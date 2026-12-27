import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit333356
namespace Cert333356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert333356
namespace Q7.Orbit333356
open Cert333356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s23720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043681222930297585694) (lf 57349) (lf 57349)) (node (lf 31339772796951) (lf 141304022384722) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357895706) (lf 134148203888666) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3285391)) (node (node (lf 96217938927759) (lf 9372026952319524274228) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819226783) (lf 891787500392595464) (lf 12819226783) (lf 12819226783)) (node (lf 9445732885817342951584) (lf 13288128562) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391797)) (node (node (lf 51129237069837) (lf 134151224172660) (lf 51129237069837) (lf 51129237069837)) (node (lf 14027399365) (lf 7305658328797149446158) (lf 14027399365) (lf 14027399365)) (node (lf 69826572574767) (lf 909834884250943556) (lf 69826572574767) (lf 69826572574767)) (lf 3178869)) (node (node (lf 11342749833) (lf 17248337958) (lf 11342749833) (lf 11342749833)) (node (lf 7583965201) (lf 13153894422) (lf 7583965201) (lf 7583965201)) (lf 13872528070710259286072) (lf 7600770212876601507868))) (node (node (node (lf 4764852231) (lf 9371765739143089799212) (lf 4764852231) (lf 4764852231)) (node (lf 3825541145) (lf 630578717978099720) (lf 3825541145) (lf 3825541145)) (node (lf 6241755165) (lf 129753378816036) (lf 6241755165) (lf 6241755165)) (lf 3244303)) (node (node (lf 7674638256168252850316) (lf 8043699252721969889338) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2105533) (lf 9395453964) (lf 2105533) (lf 2105533)) (node (lf 909351) (lf 111063962566726) (lf 909351) (lf 909351)) (lf 3195205)) (node (node (lf 52231030431767) (lf 1157554856002420748) (lf 52231030431767) (lf 52231030431767)) (node (lf 59928551710789) (lf 135249460641806) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 9076897073632771997770) (lf 2007157) (lf 2007157)) (lf 3375485)) (node (node (lf 1062952877965025444) (lf 17248600134) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 64327403610195) (lf 111058056986646) (lf 64327403610195) (lf 64327403610195)) (lf 9372081034555501134042) (lf 9371729701549977747484))) (node (node (node (lf 92369178460297) (lf 7822257252446690033710) (lf 92369178460297) (lf 92369178460297)) (node (lf 137451705696443) (lf 1107960283042856968) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967070935) (lf 1062939679261343780) (lf 14967070935) (lf 14967070935)) (lf 3277083)) (node (node (lf 47832447000599) (lf 9298122895628379537484) (lf 47832447000599) (lf 47832447000599)) (node (lf 125908377247941) (lf 76973196328972) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846266603) (lf 16509747282) (lf 16846266603) (lf 16846266603)) (lf 3457357)) (node (node (lf 1319057) (lf 141298384551958) (lf 1319057) (lf 1319057)) (node (lf 8707854109071898132676) (lf 78072708218894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664330421) (lf 8043483056850111528976)) (node (node (lf 3288719377) (lf 141300398063666) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003799) (lf 90165456699418) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792886373586534460) (lf 9371864809538799108124))) (node (node (node (lf 81000834017446539126980612) (lf 9150566940944269787182) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16980091061) (lf 8707610875103090622472) (lf 16980091061) (lf 16980091061)) (node (lf 729121) (lf 11140972582) (lf 729121) (lf 729121)) (lf 3457321)) (node (node (lf 32437673631771) (lf 9298239993616737894484) (lf 32437673631771) (lf 32437673631771)) (node (lf 14362984647) (lf 891790796242763790) (lf 14362984647) (lf 14362984647)) (node (lf 130307900154029) (lf 108857154650162) (lf 130307900154029) (lf 130307900154029)) (lf 3408225)) (node (node (lf 100617059377319) (lf 2105370) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858267791) (lf 11006148630) (lf 114912858267791) (lf 114912858267791)) (lf 136905775538359) (lf 8043483061248158040088)) (node (node (lf 11879653521) (lf 1157536168196784198) (lf 11879653521) (lf 11879653521)) (node (lf 14564384969) (lf 15838576666) (lf 14564384969) (lf 14564384969)) (lf 1153061709118423230) (lf 8043564129339985739806)))) (node (node (node (node (lf 872488965) (lf 8043708244528061857822) (lf 872488965) (lf 872488965)) (node (lf 65424633258023) (lf 1157560360003092588) (lf 65424633258023) (lf 65424633258023)) (node (lf 122060556427466) (lf 135247849963546) (lf 122060556427466) (lf 122060556427466)) (lf 3350935)) (node (node (lf 113260302041231) (lf 7896134305132256542774) (lf 113260302041231) (lf 113260302041231)) (node (lf 516153) (lf 74774173335560) (lf 516153) (lf 516153)) (node (lf 16242262244) (lf 901170) (lf 16242262244) (lf 16242262244)) (lf 3424567)) (node (node (lf 10478164998020239958028) (lf 17248092168) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1486237360290627659) (lf 747675610851360782) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69826438094895) (lf 1126007667170099268) (lf 69826438094895) (lf 69826438094895)) (lf 3252619)) (node (node (lf 59926672416805) (lf 141298384912422) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448465) (lf 15838576662) (lf 14027448465) (lf 14027448465)) (lf 16712114361) (lf 8855148809891132719132))) (node (node (node (lf 13745036271623) (lf 8043699245025388494892) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416639145) (lf 639585917232857096) (lf 12416639145) (lf 12416639145)) (node (lf 16980353243) (lf 137449960325156) (lf 16980353243) (lf 16980353243)) (lf 3457297)) (node (node (lf 1482905) (lf 9371873833230728282170) (lf 1482905) (lf 1482905)) (node (lf 2105521) (lf 90169349013516) (lf 2105521) (lf 2105521)) (node (lf 16711983305) (lf 134153707094086) (lf 16711983305) (lf 16711983305)) (lf 3342661)) (node (node (lf 122056529404046) (lf 738678859104550926) (lf 122056529404046) (lf 122056529404046)) (node (lf 44535388872717) (lf 1062927584633176078) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727329169461) (lf 1126035154961088622) (lf 68727329169461) (lf 68727329169461)) (lf 3473789)) (node (node (lf 8707709976289488437388) (lf 1056850) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308438262711230532) (lf 7382646806) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 9298289549712696230074) (lf 9371765730346996776988))) (node (node (node (lf 900812294652559497) (lf 9297996778346138517550) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16778772667) (lf 909801896485797896) (lf 16778772667) (lf 16778772667)) (node (lf 14967038159) (lf 1125990074984054820) (lf 14967038159) (lf 14967038159)) (lf 3391773)) (node (node (lf 10256777031044749778950) (lf 9298239989218691383372) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 125358554284229) (lf 738668406630432782) (lf 125358554284229) (lf 125358554284229)) (node (lf 1941613) (lf 135255768875116) (lf 1941613) (lf 1941613)) (lf 3162451)) (node (node (lf 1315075283132653572) (lf 141300398063638) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1695823) (lf 9224434964440348983310) (lf 1695823) (lf 1695823)) (lf 9150688575524852891828) (lf 9371765723749927010320)) (node (node (lf 7583703085) (lf 141303619682354) (lf 7583703085) (lf 7583703085)) (node (lf 1108007568621101254) (lf 1125990074983677978) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9445872513899808129212) (lf 8855419025868775440412))) (node (node (node (lf 94568470151309) (lf 9298239972726016966702) (lf 94568470151309) (lf 94568470151309)) (node (lf 4228341807) (lf 108860778528776) (lf 4228341807) (lf 4228341807)) (node (lf 1827025) (lf 91264968441894) (lf 1827025) (lf 1827025)) (lf 3457325)) (node (node (lf 50031738724379) (lf 9372081014206750490710) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 1098956382188814350) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057627309) (lf 111058056986674) (lf 132507057627309) (lf 132507057627309)) (lf 3514795)) (node (node (lf 1384489) (lf 141303619682330) (lf 1384489) (lf 1384489)) (node (lf 122609439662223) (lf 90167335747606) (lf 122609439662223) (lf 122609439662223)) (lf 140204310421719) (lf 9371765728147973521432)) (node (node (lf 168229171806259) (lf 1157560357452955718) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564368537) (lf 16778215450) (lf 14564368537) (lf 14564368537)) (lf 1056893) (lf 6863008537417445982238)))) (node (node (node (node (lf 4630618117) (lf 9150566932148176764958) (lf 4630618117) (lf 4630618117)) (node (lf 104465954168998) (lf 141303753916526) (lf 104465954168998) (lf 104465954168998)) (node (lf 137453853434058) (lf 747687701452734500) (lf 137453853434058) (lf 137453853434058)) (lf 3514795)) (node (node (lf 9346855575561) (lf 9371900852629469298742) (lf 9346855575561) (lf 9346855575561)) (node (lf 1056825) (lf 9224434961141814099976) (lf 1056825) (lf 1056825)) (node (lf 1876133) (lf 108864805060676) (lf 1876133) (lf 1876133)) (lf 3375425)) (node (node (lf 1302559) (lf 88519813742600) (lf 1302559) (lf 1302559)) (node (lf 120410416455883) (lf 9529868302) (lf 120410416455883) (lf 120410416455883)) (node (lf 111225898279995991998988336) (lf 909835983762571334) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3473785)) (node (node (lf 11068532865973856010252) (lf 1107976775717404705) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16174948497) (lf 16778215446) (lf 16174948497) (lf 16174948497)) (lf 69827377979451) (lf 6862945485923151052828))) (node (node (node (lf 40134926082057) (lf 9371927868729675431980) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416524441) (lf 9002650693891923230728) (lf 12416524441) (lf 12416524441)) (node (lf 14832803997) (lf 90167335862308) (lf 14832803997) (lf 14832803997)) (lf 3277079)) (node (node (lf 1745077) (lf 9298140900131284402234) (lf 1745077) (lf 1745077)) (node (lf 46734412161093) (lf 107761535320076) (lf 46734412161093) (lf 46734412161093)) (node (lf 16174882985) (lf 129755928952906) (lf 16174882985) (lf 16174882985)) (lf 3490121)) (node (node (lf 1318945) (lf 17248141326) (lf 1318945) (lf 1318945)) (node (lf 130305886871749) (lf 882783597793673230) (lf 130305886871749) (lf 130305886871749)) (lf 139104664576213) (lf 3383707)) (node (node (lf 61027123585039) (lf 2105454) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832804037) (lf 1126029657402867734) (lf 14832804037) (lf 14832804037)) (lf 68727732084829) (lf 7896044218846057807900))) (node (node (node (lf 1812062219) (lf 9371864819434403758126) (lf 1812062219) (lf 1812062219)) (node (lf 8389107771) (lf 1125974681820807176) (lf 8389107771) (lf 8389107771)) (node (lf 14966972575) (lf 1107975676206366756) (lf 14966972575) (lf 14966972575)) (lf 3490079)) (node (node (lf 10330428900450345598984) (lf 9372081008709192351820) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 5839069255) (lf 78072707727374) (lf 5839069255) (lf 5839069255)) (node (lf 68726792233005) (lf 16778215534) (lf 68726792233005) (lf 68726792233005)) (lf 3293523)) (node (node (lf 125906229502117) (lf 141303082745878) (lf 125906229502117) (lf 125906229502117)) (node (lf 43435743043599) (lf 91262015455254) (lf 43435743043599) (lf 43435743043599)) (lf 8523817079) (lf 9371864802941729341456)) (node (node (lf 91882494582086001678942224) (lf 107762944720964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120901719) (lf 91266847391770) (lf 8120901719) (lf 8120901719)) (lf 69827243663455) (lf 9372026939125384740892))) (node (node (node (lf 918828892453732493) (lf 9371765743541136310324) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228309023) (lf 9127706632) (lf 4228309023) (lf 4228309023)) (node (lf 1810641) (lf 909818391576526886) (lf 1810641) (lf 1810641)) (lf 3211569)) (node (node (lf 50031738707979) (lf 9372063002007264231514) (lf 50031738707979) (lf 50031738707979)) (node (lf 114912455614661) (lf 7453223274187839537166) (lf 114912455614661) (lf 114912455614661)) (node (lf 9298240007368016167116) (lf 135247849734194) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3285391)) (node (node (lf 10920724719606218145800) (lf 141298250432548) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 999913480378695822) (lf 909818389160312854) (lf 999913480378695822) (lf 999913480378695822)) (lf 1144050661371822294) (lf 6198817663272125448220)) (node (node (lf 33538661834789) (lf 141300801060938) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626206978075) (lf 909834881834975258) (lf 67626206978075) (lf 67626206978075)) (lf 2105597) (lf 7527109338470707314718)))) (node (node (node (node (lf 2617319431) (lf 9372080983420424912926) (lf 2617319431) (lf 2617319431)) (node (lf 3825655833) (lf 1157562559563251828) (lf 3825655833) (lf 3825655833)) (node (lf 6241869853) (lf 107763145932836) (lf 6241869853) (lf 6241869853)) (lf 3211529)) (node (node (lf 82209907429036952849055752) (lf 9372026953419035902006) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564833) (lf 639588120282644492) (lf 1564833) (lf 1564833)) (node (lf 16443547845) (lf 13154238532) (lf 16443547845) (lf 16443547845)) (lf 3506497)) (node (node (lf 34636696870927) (lf 1107974028146950152) (lf 34636696870927) (lf 34636696870927)) (node (lf 128656686547147) (lf 9530130446) (lf 128656686547147) (lf 128656686547147)) (node (lf 16577896691) (lf 1062960570116702282) (lf 16577896691) (lf 16577896691)) (lf 3219847)) (node (node (lf 103915460010125) (lf 2105394) (lf 103915460010125) (lf 103915460010125)) (node (lf 185823505580115) (lf 129749620244502) (lf 185823505580115) (lf 185823505580115)) (lf 1702429936633724986) (lf 9297933718055750565916))) (node (node (node (lf 92919001391241) (lf 9371756733043346669614) (lf 92919001391241) (lf 92919001391241)) (node (lf 34638576115739) (lf 9126985736) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523604059) (lf 909817290185850916) (lf 8523604059) (lf 8523604059)) (lf 3490073)) (node (node (lf 14295670941) (lf 9372026963314640552008) (lf 14295670941) (lf 14295670941)) (node (lf 1459208065542299652) (lf 9396142092) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 131956697792680) (lf 137452510462026) (lf 131956697792680) (lf 131956697792680)) (lf 3260747)) (node (node (lf 270353) (lf 1098966829294845966) (lf 270353) (lf 270353)) (node (lf 130305886871693) (lf 909805195557945358) (lf 130305886871693) (lf 130305886871693)) (lf 139104933028021) (lf 3506559)) (node (node (lf 105015105872015) (lf 17248977012) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 747687700647411738) (lf 1761367) (lf 1761367)) (lf 114852675792889672658419804) (lf 9297996768450533867548))) (node (node (node (lf 24740957921293) (lf 9371873826633658515502) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107757) (lf 8707601867903835865096) (lf 8389107757) (lf 8389107757)) (node (lf 778273) (lf 108862791794726) (lf 778273) (lf 778273)) (lf 3309861)) (node (node (lf 12416393353) (lf 9372026966613175435342) (lf 12416393353) (lf 12416393353)) (node (lf 12027664488512367419398) (lf 738668406630465550) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 132507057873101) (lf 891820483057057842) (lf 132507057873101) (lf 132507057873101)) (lf 3539285)) (node (node (lf 1368103) (lf 141303753916438) (lf 1368103) (lf 1368103)) (node (lf 61029271330831) (lf 134148203429910) (lf 61029271330831) (lf 61029271330831)) (lf 66528440148023) (lf 9372026932528314974224)) (node (node (lf 16174686383) (lf 1157559257807093828) (lf 16174686383) (lf 16174686383)) (node (lf 8120901705) (lf 13153894426) (lf 8120901705) (lf 8120901705)) (lf 115457138711704186097745982) (lf 6862963501421172195358))) (node (node (node (lf 43432789811215) (lf 9150566944242804670516) (lf 43432789811215) (lf 43432789811215)) (node (lf 8523341855) (lf 882780298319118344) (lf 8523341855) (lf 8523341855)) (node (lf 2105561) (lf 1107976775717765158) (lf 2105561) (lf 2105561)) (lf 3277107)) (node (node (lf 10404369013426366930954) (lf 9372081032898448162936) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 14027399367) (lf 9076536752677232869390) (lf 14027399367) (lf 14027399367)) (node (lf 9298240007367613317292) (lf 135247849963570) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3457393)) (node (node (lf 11879653543) (lf 141298250924068) (lf 11879653543) (lf 11879653543)) (node (lf 7583965261) (lf 1098969576328445974) (lf 7583965261) (lf 7583965261)) (lf 1144050111280234678) (lf 6715326497336932417564)) (node (node (lf 11363716799950966136868) (lf 141303082745938) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 67626072694859) (lf 909835981346619418) (lf 67626072694859) (lf 67626072694859)) (lf 3187075) (lf 8855274911780210950174))))) (node (node (node (node (node (lf 90117) (lf 8043699237328807100446) (lf 90117) (lf 90117)) (node (lf 34638307680295) (lf 129753177505900) (lf 34638307680295) (lf 34638307680295)) (node (lf 138003542139083) (lf 129749754937370) (lf 138003542139083) (lf 138003542139083)) (lf 3293443)) (node (node (lf 113811198713999) (lf 8043618185729653817398) (lf 113811198713999) (lf 113811198713999)) (node (lf 17114325167) (lf 9002902895471056437256) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 13556596786) (lf 1925349) (lf 1925349)) (lf 3424565)) (node (node (lf 10478020867438799962124) (lf 137449759055994) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13490495625) (lf 7453232281387094294542) (lf 13490495625) (lf 13490495625)) (node (lf 62129856700463) (lf 9224281871739832057924) (lf 62129856700463) (lf 62129856700463)) (lf 3277173)) (node (node (lf 11879653513) (lf 141298384650278) (lf 11879653513) (lf 11879653513)) (node (lf 14027448525) (lf 13288128534) (lf 14027448525) (lf 14027448525)) (lf 13872528070710125068344) (lf 7822131141761518780444))) (node (node (node (lf 2617434119) (lf 7600896322462261133356) (lf 2617434119) (lf 2617434119)) (node (lf 8120639529) (lf 639585915622244360) (lf 8120639529) (lf 8120639529)) (node (lf 8389369885) (lf 11006754852) (lf 8389369885) (lf 8389369885)) (lf 3375377)) (node (node (lf 7674638256168252850312) (lf 9371864826031473524794) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1515681) (lf 1062926485121351692) (lf 1515681) (lf 1515681)) (node (lf 974919) (lf 13288226886) (lf 974919) (lf 974919)) (lf 3227973)) (node (node (lf 86441664369572614550798350) (lf 141296640311308) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 42336231399437) (lf 137448483930126) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727597867093) (lf 1099008059235991634) (lf 68727597867093) (lf 68727597867093)) (lf 3391869)) (node (node (lf 1062946280693858444) (lf 13557309514) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132995625029) (lf 1098989367538040854) (lf 51132995625029) (lf 51132995625029)) (lf 9372081034555501134010) (lf 8043591149838238384156))) (node (node (node (lf 109961364504713) (lf 8043618181331607306286) (lf 109961364504713) (lf 109961364504713)) (node (lf 137451705696443) (lf 1125974681820774408) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967070927) (lf 90167336124452) (lf 14967070927) (lf 14967070927)) (lf 3293467)) (node (node (lf 30238650327047) (lf 8855419052257054507084) (lf 30238650327047) (lf 30238650327047)) (node (lf 1026937276964864197) (lf 7305793435686459179020) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906726091) (lf 16778215506) (lf 15906726091) (lf 15906726091)) (lf 3490125)) (node (node (lf 1351717) (lf 1318934) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 1125977980356149262) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298276040563618513108) (lf 9371648630159615164432)) (node (node (lf 7583703087) (lf 141300800766002) (lf 7583703087) (lf 7583703087)) (node (lf 65426780905495) (lf 1062939679260966938) (lf 65426780905495) (lf 65426780905495)) (lf 139105067245805) (lf 8043708243428550230044))) (node (node (node (lf 95118293082253) (lf 9298140893534214635566) (lf 95118293082253) (lf 95118293082253)) (node (lf 16980091053) (lf 9076545756577952743432) (lf 16980091053) (lf 16980091053)) (node (lf 1056849) (lf 134151559610406) (lf 1056849) (lf 1056849)) (lf 3506473)) (node (node (lf 50029859676187) (lf 9372026969911710318676) (lf 50029859676187) (lf 50029859676187)) (node (lf 1646665) (lf 78070828711950) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 108859033698354) (lf 139104396091621) (lf 139104396091621)) (lf 3440993)) (node (node (lf 11678318759) (lf 17247387674) (lf 11678318759) (lf 11678318759)) (node (lf 122609439695047) (lf 909817289648668694) (lf 122609439695047) (lf 122609439695047)) (lf 140204444672215) (lf 6862900447727854010392)) (node (node (lf 16174686377) (lf 1157554859894734918) (lf 16174686377) (lf 16174686377)) (node (lf 16711885015) (lf 901146) (lf 16711885015) (lf 16711885015)) (lf 1153061708849987774) (lf 6862999530218191224862)))) (node (node (node (node (lf 2483101701) (lf 8043735266125826129950) (lf 2483101701) (lf 2483101701)) (node (lf 65424633258007) (lf 1126029660020228204) (lf 65424633258007) (lf 65424633258007)) (node (lf 137453853442267) (lf 1108019656671526938) (lf 137453853442267) (lf 137453853442267)) (lf 3416479)) (node (node (lf 113261375783055) (lf 8855364996966898057270) (lf 113261375783055) (lf 113261375783055)) (node (lf 516145) (lf 1098953083654389768) (lf 516145) (lf 516145)) (node (lf 1941733) (lf 16375513138) (lf 1941733) (lf 1941733)) (lf 3473719)) (node (node (lf 12684861581) (lf 1157532865501102088) (lf 12684861581) (lf 12684861581)) (node (lf 1486230763086635018) (lf 9002758783581515202574) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1974385) (lf 9003074065242245660740) (lf 1974385) (lf 1974385)) (lf 3408249)) (node (node (lf 59927477723173) (lf 1157554857747251238) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432137) (lf 901142) (lf 14027432137) (lf 14027432137)) (lf 9445854497302812229816) (lf 9150296715071022415900))) (node (node (node (lf 13745036271621) (lf 9371864818334892130348) (lf 13745036271621) (lf 13745036271621)) (node (lf 16711622839) (lf 7231763262812585050120) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 882795691481907236) (lf 14832853149) (lf 14832853149)) (lf 3490065)) (node (node (lf 1745049) (lf 8043735281518988918842) (lf 1745049) (lf 1745049)) (node (lf 2105505) (lf 738667312084975628) (lf 2105505) (lf 2105505)) (node (lf 15369576617) (lf 135253218738246) (lf 15369576617) (lf 15369576617)) (lf 3211591)) (node (node (lf 122058542678175) (lf 747686058359308302) (lf 122058542678175) (lf 122058542678175)) (node (lf 59928551661581) (lf 78072707956750) (lf 59928551661581) (lf 59928551661581)) (lf 1675407239156768820) (lf 3506557)) (node (node (lf 1433647) (lf 2105426) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 134148203888662) (lf 134704738771141) (lf 134704738771141)) (lf 9372076526007534436538) (lf 7379535384781250838556))) (node (node (node (lf 1006739467) (lf 9371783754641110941742) (lf 1006739467) (lf 1006739467)) (node (lf 4094124085) (lf 1062924286098096136) (lf 4094124085) (lf 4094124085)) (node (lf 17114587351) (lf 1062939679395774500) (lf 17114587351) (lf 17114587351)) (lf 3440925)) (node (node (lf 10256777044238889312262) (lf 9372026965513663807564) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 125358554316997) (lf 9529638926) (lf 125358554316997) (lf 125358554316997)) (node (lf 68727060930637) (lf 137454792163436) (lf 68727060930637) (lf 68727060930637)) (lf 3195219)) (node (node (lf 1315079681179164676) (lf 141300800765974) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 44535523139655) (lf 1098956382189502478) (lf 44535523139655) (lf 44535523139655)) (lf 9298262528114529304756) (lf 8043618164838932889616)) (node (node (lf 3288670225) (lf 141303753916466) (lf 3288670225) (lf 3288670225)) (node (lf 122060287959238) (lf 11140382746) (lf 122060287959238) (lf 122060287959238)) (lf 9445872510601273245884) (lf 9150566931048665137180))) (node (node (node (lf 112160656195725) (lf 9372026949020989390894) (lf 112160656195725) (lf 112160656195725)) (node (lf 4228341791) (lf 111059801817096) (lf 4228341791) (lf 4228341791)) (node (lf 2105567) (lf 882796791933206566) (lf 2105567) (lf 2105567)) (lf 3522861)) (node (node (lf 32437673615371) (lf 9150666044325327929434) (lf 32437673615371) (lf 32437673615371)) (node (lf 12101460473106039095364) (lf 6125057700878335901710) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 139104127590605) (lf 1126010965704917042) (lf 139104127590605) (lf 139104127590605)) (lf 3539297)) (node (node (lf 22542605918217) (lf 141304022384666) (lf 22542605918217) (lf 22542605918217)) (node (lf 999913480378728646) (lf 1098968476816801814) (lf 999913480378728646) (lf 999913480378728646)) (lf 140204310421687) (lf 8043618169236979400728)) (node (node (lf 1482805) (lf 111061479604298) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 5503336474) (lf 1794139) (lf 1794139)) (lf 1056889) (lf 8043600158137004769310)))) (node (node (node (node (lf 4630814725) (lf 9298140884738121613342) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974287311014) (lf 137449758998638) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241869909) (lf 7453232293481722200100) (lf 6241869909) (lf 6241869909)) (lf 3547567)) (node (node (lf 82209907356971112272592904) (lf 9371909859828724056118) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 96718788214909369626001440) (lf 1098953083654619144) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16443613413) (lf 111063828348996) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 17044242358287) (lf 141296371875848) (lf 17044242358287) (lf 17044242358287)) (node (lf 129206509478091) (lf 107761669537806) (lf 129206509478091) (lf 129206509478091)) (node (lf 13577380161132323012656) (lf 108859033796678) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3506553)) (node (node (lf 90673421238059478307602444) (lf 1157560355305472038) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50033618231379) (lf 107756703334422) (lf 50033618231379) (lf 50033618231379)) (lf 68727731871803) (lf 8043537106642709839900))) (node (node (node (lf 79790579942186610048679940) (lf 9372026947921477763116) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1531963) (lf 74768535699464) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 1098968476816916516) (lf 16980353229) (lf 16980353229)) (lf 3408153)) (node (node (lf 12147990681) (lf 9371927876426256826426) (lf 12147990681) (lf 12147990681)) (node (lf 42336097181701) (lf 108861046964236) (lf 42336097181701) (lf 42336097181701)) (node (lf 16711753897) (lf 13556891722) (lf 16711753897) (lf 16711753897)) (lf 3162443)) (node (node (lf 270367) (lf 88520215904270) (lf 270367) (lf 270367)) (node (lf 112713566560397) (lf 7453376396575170412558) (lf 112713566560397) (lf 112713566560397)) (lf 139104664576181) (lf 3408255)) (node (node (lf 11142328850567662002190) (lf 16375513121) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16443482325) (lf 134148204118038) (lf 16443482325) (lf 16443482325)) (lf 68727732019293) (lf 8043618171436002656284))) (node (node (node (lf 5033287691) (lf 7822347324439237607470) (lf 5033287691) (lf 5033287691)) (node (lf 4094074909) (lf 6125057697579801018376) (lf 4094074909) (lf 4094074909)) (node (lf 17114587295) (lf 1125990074984284196) (lf 17114587295) (lf 17114587295)) (lf 3522847)) (node (node (lf 10330573028833030774806) (lf 9150548944137946316878) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4899528711) (lf 1098956382188781582) (lf 4899528711) (lf 4899528711)) (node (lf 1639378441600868396) (lf 135256305746036) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3342675)) (node (node (lf 125355869667493) (lf 17247879190) (lf 125355869667493) (lf 125355869667493)) (node (lf 52232104534031) (lf 213014) (lf 52232104534031) (lf 52232104534031)) (lf 69827109511255) (lf 9150566924451595370512)) (node (node (lf 11879702701) (lf 141300398178372) (lf 11879702701) (lf 11879702701)) (node (lf 5973401625) (lf 1098969576328445978) (lf 5973401625) (lf 5973401625)) (lf 69827243663423) (lf 9372080982320913285148))) (node (node (node (lf 1171471) (lf 8043618184630142189620) (lf 1171471) (lf 1171471)) (node (lf 8523341879) (lf 134149546344456) (lf 8523341879) (lf 8523341879)) (node (lf 2105565) (lf 9076707902657212792870) (lf 2105565) (lf 2105565)) (lf 3326257)) (node (node (lf 10404224882845128286218) (lf 9298276037806919712880) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 119310502125765) (lf 738668409717555214) (lf 119310502125765) (lf 119310502125765)) (node (lf 9298240007368016167084) (lf 137447141425202) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375473)) (node (node (lf 10920724719606218129416) (lf 1157532867380150308) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5436465225) (lf 91264968343574) (lf 5436465225) (lf 5436465225)) (lf 1144050661371822262) (lf 6346391615862070296604)) (node (node (lf 64325524299827) (lf 1157559258209747018) (lf 64325524299827) (lf 64325524299827)) (node (lf 52232909905947) (lf 107757643005978) (lf 52232909905947) (lf 52232909905947)) (lf 2105593) (lf 7822257243650597011486)))) (node (node (node (node (lf 4764803079) (lf 9371765736944066543656) (lf 4764803079) (lf 4764803079)) (node (lf 8120639543) (lf 1126035157578367094) (lf 8120639543) (lf 8120639543)) (node (lf 8389369941) (lf 108862657576996) (lf 8389369941) (lf 8389369941)) (lf 3178765)) (node (node (lf 79724190736521) (lf 9372062982216054931510) (lf 79724190736521) (lf 79724190736521)) (node (lf 2105535) (lf 1098955282677153804) (lf 2105535) (lf 2105535)) (node (lf 15369543845) (lf 134153572876356) (lf 15369543845) (lf 15369543845)) (lf 3522881)) (node (node (lf 52228882915343) (lf 1125988426656464904) (lf 52228882915343) (lf 52228882915343)) (node (lf 128657491853515) (lf 129751902421006) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846332147) (lf 9003074068540780544074) (lf 16846332147) (lf 16846332147)) (lf 3244411)) (node (node (lf 130303739076749) (lf 13154656324) (lf 130303739076749) (lf 130303739076749)) (node (lf 185823505596499) (lf 7382384662) (lf 185823505596499) (lf 185823505596499)) (lf 140204713140467) (lf 9371720694350722990108))) (node (node (node (lf 110511187435657) (lf 7600878309163263246382) (lf 110511187435657) (lf 110511187435657)) (node (lf 67624193450011) (lf 74772293795848) (lf 67624193450011) (lf 67624193450011)) (node (lf 6376087583) (lf 8707773020082839044132) (lf 6376087583) (lf 6376087583)) (lf 3522841)) (node (node (lf 116560313417880) (lf 9298086866831360507980) (lf 116560313417880) (lf 116560313417880)) (node (lf 1459212463588810756) (lf 134149814779916) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 136354744303784) (lf 15838576722) (lf 136354744303784) (lf 136354744303784)) (lf 3293515)) (node (node (lf 1319071) (lf 1157560353694859278) (lf 1319071) (lf 1319071)) (node (lf 130306155323533) (lf 8707773007988211138574) (lf 130306155323533) (lf 130306155323533)) (lf 136905641074869) (lf 3539327)) (node (node (lf 104465417232550) (lf 16510099574) (lf 104465417232550) (lf 104465417232550)) (node (lf 52232641470487) (lf 11006148634) (lf 52232641470487) (lf 52232641470487)) (lf 114852675792889672658419772) (lf 9371783744745506291740))) (node (node (node (lf 42333143965709) (lf 8855392014166615818286) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107741) (lf 738665113061720072) (lf 8389107741) (lf 8389107741)) (node (lf 761945) (lf 111061815083046) (lf 761945) (lf 761945)) (lf 3326245)) (node (node (lf 14563877001) (lf 9372062995410194464846) (lf 14563877001) (lf 14563877001)) (node (lf 118211393167559) (lf 747675606019424270) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507057873069) (lf 107757643006002) (lf 132507057873069) (lf 132507057873069)) (lf 3359067)) (node (node (lf 30239321546759) (lf 137449758998550) (lf 30239321546759) (lf 30239321546759)) (node (lf 100948774286038799349235726) (lf 135247849275414) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826975031351) (lf 9372080975723843518480)) (node (node (lf 11879686313) (lf 1157560357318737988) (lf 11879686313) (lf 11879686313)) (node (lf 5973286937) (lf 13288128538) (lf 5973286937) (lf 5973286937)) (lf 115457138711701987074490430) (lf 8043555122140730982430))) (node (node (node (lf 43433863553039) (lf 9298140896832749518900) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292335) (lf 74772294025224) (lf 12819292335) (lf 12819292335)) (node (lf 1777825) (lf 1062940778907402278) (lf 1777825) (lf 1777825)) (lf 3309875)) (node (node (lf 10404369013426501148682) (lf 88520082333708) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14564270279) (lf 91268994875406) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 891820483862380612) (lf 8523751535) (lf 8523751535)) (lf 3482023)) (node (node (lf 101716168335497) (lf 1098968479837356068) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436448785) (lf 1107976775717404694) (lf 5436448785) (lf 5436448785)) (lf 2039929) (lf 6862900449926877265948)) (node (node (lf 16443154597) (lf 17247879250) (lf 16443154597) (lf 16443154597)) (node (lf 50033349713947) (lf 1098987168514752538) (lf 50033349713947) (lf 50033349713947)) (lf 3195139) (lf 9150422816960100646942))))) (node (node (node (node (node (lf 90119) (lf 9298077834343338311710) (lf 90119) (lf 90119)) (node (lf 34638307680279) (lf 141303082762348) (lf 34638307680279) (lf 34638307680279)) (node (lf 138003676356811) (lf 1099008059235991578) (lf 138003676356811) (lf 138003676356811)) (lf 3318163)) (node (node (lf 113811198828687) (lf 9371846809433940754486) (lf 113811198828687) (lf 113811198828687)) (node (lf 17114325151) (lf 9076689871766028861448) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 671794) (lf 1990885) (lf 1990885)) (lf 3506485)) (node (node (lf 10478164998020239958042) (lf 1157502079175065608) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7969930299079227113608) (lf 747675608972312590) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8523735119) (lf 1062957271447388228) (lf 8523735119) (lf 8523735119)) (lf 3309941)) (node (node (lf 6789194545579406164104) (lf 1157532867514368038) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448521) (lf 13556596758) (lf 14027448521) (lf 14027448521)) (lf 16712130805) (lf 7895918118056491204636))) (node (node (node (lf 4764917767) (lf 8043618180232095678508) (lf 4764917767) (lf 4764917767)) (node (lf 8120639513) (lf 6051171642093026263048) (lf 8120639513) (lf 8120639513)) (node (lf 14832853205) (lf 134151425392676) (lf 14832853205) (lf 14832853205)) (lf 3408145)) (node (node (lf 7674638256168252833928) (lf 8043708259921224646714) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105529) (lf 76973196132364) (lf 2105529) (lf 2105529)) (node (lf 974887) (lf 129755660517446) (lf 974887) (lf 974887)) (lf 3260741)) (node (node (lf 86441664369572614550765582) (lf 1157559254048997388) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 59929625469003) (lf 909805195020877838) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727597867061) (lf 9224471044914414518380) (lf 68727597867061) (lf 68727597867061)) (lf 3416479)) (node (node (lf 1062952877965025420) (lf 17248632906) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 64327135158341) (lf 1107996566926999574) (lf 64327135158341) (lf 64327135158341)) (lf 9372081034555501002938) (lf 6863008536317934354460))) (node (node (node (lf 109962438246537) (lf 8855274920576303972398) (lf 109962438246537) (lf 109962438246537)) (node (lf 137451705696443) (lf 738665108095582216) (lf 137451705696443) (lf 137451705696443)) (node (lf 17114587355) (lf 1098968476817178660) (lf 17114587355) (lf 17114587355)) (lf 3326235)) (node (node (lf 47832447049751) (lf 9298140910026889052236) (lf 47832447049751) (lf 47832447049751)) (node (lf 116561924391109) (lf 882782500161093644) (lf 116561924391109) (lf 116561924391109)) (node (lf 16846250187) (lf 15838593132) (lf 16846250187) (lf 16846250187)) (lf 3539277)) (node (node (lf 10773132750418941878276) (lf 2105366) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8707854109071898132620) (lf 1062927584767868942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298276040563618513076) (lf 6862900443329807499280)) (node (node (lf 3288703017) (lf 141303082745906) (lf 3288703017) (lf 3288703017)) (node (lf 135804250415303) (lf 90167335747610) (lf 135804250415303) (lf 135804250415303)) (lf 139105067245789) (lf 8043735265026314502172))) (node (node (node (lf 112711552868493) (lf 9371927869829187059758) (lf 112711552868493) (lf 112711552868493)) (node (lf 16980091037) (lf 9127215112) (lf 16980091037) (lf 16980091037)) (node (lf 106390194915959185433296928) (lf 135251071254566) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522857)) (node (node (lf 32437539397643) (lf 9298140915524447191126) (lf 32437539397643) (lf 32437539397643)) (node (lf 44535120453701) (lf 1062927584632979470) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091597) (lf 111056177938482) (lf 139104396091597) (lf 139104396091597)) (lf 3473761)) (node (node (lf 12215189671) (lf 129753177489434) (lf 12215189671) (lf 12215189671)) (node (lf 113813078204559) (lf 90165456699414) (lf 113813078204559) (lf 113813078204559)) (lf 140204444672183) (lf 8043492068447412797464)) (node (node (lf 168228903354419) (lf 141300532625478) (lf 168228903354419) (lf 168228903354419)) (node (lf 14564368585) (lf 16375513114) (lf 14564368585) (lf 14564368585)) (lf 2105473) (lf 7822230222052832739358)))) (node (node (node (node (lf 4630585349) (lf 8043744273325080887326) (lf 4630585349) (lf 4630585349)) (node (lf 65424633159703) (lf 1157562559026380908) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126021967399051466) (lf 1126034055449444378) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3449251)) (node (node (lf 113261375897743) (lf 9150512902146787754038) (lf 113261375897743) (lf 113261375897743)) (node (lf 499761) (lf 1062924286232985608) (lf 499761) (lf 499761)) (node (lf 2007269) (lf 16509747250) (lf 2007269) (lf 2007269)) (lf 3506487)) (node (node (lf 14832345229) (lf 1062938031873163272) (lf 14832345229) (lf 14832345229)) (node (lf 1486237360156401674) (lf 9076545759876487626766) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 62129856946257) (lf 1098986069003452484) (lf 62129856946257) (lf 62129856946257)) (lf 3424633)) (node (node (lf 59926403915789) (lf 141298385141798) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432081) (lf 16375513110) (lf 14027432081) (lf 14027432081)) (lf 2056315) (lf 9297870667660967264284))) (node (node (node (lf 22541666230281) (lf 8855419034664868462636) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416622761) (lf 7305550239107557474312) (lf 12416622761) (lf 12416622761)) (node (lf 14832804045) (lf 909817289648783396) (lf 14832804045) (lf 14832804045)) (lf 3522833)) (node (node (lf 1482909) (lf 8855419042361449857082) (lf 1482909) (lf 1482909)) (node (lf 9445588753034933305504) (lf 91268860657676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16712081609) (lf 137452242026566) (lf 16712081609) (lf 16712081609)) (lf 3408201)) (node (node (lf 999903581619609742) (lf 1157516373229092878) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 100344827939109294114947084) (lf 1107963581577969678) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1675405039931916340) (lf 3539325)) (node (node (lf 61026184060943) (lf 17248911468) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564368581) (lf 129749754937366) (lf 14564368581) (lf 14564368581)) (lf 2072701) (lf 7527109337371195686940))) (node (node (node (lf 1812045835) (lf 8043699246124900122670) (lf 1812045835) (lf 1812045835)) (node (lf 4094124077) (lf 74774172876808) (lf 4094124077) (lf 4094124077)) (node (lf 14967038111) (lf 9003074047650059616292) (lf 14967038111) (lf 14967038111)) (lf 3473693)) (node (node (lf 10256777044239291965446) (lf 9298276018015710412876) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1630279) (lf 78068681195534) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 16375513198) (lf 68727060930605) (lf 68727060930605)) (lf 3227987)) (node (node (lf 1315079681447600132) (lf 17247649814) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 52232104534087) (lf 9076897040647423164430) (lf 52232104534087) (lf 52232104534087)) (lf 9298276040562678857908) (lf 9371783738148436525072)) (node (node (lf 7583703081) (lf 141304022384690) (lf 7583703081) (lf 7583703081)) (node (lf 135254830153943) (lf 909818389160312858) (lf 135254830153943) (lf 135254830153943)) (lf 2089087) (lf 9298140883638609985564))) (node (node (node (lf 112161729937549) (lf 9372062977818008420398) (lf 112161729937549) (lf 112161729937549)) (node (lf 8523341883) (lf 9127477256) (lf 8523341883) (lf 8523341883)) (node (lf 1826977) (lf 909818389697478694) (lf 1826977) (lf 1826977)) (lf 3359023)) (node (node (lf 50029859659787) (lf 9298239996915272777818) (lf 50029859659787) (lf 50029859659787)) (node (lf 12101460473106039095304) (lf 90169483231246) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 139104127590573) (lf 129749620506674) (lf 139104127590573) (lf 139104127590573)) (lf 3178861)) (node (node (lf 26940786647049) (lf 11007172644) (lf 26940786647049) (lf 26940786647049)) (node (lf 8191291231262545068174) (lf 1125990074983677974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 135805995245751) (lf 9371864807339775852568)) (node (node (lf 31339638579237) (lf 141300800831562) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278171) (lf 129749620244506) (lf 51133398278171) (lf 51133398278171)) (lf 1056881) (lf 9371765731446508404766)))) (node (node (node (node (lf 1006706695) (lf 9371927861033094037534) (lf 1006706695) (lf 1006706695)) (node (lf 135252682408119) (lf 141304022384750) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241869901) (lf 747687703600218148) (lf 6241869901) (lf 6241869901)) (lf 3383707)) (node (node (lf 82209907429036952849072140) (lf 9298140897932261146678) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564861) (lf 6051171644292049518604) (lf 1564861) (lf 1564861)) (node (lf 15906676933) (lf 13154009156) (lf 15906676933) (lf 15906676933)) (lf 3440961)) (node (node (lf 34636696870935) (lf 1098966828892192776) (lf 34636696870935) (lf 34636696870935)) (node (lf 129207314800843) (lf 108861181181966) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132188794928) (lf 111058057052234) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3539321)) (node (node (lf 97318390243469) (lf 1157562554328760358) (lf 97318390243469) (lf 97318390243469)) (node (lf 1522266157846528083) (lf 108856349179926) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 69827243499579) (lf 6862963500321660567580))) (node (node (node (lf 79791760605864921497911300) (lf 9372080991117006307372) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33539064487963) (lf 738665108095549448) (lf 33539064487963) (lf 33539064487963)) (node (lf 16980353181) (lf 882795692421578788) (lf 16980353181) (lf 16980353181)) (lf 3424537)) (node (node (lf 14295474329) (lf 9372026955618059157562) (lf 14295474329) (lf 14295474329)) (node (lf 1459212463857270853) (lf 111060070252556) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 136355549839560) (lf 134153975529546) (lf 136355549839560) (lf 136355549839560)) (lf 3195211)) (node (node (lf 270365) (lf 141296774037518) (lf 270365) (lf 270365)) (node (lf 130306960629963) (lf 891790797048430606) (lf 130306960629963) (lf 130306960629963)) (lf 139104933028069) (lf 3441023)) (node (node (lf 11142328850567594819598) (lf 16375881844) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443416773) (lf 135247849963542) (lf 16443416773) (lf 16443416773)) (lf 68727329366109) (lf 8855274910680699322396))) (node (node (node (lf 5033385995) (lf 8855364992568851546158) (lf 5033385995) (lf 5033385995)) (node (lf 8389107765) (lf 90169080578056) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 11140481062) (lf 778333) (lf 778333)) (lf 3178789)) (node (node (lf 84628054252200188107210760) (lf 9371909873022863589454) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5839118407) (lf 1107963581577740302) (lf 5839118407) (lf 5839118407)) (node (lf 1639371844329504812) (lf 137455329034356) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3391829)) (node (node (lf 125356406538405) (lf 134151224066070) (lf 125356406538405) (lf 125356406538405)) (node (lf 61028197556239) (lf 111055640674326) (lf 61028197556239) (lf 61028197556239)) (lf 69827109511223) (lf 9298140877041540218896)) (node (node (lf 11879702697) (lf 1157554859760517188) (lf 11879702697) (lf 11879702697)) (node (lf 8120901717) (lf 1125991174495322138) (lf 8120901717) (lf 8120901717)) (lf 69826975227999) (lf 6862945487022662680606))) (node (node (node (lf 17043571204103) (lf 9371864822732938641460) (lf 17043571204103) (lf 17043571204103)) (node (lf 4228243487) (lf 135249057988616) (lf 4228243487) (lf 4228243487)) (node (lf 1810593) (lf 9224281855247157641254) (lf 1810593) (lf 1810593)) (lf 3162419)) (node (node (lf 10404368998033204142090) (lf 9372063014101892137072) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 13490512069) (lf 8707601871202370748430) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007368015970476) (lf 1099008059235991602) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408241)) (node (node (lf 92919941079177) (lf 1157536165915082788) (lf 92919941079177) (lf 92919941079177)) (node (lf 7583965263) (lf 1062940778772611094) (lf 7583965263) (lf 7583965263)) (lf 1117028513516011702) (lf 6420178592157042720796)) (node (node (lf 64324987412517) (lf 1157560357721391178) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232909840411) (lf 107759522054170) (lf 52232909840411) (lf 52232909840411)) (lf 2105585) (lf 7896044219945569435678)))) (node (node (node (node (lf 1543626759) (lf 8043618178033072422952) (lf 1543626759) (lf 1543626759)) (node (lf 3825639449) (lf 630578716367486984) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 111061680865316) (lf 6241820701) (lf 6241820701)) (lf 3244301)) (node (node (lf 114908697043081) (lf 9372080996614564446262) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548465) (lf 738667307118837772) (lf 1548465) (lf 1548465)) (node (lf 974959) (lf 135253084520516) (lf 974959) (lf 974959)) (lf 3547567)) (node (node (lf 52231030431771) (lf 1157516373094875148) (lf 52231030431771) (lf 52231030431771)) (node (lf 128657491869899) (lf 9530359822) (lf 128657491869899) (lf 128657491869899)) (node (lf 16846348531) (lf 9224434997425697816650) (lf 16846348531) (lf 16846348531)) (lf 3309947)) (node (node (lf 130304812884109) (lf 17248583748) (lf 130304812884109) (lf 130304812884109)) (node (lf 1744981) (lf 107757643005974) (lf 1744981) (lf 1744981)) (lf 140204713140459) (lf 6862972507520915324956))) (node (node (node (lf 110512261177481) (lf 8855256906177794457646) (lf 110512261177481) (lf 110512261177481)) (node (lf 67623924949019) (lf 74774172844040) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523604055) (lf 909817292064899108) (lf 8523604055) (lf 8523604055)) (lf 3195163)) (node (node (lf 30238650343447) (lf 9371873843126332932172) (lf 30238650343447) (lf 30238650343447)) (node (lf 1459212463857246212) (lf 135249326424076) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 136355549610152) (lf 901202) (lf 136355549610152) (lf 136355549610152)) (lf 3342667)) (node (node (lf 1319069) (lf 1157562552718147598) (lf 1319069) (lf 1319069)) (node (lf 130305886822541) (lf 9002920913168100835342) (lf 130305886822541) (lf 130305886822541)) (lf 139104664461525) (lf 5829873768000938803216)) (node (node (lf 104465417232526) (lf 17248993398) (lf 104465417232526) (lf 104465417232526)) (node (lf 65426781003847) (lf 90163309215770) (lf 65426781003847) (lf 65426781003847)) (lf 114852675792889672658288700) (lf 8043681221830785957916))) (node (node (node (lf 42334217707533) (lf 9371900848231422787630) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685058221) (lf 91268592222216) (lf 12685058221) (lf 12685058221)) (node (lf 761937) (lf 11140743206) (lf 761937) (lf 761937)) (lf 3211559)) (node (node (lf 972878685320454280) (lf 9298140914424935563348) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 13826064583) (lf 9529671694) (lf 13826064583) (lf 13826064583)) (node (lf 139104127639757) (lf 1062957271447273522) (lf 139104127639757) (lf 139104127639757)) (lf 3318163)) (node (node (lf 3691323431) (lf 141304022384662) (lf 3691323431) (lf 3691323431)) (node (lf 114912858300615) (lf 137447140966422) (lf 114912858300615) (lf 114912858300615)) (lf 140204444672243) (lf 5829873772398985314328)) (node (node (lf 11879686289) (lf 1126007669787672644) (lf 11879686289) (lf 11879686289)) (node (lf 8120901657) (lf 13556596762) (lf 8120901657) (lf 8120901657)) (lf 1153061709118619870) (lf 9371720695450234617886))) (node (node (node (lf 81605370651179753903570950) (lf 9371927873127721943092) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12819292319) (lf 74774173073416) (lf 12819292319) (lf 12819292319)) (node (lf 2105553) (lf 9076897053841562697766) (lf 2105553) (lf 2105553)) (lf 3326259)) (node (node (lf 1286173) (lf 141303082745889) (lf 1286173) (lf 1286173)) (node (lf 119310502125705) (lf 747675606824828942) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584210991) (lf 891820485741428804) (lf 7584210991) (lf 7584210991)) (lf 3506545)) (node (node (lf 12416524455) (lf 1157562554194542628) (lf 12416524455) (lf 12416524455)) (node (lf 7583965257) (lf 1125991174495322134) (lf 7583965257) (lf 7583965257)) (lf 13872528070710259515480) (lf 7379409283991684235292)) (node (node (lf 1098981675520925860) (lf 141303619682386) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 67626072694811) (lf 1098989367538040858) (lf 67626072694811) (lf 67626072694811)) (lf 3227907) (lf 9297996769550045495326))))) (node (node (node (node (node (lf 141837671120900) (lf 9371864810638310735902) (lf 141837671120900) (lf 141837671120900)) (node (lf 30239992635415) (lf 1157559260491448428) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967399051466) (lf 134148204118042) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3326211)) (node (node (lf 95668115996815) (lf 9371864823832450269238) (lf 95668115996815) (lf 95668115996815)) (node (lf 516157) (lf 8707773004689676255240) (lf 516157) (lf 516157)) (node (lf 1990891) (lf 15838576690) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 85837127663781805736280076) (lf 88519813021704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663051) (lf 8707610878401625505806) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 107759522168900) (lf 8523735087) (lf 8523735087)) (lf 3342709)) (node (node (lf 1417261) (lf 1157536166049300518) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 671766) (lf 16174948559) (lf 16174948559)) (lf 16712114393) (lf 8043492070646436053020))) (node (node (node (lf 1122313) (lf 9371783753541599313964) (lf 1122313) (lf 1122313)) (node (lf 12416639157) (lf 78074452492296) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 135250937036836) (lf 14832853197) (lf 14832853197)) (lf 3440913)) (node (node (lf 1286297) (lf 8855364999165921312826) (lf 1286297) (lf 1286297)) (node (lf 1450145) (lf 1098955282677186572) (lf 1450145) (lf 1450145)) (node (lf 581671) (lf 13288456262) (lf 581671) (lf 581671)) (lf 3293509)) (node (node (lf 104464343359630) (lf 141296773840910) (lf 104464343359630) (lf 104464343359630)) (node (lf 59928820162629) (lf 78070828908558) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528305913909) (lf 1108019656671527022) (lf 66528305913909) (lf 66528305913909)) (lf 3441021)) (node (node (lf 1062952877763625100) (lf 1318994) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544308438262711230546) (lf 1126010965704917014) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9372081034554964132026) (lf 8043600157037493141532))) (node (node (node (lf 109962438312073) (lf 9150422825756193669166) (lf 109962438312073) (lf 109962438312073)) (node (lf 16778756283) (lf 9127018504) (lf 16778756283) (lf 16778756283)) (node (lf 14967070879) (lf 1107975676206137380) (lf 14967070879) (lf 14967070879)) (lf 3375389)) (node (node (lf 10256632915856673923078) (lf 9371927886321861476428) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 125358017413317) (lf 1098955282677645324) (lf 125358017413317) (lf 125358017413317)) (node (lf 137454793089226) (lf 134156257230956) (lf 137454793089226) (lf 137454793089226)) (lf 3457359)) (node (node (lf 1315079681447624741) (lf 17247387670) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8707854109071898083468) (lf 9003074035555431710734) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298276040563618382004) (lf 8043492064049366286352)) (node (node (lf 3288702993) (lf 17247879218) (lf 3288702993) (lf 3288702993)) (node (lf 135804653068487) (lf 1098968476816801818) (lf 135804653068487) (lf 135804653068487)) (lf 9445872513900345000124) (lf 8043744272225569259548))) (node (node (node (lf 112711552966797) (lf 9150666020136072118318) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341815) (lf 107761266884616) (lf 4228341815) (lf 4228341815)) (node (lf 1827037) (lf 137450094542886) (lf 1827037) (lf 1827037)) (lf 3391789)) (node (node (lf 50029725442059) (lf 9372026971011221946454) (lf 50029725442059) (lf 50029725442059)) (node (lf 48933166964805) (lf 78072707760142) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104396091565) (lf 1062960569982206002) (lf 139104396091565) (lf 139104396091565)) (lf 3490145)) (node (node (lf 12215238823) (lf 134151224066074) (lf 12215238823) (lf 12215238823)) (node (lf 122609439694991) (lf 1062939679260966934) (lf 122609439694991) (lf 122609439694991)) (lf 136905775308983) (lf 7896017195049270280216)) (node (node (lf 168229171789875) (lf 1157559257941311558) (lf 168229171789875) (lf 168229171789875)) (node (lf 16711885013) (lf 16509747226) (lf 16711885013) (lf 16711885013)) (lf 1056895) (lf 8043591150937750011934)))) (node (node (node (node (lf 2483134469) (lf 8855419026968287068190) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407757334) (lf 141303619682414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 137453719216330) (lf 91270471270436) (lf 137453719216330) (lf 137453719216330)) (lf 3482023)) (node (node (lf 1187857) (lf 9371873831031705026614) (lf 1187857) (lf 1187857)) (node (lf 466993) (lf 9003074032256896827400) (lf 466993) (lf 466993)) (node (lf 1876165) (lf 16778215474) (lf 1876165) (lf 1876165)) (lf 3350935)) (node (node (lf 990895282853224588) (lf 1157554855733985288) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1486237360290619402) (lf 9224119712466432475150) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 13577380161132323242064) (lf 909835981883523142) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3449251)) (node (node (lf 11068532865974057410572) (lf 1157559255793827878) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027399313) (lf 16509747222) (lf 14027399313) (lf 14027399313)) (lf 69827377979483) (lf 9371657643955939688476))) (node (node (node (lf 40133852274697) (lf 9298140892434703007788) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622837) (lf 8707502788712033533960) (lf 16711622837) (lf 16711622837)) (node (lf 16980353237) (lf 90165456814116) (lf 16980353237) (lf 16980353237)) (lf 3211543)) (node (node (lf 1745053) (lf 9150566947541339553850) (lf 1745053) (lf 1745053)) (node (lf 1613893) (lf 9395650572) (lf 1613893) (lf 1613893)) (node (lf 16712081577) (lf 13556662346) (lf 16712081577) (lf 16712081577)) (lf 3457353)) (node (node (lf 999903581619609742) (lf 10805690382) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 114912724082829) (lf 7305793436785970806798) (lf 114912724082829) (lf 114912724082829)) (lf 1675407238955171892) (lf 3359103)) (node (node (lf 61026049777679) (lf 1319022) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206597) (lf 1099008059235991574) (lf 134705007206597) (lf 134705007206597)) (lf 68727732084845) (lf 7822257242551085383708))) (node (node (node (lf 5033271307) (lf 9298077843139431333934) (lf 5033271307) (lf 5033271307)) (node (lf 4094124061) (lf 1098953083653931016) (lf 4094124061) (lf 4094124061)) (node (lf 17114587343) (lf 1098968476817408036) (lf 17114587343) (lf 17114587343)) (lf 3490077)) (node (node (lf 1253401) (lf 9372062994310682837068) (lf 1253401) (lf 1253401)) (node (lf 5302198343) (lf 78070828679182) (lf 5302198343) (lf 5302198343)) (node (lf 62129722466349) (lf 16509747310) (lf 62129722466349) (lf 62129722466349)) (lf 3277139)) (node (node (lf 99517413531813) (lf 129753177489430) (lf 99517413531813) (lf 99517413531813)) (node (lf 61028197556295) (lf 90162369609750) (lf 61028197556295) (lf 61028197556295)) (lf 2023543) (lf 8043681215233716191248)) (node (node (lf 7583703057) (lf 1157536168062566468) (lf 7583703057) (lf 7583703057)) (node (lf 1108007568621101254) (lf 1062940778772611098) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 69827243729007) (lf 9371927859933582409756))) (node (node (node (lf 112161730035853) (lf 9372080992216517935150) (lf 112161730035853) (lf 112161730035853)) (node (lf 4228309039) (lf 129751499767816) (lf 4228309039) (lf 4228309039)) (node (lf 1810649) (lf 8707773021182350671910) (lf 1810649) (lf 1810649)) (lf 3457327)) (node (node (lf 50031738740763) (lf 9372026973210245202010) (lf 50031738740763) (lf 50031738740763)) (node (lf 12101460473106039078920) (lf 7305649321597894688782) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 139104127393965) (lf 7382646834) (lf 139104127393965) (lf 139104127393965)) (lf 3309933)) (node (node (lf 10920724715757726105608) (lf 17248321572) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 999913480378728590) (lf 11140382742) (lf 999913480378728590) (lf 999913480378728590)) (lf 140204310192311) (lf 9372026936926361485336)) (node (node (lf 64325255864371) (lf 1157554860163170378) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626206978123) (lf 7382384666) (lf 67626206978123) (lf 67626206978123)) (lf 2105599) (lf 7379535385880762466334)))) (node (node (node (node (lf 1543577607) (lf 9372026940224896368670) (lf 1543577607) (lf 1543577607)) (node (lf 3825655849) (lf 1157560360539963508) (lf 3825655849) (lf 3825655849)) (node (lf 8389369947) (lf 11006263332) (lf 8389369947) (lf 8389369947)) (lf 3178761)) (node (node (lf 82209907429036952849072136) (lf 9371927874227233570870) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564849) (lf 78074720927756) (lf 1564849) (lf 1564849)) (node (lf 15906676901) (lf 129755526299716) (lf 15906676901) (lf 15906676901)) (lf 3473729)) (node (node (lf 52228882915351) (lf 1157559253780561928) (lf 52228882915351) (lf 52228882915351)) (node (lf 119860593524939) (lf 111060204470286) (lf 119860593524939) (lf 119860593524939)) (node (lf 1153054011597390000) (lf 1107996566927065162) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3187075)) (node (node (lf 130304007577741) (lf 1318962) (lf 130304007577741) (lf 130304007577741)) (node (lf 185823237144659) (lf 5503336470) (lf 185823237144659) (lf 185823237144659)) (lf 1702428837122097210) (lf 8043555121041219354652))) (node (node (node (lf 79791760605869319544422404) (lf 6862999539014284247086) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 67624059232283) (lf 747672307484508168) (lf 67624059232283) (lf 67624059232283)) (node (lf 6376087639) (lf 882795694300626980) (lf 6376087639) (lf 6376087639)) (lf 3473689)) (node (node (lf 14295670937) (lf 9372080998813587701818) (lf 14295670937) (lf 14295670937)) (node (lf 11953868503918762827780) (lf 9395912716) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 136355549839528) (lf 135253487173706) (lf 136355549839528) (lf 136355549839528)) (lf 3244363)) (node (node (lf 270361) (lf 141296774529038) (lf 270361) (lf 270361)) (node (lf 121509793849485) (lf 8707754993589701623822) (lf 121509793849485) (lf 121509793849485)) (lf 139104933028053) (lf 3473791)) (node (node (lf 97318524477583) (lf 16375619700) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269854716100) (lf 1126034055449444374) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 68727329366077) (lf 9150422815860589019164))) (node (node (node (lf 1155085) (lf 9298086850338686091310) (lf 1155085) (lf 1155085)) (node (lf 4094009373) (lf 738665109035188232) (lf 4094009373) (lf 4094009373)) (node (lf 778329) (lf 107763280150566) (lf 778329) (lf 778329)) (lf 3260709)) (node (node (lf 10330573028833030774792) (lf 9298239990318203011150) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 5839052807) (lf 1125977980355657742) (lf 5839052807) (lf 5839052807)) (node (lf 1639378441399271468) (lf 137455463252086) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3424597)) (node (node (lf 125356406571173) (lf 141303619682326) (lf 125356406571173) (lf 125356406571173)) (node (lf 61028197523471) (lf 7382188054) (lf 61028197523471) (lf 61028197523471)) (lf 8121147447) (lf 9371927853336512643088)) (node (node (lf 11879702673) (lf 141300398407748) (lf 11879702673) (lf 11879702673)) (node (lf 5973385241) (lf 409626) (lf 5973385241) (lf 5973385241)) (lf 115457138711704186634616894) (lf 8043537107742221467678))) (node (node (node (lf 25840603766799) (lf 9298113875234985246772) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523341871) (lf 137448081276936) (lf 8523341871) (lf 8523341871)) (node (lf 1777873) (lf 1062940778772971558) (lf 1777873) (lf 1777873)) (lf 3195187)) (node (node (lf 10404369013426501156891) (lf 9372081028500401651824) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 110514274869385) (lf 738668411596603406) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298226494919463764140) (lf 134148204118066) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3441009)) (node (node (lf 11342766245) (lf 1157554857613033508) (lf 11342766245) (lf 11342766245)) (node (lf 5436465169) (lf 91266847391766) (lf 5436465169) (lf 5436465169)) (lf 1144050661371592886) (lf 6641539521041959993372)) (node (node (lf 11363716799950966136882) (lf 1157562556744679498) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 67626341195803) (lf 1126007667169984538) (lf 67626341195803) (lf 67626341195803)) (lf 3162371) (lf 8043618172535514284062)))) (node (node (node (node (lf 2617368583) (lf 9372026945722454507560) (lf 2617368583) (lf 2617368583)) (node (lf 8120639541) (lf 76974940848136) (lf 8120639541) (lf 8120639541)) (node (lf 8389369933) (lf 11006525476) (lf 8389369933) (lf 8389369933)) (lf 3211535)) (node (node (lf 7674566190327676371080) (lf 8043681238323460374586) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1548449) (lf 747674506507796492) (lf 1548449) (lf 1548449)) (node (lf 909383) (lf 137452107808836) (lf 909383) (lf 909383)) (lf 3178821)) (node (node (lf 34636696838159) (lf 10805673996) (lf 34636696838159) (lf 34636696838159)) (node (lf 1679437) (lf 134149948997646) (lf 1679437) (lf 1679437)) (node (lf 137455464251635) (lf 1098989367538335818) (lf 137455464251635) (lf 137455464251635)) (lf 3342715)) (node (node (lf 846773498580074636) (lf 13288874054) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48933972369477) (lf 108859033698326) (lf 48933972369477) (lf 48933972369477)) (lf 139105067163835) (lf 8043564128240474112028))) (node (node (node (lf 110512261243017) (lf 7600896323561772761134) (lf 110512261243017) (lf 110512261243017)) (node (lf 12752224443) (lf 1098953083653898248) (lf 12752224443) (lf 12752224443)) (node (lf 8523603999) (lf 9224281854147646013476) (lf 8523603999) (lf 8523603999)) (lf 3244315)) (node (node (lf 47830836387863) (lf 9371900864724097204300) (lf 47830836387863) (lf 47830836387863)) (node (lf 117111747322053) (lf 137448349712396) (lf 117111747322053) (lf 117111747322053)) (node (lf 1117024664285675688) (lf 16375513170) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3375437)) (node (node (lf 1319065) (lf 141298250317846) (lf 1319065) (lf 1319065)) (node (lf 130306960629901) (lf 1062927584633438222) (lf 130306960629901) (lf 130306960629901)) (lf 139104664461493) (lf 6862891436130552741904)) (node (node (lf 855780697969049742) (lf 17249026170) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 47834326425623) (lf 909817289648668698) (lf 47834326425623) (lf 47834326425623)) (lf 114852675792889672121417788) (lf 8043699236229295472668))) (node (node (node (lf 42334217805837) (lf 8855419035764380090414) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685058205) (lf 747672310437429256) (lf 12685058205) (lf 12685058205)) (node (lf 1056857) (lf 129753513033766) (lf 1056857) (lf 1056857)) (lf 3424553)) (node (node (lf 17044376608779) (lf 9371927890719907987540) (lf 17044376608779) (lf 17044376608779)) (node (lf 14362935495) (lf 78068681228302) (lf 14362935495) (lf 14362935495)) (node (lf 139104127639725) (lf 107759522054194) (lf 139104127639725) (lf 139104127639725)) (lf 3375457)) (node (node (lf 10846928735012546469894) (lf 1318938) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 114912858300559) (lf 747687700647411734) (lf 114912858300559) (lf 114912858300559)) (lf 136905775538391) (lf 6862891440528599253016)) (node (node (lf 16174686381) (lf 1157562556342026308) (lf 16174686381) (lf 16174686381)) (node (lf 14564384981) (lf 671770) (lf 14564384981) (lf 14564384981)) (lf 9445881521099733975230) (lf 6862972508620426952734))) (node (node (node (lf 81605370723245044522893318) (lf 9298239976024551850036) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 17114325175) (lf 882780301137838088) (lf 17114325175) (lf 17114325175)) (node (lf 1712289) (lf 13153894450) (lf 1712289) (lf 1712289)) (lf 3375413)) (node (node (lf 33537051025421) (lf 141303619682337) (lf 33537051025421) (lf 33537051025421)) (node (lf 13490512009) (lf 7231871352502177021966) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574799) (lf 909834882371895364) (lf 69826572574799) (lf 69826572574799)) (lf 3539313)) (node (node (lf 11342766217) (lf 11141390374) (lf 11342766217) (lf 11342766217)) (node (lf 5436416017) (lf 409622) (lf 5436416017) (lf 5436416017)) (lf 113643749955258445950812216) (lf 7526983236581629083676)) (node (node (lf 1499191) (lf 137449758998610) (lf 1499191) (lf 1499191)) (node (lf 67626072629275) (lf 7382646810) (lf 67626072629275) (lf 67626072629275)) (lf 3260675) (lf 9371783745845017919518))))))
set_option maxRecDepth 524288 in
private def p23720 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17bc2f9889b08f20a9411283c306f303743b441cd8bde17cc44d889107aa17c444e85230bea22641ba84cb110e133441080b30bca0aa415085830e1a183431381cd1bb2245c3a4848d039e15340c98dd1035107362f785f3113622441ea85f1113a148c2f285830e1a183431385f511320dd42658887099a2084059847d08e607340c98303068d064e02b80650e9204e40c94375816617bc2f9889b0bea22642f8889d0bca243c17f8303039a0dd437b860d0e1a0f0c1bc88910a460f542c143798bde17cc44d80b3121e0f0c17f83030bea22640e683750dee183432f89e306f20f743b4803f1036129c0b843c38446089440d803f0ed10de6059890f05fe0c0c2f785f5113207341ba86f70c1a1c3431a88fd0be6226c2f8889d0bca160c2c08525078621c406a80b70ed10dd605985ef0bea22642f2847d08e611ac28a837906ea0e04443888f0e920d1c04d8370839b07340e7881b007a1d221e1c54f016617bc23c846b05fe278c1e783c311250bae05985ef0bea22642f8889d057e221c2658303121d064e1c080988167122c0c985ef0be6226c2fa85f108f211cc23584f101660f441ea83d907ba224c44888850ed20afc1db80b70a8a14641e640b38bea17c40c984f1099217bc2f9889b113a179423c847308d602cc29085230a4a224443883b7016e02e41578331057e1da43d48885026e108c12d82eb0c16192439181050b7e102444b83fd07fe27b2175c5ef0bea22641be85f31136089409b85e508f211ac31986ad0e16034c17585810786153c1e68892816713242f785f3113617d444c85f1113a179423e82ab055202cc3d481350846096c6ef85c1051e088c11287230e56206c3b4860b0c221bd4327851502120df41c08057110a1d2401f80a4816717d42f8819309e213cc26485ef0be6226c44c85e51bc2160c385870d0e26182c30686110e461bdc31c80b30ed204dc06b80271bb21d246f2c1cf07021452059c5f10bde22742f280b501662244438841b1bc709542e04de1844a087c3b480b310e1377e12d84230b0617046eec70b1bb71c943914dd988fa0aac15480650149375e1d38d9d0e1537562f985f5096d374e32c8dcf8dba1a9a6e3c525137118ee309863a8327120c26485ef0be6226c2f8889d0bca371c0a1819310e2055c2928255043e13840fc88870d06107c30687270b81064e6e38dcd0326130c24185ef0be6226c2fa85f1113a11f44dc85231122373c6d884f91ba3053c25b4dcf8be617d425a4dcd890e120c2f985f103f615126e3c5ef0be6226c2f8889d1b9a21c42928483090e15142b98dc69b9b121c24185f30be20a9415080b10a8607f26e5c0e912d7164c4b546698bde17cc44d85f1113a148c292889104b302c443841938906015c26485ef0be6226c2fa88990be222740a1819b1042055c0e48259032619a4307864d1372148c44880b701721da43d481371b93108c0844dc7942e12745074dc588e60aac150810e8f330e6c367c0070d9e1bc42ff46178e2e185a137c26f04a209343cc426f8f2a09643dc421b87a217ac10d826f0ab236f26dac38b1b69367e6cf8108825b0a6c235812c9b8712440a94dbb88ca36ec3714dc188ca175c39786de9b6704f42158db29b7f1a040fc4dbd85261a546ddc60d0e1a16026dcc49102a936de28d84889b6b0afc1824db3888612021b6c385088636bc1b6848106220f941654db1857e10b41a14daf884a109c1654dad8d260a4a1b6c38506da12026d5c5190ae50db6179836c9b531cbc3234da78a3a15c26d2c6130dd5368e0b082109b4318343864d9f88ca192439286e08ccf1c943334d9d8e4a1b52373c6110dce1192361c6e90d851cbe398872e8c5f1c643174c3f98920fec61f4d9b8e4a1a026ccc3991b2f03ec366863f8e1218fa6cac23d18fd364e24782c89b230f541d44d8f876a07f26bdcd7b0c5d076e0ed825d029e067a6c6c13f01ba11e41564d8b821207e4325870f0d05362628e84889b0f053c12e81fc9b0b13046c1c48b0911049e09d81269b0313042444d7f9332265c1564d7d92fe260415643138626122206ec13f01b935ee38c86b49af30c346bbc65b0d9935ce12d8d729aeb1c2431045db8bce176a6b9c5e908460a4c08486931ae31c943244d6f8bda144c6b6c2930df21bec34b44d38bd217b42694601800603ec32086010d720c3a6b5c6cd0e371c2438d46d18da214bc30287048ddb1c5c3764d69892207ec0ab46318de218c2498c1af126121ae2fa85f10bde21bc43584cb10a1359e154829b0375359623e82ab055201940504d439a860c3a2fec5fd000d1ade6a0863e8c07001c30286028c3f1c6430f46ab8d561c64365465b8e121ada304c6090cb535562fa85f11aa9358e19982ca9ac334e4364488b8a1214044454d5f8a4a148c6aec1e71ab735441cc4d598dba1b426abc6f10d9d355619884f09aa70e6c0f48d518da21b7433d4d4f942e0e944ed434f94220d3c4f44d4d840e25626a5c6751a931c5c32a4d4783ea079a30dc7170c3519e637886789a8b0c346a1c0070d6e350638485fc91b7156446d4d3f8026052269dcd3b05711aee36e86ba9a7b0c841864d3b8d6634e638b869e9a6f026c0454d35857e0d02699c14b000e195438b85f69a6312844d84d2f8e321aaa696c4cf09a223b232ec7190cb934ae1be81cd0a25) (q (ReplayFast.packedGroup 6 0x17bc46785f111a2153443a8525076a281a2a6c2a50542363a2a3c303058d13e615e81cd9ba6052a0a8c48d1ba904be2fa85f302fe12da08fc6130c5902d615480630bde01ec2f888d10bea232c15081a9105613344d6406380c6370c05a80630be617d40a840b59b72018e0e685ef0be6233c2f888d100c614942918875117e053c05c806e80c7073402b81430be617bc46785f111a202d43a880630f8201bc211825b029e21d410f81351b15018e0e6807b0bde17c446885f51196018c41584cd1ad2281a05ac07b0bde17c446885f5119602d40a7882b099a07ec50340b58bea17bc4658381039e04e40e68057028617cc46785f111a2179443a8255043e047c3b681f90d021a0c305860d0c4a1a4c3258095052602d46e487c0816b01cc2f985f10bde0aac05a812d0326201c08c8968823f17cc2f788cf07ba087c2f888d104aa17d44658381039e04e40e680570286179423582ab053607e4340860b0c4a18cc349809501a60a4c039811f025e201a101c47d05560aa401e80a4839b01ec2f985ef119e17c446885f51196080c43a84f90a8e053c0e6882b0f82133450380b90a4622fa2a3c4911ba913e62f7820303f621d20e6c5ef040621d403d85f111a217d4465847d05560aa40a78181105602940e6875089eb12442fa85f302ee12da1ecc4bf1315080e2f985ef119e087c2f888d104aa07ac24885f5119611f415582a9054a0a6c1ec85450a3212dc0c08177014a084c3a880b30272073c1c085571396264c25082031add0f662f785f111a217cc467852507b112fe109840d841202ca1ecc4910bea17cc25b8177131e128450742eb8a4a21d203dc3d900f617c42fa83750be60bac0a7815182a212da1ecc5f10bde17cc46788d110ea0df46e342eb8be217d4175837487930ae46e9814886fb17d42f985f10926151424384f0820f1924392863280f717cc2f788cf0be2234403d852506fa21d203dc5f10bea0dd402b84c90bde232c2f2847d08d60aa414d848b09e2130426181070f82018c3a88139039e0e0428a86fd0c2218ac04a8073037a0dbc428807b1179041e2f785f111a21794239846b05420a6c09a842304b6170439586110c9e041c122840d114603a446343c38c1e1be21bec5ef0be223442f988cf0a4602c445f437589f2120c27a42eb85520a840cf425985520a840d041cd81fa061c266805900e224820e4c5f30bde15ca0c9c54d090a151a090c48b096902ce2f785f51132064c442837d0be6226c2f8889d06ea208426685e50392145437c860f0dca1a5c37b860d0c6a09640598a070a4a21c41758769044a04dc0e683d90172034c09087a886eb17bc2f9889b032602cc2f8889d05520a841ba852510e206842fa85f302a2053c25f43bd8c2619921bac5ef0be6226c1758769044a09642fa8899032622141ec837d016617c444e85e508fa11cc503858309961c44443860f0d5e0ef41778375055e0d1a1dec5ef05d61da40c98885004e00bc6ec874885d707342f785f31136064c44283d9016617c444e85e505520a841e183bd016e02d443887a904aa087c2c182eb0e1606a430581431b7d0ef60e685ef0be6226c2f883bd11390f0e12c81cd0bde17d444c85f3113602cc2f8889d1042133450383bd8a4a02dc43842598bea17cc0c9825886eb015c2f785f5113217cc44d8193110a0f641be85e5044a160c386860d05d604dc31387a900c61d240e7809885d7015c2f785f5113217cc44d8193110a0f642f8889d0bca377c17584cb0e92019444341cd8326364c2f885ef113a17cc44d88910a4617d444c8193110a02cc23e8473054a0734443834700ae0ac450384cd1042019403387490f520dd4111821f1036361c43842b18bea17cc12cc48d0969073626582b113a9064e05985ef0be6226c2fa88990be222740c981cd110e132c12c88910a46281c1bc89d5091a12dc006854d02d207ac4e281e50cea07ec2fc89770caa052a1bcc499059509662f785f5113217c444e81cd110e132c2f9889b04b20f0a0e6c5f50be611e423981cd06f20afc25b848d076d0de62f785f51132073440d8193004e17c444e8479054a0ef426688211bb21d240168378877b17c42f7889d0be6226c4488523063e02cc503848d077907360e680b30cd2281c18f84ab0d5a0ef60c982e3016617bc2f985f108f211ac2a6854303d6146450489f9138a079433a85f90d3e1fb44ea82f513c60f241de88928fdb003415c46ad839a19a41e1c5ef0be6226c2f8889d0bca1ab405880af10e21ea410f8dde839b064c01380b30bde17cc44d85f5113217c444e847d08e613341e188211bb21d240e6834700ae019c3d4837511221ab417582598a4a0962356c5ef0be6226c1ee80ab0ed10bae2f885ef113a096c21185f511320e040e781390be6226c2f282ab05d50dd62f885ef113a096c21185f511320e040e781390be6226c2f282ab0a460f54175c5830e161c34305860d0c92189c3718107012a119408d8073025a1fb20e6c5ef0be222741e185f31136179415782bf1122148c1ea841b0b061c2c30586d5075104862f885ef113a179423582ab0536108c12d84650526048409587ec832702cc2f785f5113217c444e847d08e60dd426684cb1042221c1e181cd05d60d1c02b806500ce1d243d48139039e108c12d81930c4a182c32481088787) (ReplayFast.packedGroup 6 0x17bc01f860b0d5e238c39186490be223dc12d84230bca16f42e084c90b1a17bc2fa847d05520aac05c80a50eb217c447b825b084604d4239846b0d4e041402d80b5068e0ed420589fd07fa23ba357c5ef0bea11f415482ab017202943ac87230daa19242f888f704b6108c09a85f311ea1794239852307aa170426486a70752016c157834701691a7e2f785f50be223dc340c25b0cc3108c158463989ea17bc2fa847d05520aac05c80a50eb218e415f806300b634c448e4639892217bc2fa847d05520aac05c80a50eb200fc30587230c9217c447b825b084617cc47a85e508e612dc158805900b620cc05a814f068e22042648692856304d4084403f8bde17d409a85f311ea18cc01f876f07ba0894069403f8bde17d431c88810e1617cc47a82a9054a0a8414d8d8d0e1a02dc4ab88e307aa1984111881f007e0ac2330c5ef0be617d447a85e50e1a160a31cc6330bde17d42f988f50c721dbc33083d50156238a330c5ef0bea17cc47a821f0be223dc292870b0bca160a31cc21f026a0f7406940b98be217bc2fa88f70be623d402b86f90ede04dc1ee82250c721f0431c85f10bde17d447b85f311ea02e4440852505d6255a31cc5f10bde17d447b85f311ea02e444085250eda205c37c876f044a0f7402b85e5054a0a6c05e80b3042a153c2bf870b0c16192432a86390fa1195609b84230d4d18e62f785f30bea23d437c876f044a0f742f285f111ee02e444085250eda205c05e80b3054a0a6c10a854f0afe1c2c30587230d02095415081f705d602bc4b488e3083616f42c6823d0ed118b6071896a81731d442fa85f3054a0a8405c84f50c5a07f22fcc6fb0cc1096609b825881730a9405c8751054213d40fe40b982d207ac2f785f50eda205c2f988f50df21dbc11283dd026e17c447b85e5054a0a6c29081fb028a206c2fc80bd016608542a785190afe1c2c305848d01721f44211825b0d5d17e62f785f30bea23d411283dd026e17940698947127e252431c80130c22052c38986550afe17e42a786750d3e079240dc5ef0bea1db440b86f90ede17cc2f882a5053612642a685430a32085405980bd0d3d201e2f985ef1b551a7e2f785f30bea23d423c846b12b20f3434f46358e1e18d23e0c7d108461a9c08380d28f531a54149476d88d60aac14d812a8ed3090c45a47518bde17d437c876f128a17d42f7846b05560a9414d812b0ea11d6e15282a103f91d4640b80bd042202ca3a4c48f09691d0e09b80d701321c9631a870f0c4d1c362f885ef0bea23dc2f988f50a46149447180b711011a1e39886868df3015c15585f10bde17d447b85f311ea1794239846b053602ac05480a70256238c44081930fa2205c20d852304aa23fc35389690c9e038c30888ef0e561bde205858d0b791abe2f2847d08e6192439186a70b82015c26483468d5b1ba431c46a784b60422349c5251bc519a62fa85f30be2124c2a1848709e504862fa85f3024118a6232860f8c6a1c3c371437d8c1e18a20a2c48d0289096606b8107021105161be85f10be601ec0a285f50a86121c28c84f104b204bc1ec42598bea17c41be85f30a86121c278819303f60964031437d80f605141be848d025d19962f985f10bde14642b885730a8a0ee40ff81eb072e35440f244cf92a22714152829b042a282410580b286fb018c2fa85f10c0a02cc1be8485090e146427883d908f211ac1e684cf06f10df630280b300c611e423581c9079a0de426783d901620df2302c2a505360842267c5f50be617bc349414580c617d42f985f1054a0a6c24684b7096a05a417186af099e051430285450a32276c33284f5042610344c2466593aa096612c83048c0b018c24685f50be612dc25a82e30d5e05a4267814513aa1ab4182c5f50be217bc182866911ed05161548169091a018c2f985f10bde11f415586050a8a150c05c81eb03f60e7412c806f014a19944bb8921028a017c02e87428c0b018c24385190a3618144d6466585520a840d483050cc91816190847308d60a9414d840b042a0c6c05989f50416252a267c0630be617c4239846b138a270419084cf138625c40fd8dcd0a8a0c6c28d840a899f018c2fa85f10bde004c37b839d05761a9c30286590292271426784d111ed1bde2f985f108e611ac2a184870a36271419089c308160c6a357c1690bea17cc2f8837506fa13c40c381eb03f6121c2a1839d133a25bc0a2c013028a374c15d43d9938a2824152829b07b11ab60fd82588d271a4c26588f50d3f156447346938be617c42f788f90ab223a205cc5f30be2151405c85428cd3133c41a46658be217bc2fa88f708fa0aac15482a1014a06a43ad883500ba133c49043058bea17bc18245578bea17cc25e4379939635344c943058996134441942eb8be617c405780ad032505462fa85f308fa11e418284b480f70ed41bc40638bde17c4468806300f617d44658151099a0964415415180c601ec2f985ef119e17c446882a5054205440fe82eb140d05462ab816902a118b624684b68aaf01ec03189770bde17cc46785f111a2155c45f8523140e064c1bc82b103d627541718013039a0ae22abc07b138a018c4bb85ef0be6233c2f888d1073a155c4ea8013057a13e434f81eb0a4a17e450386750d9212342a285190a3627e45048a0d072e0e642ac859303d1155e03d80630be6))) (q (ReplayFast.packedGroup 6 0x8261bc8209041a251a25fc9bd05520a6c15282a11afa12fc6bf4615908a164443446138b2a164c0874509904a164441745038a12140c01d4611918a230c26688288c1f044c00e807f000e3504310460d826a088406b460b805e071c02c87428a6314c429e848884cb09942e445a38716109c24045138bda144a2bec1c30a2108be2f8822f0a72162a2acc25b0b7d151e2478546821304e402d84210211155e09a825700b20422155c5e9083614a42e040f3800e1adc0794145844a0f74232860f01a5043e2f885ef055611cc23582a1053608fc09588b710320ca40a2851d0b46043c2d244cf8a3a168a1d3c5f50be60bd43a44223844605ca175c6e90c55076e0e783810129040e28c80b1891a122201fc521007e015c2f885ef0bca11cc23582ab05420a6c175812b0162040c41a879b04b604d421181090c9e184439585bd0b1a090c20581da82070a6c23582ab025600ec2f885ef074e13343e98819028a146408141458be217bc2f988f908f211ac152829b079a085447480b30ab203144ac41038be217bc14d846b055604ac01d84cd103217cc47c803f00ae15cc2b881ff077226644d5854f04ae04d429085e5028a040c324860b0e1612342be83d50cc9051607180e11aa502c62f985f1092619a40a280b1090e15121d3c5f30be2133c4e289f90a3212341d3437788461a9c1bb85c08a9b0bdc16344018a320e9e332839d0a850dde39583758dd2193a01fc03f060b0a8414d823e825b126424440b981721f3c3dd80ef0f1d02e605c87ff01c622ca01fc47308d600fc205803f08e617c42f7846b0a36168c087c4c5081100fe01f85f10bde146c2d2403f88e60a84155810f0bde11f4154829b060a0ca4459803f014204b43a687ff01c6249c03b81bd00bd00fe01f85f30be211f42398365062e0c74241848709860b742a18373857e0d1a194c961137e08f44cc43058be217bc3e987cf0f76164c4df42458c26194a0edc5f10bde20d43ee88310c5a209a0a2c5f50be2124c27941059ada145205cc0e901c2205205bc23d1aa5017e2f787a10be217bc43788651b96212a01fc5f30be211f423982a9054205141a28343076a064c33481fb033d00ee2fa85ef017200ec6e287d0807702e42f885ef0bea23dc2f988f508fa0aac15482a505420a6c02f80a51b1a1d643b7803b00c6016c482802d103e051449285251102076c1ba8305124100ee2f785f30bea23d4154829b05420a9402f8d8d0ede08941ee847d055602e40528759007617c447b825b084602dc29188e3065236c445c802f007d02de23e80b9007611cc1a284c90bde17cc2fa88f505520a6c15082a500be36343b7822507ba17c447b85e51bbd017e2f785f5004e091447180b70ede17c447b842304b60ca42f988f507ba017a01fc135007d02de194803b0be217bc2fa88f704b6108c09a80b90be623d42f2847d08e60aa4150870d016e2204082864b0c9e183430886830e561abc2e08143099206a431c4329807617d42f7847308d60aac14d8328848b00ec2f785f508e611ac155829b048a0ca6095881701c6102447742458bde17cc2fa88f507aa17c447b85230076096c21181350172179423e8473020a192c327860d0c221b5c39583a90b820abc1a18063028a0cac492405f826a089401fc0d7020e041201dc3070bea17bc01d88ef0bde17d414d846b055604ac40b843b01c617c447b825b084604d415081050c8e185436d84010b1a164c3b4403b8be217bc2fa88f704b6108c09a803b007e1dbc386810512d2193c308872b00bd00fe2f785f5053611ac01f82ab0256205c2f8847908e602fc05e88e70166091420583cd098a15b42d14245807e17bc2fa829b08d60aac0958817017a02fc2f988f507ba00ec1f585f111ee096c21181350466091419488e30a46041432589630c1a354c36b83a6865317bc2fa829b08d600fc155812b102e17c447b85f311ea179423c847307ba089405f80bd11ce02cc1e6840b0a9e15b42c68489016a148429283b71102126c2a640b584b6108c2de8ddd0afd00ee2f785f5053611ac01f82ab0256205c07088b5022e17c447b825b084617cc47a85e508f20a84121858d0076238c05880ab11021dbc292821f07ba02fc2de88e70e460f34305854f0e1615fa01dc5f10bde17d447b825b084604d405c85f311ea179423e82ab0552148c1ea85bd0e461c9c395860b0c1a184431986e10dae193c23283a90d4e0ca405a831111b20ddc1b9875911720294101803b004e207c3b7822301ad0916150829b098a091202fc25b08461794239846b0a421bda01fc5f10bde17d447b8423007e182c02f85e50be623d4391855709921a4c440825b0b8214843ad4557807e182c324869f135a17bc2fa80b905420aa402f81a9106606344b7405f8bea17bc2f888f70be623d412d803f0c161c8c21185e500be13242e0852311c61a4c058888080bf155c01f860b0daa17c42f785f511ee108c05c85f311ea11f4239805f068e0abc15f88e30a46364202fc06300be00fc30586490d3d017e05c85f50bde0aa4150805f034a20ca31cc345060a018a2abc6390302155a357c525043e07e231cc03f0c1619242f885ef0bea23dc2118135017217cc47a847d05560aa405287590df2149444086a700b220cc0a785570bde17d401f860b0d5e18e447146f98bea) (q (ReplayFast.packedGroup 6 0x12142f885f5090e13c4279827713e21a7c4eb8339124600442be8639138e0c7c30984a5142118e64c6863902c5184e28e851913f6285450783a50c2518e64e38187063e17cc2f88639141e146c50a89fb0c260e740c981eb029e1bac4bc4613857a1aa4352867d1aae07a430983988c73061c4c686f109ea25e213bc2770afb07fc0b3863884ef0c1c26485f50be611cc23588ef0a9e147428c89fb142a101c4e38a0f07f221843a9852304ee15f42c888f51aa623ac21e83810e6e176a2bec2770a9e17d42f8889511da15b41c088e50afa10f4379872f0bb5148e2f985ef021e23c429285231ab607923a9c8d911de27ec28e8a1507f211cc183846b080e17d42f88485090e13cc27885ef08fa1d4c3ab886501651d4e46c84850be217d424384f109e60c1c47789fb0a3a28541fc8755138e1464507847308d6101c18f85f30b2223d40f487530cf6359435d88db06920c223aac47308d6147420385f108fa1d5444a88659bb201942b6883f068521862f985f10bde2194430886311eb16446af48e991d22842477ca1111ce23a6252898c91cf059c152829b0429238e16d84b491b723642fa85f1090a121c27984f105ba236c0b1808b007a376246dc8d905ba06162fa85f1090a121c27984f108fa11cc15482a51baa0e9c17f83430336061246cc9b1093e268246ac4a71af9234e24f89e08e6f15f41e1873691a305d40b145038a0617d42f985ef10ce13fc43648cf89860ce418c469f892a1a7a465c4c30631231e2458dd4918b073c1c088bf8dfa145245ec1d90a2d22e60468089014b075c052471983561c6245bc177111205940aa822704f6085245ac2e305bd22ce2de8ddb1b5922460ff816483bf12440c082ff1122054c16e81df070d224e12e81d3055914be1d2852e9057224c351865b06160d2441582e09153077c28b48a39b42160a44ec5b7082e1a6a44dc2ff0ed9226632d830c912f0fac1cc4893856a0b8c16f882b877220aa448c49103020bfc25c488f872e223617183b905bd22260bb8162910f0c7c16548858606364a440c4b903b20e1a43ac00d002e17f2438c321057921be2fe88210cb61be242cc1e910af19e42ff485182c212f2425c413057908ae115858a907f0bdc16f476f8ede0af241ac0170c0d20ce15c86f98df20c2a418cd39057120ae1cb86cd0d92196c69c830b0df20ad2410c76f05710e1e1c38516903f0c3c40dcd77073102c628d80b08e130fec384481984161e3a3f6c6cf072d1f7617b82c88fa70bc416e45a785ea0b722d2c5a7090e1692391c16b0e451c0600587008fa318bc06647cf83ea002c37547c19aae0e6a328c65105251eee17a82de8f43355c36e479b891e12223c7c1f503c91dbe69c80068edb026c022476983fe1d6e0b481648eb3180c33d81e48ea30e34051474d8b3612223a4c3210fd91cc60f585488e47002c0a4471983fe059a38bc30f0e1f0ee4386c34905c11c2e1fd82dd05be0d241dc8709861e35dc36e47038692196c1874701802e180a37dc2e305711be6171834905b91bde00a8091001217f430e80608de307d4375c1e51a960532374c00f029104b628d812c8dcb0e5c6b082bc8dbb0fec1cd46b187861b7a213c427081504d609a8d9e8c170dfc30540b58bd202d20a2c13702890dde09a83768d4f17a46ef469d826a35ca306c3d70c1915f62f6857c8ab317a42ac45d9826a1a9a114c2291b45160e2f585828b0317ac2c045d78bce175a09cc5e70bb1024e09c80928aff17ac2bf45bb8bd216ea04cc1390131025609c80948a1f17b428745158bda145206bc13701ad034e09b80d281a304dc06840d5826e03522dec5e90b7917062f485c08b7317a42dc45bf8bd216fa288c5ed0a2119ae34e866a8d1f1ba435846518dd219422fbc68f0bed181e34786068cfb1a3c33e46458d1e1912321c6dd0c851b1e37d86c68d831bec360466f8df619ba344c70f0d111b8e37887028c831bc4320461d8e1218720e8c71903a1186638c86188dc31c5c38044658dd6119236fc6e508c91a6637184648d2f1b8423246738dbe1192149c699052519c634b829283a319c40e845f78ce60742003c5f7000d181e30380068bf717ec00341238266048a04bc139012d0496099812484cb17c413242ab84aa0aaa0edc13903b51b6e2f68de48daf0f946da46d5871636c235bc22d1b0d02960a080a4813f050404f40a38282028a050c141014104ae09d812a8a2f17d428b46af8bda34aa34fc4c31aa9172e2f885ca8bc717bc2f1458b8be6162a094c13b025117862f785e08bbf17bc2ef45dd8bde17722e4c5f10b91171e2f885c68d2b05c414986950cbf1c3c32f469b852611946d2869a8d231a44149469385261a7434d4683813601b2307c0510c1d054609781508cdb1cc4336455382c212da1bcc5530be617bc1bc45ff8bfe001a267c5f10bde133a334c03b0bea17c4453859111ad194e0fa81468ab717c42f7883f10b2215c41d85910aab15544ca45538be617bc2a988db0165154e2a9855b1119193e291885c86f30de446a4649930206bc4d8462b8c5624f2323c5f50be200ec4768591115918e64c689c7040e254a2aac9cd040e25721bcc8890aaa234a104c20912820de410589828c5b16646b5839a8c570a6c1528213126e24b449d89350b9e1032310c5030bea17bc45385011151) (ReplayFast.packedGroup 6 0xf5446c83a704ee17d42f984b505fe12dc0b482e308fa11cc02f834109e213d430285f50be617c450789d7122626342d78321001a00643a488c9119a1a8430c8037006a129411283dd0702073c2c0851307861c42302c4f50c0a201c474447987aa017c4fc83f908e61634235840711b20e9c4ea85f10bde11e450383b7074a237c46e85910ab622aa200c2770be617c4200464f80be27e419089d28c93081c0f243d58c9227c4327805f13de17c423c8473054a0a8427a83a712ea273c1ea849d13ea147428c89ed076e270c4fb89f303fa16bc0fa83a510ed0f5623e847300be0e9c1a082770bea17cc25a84b713e2193c4f785ef093a01944fa85730ae2058416d886b0a0a0f52327c64f130d199645880e10f99193e25089f08c2317d42f886108c93234c4f8464787f60e622d0c65b0aef0154187452780260ae2278c05f140909de4d889ab04ee13c424685270b5e26e2293c473091a11e424783b7092209dc24285f50be617c42f7810f0b9e127c250806509f6141443488e111ae353c2b885730a4e279c2bb82db10a1149e2f885f30bea23cc15282a10a4e07f443f40b787fa02da2bbc48d131d13ce01d84cb021d09de2f785f1090a120c13b85a1137d09de0e483eb090a17cc2f785710ae60ee40ff84f3140227341cd86d30cfa079413b897d091a07d450c44f38906133a278c05f13590f3e2e7862c81831fd43f480c10ec50de62c787fe86d70144410434f86660c6219ec0410956010a122c0550e15084e2a785d6833f0914232415180260af2090c17502a5017e02f82e30241017e2fa85f105520a840a88495074e017c27984f1067a067c27a89a105520a94150829b11a9017e2f985ef090e17d40a88495096e017c15483a7053606ec0b0857304260d3c251849d13c9084e2f985ef090e17d40a88495096e017c15483a7053606ec0b08573042611f4235836b079e0de4508849f13d10f3e2f985ef0ae611e423583ce82a3017c154829b091615dc0a881ba8aef192418f899d0be617d424584b700be15dc0b084f5096a0bfc0b485f10bde193c0c3864709e50f2600983c88c9f24244b7800d079119262f985f5091612dc02f857702c217c42f784f10c8f121c2b989bd093a26c231ccd61072d18ae2f985f10bde21e443d88f510f918862f985f10a32150c1ce89ab0cca266230ac0131a75184e24984888aef359c02f455b85420a6c120406780ce26c21a7c213069e27d2267c2a1053608fc2674213898617d42f882130916130c2f885f509e20ce402f82a905420a6c30981ba8aab0d940de41858f821a9202fc48b030a130c02f84888a47014430145039ab2373c281451f874a0e52281c3a505761036446839487ab13ec42a432988e611ac2044185830a130402f8d82830b06144df4277894213d44ca4213891613ca0c2c185136108462fa85f10c2902d62f886470a0202d442142039bb61a5a0e4c49d137906162c6818500ce239c25f418585360a8415282a91afe26942c6824100be17cc2f885ef08e611ac0e48571080e26ac0ff83b907f2191c6a9839b0da619f40f281eb016a148c4dc84930a8902d6280818481670fe41cd405f84ee017c032c50709fa00ea02fc8d9074e2364032816703fe017c13b85f50be2121424384f3030e02cc05a89d9090a17d42f984b509ea0bfc4e089730f9e242a05ac51b0a32277c2e789da816701940b1816700be17d42f88485090e13cc152829b042a17cc2f7886d021e146435b80b513b1019602f85f30bde11e42398065021e21b4059851904220e9c46c40b380be2364059806500be23641d38202842327641db864e84072614152829b042610344e0406580ca147410182768413127450b4203894212744c94065854a0a6c1088064830b164443140b3874e276a032c05f04ee12142f885f5090e13c446c85f30bde11cc23580650a3215dc05982030aaa13ec43488670b1e061442f89c10662101a101c9c912ae081c4c741858b1e23d44a68207131102ce2fa85f3107a13fc471883a80cb17d4104863880bf17d42f88485090e13c42f782a10536019402f80b3062208fc2d240b3830a02cc13b8473055e11e41db820313720e944d542038bea17bc42e885b09fe214a02fc185090a17c42fa848709e2019419c80b3055e09dc27988d90bde11e423982a10536090446386b70a3e153c1db805f05c215b40b3855b0a0626e4282810f016b149441c405f85420a6c12085f30be20c446e2805f0652210c41b88411092211c3ce821f0a4e0f542c780b4830b236403284850be217d424384f10672231c10184f305520a840c2861389ea067a0c2c18504ed080e1b2808b04060b721a1c04b0ded061615482a505420a6c4988d7c80cf26fc2e789bc80cb236415784850be217d424384f108fa11cc1a184f300ca019c13b846b05420a6c0c2851d080e0904309836f05c215b419481670c42156c02f84ff1089184e235829b0256021a0c2c8d908f211ac152829b042a0f340b3818505bd02ce15785f50be2121424384f309e2236423e847908e611ac14d851901660d0c03283cd02560b84043836e816712142f885f5090e13c419c84f305520a840cf85190a3609dc46c861309ea17d430280b30c5618e627d883c8c5702cc2fa864911160d94315461383fe059c104457d937a173c27a84be84ef)))) (q (q (ReplayFast.packedGroup 6 0x1e1c13581410e821d5c23f825100861f2c11283dd0b6a1f642d685a507ba08942f4846d02620a6434987150b02153c2f145b5827a04ec284846d0532282c40285df017204ec09e8787087e17a40a087410262201c3e481cf07021a4c34d87150b6a160a403c47f054e145a402c5e9027a05043a0813108fe153c2c087150d261f660e381cf0f2e22a43e440438b5a1d5c3ec85a500851f6e29d87c48087142409e81410e82010448d802f005a1ef425987928083050409f804309660102021c141027e010a3ecc46d0532178c09d813d0f0e1d5c2b287a7017a250a284c46d053216342f085088f9f050409d8745039e1fe23e0c13b027a1fec07187b6825f04ec09e812e8ebf04ec09e813f0ebe038c3b147738f960384408476581c2108c4094757827604f409f876501c21d82328c5eb044a0f746dd450988ea0a7c2c685c9028204ec09e847f01721d543a9874b0ca21d5c0e381cf0a1222a44564757827a1ecc23a829f0b1a1724458842304b604ec3fb843f04f204fc3b581410e96179c09887570d261cec2ed8773115a154445784ad113e0dfc1ed869a8ee704c434986ff0282156c3a5475782761fdc21f813f0ed605043a585e702620884112881d115e12bc45683810966144c44f86fd07b61b9a328c13b027a02e423a829f0b1a17243aa875308fe0a9c28b84fb1159049605e82190ca204923aac13b027a16542c882088ea704ec09e858f025f04bc3fe473786660d3c18d84bf00ce0b1a392c2dd05c20b8c1dc84f28b4316843664711826e04cc1df80c88e1f113409543af80a2181a1d5c3ab075e017a385c33106351c26369839a8def015438446eb85be0e1417040c78002044c06346138a32184a350c51d098216aa34fc57d07fa365a2e1c4c10a36170c2d443d5801a0f52334c01506aa350a327c6bd061d18ae19983168c430e646b585968c230924221831a81b3036402045d188fe11d41a085d08c0b063437445f5893e26ba28fc3a509e2147a2f9c3c11aa517c648f804b125d17be1df82071aa5179623f84750f36122424583468ba7050409d8365011117460a0813d00d5168e4d1805512bd0a1e31a87a8820f0a1c1448107056108b612d85bc81070e240414227845a089c0b2457f8336055a2bec3fd0735069e17f82dc8347068c14e81a68ab7073c1c085128aab08941ee80d50e4a025a286c2250afd13d61fe839888570f941ef82de83330c6c1ae836303ba10ac205409f813e020c4684195832a066401f44f3872e13c66b082ba899f06e4043827d02cd12fe1b28318890313146c4447d877e0e5a0ebc16504f6089c01b40a188521722041c1d70106028223cc5a50b56146c2e5447385ba0b84087c441021d11ae1fc881e88c3080c2de440782ea0fba200c42d00bd0fbe0a9825d02a90f6622785e087ab0ba415c43d1889e178a1e4c17f02c5043e1f0810e874f0d54187436d828204fc0ba8040860b0af4156cd6107310aa60a0813f00810a962268128854308ac2b08d848537159c115429588b6117c230859104da22ca13bc667031d087e10f85250afd092619888ca848f12ac244424189b6145a108c0b10b95041e08380d283bb01bc03581dd0145072600e861f0c5e01fc38780cc806f00dc449410f806e168a033c03706d9019601b8db280bf00dc240403f806e0ab201dc247052a092201bc037007613144d8849d099e26f201dc9b1007e00ec28c81c8807726e401d810f137e017c2d789ac8077017c4d6803f00ce26c4150829b048214644df803705520c1410885af093e019428289e7007615543344211842200dc4d882a1053609044df85f50be20aa401d81bd093e141446b83651341084603289b084131994409412f81c61ee201fc05f135a00fc4d840639ba2068201fc9bf04ee17d42f985ef05520a94150829b048200fc2d7810f00ce15cc250806509f635f42a98210807f0a844df827700be17d42f985f105520e9c104854300ce018c25f857d096a04bc0d0803f0dad0e9e4dc82770c4100ee108803a839b004c0e682ba865310fc13c8dc0860b13ec4d8419f874a1b92091c43f04f21a6a05ac7bf1006038445040858ee61f6c07487d8806f00dc2f885ef06520c142d24037937e1634239846b080e0f5402f8085006e0fe44fc403780be021401b82a5054202d427a8977093a28244fc89c50802181450340b580be021401b80b51412173c1ec40b5810a017c4fc847908022712042c03708fa11cc02f88d9074e0d04154858d07aa11ac14d806307920214203864f07f206ec2ad80b4810b0f2401b847d08e6017c46c83a7068216342358085080e13c2042c3c9006e11f4239805f11b20e9c1a080630ba6174413b85f50be612d41ea85f10bca0aa414d83ef07fe163c46488cd0a02143427f884f117606fc04282db00e62014460813302460f440cf44f180c617d4154829b118614040dd884c80c713cc03143c989ea11f4239805f11b20e9c1a0858d08d60aa415084f10342101c2fa85f1079220a441784cb105918160fe81f50c5513c601b847d08e6017c46c83a7068217d41ea85f107f2193c031858f09f623221e4c1870bea17c46968610806f11f4239805f11b20e9c1a082770bea17cc25a82e3096e05a42c683d508d613c401b8605064225e44fd83c907f2061c20386108c0b23641d389d6806f) (q (ReplayFast.packedGroup 6 0x1d14073c38106fe1fe425687ee80c7010c09d813d00821dec20c81410e8a1d7c09886e70d2e119439586631ae2367431d80630ff212bc25687d50fde08843ec4063808604ec09e80410ef6039c20c81410e8a1d7c284829f08fe11d428581cf00c614842e5812f0ab2132c26687f1010a05843f981730fc6087432a87d900ae0dcc3f74173827604f43bd825b02e6015c3304173853e11fc23a82a703520d1c248814f057e12e20b0c13b02821d1409e877b053e0a9c29485d90fc6015c0d48143029e1f54016822102e5018e09d81410e8a04f43bd829f08ea08b43fe85cb0a6e14e43f987e3043a094c3ec88288083010c09e829f08ea04fc02085cb00c61f2c3e04063827a010c0718807087604ec0b080b90bce11d414f80410b9614842e48479098a1d7c11283dd090615ec0a0813d0e7e1ed41c0813108fe11d425a85830e261b9c20a84130f5a34d43d74041828204f402180e30e7e201c3da8381039e04ec0b080b90bce018c21d875f0a1204c409785a5082e282c02087c1044a0f7434d86e70b6e1c4c2c14041828204f439f8041123600bc01687ab09661e420b0c13d0086038c23f82a702c2145c3da416180c6010c071846d027a0a642f185e10a9e08443e08275082e1ee42ce816084eb010c3af8141027a038c39f8381087604c4328421188da0a642f18141027a038c39f8381039e17b421d875f02620a7c23a82690ac61e943d880bd0432253c1e985850b96255444e812e82c304f414f8475082e104c3dc87af0a62172a031c141027a010c071873f0ebe04ec14582790232045413a827101721e743d2880704d21ed43e083810aaa00b40b087908087010c23f82a700c6145c4564063827e010c3b58063115e0f741128211027a1ecc0a0874b02761fdc098829f08ea0a9c0e78381065219942e485cb08c20474129825701fe21cc4128743005a201440e446182761fdc09e82790b0202e208ec11d0702073c34d829302020bac35681db0226034a08ec1cf02390ca60e783dd044a096c194811d823a045c14986ad01a50ca612d84230702073c1ee82250d3604540a240638422010c09f876b027a1ecc0a0874b02761fdc284847b054604c414f84750aca018c1108219043a20744418873095e09a445680b9070210fc23085cb0b1612cc332854f113e108c1ed832888c304fc3b5813d0f6604ec3fb81310a4214ec29c88ab0cca10741eb84608423010c09d87f70a1204f414f84750bce17a448180b90cca1674108406380861f842b28063027e1dac09e87b302821d2c09d87f70a1204c414f8475054e0a4c6d687a905d61ab439c8ddb0cbe227c3e6881d005a183445586d90b96199425684230ab205cc45681430702133404c882500ae06a23e6c0430fc2159403187cc8fc304ec3fb813d04f209c405c82691105159609e80430f6604ec3fb829f08ea094c12d88730aca19923e6c13f0ed605043a5813105261ce4259889e8e731ab41ed87d88db3148429b8665084616f2031c1410e96072c0e7881d095e22b2021c509028204ec098813d0eae010c070824f0e8e018c22b845f08b60f5c1e983db07ba202c4068801102217542b180b901ca18dc34981cb039e1f5c258880e8c6f04ec11084b30fad039623d82a302761cec39685d70a9e162c290853701c9158e23682990ac6178a2eac13b027a099c13687eb044709a405c40638276010c07081410e8e093c3ab8131027a018c3eb802d039608842ea80b9100e203c2f68381050e099c3f5826910221d0c11081cb005a04ec09e829f054e015c02c808501ae06a431b81430bf2088a143c221050d17563ab8221028204ec0708747049e04c42f3826d050d018e09d804301c205043a387570a1204c409e829f08ea1f3403182890432089410e87eb10221f9c257880f070209a405c85250a9e159c406843d0bae1ce437387650acb14e42e54525827604f40708269017205043a38381049e11ec098822f04561d9440985a50a42286c2de87290e560f0c37385d50ab509a623682990aca178a031c04301c204ec031826904ce1f843f5816182c20a9c14c81ba856f16042e54063808603840a0813b0e8e11fc1538063039e0ada031c04301c21f340a0813b0e8e093c3ab81310f5218d43ec880100c612cc40840e58b7a204a031c04301c204ec03187e70eae05043a381310f9a093c3d4863505261f6440084b1101e0dd434986d90e5a039414f84750a4a172c29085411016107441440638262010c07087cd049e1ea431a875700c6035a414c0d702120ea4014802b10411496021824f01c2142409d813d053e0a9c3b288130ab216f429284cd0fce0214402c14f03411f6601780d68f9b04ec2f685eb101e12bc40840638276010c070847f054e018c2f682b78a2e203a031c043027603843ab81410e8e00a4072802b0c0e1aa4017880103d6093c284847b026204f423f847505260dd408480b500c6202c15b82bf13ba0d0426280b1076d018e09e813f073a02ea021c13d053e11d409f80430f9a172c03187cb8a7214dc05d4287805a072c14380d680c704f402187cd0eae1f2c11283dd00c516d62a885d680c704f43e585eb08ea0a7c2e5852102761e1c13581410e8204c423f82a7091a160c28b87150f92073c349824d04961e5c03187a28b0311b414c859d0206178a021c13b027a) (ReplayFast.packedGroup 6 0x5043a580ff104a01640e3813f0ed604ec3fb895f084604d414a83dd044a1a7408a8106826b05043a580ff104a071c0ed88ad0bd2037c09f876b12be04c43f084af095a207444f82210e720a4a07fc0df02821d2c09f876b02761fdc4af8041028e08242f4842301fe0a3c0e581cf103a22b425784e9052a22841ee837b00b60ac409a864b022e18d406940ff828e082421181410e9604ec3fb8041099211b423f81db115a13a4450837b00b6094c1be86c1012a0cb4039807901fd094e0a0874b0082051c10481db115a13a445080df0c9a04220edc4230bd2037c0a0874b027e1dac09d87f712be01042648131027a0ca41c082950fc21b6c37e86ff07860bac34983730432207414584b304d2227c05c83db087e1b7a0a3c0df02821d2c02084e709de22b4450805b0842051c32682b0828f05043a58381039e0104264846d08fe0df436083c303b60cb4288807306aa03fe183836f1149037e4af813b0fee037c0a0874b027e1dac020828d04ae03fc129825b104a21cc45884e7115a11e40168147103a148435b447982821d2c1c080410992026417588be828f209402084df10e605043a5813f0ed600b4017802b0052207444f8603029e19640a382470a6625ea101c5c106f6080a082c1cf07020412230c13d02821d043d9895f0082071c0e7879709ce0c4a1fac4e50ea50fce1c086b10db50d164af83f30082170c29084c9027604f409f81bb01721f2c09d813d0ef609e421d81410e7e1d7c09f812f0ea6105c2dc87210e521cbc1e185d70a9e1b6c3da84af095a0d143c843f38082170c290895f0992050409d813d027e03a4077873d0eba06ec05c8595087209b41bc878d04a216ec39087290e5e0f0c2eb854f0db61e2425784ad068a1dc21bcc13f027a1f2a0fbc13b027a257c02085c3037602e43c3826b0eae148409882370eaa08f429c87a3043a36b46cd81f6862704ec09e87c901c2203a018c13b027a257c23682990bbe02e43ab8141027e12bc256804906f20c4c01680310e9d0de609d813d0f2603843eb43478b0a0d1a1b9c02d0442026407f8692868f05043a5813f0ed612bc256881d068b01240168313923624642e78910852b257c14a88ae8413257c09d813d04110ade13685d6852b04ec09e87728517257c09d813d11061fa407187a484eb07d43688396845b010426085a90b5608ae26084eb0e99087e00e8d428423130c19c831a837711b414c85e0834312342c284b482c312342c284b6827308941ee8dbc80c71784021c0430b26164440a404386f21fda020c95f00c604f4021804101de050409d80e90e7a201c3c48381039e17b409f875d0a1211ec151829f08fe11d409c85cb0f1a105c1288161017216941368a0b1426132c27f877f0f0206841eb83d307b60f743c187850efa1e2c15f858b0952157c1898340834304ec09f813d0eba11ec09886730d361cbc10c82250bae1de43c5854f0455058609e8043008203bc09d80e902c21ddc23a829f0b961e34128841700c6050439e88070f120e040e785ed027e1d74284846d026211fc15382990bc617840d4851d0b521a5c36f84c51bb60df42df84cb099a1dfc04283450342015c0a78099005a1dc20b0c0410276010c07780e9027a11d414f85cb0f1a094420b806302821cf440387890702073c2f6813f0eba11b40988299043a05842f1854f03521a6434d8da104ce087c3bc82690f1506a609e813b027e1d741e983dd0f0a158c3c5416180860104077813b027a03a423a829f0b96201c3c485090172169427d8a128273018c09e8043008203bc0a0813b01d21cf440387890702073c2f6813f0eba1424098852102721e3420b82510b7a1cac37383d707a60f743c187850f1614ec2b187770172087414a41398a42018c09e8043008203bc0a0813b01d21cf44038789070217b409f875d026204e429c85410f161e0c11283dd0826228c34c413988ea0a7c2e48063027a010c02080ef028204ec074873d100e1e240e785ed027e1d74284813108fe0a9c14c8777049608740b080b908f209b426282930d260bac39d81390a021dd40de807303b6015c1a281a50efe01740424161827a04ec23a829f0b92146c0a0873d070204fc3ae846d02620a642f1859d0a9e122429885350f061e2c209865080c7010c02080ef027a04ec074813f08da0a7c23a8299086e10e41fa83f30f0a02e42f185e10ad227ac26284890b52172c29e853f017501060a0813b08fe0a9c020874500c60e0428b87f880c711fc153851700861d7c03187c107ba04c409d813d00821dec20c81a902c202e421c86e70dfa05043a287f909f6156a0b0c0430ebe018c3e0813b027a01043bd841908da04c414c81610bc6153c32841738c76035a0b0c04300c61f0409d813d00821dec20c875f086e0fd41f987f507ba04ec236829f08ea0a642f185e10a9e15a44f584c50b5212242e585210a7a14346eb87f280c706a409d8041008604f40b0817300c610dc21c87f50ac602e20d4c13b0082142409e829f08ea179c2f4890301720adc3fe41738276010409e80430ebe0f5c1e983db0fe61fd43f78563017205cc25687cf02761fe40b081410e8a0a9c14c84b30faa00b411080990c4e0bac32f86fd02e2144c0ac850103761f7a0b9c13b02821d1409e877b08fe11d402b805b06e61fc20b0c13b0282))) (q (ReplayFast.packedGroup 6 0x1f1c2eb856f0171037e03c813d00621ecc09d878704d6010409880b502020a4c126824b0f2e1e8c26f84ed01be15742444101827a00c43d9895f008204ec2f685e712060c4c05c84c10b36138c24440b5827e04f40188761043208743d387a304d2037a03cc0e1027a00c43d9895f02761e1c075826b02821d04104810108aa107c20d80b50f8a034c03c80b90b4a041c08e80970c4604243978212823b04fc09e876102821d04017802b00521ef44108119857e2772084c0d3027a00c43d9820904a217a409d878704d604fc3b08041099211ec15181310c4a0bac6ed82930b760894290858b0529041e09d813d006202563c381410e820a9c14c807300ee06f43cf4079827a04ec4af82090202107c05a803108da0a6403c87c307a2178428e822c80f304f401882090202106c3e2813b12be107c05a84550f6609442f480e10f0e09ac09f876102821d040988079024a1e9c1348295044a19c41be86c7012e0254013802f00ae1ef436a86d7060e0b341ad410184120404069c58d08da0a6409d813d12be082401880d30f65040609e80310f6609442f480e102761e1c135813f0ec2257c02084c908f60a8c09885bf0e421cac396872f0d260864112821d0f4e0a543d18269017210fc2eb86e70a9e0f5c3ed858a81c304f401887b302761e1c135813f0ec205043a0895f00821324098846308ba0dec1c080b5062613a4272820904de03842df872d0d260884112879301ff12bc14a40e192be11b409d813d05321634069c59100c7178405c403192be0104264813b01a61d5c070806301fe00c4144823b0baa0a541ee810104121d942ac87270c6a035c4af80d301c204ec0a087470eae018c07f803105120104264823b02021d9410485590e561ce44008729078600b43eb84b10db60c4a080c95f01a61d5c070806301fe00c42ea829507ba04ec09e81410e8e093c02084c908da04c423f810106260e04083808509de200c02d842102121bf417586c30dce0254196835300e60c1c1b788088213050409d874707021452083c38100b2063c33386f50a29040609d81410e8e04f427284e7100601c402d891e81ff050409d895f01a603843a38041027a17b42f4831310261394273880300e2016c47d4063828204ec4af80d301c21d1c020846d027a0a640e381cf010a0c4c26d84e700c617842f180e58a3a16a2031c1410276257c06980e10e8e073c1898041027a071c04284e91006139c3b28209049e132402185590e560dd408440318276257c06980e1049e1d5c098813d053e11d4018845708b60f4c1eb83dd07b6203440582951002158c31b80b90d2603942c687550a6e171a018c13b12be034c07087570082132409e80630432089410e87eb052a1f9c13480b901be08243b285a50eaa156439587210e5e03fc21e880d0ace00c4292831281ff050409d895f01a603843a381310dce0e042eb83130a9e00c206fc04108f60a7c23a822f0a721a842e34063828204ec4af80d301c21d1c127875700821324098813d0ce236b414986c107861ce406f828700c603fc34d8765084202d42728105062503fe4af80d301c204ec3eb88010082132407f851109620c4a07fc45500e604ec4af80d301c205043a38041099211b409e847f05320d64404836f06e20c1c26182db101a10f405c85e10bc614742d4822b1006016c19640638262034c1278dad01be1a4c396867106fa050409d895f01c21d1c02084c908da04f414c8101012a115402c805b010a02d427782090b7e163403140df828204ec4af80d301c21d1c1278041099204f41bd8381016a0c4c274808500b209da069c95f0082050409d8131027a04fc3fb876b0e96037c06980ff020e0a542f583dd0232170c0dd80b904f2047409a88ac820319c434d837d0202025208cc13f0ed6041c14a83dd0bd603fc06f81410e9604ec3fb895f008204c409e829f08ea051c4568329039e0e0408e88b104f2046408a85c701721554260859b005a00bc40e8247113d051e09d87f712be0104236813d0532051c13c80b904a717842f181db8a3a36120a3c13f0ed6041c14a83dd01fe034c06f81410e96010409881358bd61324353858311621c542738693038e2092083c0ff01a6037c0a0874b027e1dac4af8041099204c43f081071202041445684af095a2074024802d1229041e4af87e101fe034c06f81410e9604fc3b5813b0fee01042648131027a170c0dd80b90bce041c45681cf023a1a4c22d83d70e5a22ac2e085371161041e09d813d12be01042e181bb068e02e207fc0d301be05043a5813f0ed604ec3fb895f00821324098813d05220864112821d05160a544398269017210fc07f85390a760824455842307ae17041bb872b00b2016c3738825016a0e0427488ac81ff04fc3b58225052a08641458221103a0a3c020847b053e11d425782a1115a171c0ed820881a704fc3b5804108f60a7c23a8521020e22c42e380d30432089414582a10529034e0a0874b01fe20940e380df027e1dac4af813101a6117c22d83dd0aae0a541ba87e10525034e23a852102821d2c07f8825027e1dac4af847b027604f4305889f01a6108420e80b511560afc1db40d382821d2c09f876b01fe2094305889f00b2071c06f813b0fee257c098855704b2192c1ba802d0c6a207406984b3022a0a542f58292820f) (q (ReplayFast.packedGroup 6 0xfb44ff4049827a00c44af804901c603b43af80bf082a104c1f687af018201044af80310092038c09e81410e7e018c3da84c9012e01cc03b80b50f39030609e87ad02821cfc017802b00521eac41082bf13a1025e0a0813d0e7e0e040e7809705d6231205fc141027a00c44af804901c61cfc03187b50876010c3af83dd0bd60104264813107e5018e09e803112be0124071843b00861d7c1ee85eb008204c406080630f220344232863b028204f439f875f044a0f7406b802f017d0346018895f0092038c09e80630f22050439f837f017f12c43d540638082257c01880e30182050409e873f0876010c3af822507ba17ac236813b02620a6405f837b0f5a139409780d10b1a163c03140d181c604f40a0873f02621d7c21d80c1017e0dec3d684e5025e13a4137802d0396132404a85bf022a1c9c31a80d4818304f420b8415025e13943d640bf805a072c04cc0bf08ca047c04b4095828204f439f84c9026211741bd87ad09d21394137812f0d261cb42df40498086257c018875f044a0f740208141027604f43a2877b083201243ea802d013202541bd83810fe21fe402cc4e9010a095c02c8258813304ec02487d502821d14021803112be0104236829901320dec1c087f10ff2178c2f084d909ca039204cc75f027605043a2802d027a1dec20c822507ba17ac2648131053e11d40b9872d08ca0fdc2ac812f0b8e166c6c24049806204ec09e877b083205043a2804312be1d7c11283dd0bd601042648131009202e421c807900b61fba04ac95f006204ec09e80b9012a10e43bd841900861d7c1ee85eb0082132423d846d054604c414f8475053204fc373872b0ab204bc2e386a1028a08541e680c0812b0a7c23a858d0b8e1d4a02dc13b02821d1409884b100b501e6017837f00eb05cc23240498092010202dc3f30ff10126236829904a5010e018895f008213240a0813b026204f409f804901c6106407487450ec61fec02184b3095e1fbc07387f907b617b436d86fd0e721b9c10c843904460a2a021c03112be0124071813b01d21fec09f876302821d14020813d0faa00b402185c303760de405c87530552246a021c95f00620124074813f0276038c3b181410e8a00b40e587fb0082132423d82a3027a162c07380750132015c02c805b010a1fc427784e10bca04bc2ae85610abe147402180c112b501d609d81410e8a039c09f8763005a072c110862705d618d437e85150ff212b404a87ee809300c44af80410992050409e80d300ea01e43af873f009203441c0837f0f6a12b43d540d1828204f439f8791005a072c06f80968093050409e873f0f2200b4110813b0ef6132408980490f6a1b6c37e86ad01a101260a0813f095a012448340df828204f439f8791005a072c110862705d618d437e85150f6a12b43d5809587b6035a03cc031012a153c4af8141027604f409f80ef0e7a1d7406f87710442072c01680790f1212b4024877d12220f6c1bf80e10cc605c407f80970c4e18d406b40ff82b204ec09e82a7053201cc0d781bf0ee9038609e814102761cf41bf813f0eba0f6c236847f05d61a3c04b82ed00e60b341ab83710f0101e609d813f027a257c01880ef0eba050439e802d0082132436d86f30dfa1cbc03c81a90172165415b40798d5a088406b407592be00c40698041099201e425980e1028204ec098813d0ebe1cfc3bd87b50f5603b421d85ed039e0e0436d83db005e1bf4175868f0dce025c04c82ef082a104c03a80110edd0386018895f008213240a0813b026204f409f80f101de1cf43ae87890efa17b40e783810db60f6c01786fd07860bac347809701320bb417780210022181c35480df0dbe105442540df8062257c09d813d087210dc05c85630f09034e09d813d0f8203bc3c54095806211ec15183450b1501e609e8079095e1eda03cc03112be04ec09e80ef095e1e2a018c95f028204f401887b30e8201e40e581cf0f260c4c07f803100f2257c09e87b302821d040e78313012a072c3c981c10f3e0a3c09d8787027e1d8414c83dd01a6035405e82290f4d034e018807908c2082409e81410e82071c3cb804112be1ecc0e7831309d21efc20f828d099218cc6ed80d30b7d02fe089811b0c52035204ac13d02821d040e58793027e1d8401784b10f7901e609d813d0062025403c40b5854e0a640de407980f204f401887b312be04ec3c3826b027e1d84098829f08ea02d42c682370b8e14840dd80b90bce07dc14a83dd044a228c3d440b5827a00c43d9895f02761e1c075813f0ec205043a080b5005a00ac01487930c06196405f824d04961e5c0a487a3029e25b205fc13f027a00c43b0807902821d0405a802d0f2600bc3de84b3052a08942f587b302761e1c135804102621ea46d080bf0982037c2cd824681bf010409e80310f6604ec3c3826b027e1d844af82a302620a6405c86a1087e049406f40bf827e04f401887610f261ef42598295044a0f7414f84750b8e14842c140b580f2038409e80310f6604ec3c3826b02821d04020847b054604c404b82eb017e040414a858b016a08bc2e187a31206092c1494101827a0504018874101c204ec3c3813f0ec20a8c14c8555017a037e10a87a6817f04f40a080310e82038404b86230e5e0bac3d9813b0f0e09ac09f876112be153c06f82950aaa02f405f81170f4e) (ReplayFast.packedGroup 6 0xe6084809500722c6206fc6090cfa051a01cc131002600e406f8b3d15d20fec122839905c613c2071c01310e20c84354814509f1037e01c81310916037c35486a50cfa355c1cc839707720b7c255816503fe1e3c59283fb15bd037e00981510576038c17182df05ba0ee41a4813316761bdc57240398262004c1578483007224e45a5849d169a122c09b8ad3027228c201cc039026102be0fa81468073004c2458137015e1b2469c818f007207d456640af855e120c1cc839707d60ee418d82df02460cdc17d83b701bd00e6009872506ba05440c7831f03ea07744998a29165602bc00b849d00722cb20c7c48b0026120c0a882bb063e0b8c18d831907d60d7428186590e0a052c29681690af6058c45e84bc82e70ab415d41458cfa051204ac095166a127c5a04095821204c404a8013091605cc5998b3710e21a946ab818e83530fec186418f87320fec57041738916004c0b98b3d168e21c43528d5708fa2b4a0b9c013162207d408e815d8cb2053e33d8147828a052a0a0c6a51aae11f204ac131012a2c52099c1f500260e5c13a86c91a9234e40a684d102a1025624f8b4b0946127c00982af090a120c0998125076e0f7c1f483e7165607d408e86590cf61c140a5814d03ca079c296852f038a07fc13382510bd615d404a81410ecd04766e78d59023904ce24f8133077e2b42099c01302b2120c1cb86c90da6352469c867d02a20aec18f82e906360c642218129165607d413a81e503ce052c0a687e50bd2099c1288217038a04cc34a414582d222440f2414189460efc56a413182622bc45798ad907f601541cc86cd0cb60c34190813d89162bd209dc5af047a1882098c483125204c457b8af3055e127457c848b159204dc512800d0273005c091803907be04941db413782020bfc0d3817f06ba058c0b288bd009212f201cc72502460d8c1ae83b9078a017c1cb8337021a1b2c05d806b03ba18bc06780391122032a09ac17f008d04c6577849f15ed04761cb82d10575042608e8108825f008c08c411d823a04bc2508b0a825f0e942508b04823b2d2c1d28b40822b045457541098212128458e411589422bda084caeb1612047424f8b01022a042208ecb09023a1274586411d960a04745854125884a10b418d411d9612122c583849f1602004c495811d02470404241872505be1bac1b182fb00be0cdc18d806503b90476495848307720f141e383970d9a1b2438d8d3902a20c7c18d831907d60d7402f8adb08062c3c57e85af047a165a08dc1190da61b7208cc0550c0d04561dc801316062c1417082df06920b8c15d86a30cb62b6c087c3fb0aed04265818b05072e004c3648d3910e2122c5834107872a1b2469c8150820b0d240d340e98d5203a2080c2ff05bd03fe1fd80551a8903a645a82ba81cf05740f240e583ea1922071cb2506422ca2070c8571a8d037e09f813d0175035e19b805e81ab102c01440d383ea034611e83fd1ab90306087831c817f1b4c27a409f87d6027a05cc319016b11cc18e409f863e0c6a04cc6cf0731025e2f38122805b0f5c0164095826e04e2042c389013d01e612d837680ef0094388407586621842038c4c30e15018e24c83b5059101760e982408057125c015405b84fa1c3a02cc4970afd01261f1829a808710d4132404184c610bc2e440318822119c207402f826e08746d6402b8336054a014c46d027604f414c804112be00ac05c80290bc2178c26080e4805304ec09e895f005602e4018802901de03a402081410e7a06ec260859b045612243bf84ed010a01c402e891e8057010c4af8031005203a409d813f027a03bc3ae822507ba050439e85eb008213240988595087209b4015878d082e09442df872b0e5a1b9c349837b0702071c3bf878909d20212015c02904da00c4021895f01d204ec09f813d01de1d7411281410e7a17ac02084c9026200ac20a877f09ca13bc3c48085049a0412015c04112be00c401480e901de00ac13684390b2a010c09d813f027a1d741ee85eb026219cc39785b4805704f40a0813b0e7a0dec1c0877f09ca1e22014c0430bd600c44af8041028204ec098813d0ebe0f7411280490b8600a407184190e8a06ec05c843900f200c409d813d12be010402485c30052038c0dd80b9087205043a284190a42010c3af83dd0bd604c4015837b0dce1c4c04a402b8062257c01480e3027604f402080490b8606ec05c843902821d1420c80430ebe08941ee85eb09921fc40158059027605043a281310ff20e0403a402d81ae0ea46ce8632805704ec3f781410e8a0f742f5802d00b61f52014c0410092170c4af80310ebe050409d813d0e7e1dec0768063005e00ac01487ab00ee105420983f10f5a208408c87ae80ef00c44af813b027a1dec0a0873f0ebe010402485c3037602e413c843b0a42010c11283dd0bd604c403b80970e261c54373869306f60e043d687b509d21394137409787ba02562a8850c80ef04f40a0873f12be00c43af8063005e1eac0168791039e12c43da4063827604f44af80410092170c0dd80b900621dec21d81410e7e1484021875f044a0f742f584c90262018c03b87b5012a0a340e3879509d2139c3d68203025d025609e81310ebe050439f813b0ef610ec03b87b504f202641bd809507ea1eb203bc1cf07020262031c95f008201242e1803107e2))))) (q (q (q (ReplayFast.packedGroup 6 0xfec18686b905aa1e82147c3a50c8d086614186f7077e086208ec491051a0704147811d00aa0c8411780ff183d0a3e02a8321050e08bc07f8282838312441478061183a32bc0e08b84851f0184246849f1a3d0a36248828d093e2f12146c26517be07045a9428b891a2ff208ec11d074a05ca144c48d19690a1e0128268845f004c30386a90d7a0c8418582cf0a4d04760128b8680c31244030811d045d0a0e2468491188909de245848d19e909a62468b8c80c3018408e8b8684bb12345d541cf88a204aa030c061039d094e2478c94839f127c08e848f1a0d029e245848d180901860128277014e04740e7865900c1073e0098603009a2faa030c48b17d6013400980071a7217f430e8ced0656063441083d500c21ba4171825d14f5029e13b82530026047405381cf091609a20e7c013039e01345ef4277823a029c55b426983ea19ec072826884a7094c0098025023a12342458d2318020cac0c6804d1042073c2fe82e305d2196430e82771515094e08e80a7091a2b1a0e5c48f04a5047624781cb023a127c66f41cb823a072a13ec3a508f909e6026860684ef018412e81488397029c24f8ac10916123467b83a5173600441df802508fa1b94369832b0c0e01345f6417385ae0b4c279411d823a029c24f81cb04ee0044248817284ef127c08e8491091e30dc08e849f014e123413c82770922072c19583a50dca0efc5b442798922313a13bc48b04df1244625426d89061dbc303826b863e1b4c12fc8970635072e2488aaa823b0474009800f014e123c24f8ac4823b047412f417189162e2208ec0a7093e05c424681cb171a04742478b808397073c0268ab882e3123c253848d091609a40fa81ed19362aec663804d02e200945c641718dde196424f84a70c0e001c354861b031a0cac0a484d50a4e0f5403081cb0d5e05c41de86fe84d319640ae814d18be06345564267891a333212fc48b091e097a132c48d17c9097e5ec8be116a612341df813317c904761d2811c83830efc09940a7891e029a075c48b19b9029e05381c11929029e05381c11909029e248848d059a097c075831f014e070465f822f03ea004c5c38a6d07aa1aa46e7867d02ba039462e426389162f8212fc48d038232fc60f801303ea098c0ae825e84c7096c5ef425f894e317212ec169011e011212dc0210a450966246848b1a15095e24f8c9884a7123468641fd8fa219da0e0c1c103f9094611e869e846700841d741c18922094410c82510906070418c834906360b34119848d077e0fac01080570736127c36586d31a5e187c31782d905ce0ba4172825900060acc12b8113019a032403e825300fd096630380511789094624f8b8b077e1234009848303820c6c1f582cd0466008424f839b0da6181c028848b17de300c0998c0683831234166823304a2070410cc49f16d107061df82cd04661234128831f0042015c24f825700a2044c62783a5072e1b2c36486d30c3e18bc69c86070192033415a800d07b6086417282cf00fe070403e4257894e0efc5e383a5072e355c36586a50c5e0ad417182e9177229140bf8165026a07fc06780ca84a3094424f8013063e008412b82d1104201445ab4257893e0c7c12783a5176509461df8013063e008402b849f049e0e7c1288051022620842ff85fd05d20b9416786311aea183c06480cd00fa094e10c81c183821d0a128c31f049e0e94603424f8c720542126c61f0c5e01fc38c80cc8467123411d80eb014e004c119822b0497127c66642338622004c19c831f093e092c1268cc50a4e1a9437186a90cfa3334242848303ea351c29782330b5a16bc2d48cd0849b33dc53e81411735092e24f82e905a22a4c546813314f908ae1d2822a8477127c61140eb81d608de24f8cbc81d7123405380eb03fb127c2478c988377127c0b9c48f186d00d60b58723046e00d2075c483093e03ac0b982e90376122c5d6417389162a32075c48306360fac075801302e6127c0fe81bb171507f624f82e905a22a4c099c3a5026505ce24f8a7d19ee0ba409fc3a502e503ae24f8c4f14b60e94174800d02e5036e3658d530c5e03ac06640a783fa026c053809b090608ec19e831d027e036c12540a780d6029c19e423b862208ea125c36701ad091e01283bf0235050617483a502820aea04cc3fb00aa0262120c05507f60464327423b813608b42238088846f061c047806c845f127c621422d813634dc0448281025508ae241831d06320fac18f830484530094367847c8213226435140a388ce11bc1e54039807207f40518108844b015456e42238e060b82110cdcf0d761be42934131834e05fc0b18165009204c20e3c88f0575028e05180a905fe04d2051c0a3038d087606b805f06ba0c6210bc3b902010856190886e84270c7418c8441084d08261b180d6840701a43a8806e808f0bfc02341fd962a07de24f8b1c831f19ec6a340a384be09740c7829d04be09740518068839f009430141c7844e07f20e2c5af0b2d039e33e80e6833b0c7c056c0ad00dd00e60ce8038813b0cec04e806c837f1c342bb41bb877e009418d831907d60d241cd86ab05b1067658c83a5163d065e59f83a5168d063e037838d00d1035e19780d6828f05fc0b2414585fa0b7a098c2db02620b6c1c384bc82730a0c2f0413183b212f2091c19d032e00fa04ac5cd0ae5) (q (ReplayFast.packedGroup 6 0xab604d8d37010e0da409542a180aa320a148c05519690a2e02a8cb085130c84110428782ca058c0ff82a0842b015410a426d86d20d8402f4265878e0da417042638002123465f421996320a7465740018916000209ec2e30489042604d810d067e01aa039c109057900062488289027a0034009800100e62f0c1048a58827b00040398289043214841d28725069204f4011801704c62f3c1338a4a84c70fec2d0828e843301cc14841bf87f606fa0e5c3fb00aa181c0dfc6d30d7a05ee36e83b9037d04f604c8be08073181c0d84001892201cc156813d0026098c10e8011002601cc0008af5152a124c01c4001801a004c001800100e605ec1d2848b039503d600180010422233c19c83eb06920e6436586cd0c3e18fc03e80f5011e03f403541cb97862964089826c82f701cc143413d855a01cc0e5813d04c60ab40e5813d02f504c6080848d026105ee245807319ce0ac40d886090cfa05ec0fa80e5029607943b48c6e82f701cc10c413d80e6087409e848b043a01cc5948b45091a065c5a381f509420a2c58340d982f603620e5c2ad03960ac41328bdc8397072c24580731841072e1598073003a072c5f0849317c62f945eb84a103ea0a2c5e542b58942317a159c48b00e60e9414842b180e60e9410c42ad89160a260398061194909fe0fa828a84d700e454b426583e206c2039c49100e508ae20682b4843b120c14e41cb80a2120c0f8826b0edd06a61908288826f06a42028403043901ce039813706422f5c14181ca826f01cc26482650456004c0068c2d14ae123409b422b80e608ac641426782620402115c07317ae072c1d2822b03620d940f88b1084cb01846404137826e30c42508c10838300741b54073892201cc190827f04ca0a0c14480130381099613f8073064209941d2882b000621c43728bbb1b9e0f04133427f80e60c8403082ad050609fa156c06117b5031607d80c503d10aa632080fa854306ac0e44289814e091435982e31061082617f824480e7124403941a9863a082418d411583520af2039c073022a0a22133c3a502660ee4133428b890609340ae411580e60a2c08a8c1c80e71244039429d8ba602d20d8c6d30d52071a08ac3a505520a7408a8001000600340d8811304da294c2508a5a84db04040d383b906920e5c365861f0c5e01f4064808f054104561d282a9053a08ac136836502290aa62648521053a04dc154800d14a90aa61d2826d03610a760308c1a84db0074028826c85170e940308483002604cc1dc83c104ce373c12682bb05c60b7c650428997760e940308483002604cc1dc83c104ce373c12682bb05c60b7c5fc426783ea121433d870502ba03940f2852d03fe15ec2ba8c64849b373c6ac81510353027c1cc4073835201ca0f8c01d075d06c6241896d016a2bb20d6c23d195906a614481c104ce12840d4848d18c506a61458483035212344da80b5163d06a6009828b09060074028826d0c0605740f681f1091a26d44db89b303520d2405c41a987460e7c00e80510bf6044c307824d035a06c41dd83930d360c9c0d4428b80c209fe2468ca884ef15d408ec27f07b101ce0308483023a0a2c246896717f601cc05a8ae880e701cc246848300c22fec4b38c070992128424e8bd3181604dc1378a4f04ee0a7418c835d00ca077455382a3865606ea14ec31108e509de4b3831d06360d8c18f80d703762a9a137c2fb078a0b7a0ddc18d068506a6410888d0f3105161e28144816b12fc1b280b480c3124403040eb80aa0fec69e40a780aa06a2030c0610376122c137406183760184053848b1731018603081bb014e122c676406180c206ec01280a704ee123c0758013074a02640538bd680c3018405381bb0916339a0ddc1bb014e30bc03081bb014e30b45de848d091e30cc615825986420a0a0ddc48f037508be02a83510466193a0ddc1bb014e2dfa0ddc0a718fe029c0dd825900260c840cf8025045e2faa12cc0a7039508be02a822e833f0efc0cf41cb891a322a0ddc49f014e018467440a784b2126c0e580a7037509660e580a7093e124461b41cb891e072c0538b80839709640e580a7091e122c682425984b2072c05384a718ae125462f4259877e0a740e58025014e09640fa82a300aa09d41fd86f70d9a1b24369879906a2196c6a4867d001e002c18681e5063e07fc0b281690ca6061c2478ab116261a0c53342a3891e2f6212cc48f04b10a7603080a7039632c424a8c9283fb07f40f44275877e1b720e5c0a704a60a741518055039607d425380a7077e0fec36e86f70d961b3436486d306960d34317865b1a921b8433e8077061a351c0f28325046a08e40ff820104ea194c0b48165091e315a13ac1f50312134413a852b074217ac34d42a3814e123c24f8bf4853b123c14e42a1819e0cf214ec0a700c2127c68041cb814e127c0e5429b8922122c5b3428789160a1a14ac49116c90476248848d178d029e24580a700260474137c49f04dd0a1e2488286852735640ae4291891a331a143c48d1899098e24584911875029e08e80a702e3122c65d40a7823a018414380a7074a098c02a822902e10a1e2458cb0814f029c143805507f61e641df828d891612345d742198916123468d41c1891a309208ec491023a004c0e08321051a086460f828380aa0fec6bc828e8433015419082190506) (ReplayFast.packedGroup 6 0x7061d2839d02aa121c0008cb3199a2e2c2628585038233442a183fd047a16b42cb41c1898a334411e8487005e004c38f867d03e207a458e81ff016906e61fe823d0343014400e8113055217fa0aac3fb0219038e0718bcb005e004c264800117ba13145f481550e4a03ec5f281f50b5e037c383852e82ab131424384c900020e741d28be5014303ec0c985850a8609842e480a10565038e5e58001021a0fe4190802f02aa093c07183b903d607d45f48be5030b121c2c28da70b3a15120aac185074a000408683f907d613245f28be904de01f42c2815505b6113c6d34185821a0fe41f582dd05c20f841e38155874a0e74243800117ca2fa42c282f90a86167c2e2802900bd0436190802f002604341a483090d661ae469c8d57057222341cd410d85ba0b8417183b9030a149a07dc48700fa161416d807f84ee15c203ec585034212ec0f18386805f01fc03e802f181d035e31880cc816b059c0b2836504ca06e416e85e101ad01fe03e815503a600040e080b5021a305c576805116c2007408981c3035230a41fe825101f60ee431e864305c2187c38e834900fe141c2cc41c389021274613410d80fa308a05ac1d300fa05540e083650ba602d426282e10772308c24382dd182e30a40d483fd093a354c316810d184d070603e8bba821b07fc2e6816501af12cc2b940c18862077203ec1d3005e055426481df01820afc1468c6103820d241ae836312fe297457d800d00a200545b785fd022612746ba8c6500fa09bc047809100be2ab406b810d00d5070615f828d01820b7417082e30772297457d800d00a200545b781c103861e62060c2bf051a0d9416e82e10182121c26282ff059d0b4e1fe862d09f6141445342cf85ba0b841dc82e318c2315452e8c67001a0ff411e83cf1aa618b428f8c6503fe173463185850ae502560ff8094857f0a345e542b388660c5a11cc47108d20e2c205831682ab074c0178155047108ae0f580d082ab132400082af056606545e5832100020fec12c80eb0d661ae469c86ed1aae08ac1ce824502aa318a15bc3fd047a03ea159c4c900020abc0ca8c5a854f0db4090423984722d8c5a781d301d6091435982e31a721d24153423984722eea14ac519032508e601781d30992000460e81a50472085452a423998260824529402f805e12845c541c387d60c7c18b402f89422f8c0e98295038600ba11ac04d00a22a620e1c4a11912129400084a10046081c0e18235163a333c02886030cf607a411e848119a1070e1b282dd05c2030424381c3046b00340238a70838712940008725073a0e946678ccd03f6064e2c285488183174c1b280c1097d031e66880c7163900be0178193036712845ab4193805e0a540e981930642015412c80eb048a09fc41586b30dda0e740008155008e28fa0c9c4a11741057e0238a50805f00bc0abc4a117c500be14a81d309420ab4190817500aa0964075824510561ad435986b90c5e1974376867907460e74000815519ee081c0f4823d005d05560fd8d6902aa061c26b85ad0966064a063c4f503e21b4a017c023040e07a40f28235047207ac0aa815702d2061c0af84d309aa135c0e185bd0e42376c336802f018e06ca156c4a119650a6e2528cb6852b0a542508b68852b0a542508bc4852b128461884a10046081c0e9829b055a0a52109c21305c10a5662983fd047a07a46a9867b07720b8414a8365001a148c57b42ad80020a6c26284890a3a1294628429b83a60a6c5b18321169e0154122827f054f0bfc51a429b89422f1425081d3187a0fec0d280eb0d72355c1cd83b9052b040452d41d3983e06040e9428d8002089e44481d705320a9c2e981bc83a700040e9421585fe05fc0b184b9008a0e4445e4181894232f2054c3ff0619011e0c08db90152011a0e9cc5d134e075a020c58502ae1524020854482eb008c10a4121880e23440ba812102ca05540e9827b044e00fa13fc00d003221ba134c32100aa20ca0ebc88902ee05540eb8152818703ec06181e8806f089c01b425d8942316a0cac177032904762ba8571023a0b820d2c00d002e08520cac15502a60fbc0b28163044e074c0d2827b0ba2065209bc4c5026d06a611e8c28807316b42a2400180c200e40008b8282b71284689407387f601541908072807300045bf800116a6000413480550352097400981f5056e0fec1d285030072196433d815d029607940ad8b6e84bb000413481a904ba096414d425d80020a520d4c269000209fc009825d03520a3212ec00104b909fe0008491055909a615982b709220afc0098001171609a41d2827f09422dba134c00104d10afe0008b60856f00045c342b380022e12158c28915a10ab62468b6a8513007c1d7426b89422eca131c4a1184507262508cc4835f014408981af039217ea0b8c4a11885036610388588003124406c8001183d03660b880011909026e04d84cf01b20ab409181b700d2042c01f417184c600040b840af8c1219f4057426384c607d4290801302860ac415b82890046081c07286f10cf619d40c686031a9209ac0a5821d02d205ac15f8055156a226c535428984c60adc15881f50026000424182b3057e086402a8288857f00045ef42b78026000400e82b701ca19ec30184a100a22ffa15bc01d03ea004c0008bdf00a2180c159c15d18b90ac600080611945))) (q (ReplayFast.packedGroup 6 0x10404f824d006a0a7412f403581a62e8c02a824505c60bfc51f801904fe001c18f83230c2e352401a8a9a849b000403f84890a3a2e4204fc1b3000201fc24485190a3a010404f8b8d01a70e94069409f96fa2edc1d281f501be1b4c354828f0732054404f8ba68367000403f84890a32147402081b3049e2d645a88b5d074a07d412680df0cf61c1436981e70a5e164c1cc424f96aa2d645a88b5d07f2080e1d281f505260e6203fc20316a600bc03f84c3171101fe2438b91047a2e2c5c2824500aa090c17183b9027e0b8403f85851719090e1fc839b0c5a1b3432d8505061d080e260802f17110106101804109422ea210dc51d1b0101061018001049e09dc02084890a32086c14e821306ba0d8c121825f84d60e9427a84a105621b4a121c29d0002122428c802f1762256c5db8ad704de0e94144805f0da60cd412f4041805e010426182428083010410dc4a117422ecc09ec13d04310106243802f000201045b08001043501065b381fb008109de0d9820284d300bc121424f84060004017851d09121304121c4a1175904fe1fe813e807308f41fe80d10b0a18840f580388407080c5b7421b8c2614640fd8d690b0a137c2a24219874a13c4147420382f2080c0e640d5853211d414f824301a9080e000822716c107360008031007600a40e641df87f207760298668839b075c5b041c1874a13d20d5c597064601e407c41a587f20d2440f4179805e000428e848909822dd4017800102eb2d9c4a781d6814302840d341559912127464640f381e631b2099cb6f0416319207dc6a90d7a09a2079c4a11a29039e1568c5a8173039c5f340a181f6040a021c4a1191100be021802f1912128462a402f81e6010c0508c8500862dfc0008489005e004c26481551906322414e8997162202e4028801d02260d241b185fb050e183c094849d035613f42838c8d02f20692050c043190a03cc0218155190613146448c8f16fe127464684c5090e00bc00984c9000204cc58881f10da613d41ce83a50142322a099c4c90002016a079c04317ad02d62508c6c808703cc00080b5091204cc021802f002605d465e81c1094231720e0ccbd060e132414e89a7043202e4028801d02260d241b185fb050e183c094849d02f206ac27e8507198206961c381670ad6205a0bac0f30266010c0d28caf005e004c0ba8c5c834b010c0d28cae81e7010c5ef40b581e602d402180fd893a32f2079c043030102d60218bdf090e04cc6608c5d034a32bc2628cc3047a00bc00984c900020854536801700b62c6402881130c0617ec14380f30cb205a40bc80fd0292061c0c68203156d016e1b280b505ba0b842b3805b0472023445e8552834b010c5ef8133099200040d2821514d905b61b282e082672e1c021c1cd005e05b40e0804304160f0424e80b7026600040ee40d780a2007408980d70bfd07762448cd10a3633320e6c16d0086070410583c1016e073426281d3893a33420e6c16d0086055424e8cb28383010c0c5c49d1715061624e8b7682db010c073c49d17c501f619b81988087010c03e810d01cd05362508bb481cf039c0aa804300fa00bc00981c1039a06145bd899118fa0e940fa81330e4a09341dc834906ca196433d870502022c340a5814d03ca14b4531860f02da062c10d4185808601f40e0818519a5073663981851a41070607381550002010c244807d0a3632dc0178013007626ec66b8ccf053a02e411e8b21171e0d241b181130c1e177409485070ffd039e0218be700fb00bc00980010912146403e80e701d31284666407d80fa055400084890a3a00bc00981c1074a07d4099872501d203441dc8c7505be0d941718b0f16fa0aec0f886a8838301f40aa80010912146428e802f002632d405fccd507fa08f45c6829d03422c7a03ec00109121464017801300fa02fc073c3a503ea04cc1dc82df05c60aec0e680e70d5102fe2508c0680fb000424485190a3a00bc03e80bf0382074c1d281f50b5e0934382852e83a70004244851917c907065e68bfd030b0e94074407d981a0e940748bd4808701f4021810d8942333a071c4a11811010e03e802f00262f9c07184c518ca335c1fe81d3171e07ac0fa8cd300861c941cc83650da607c45904043890e1324000804281c701f45f38155196d010e1ce854b0a92085402185890b0e037405d40bf87f2043203ec02f002601f40ab8155017e1c9425081df196502fe0ab815500020e741d282ad094202fa050c4c5014102fe26284c90142333203ec0e300fa0554017801318b62dbc2628c67017e1c9427a83650da607c457d40bf82aa316c26284c900020e741d280a118c501f60e080e9000200bc00981550e4a132403e84c701f62e3466a81dd017d01f6262807d196903a6017801303ea04cc06f83b901d101f601780130992000403e82e305b60aec0c286a903d6037a0efcb8b098a0d9406341d3847a0ff4017801301be079c36986a90e3e19d42be85971a920ee40a682df09a21bea0e0c1c1074a0e740aa802f0026132400081d3098e02845c68cd507fa08f40ee86d30e3e15f42cc83b90a0a141c170860f06ca2c7a0eeccd5047a121c009867d03e207740f440a1890e02820eec1ff016a2c7a0e9c39d090e132400084c5134632d413785850a8616742e28da7078e017c17c807d05b9070e06f83b90e11) (q (ReplayFast.packedGroup 6 0x4244851d042600d414e805b033201fc1d281b103e22a5c513804d106901fe00084890a3214745398cd5157608f41fe804d018900f6032802b00b60004244851d006a00c405e80e70006004400980dd074a00f465c8c1d01422ad201ec03b048a0a0c03f831f047a06a401e8abe81cf0004244851d01ba0e9409e81b101ce060a06ec001091214641048cb4817b000424485190a3a02f4001800d14e629ac01d8a77047a01fa05ec0010912146428e80bd074a06c409e80e701ba181c00b8a6a81cf19f406980e5015e31d206ec5a302bd02f6539809f19690286115805880ff0e941fd828f1b3222ac36980ab0cfa1dac05e81e880fb19f40d8405b800200bc02d807d0026028203ec0010912147428c805b006a00bc06e829d021201f403f801d054e2d240738b4681bb00bc06e8cc701a6332a03fc023003a2c1a02dc02f00fe000424485190a3a00d4017805b053a042403e801d002e28ba084c0511635039e0698af480fb00d401785fd0c0e18fc0d883a5032e349408982b680b700bc03e805a80ff0034537405b951e2a4454383a500aa0692015c065090e016c00180110026003403f84c300560424073804718450426104817481cf12841048c5a8057000410d8a5514e2287c5358a770056091411e8243077212cc08e407f801a004c017800100fe028661082a7014103760178001041234640a48c3a80ff00bc000890d14b22a3425081d714c1016e2438065005e01fc261805b198a0ad4000821480b700bc02d80a1856a331202dc001090200d40178a6f199608f41fe80c500a2016c58d407f890e00d4032807f0062028401d802901ba04240c1819501cd036601180d8832b04240ca804d00a22ad404d8b16832b32e41fe8195042e1e620caccb901a632d41fe801d032a2c5a0c1c0e702eb00041538c1c8213057c659810900a232e458b84a107fa034c62d81950521042653581091971057e659825d0002075c60e4109847a0ff406240dd890e091406e82ff00aa0fec0bc8023013e297412282e3043201541fd8179003a027c5398195144d037604f824505fe295412282e304320154243800114ee29cc0d281fb1ad20e7426f854a814300d4017800101ba042468e8a871a32052461d80d30142346a0a4c2a7094231ba084c02f07f601540bc805507f606fc322867d018608f466540dd80fa00d2062c01710ea17fc3cc863f0cf2031204fc3fb00aa027a03fc02f098201f4658802f048a0bfc537407d805e0a2c00b8cb100db0fec0bc406580ca003400980110006000403f84890a3a05d403e806d042603740a2810900de2eea084c001154a2a7425082a7153d03760cc8a1c80db0004244851902ea042428e80dc807b066c015803d00d904261d28bc7008e293a03ec1750002122428c851d053a01f41d280dd81ba069c023815f069211ac5df40dd9492291450e882b0336067402c407d84ca259c5538a4f02120514136822c80cb000403f84890a32147401a81c304260d8c0e681c703621824032804705fe04041dc855f0dca12d425d831f02d205fc0c1831b070e102c21484f7030e05245e284a11771019601780010912146414e851d04260d741b1826f038e01f40cc85f100be0cd4092831b07d60194214839909ee1b2469c82bb05c60b7c2af84bb0d6e02ec11880dc80fb0d8c1ae8ae512ca012c02f807d1545066619c8198839b0a7400084890a32073410181b10c0e008c00e8adb0422288a101c519074a301c2508222839b005c30381b1038f0e945f241c3839a080c00084890a3214740e380230a3a00040e18223074a06c40d2815f015e2f52111c519149e2f4c108c10102fe15b40b242038002122428e8519002e071c0e6c001091214645f283a503622f8c2508bcb0b46075c0578bba838f071c30381cd181906960d28724838f071c3038bfd039b0e940d841c787f205e6303817880ff01fc009800d148e011c5dd415f82be2f220bac02f1786011c525407f800201fc0ba821b098600c401d802917c62fa45238bdd0202069c1fc83b906920e6c366865b061e12840278053044a2f2c04d8aa0838729245e682ff020205fc25d81650b0a01220bac07f005e00045258c03042a05d20bcc7990d7a1c5a03fc487006a000403f81790436130c018803b00522fa45f184a117962f741fc809f00a62b740ca820317c906562c28195023a07ac0e1419584de00040c9839d076609b4392409f802e027a0bcc02f17c105d62508bce813f1e6443a83b9044502761d281c680ff00bc04e8bbb00fe055c5e5407f80fe130c2c68001006200ec01481d680ff00bc04f8bcf005e01fa04fc02f000225940eb409d800202745e1821b179102765f48001090213040208bcf00ff1284601404180020abc0ca4035806a01040098b65001a011c51d4041806a000c0088013001a000402084890a3a146404f807e80df233c0cd809d04220ce4032806e80ff153c000817502f20e9403f81b3847a0ff406884f51b3207bc36686d30c7e19f407c81e904e2083c34683750d0218820bccb7916d60a9c51f4175969e28cc1538b50808300d4020809f801a004c2508b69008e28f2020c035002600340208b5f008e28da020c041006a004c017800102ea130c0e6407f96da2df41538a42808300d40098179098209a201acb870366000403f84890a32) (ReplayFast.packedGroup 6 0x40018d890946127c67c406d80ba02dc0098001000636242c684a3093e122403f806c816f017425180b7094e319202ec05900ba016465580b7800600046c440ad8986321a053cca50986328201cc1670ae615d422581388007000c01c8097893e2f8a049c49f16ad01fe13e80af0da501de25d81e30a2d00e602c800317b500d624f8cd08007000c668849f000601646564003800600e4008c49f1911000e001807f00ee02b401c80010946127c5b48bb5006a040a001c07f015a056401c80930006004404b83a5094606ca04bc07f017a00e2049c07f00ee02b40ac823d00720ff404b83a5027e13d4068817305a21b2c36486d303de07cc05b862d1a72029c1198092812f092c01c407f80ee00e411e83fd077e0e6c369867d03ce009405386cd0e3618fc05b82050402020c316859704aa01fc0fc867f0d0a1cbc1ba868101ee045c24f85da80ff127c03f4077807202b403b8079893e2e2a03bc3fd047a128c0698013077e00941cd80b70c5a1e6436586cd0d921b4c0ff8201040a0134317863f0e36352469c867d00ee165c0f3849f04aa05940b48d3f00f216cc268818902a2149c34e839f05ca025c07b407984aa179c03c80f7022e176c3998ddb0556170420f8106817b127c5d9409384e608f41fe86210bd2128c15d82bd041e127c0b982e905ca107c346868b0d0e1a2404c82eb0d8617e4337873501260cb40b781b50bb61344265845903a21a42056c0bd007202b424f8b76817b129c01c40b98986040a056c23d07fa17bc04240a7802209e2042c49f18c101fe1fe83bf07361b3438d863f016e081411e80830c5a165c03f80030022094407c81170d0236a42ed407f87fa0efc1cd86cd0e3608f42cb85b1038a1b4c33e81e704aa18b42f380250d9618bc03b80b7040a08042f7813f033e1e6408c823302820b94026832d0d7e1b14361866d077a047c33586930dfa06d40b780930322143c2fb403980b2320401c807d80fa0164000899f00fd01f602c80a08073016403e83fd010a32ac02c807d0142029c28c8038814f034c02c8ca88143316404fc4a1194d026e28c85850a8500e600983fd000200e41ce85850326150c0f585ad01be1c7c2cb4085893a2e7c041c20b0be501fe0eb8c1a80fb08f4640406f9956017624e8ca680b30174015806f190600bc64384c3053a2c445eb807d0022004c5578059182d01f600081f10da6055410d8613191e0704645404582c6020c022406f80ba00ac037802b17ad01be02a824500de0bfc532406f87f6003400b88750232196c369817a80bb00ac5bf40598336016419c80ac805700ac02e80fd1981017602e84a500ba00ac086406d9a52146c693405d810a00ac0178001013e01740368c5f18ca04cc1e0807d016e318c03f8c6680db00ac036806f04160f0405b81d3005e000404d849d1999026e03f849d198901be0368013005e00046648cd300fe335c11e83fd00de32dc261829d03422c82037c20900dd017602e802b013501f600983a500fa206204fc02b0171026e613849d1845024628d8d84810b00ac0c58b8e80ff13046db406d80260e9405781b080bb01b4015807f00ba12941038023005e33245f38091199e130c006829d035e2c8202ec07f00da00ac0178001010a082c1e0809b013e130c14e805d15f6011c06b800d14b9027e45b8c5e813702140158001116e12745e840858056000445b8c6480ff01fc252802b029a01fe036807f051a061203fc06d005600041138b7a80db01fc015829b00fe021401584a50046038c02a806d001a024203fc07f18b6021403f802b005e2f2c62f8c6504160f0436e8d590d9a19ec32d81e5014e07ac1918059155902460238a74810b00ac03f8085174a12945b8408580fe00ac0428245005601fc048809b094a0bfc51b409b85fe2902048c3fb00aa00ac03f800d02f200640c28b7a810b2d6c2528b5080ff000401588b680df2f9c53a800d013d00a6204802880bb000445b405b894229c201ac1d7111205dc23f815300ba0582015c02b00fe01bc02d80350302317201ac03509860a7430980010902021458c8051183e330c65f8b19002608f404d408589860a74109836302520a9c0cc808519862adc58c803b047a044c3a2809114d901fe000802b00fe004c00680a1017a05c460a40bd805601fc0008013001a02840238a5f09422a22050cc1f054e29b203fc05b00560004037821b00fe02f4050805501e5028601a80d918b901fe000806f0436016c01580bd017e01fa04dc01d01c101fe015805b00de01fc000821b183e32bc4d48cc30136180c0c780c48137000410d8cc307fe269c01a801d01422c6404d8ab706460884186867b0d72190406140c587fe00bc30185fd10de1c7431f81aa80ff000410d803500fe317405e80bf01b101fe000821b006a0a9c05080bd00fe02fe02a8cae817b08f466140a1802e29b203fc6030cf6079c0f58059195e2adc191886e80df00ac032c02f1975016e0158bde807b0fec40d80a6805700d403280010056016c01e807f0022004c006806f074a122428e8213053a02840238aa915da044c07a40a18332287a037c001091214645398145157601bc612407f807a000401584890a3a019401a829d00fe02841d281b103e20e9400080c7164612840698afb054e2bb2050c0010912146428e80be80ff)))) (q (q (ReplayFast.packedGroup 6 0xd941b180c100bd023e00080fd062a041a046c0011ac6031c1a7812507ca0d9c02f4001891e0002043c1e1010d0226005800f14410216152812908a20b82040c4a118d101b60368cf307fe3392036c3fb07fa33aa035c015000d015e10580d6807f0144003c0070c0635240a740018002015c01f8b8080d3122c09840618942341a02bc00118fd013e24e8c9c807f00fc027820703fe000402b814718ad015e02b804f040e07fc2468001193600040308c910002315c0fa800102ca05a425582df077201a40a5800b14cd01a60fa80010cb2195c6ac86790736079c533870101e22f6202bc00104a5013e0008c95009e015c246848b0002299c133800118ae018e2508c9880af00040308c90809f00040308c91007e002c00b804f039600045ec404f8016005c246800117b2326c64981f5043a1d640288b12807f124401f403d863e00f201fc001183100ce02a80a88053123414a4005800a030a013c5850a3212342a18261052900263658d2f0da6006c00183bf02ee00241a482d905c6127c253802700522fbc5fa8bd100c602f460380af178900a624f86d3023232ca013c2e30036181c0308003004e3264063813306ce08d2013c2e300c200a4025802680530b8c5fa813306ce2b9a013cbf5018e2a92004c097007e1b2c317801b077e002401480c90222032c36981770c32000c119806918fe2c4c03680330109002600d86d302ee181c6ab8009009e2f74253801b0da605dc303804b1aae002402b86cb077e1b246a4862f004e000c5ec807500d604440668bcb17c207fc05e8165177605a4302406b80c201ac56e4029812e1b4c0bb8233007e00a4001825700d3009c0308069152e01ae0468089011e05c4052406980ea0184315834f1ac60fac262839d076a037c24f8c8919a204ec666403f80361b4c0bb8097023202da014c4a300360efc365862f022203340ff811d019e1b4c0bb86070d92352400184a7014602f40b3816501d60a040b4817d024e04ac01f808108ce11a422684470292025c08c8c1d156a0a84085806900d6061c014810901760d041da86530521052618e84870af22af43158c9c81470efc365862f022203340ff86d30c0e319408e82cd0146121c28e814918b601545e541498632052418e40a38af215cc0518159089a0f8c02f4149888e109a047c149117100ce0ff8089011e00ca0bbc49f02ee129c6304177801602f46114175894e324203bc077096905ce0fa8ccc82e30e34163416f960a000c57f416b87f6077203ac4950662092403a82cb058e0e14077413380c204ca0afc43309ba17220acc46908ee0f2a0a9c01f144d05461ae87d2829b0c8430a830c82930e141c7808882830d7c18c413f85ea0bfc53340ed85be03b416e40d9891e036209ec6a9013904e624f8a70820f0b843e98106826f014c1d3413585c21bac22184250856017a08ac48f01e70404442854d034e0f7c2168449022a017a06fc0f3198e0e745c48cbb0392317c0018c97017a308409a83970da619f464381f503ca037c0ff800b028e29ba09ac3b9077e1eec65240f39976000c64b8499026a03cc6524135893e3312096c4c5025902ae18180ab110903663dd85a705ea0362099c2c705920e0c0774123898a36da004c04d001217fa08ec2850239048617b82dc823f0d54029821e823b114c0954117983632940c68ab2820f358c06d862a81e7169c3dd80f3022a1124083411587060c0416340d988920b1c1c180d8821f311c2528c14806f131414e4029805200da06cc02901b103be01480ee81b700a406d40bd805202f2086c029026d04260148122820f00a41d540fd80521cda033c02900cd017e014805e807f00a401f40f58662125407a40ab815604d2019c75b006503d617a82c2805300a42fa899e805311b423d8029079a1eec07a40f99af60332014c0f5091e00a2012c3bf004a1e6207bc355021d0356005816b1a6500a606a8481005103d64d38003133503ce17a8d9281ab11b406a4029853211b414f8475047e00a2077c3ad0762017a076c449079903ae0b281d502cd039e5718b3907fe2d0a070c0e101c7038c1fd83fd1a05038e68483ff19fd03865fb8bf307f22fc206ec0dd17922f041fc8bbe81bb30fc1ff83fd1871022e6d7840a810f021c0e7808a81b710941ef844100bd036616482c707be1002069c08518b1031e19982c68143056425380a0808b0e9402240c5870a08e204dc48d013502fe2628cb280eb130c03a407f89422a0203ec2ff097501b601283bf040e01f403680f101da07f203ec207004a0efc2ff879900fe0362039c073091a01f205ec49103ad01f6133848b00e7069c08082ff02fe112425d83e30799017626280b080b3128468840458da61aa408a4041874a3332006c1a705fe05fc0224003800601e402c8b830007003424f800317c5003602c8bdb000701f4039800d0026000c02e84c1098a0004253849f008209d4366865b01d62a345018c7b0242312a020cc71008230f203ec073002601f2039c073048e017400184c5016f127c659407380fa01cc02c8c8080e7000c02e84c1098a121c02c8ca1194a09640378059000232846538ca51952128403980eb0b0a31641ce86bd0e62037a03fc63101de0332036c025077e036c1cd405d80ba000400180b71b1201b400088b70946309a036c05d00da) (q (ReplayFast.packedGroup 6 0x2c00d811b05aa0902004c033059a00d40048045190900d606c803380b600260198009006a000c070808f000a2e046498a6700c20154067403580120d9416e80c502da0ee40328033000602a401d80590a2e00d45ec82d3193100d60018c9e80670364004c003001232440018256801301f40268001006a00246508c8107f22f6c02a823d00ae07d45c18ca901060ed465582cb00720c7c019405d8002002c02e40578002079c6ae867b073a1aec02b400980fa013400480b700f2091c24f800b00d9002601a804d016e024c1df849f01660024036c0ab14e101360018081009a01f4000808d1ac60e7401a807517b6320465380c107fa13d4068849d1ab207d4655806d0b0a32a203ac0110946127c5f18ccf07fa08f427a80d11ab207d40368585199901360018081009a2ae424f8ab2809b00d403a81a3007600040268bdb022e329c06083fd104a022c2228443104e1414411404d80fa003c01a849f17c60ff40268025171502160558a68807319ec6a381e9007232a201ac0351959020612b8c9080ff2a0424e8a84803f007c642407d8476306a03bc49f0946333a039c49d1955019e03b83e301d9017600b80988093019c080805d0092051a038c0bb00e204d407a406d890e19ec38e81e9012a1662034cc190006307a02bc8870619013e02980150c0e1fb435e830b073a0c7c162403181b200c2023c3f9019900c6015804e803f036401e40198d760572002c005011d00360398101028e159c0334005822a0014001800c800b0014649400d85fe001468a80b5000a345416f849d028e019c2b38d16800b04541048019000a33bc04082ff02fe1db40064019841200f2002c0470032001400f820900da30bc5938013172e047c6774005803e0064001803115e62d0c0738013047a2b3c0828004806300c402b80dd189208f40428b65022600ec3fb405780ae004c661823d00d1015e1ff8cc2803f006407182091a122cc466d823d173a044c0d0860106aa341a00cc20900ae147402a8101034e36141dc83490136006400f8c2f15e631045b28c150642044c00e820701f20c2a00fc019003e004c63b8b7302de07c407d4069963206845c3405780e604041dc81a706920824034810f003e004c5b98c7902de015c63440698dee00666358019186901660db805902c5019e034807c80cb130c14e406194ce002c60c40338d7600ca02cc1d5010d00660a18018800b01542bb8d430d72190433c8004809f013c64c402383ea32a200cc4a7011e008c02c801900c203640ad406180320116651803d8056325200cc019008a002c01e807e808b000404f80988033000c00c800b094203a40ba40198006011400c80cb1921011600180550c0619ec0308091008901860018b8080b3129c02c806101b23382030c05919b60164670806100c90166253805901b2039202cc0590046023c0018cd9037e04bc005820914f1016602c80d9172901660018b928047008c03384a700460164051402f992600bc658406781b2019a051c0d519fd016625380230146036402c40a38046000c063407f81b201fa04fc019007a0294534409187f6015404f8209012209140df82e30c0e0064533814d14dd019e2538ca080c3076c057401f894e008c06b80df003e028c005806700160182051c0df00aa028c00c8607016203640df8b308163000459a8099165d028e06f806100cf03640588b3080c32cd4516803d165d007e01180d701be018400584a10146036466f806705c20d24683801f0481028e00f800b01be000405180991945018601180d701be036c06c806101b21284074c20914fd036e06d815b094200f45404067803e0ee4033811b1739028e02a86070d7a028c67d40e58942338a06fc0030002328c0158065043602ba06bc0d50942031c06c8d1081ab000c687802b19c900f62a3803d1109032e09f8244818f128468040c387f608ba058c2091455026604c839d05960c7c07f40a585ea091201ec39d0079028e07b8cfc80cf081c06b405b997a127c651402382ae008c131404581ca326a020cc8703762992011c4a7013e008c08680410026002c02284a114fe0ccc17983ad058901160a2805f094a3272020c09f006e008c262806700c6060404f8023021a00dc2628067008202c405180eb0c0e011407440418202051400183b9162632740528b808047027c011800f0016031c50f80f301960b040614023813e00dc06f80230082018c09680e901d6016c25080d503ea3222020c181013e00dc06f802301d617fc6ab8607098a04f405880e88047060404f80370082008c00f8aca808300dc06f85ff1aae13140588101022a0ee4250839700823262075c01902a5037e0268051152d023619981410119036e2508cfc80cf0ccc1a7831b091e019c16340c78026003c558403983fe14642c28038811f023c06c80c6819f005c0bc408f811e2f62066c01500a605e2035c1f5001601aa04dc17f0792099c17f81a7091a220203ec17f00f9009e081807b076a009c0af809a80530e7401440cb80021f72063cbe3093e2f6a032c00300c9030e090883f06c60d7416d80ef0589030664081ad17b502ee07a815101b601c2057c4a519e102a664f8d9517b1029610680d68147023c02880031631023e0018bde810f0a5c043405f80020ccc6b180c7011e0c5c2a6842b05e2) (ReplayFast.packedGroup 4 0x2acc002801700960c1c534801319220a8c053806b1952040c0374013809601ac6548ca7093a009c655400d800a005c656400580262c44009801b001a00145328c8300623212006c013190a004c006805f000631fa006c00d0026022455780d918fe299400a804b1912181c24e86d30d52323404e8c8b020602e4056832b008100c600580468037004c00b8c8e8027004c01580d91625004e06c800d007a036400b802b193e01845c081b917b1003e009800f1585005e00b8c81002e006c63f80031909006e00b801b1906305c08a8a6500162c446428c8906aa0bd43dd83b9009d005e00b8c1b003f03640344017803e005c017cc910006328a00bcb15002e3284017800b010900be6518ca717b605ac042401780020c1c00b806e803f00ac06c8c951626007c0028c9300c2299c02980150c0e06fc047401f80562f6401580010246326c028806b0092299a00dc151098a1e6c24782f50f7614740388066802f120465040098012005c0ed801b0062055200bc01b003e00cc004801b00062e0401b802f000a018453380170396023a019c0d90037016c03e8033003632840018c91006a02ac534805d170500d603e8bdb0037000c12b8009000201dc6c48097093e02fc055801b14e100ce0008009098a36240378001001213146c480768037))) (q (q (ReplayFast.packedGroup 3 0x29b4290802100a20abc00381ed1472008402885ff0c62044c012800d0451003e010803f03ea29ca006c3bf07da00b4064400584b60572000c0011836007c000c0051902001458a8001000a328a000c001000a02ac0018c9080030014651800d000a0004650800f001629a2007c00f03be329a007c3f900a62a0403f800f06aa07ac0fa846b00522a0a007ca81003204da000c001001e0014017833300f500060028bdb000a005c007802f195a00046b1839d00b6008c068400f800a2acc0098005001e0f240a3827b02fe329c0de81d902c201ca007c005002602ac007804b028e07fc65481f50eb200745c14013800a) (ReplayFast.packedGroup 2 0x2c09c4005800a07dc00040058002001404780b7093e030c65e40058002025c0008007001a08dc007800503d6000c0288b81094608a40148c9c801f014403580031935003653680070006299a003c001000e025c00683b50932358c165831f0662127c66281bb1571003624f81730009001e24f8a4d001e)) (q (ReplayFast.packedGroup 1 0xe06980d918ba000c62b400580860284015806301b20282000c009000208ec0028001093e000c65e40058002095c055800500220002002c0050002) (ReplayFast.packedGroup 0 0x1400180bd0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23720 : (runProg 6 (evenMask 217) (s23720,get4 s23720 0) p23720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h67 h73 h74 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s23720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5272,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1363,(R Z6652 u105 105),Z1363,Z1363⟩,⟨Z2319,(R (R Z7471 u77 77) u105 105),Z2319,Z2319⟩,Z3324⟩,⟨⟨Z334,Z5649,Z334,Z334⟩,⟨(R u96 Z1606 96),(R Z6852 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2487 112),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3564⟩,⟨⟨Z680,Z5943,Z680,Z680⟩,⟨(R u116 Z1856 116),Z7098,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2796,(R Z7744 u119 119),Z2796,Z2796⟩,Z3842⟩,⟨⟨(R u116 Z1031 116),(R (R Z6404 u21 21) u85 85),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2050 48),(R (R (R Z7333 u21 21) u75 75) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3077 u52 52),Z5065⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5453,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1430 32),(R Z6720 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2363 48),(R (R Z7507 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3385⟩,⟨⟨Z403,Z5720,Z403,Z403⟩,⟨(R u96 Z1651 96),(R (R (R Z6934 u21 21) u77 77) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R Z7652 u21 21) u85 85),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3633⟩,⟨⟨Z743,Z6084,Z743,Z743⟩,⟨Z1930,(R (R Z7116 u21 21) u85 85),Z1930,Z1930⟩,⟨Z2946,Z7815,Z2946,Z2946⟩,Z3873⟩,⟨⟨(R Z1143 u85 85),(R (R Z6460 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2139,(R (R Z7373 u75 75) u119 119),Z2139,Z2139⟩,Z3152,Z5114⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5535,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6777 u75 75),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2428 112),(R Z7547 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3446⟩,⟨⟨Z522,Z5805,Z522,Z522⟩,⟨Z1755,(R (R Z6988 u89 89) u119 119),Z1755,Z1755⟩,⟨(R u113 Z2712 113),(R (R (R Z7671 u21 21) u85 85) u105 105),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3675⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6244 u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1971,(R (R Z7154 u105 105) u119 119),Z1971,Z1971⟩,Z2991,Z4763⟩,⟨⟨(R u32 Z1209 32),(R Z6496 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2205,(R (R Z7404 u77 77) u105 105),Z2205,Z2205⟩,Z3184,Z5164⟩⟩,⟨⟨⟨Z270,Z5578,Z270,Z270⟩,⟨(R u96 Z1558 96),Z6813,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2467 48),(R (R (R Z7574 u21 21) u85 85) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3512⟩,⟨⟨Z621,Z5848,Z621,Z621⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7073 u77 77),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2770,(R (R Z7698 u89 89) u105 105),Z2770,Z2770⟩,Z3759⟩,⟨⟨Z967,(R (R (R Z6304 u21 21) u77 77) u85 85),Z967,Z967⟩,⟨Z2010,(R (R (R Z7308 u21 21) u75 75) u85 85),Z2010,Z2010⟩,Z3029,Z4916⟩,⟨⟨(R u96 Z1244 96),Z6572,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z7429 u21 21) u77 77) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3261 u119 119),Z5230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5287,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1375,Z6684,Z1375,Z1375⟩,⟨(R (R Z2343 u77 77) u105 105),(R (R Z7484 u77 77) u119 119),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3328⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5681,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1628 32),(R (R Z6865 u105 105) u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3575⟩,⟨⟨(R Z697 u10 10),(R (R Z5984 u21 21) u85 85),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7103 u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2807,(R Z7753 u105 105),Z2807,Z2807⟩,Z3854⟩,⟨⟨Z1108,(R Z6424 u105 105),Z1108,Z1108⟩,⟨(R u112 Z2065 112),(R (R (R Z7338 u21 21) u75 75) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u116 Z3093 116),Z5069⟩⟩,⟨⟨⟨Z146,Z5476,Z146,Z146⟩,⟨(R u96 Z1444 96),(R Z6737 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2377 112),(R (R Z7511 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3395⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5731,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u96 Z1656 96),(R (R Z6947 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 Z2668 116),(R (R Z7657 u21 21) u85 85),(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3641⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z6114,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1937,(R Z7123 u89 89),Z1937,Z1937⟩,⟨Z2965,(R Z7851 u119 119),Z2965,Z2965⟩,Z3877⟩,⟨⟨Z1147,(R (R (R Z6467 u21 21) u85 85) u105 105),Z1147,Z1147⟩,⟨(R Z2162 u10 10),(R (R (R Z7379 u75 75) u105 105) u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3156,Z5137⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5540,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z6785 u77 77),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2432 112),(R Z7551 u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3452⟩,⟨⟨(R Z534 u9 9),Z5812,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7054 u75 75),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2734,(R (R Z7680 u21 21) u85 85),Z2734,Z2734⟩,Z3697⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6256 u75 75),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1977,Z7166,Z1977,Z1977⟩,Z2996,Z4848⟩,⟨⟨(R u32 Z1216 32),(R Z6524 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2236 u105 105),(R Z7410 u77 77),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3208,Z5183⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5582,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1574 32),(R (R Z6820 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2474 112),(R (R Z7581 u89 89) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3531⟩,⟨⟨Z628,Z5862,Z628,Z628⟩,⟨Z1822,(R Z7079 u77 77),Z1822,Z1822⟩,⟨Z2776,(R (R Z7708 u89 89) u119 119),Z2776,Z2776⟩,Z3763⟩,⟨⟨Z989,(R Z6340 u77 77),Z989,Z989⟩,⟨Z2021,(R (R Z7316 u75 75) u119 119),Z2021,Z2021⟩,Z3037,Z5001⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6596,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2281 112),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5304,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1407 u75 75) u89 89),(R Z6696 u119 119),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7490 u89 89),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3337⟩,⟨⟨Z354,Z5692,Z354,Z354⟩,⟨(R u32 Z1638 32),Z6877,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7643 u21 21) u85 85),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3614⟩,⟨⟨Z724,(R Z6014 u119 119),Z724,Z724⟩,⟨Z1899,(R (R (R Z7107 u21 21) u85 85) u89 89),Z1899,Z1899⟩,⟨Z2864,(R Z7772 u119 119),Z2864,Z2864⟩,Z3862⟩,⟨⟨(R Z1120 u21 21),Z6441,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u112 Z2076 112),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3109,Z5077⟩⟩,⟨⟨⟨Z161,Z5502,Z161,Z161⟩,⟨(R u96 Z1456 96),Z6745,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2387 112),(R (R Z7518 u89 89) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3427⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5745,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨Z1723,(R (R Z6972 u21 21) u85 85),Z1723,Z1723⟩,⟨(R u116 Z2673 116),(R (R Z7662 u21 21) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3658⟩,⟨⟨Z777,(R (R Z6124 u21 21) u85 85),Z777,Z777⟩,⟨Z1956,(R Z7130 u105 105),Z1956,Z1956⟩,Z2978,Z3881⟩,⟨⟨Z1168,(R (R (R Z6480 u21 21) u85 85) u119 119),Z1168,Z1168⟩,⟨(R u74 Z2180 74),(R Z7391 u75 75),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3164,Z5142⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5558,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1523 32),(R Z6792 u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2436 112),(R Z7562 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3465⟩,⟨⟨(R Z586 u10 10),Z5816,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u51 Z1773 51),(R (R Z7064 u75 75) u119 119),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2754,(R (R (R Z7684 u21 21) u85 85) u119 119),Z2754,Z2754⟩,Z3704⟩,⟨⟨Z927,(R Z6276 u75 75),Z927,Z927⟩,⟨Z1990,(R (R Z7294 u75 75) u77 77),Z1990,Z1990⟩,(R u51 Z3004 51),Z4875⟩,⟨⟨Z1224,(R Z6542 u105 105),Z1224,Z1224⟩,⟨(R u48 Z2248 48),(R (R Z7419 u77 77) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3225,Z5189⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5597,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1578 32),(R (R (R Z6825 u21 21) u85 85) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2478 112),(R Z7608 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3546⟩,⟨⟨Z638,Z5867,Z638,Z638⟩,⟨Z1845,Z7087,Z1845,Z1845⟩,⟨Z2781,(R (R Z7716 u89 89) u105 105),Z2781,Z2781⟩,Z3823⟩,⟨⟨(R Z1014 u52 52),(R Z6360 u89 89),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z2028 u119 119),(R Z7324 u75 75),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z3046 u115 115),Z5057⟩,⟨⟨Z1312,(R Z6616 u119 119),Z1312,Z1312⟩,⟨Z2305,(R Z7445 u77 77),Z2305,Z2305⟩,(R u112 (R u96 Z3306 96) 112),Z5259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5312,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1419 32),Z6708,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2352 48),(R (R Z7502 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3352⟩,⟨⟨Z379,Z5704,Z379,Z379⟩,⟨(R u96 Z1646 96),(R Z6897 u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2556 113),(R (R (R Z7648 u21 21) u85 85) u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3618⟩,⟨⟨Z738,Z6022,Z738,Z738⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z7111 u21 21) u85 85) u105 105),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2921 113),(R Z7808 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3868⟩,⟨⟨Z1138,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1138,Z1138⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7348 u75 75) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3131 u53 53) u57 57),Z5100⟩⟩,⟨⟨⟨Z184,Z5520,Z184,Z184⟩,⟨Z1478,(R (R (R Z6767 u21 21) u75 75) u85 85),Z1478,Z1478⟩,⟨(R u48 Z2404 48),(R Z7539 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3437⟩,⟨⟨(R u74 Z504 74),Z5785,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R (R Z6978 u21 21) u85 85) u119 119),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R (R Z7666 u21 21) u85 85),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3666⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6158,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1960,(R Z7145 u105 105),Z1960,Z1960⟩,Z2985,Z3885⟩,⟨⟨Z1191,(R (R Z6484 u21 21) u85 85),Z1191,Z1191⟩,⟨Z2189,(R Z7398 u77 77),Z2189,Z2189⟩,Z3179,Z5146⟩⟩,⟨⟨⟨Z261,Z5565,Z261,Z261⟩,⟨(R u32 Z1534 32),Z6801,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2460 48),(R (R Z7569 u21 21) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3495⟩,⟨⟨(R u74 Z605 74),Z5834,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1787 u33 33),(R Z7068 u77 77),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2763,(R Z7688 u89 89),Z2763,Z2763⟩,Z3715⟩,⟨⟨Z936,(R Z6288 u75 75),Z936,Z936⟩,⟨Z1997,(R (R Z7304 u75 75) u77 77),Z1997,Z1997⟩,Z3009,Z4900⟩,⟨⟨(R u96 Z1236 96),Z6560,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z7424 u21 21) u77 77) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3235,Z5211⟩⟩,⟨⟨⟨Z309,Z5644,Z309,Z309⟩,⟨(R u32 Z1582 32),(R Z6829 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2482 112),(R Z7616 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3559⟩,⟨⟨(R Z643 u9 9),Z5872,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u116 Z1850 116),Z7093,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2786,(R (R Z7728 u89 89) u119 119),Z2786,Z2786⟩,Z3829⟩,⟨⟨(R u116 Z1022 116),(R Z6388 u119 119),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u48 Z2044 48),(R Z7329 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3051 u115 115),Z5061⟩,⟨⟨(R Z1333 u10 10),(R Z6636 u105 105),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2312,(R Z7453 u77 77),Z2312,Z2312⟩,Z3318,Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5280,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1371,(R Z6674 u119 119),Z1371,Z1371⟩,⟨Z2329,(R (R Z7479 u77 77) u119 119),Z2329,Z2329⟩,Z3325⟩,⟨⟨Z336,Z5658,Z336,Z336⟩,⟨(R u96 Z1607 96),Z6853,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2507 113),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3566⟩,⟨⟨(R Z692 u10 10),Z5951,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u116 Z1860 116),Z7099,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2797,Z7747,Z2797,Z2797⟩,Z3847⟩,⟨⟨(R u116 Z1034 116),(R Z6408 u89 89),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u112 Z2058 112),(R (R (R Z7334 u21 21) u75 75) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3078 u52 52),Z5066⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5456,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1431 32),(R Z6733 u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7508 u21 21) u85 85) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3392⟩,⟨⟨Z404,Z5724,Z404,Z404⟩,⟨(R u96 Z1653 96),(R Z6941 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R (R Z7653 u21 21) u85 85) u105 105),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3635⟩,⟨⟨Z748,(R Z6088 u119 119),Z748,Z748⟩,⟨Z1931,(R (R Z7117 u21 21) u85 85),Z1931,Z1931⟩,⟨Z2958,(R Z7824 u105 105),Z2958,Z2958⟩,Z3874⟩,⟨⟨(R Z1144 u85 85),(R (R Z6462 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2141,(R Z7374 u75 75),Z2141,Z2141⟩,Z3153,Z5122⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5537,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6778 u75 75),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2429 112),(R (R Z7548 u105 105) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3447⟩,⟨⟨Z529,Z5807,Z529,Z529⟩,⟨(R Z1759 u97 97),Z6992,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2713 113),(R (R (R Z7672 u21 21) u85 85) u105 105),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3677⟩,⟨⟨Z883,(R (R (R Z6246 u21 21) u75 75) u85 85),Z883,Z883⟩,⟨Z1972,(R Z7157 u105 105),Z1972,Z1972⟩,Z2993,Z4767⟩,⟨⟨(R u32 Z1210 32),(R Z6504 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2209,(R Z7406 u77 77),Z2209,Z2209⟩,Z3189,Z5167⟩⟩,⟨⟨⟨Z287,Z5579,Z287,Z287⟩,⟨(R u96 Z1560 96),Z6816,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2468 48),(R (R Z7575 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3514⟩,⟨⟨Z622,Z5849,Z622,Z622⟩,⟨Z1818,(R (R Z7075 u77 77) u105 105),Z1818,Z1818⟩,⟨Z2771,(R (R Z7701 u89 89) u119 119),Z2771,Z2771⟩,Z3760⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6308 u77 77) u89 89),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2014,(R Z7312 u75 75),Z2014,Z2014⟩,Z3031,Z4926⟩,⟨⟨(R u96 Z1245 96),Z6584,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2274 112),(R (R (R (R Z7430 u21 21) u77 77) u85 85) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3262 u119 119),Z5236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5293,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1376,Z6686,Z1376,Z1376⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z7486 u77 77),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3331⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5683,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1629 32),(R Z6866 u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3577⟩,⟨⟨(R u74 Z714 74),Z5992,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1894 u33 33) u53 53),Z7104,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2840,Z7760,Z2840,Z2840⟩,Z3859⟩,⟨⟨Z1113,Z6432,Z1113,Z1113⟩,⟨(R u112 Z2067 112),(R (R (R (R Z7339 u21 21) u75 75) u85 85) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3101,Z5070⟩⟩,⟨⟨⟨Z152,Z5480,Z152,Z152⟩,⟨(R u96 Z1446 96),Z6738,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2378 112),(R Z7512 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3397⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5733,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u96 Z1657 96),(R Z6955 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2670 116),(R (R Z7658 u21 21) u85 85),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3644⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z6118,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1943,(R (R Z7124 u89 89) u119 119),Z1943,Z1943⟩,(R (R Z2968 u50 50) u57 57),Z3878⟩,⟨⟨Z1148,(R (R (R Z6468 u21 21) u85 85) u105 105),Z1148,Z1148⟩,⟨Z2176,(R (R Z7380 u75 75) u105 105),Z2176,Z2176⟩,Z3157,Z5138⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5541,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1520 32),(R Z6788 u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2433 112),(R Z7557 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3454⟩,⟨⟨(R Z536 u9 9),Z5813,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R Z7056 u21 21) u75 75) u85 85),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2748,(R (R Z7681 u21 21) u85 85),Z2748,Z2748⟩,Z3699⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6264 u75 75),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1978,(R Z7167 u119 119),Z1978,Z1978⟩,Z2997,Z4854⟩,⟨⟨(R u32 Z1218 32),(R Z6528 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R (R Z7411 u21 21) u77 77) u85 85),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3210,Z5184⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5583,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1575 32),(R (R Z6821 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2475 112),(R Z7590 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3534⟩,⟨⟨Z632,Z5863,Z632,Z632⟩,⟨(R Z1839 u52 52),Z7082,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2777,(R Z7711 u89 89),Z2777,Z2777⟩,Z3764⟩,⟨⟨Z992,(R Z6348 u77 77),Z992,Z992⟩,⟨(R Z2024 u119 119),(R Z7317 u75 75),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3038,Z5007⟩,⟨⟨Z1307,(R Z6602 u105 105),Z1307,Z1307⟩,⟨Z2295,(R (R (R Z7437 u77 77) u89 89) u105 105),Z2295,Z2295⟩,(R u48 (R u32 Z3283 32) 48),Z5253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5305,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1408 u89 89),(R Z6698 u119 119),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2349 48),Z7493,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3339⟩,⟨⟨Z375,Z5697,Z375,Z375⟩,⟨(R u32 Z1642 32),(R Z6878 u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2553 113),(R (R Z7644 u21 21) u85 85),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨Z735,(R Z6016 u119 119),Z735,Z735⟩,⟨Z1900,(R (R Z7108 u21 21) u85 85),Z1900,Z1900⟩,⟨(R Z2865 u52 52),(R (R Z7778 u105 105) u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3863⟩,⟨⟨Z1121,Z6444,Z1121,Z1121⟩,⟨Z2084,(R (R Z7343 u75 75) u89 89),Z2084,Z2084⟩,Z3115,Z5083⟩⟩,⟨⟨⟨Z162,Z5505,Z162,Z162⟩,⟨Z1466,(R (R Z6764 u75 75) u77 77),Z1466,Z1466⟩,⟨(R u112 Z2388 112),(R Z7519 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3433⟩,⟨⟨(R u74 Z497 74),Z5746,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1725,(R (R Z6973 u21 21) u85 85),Z1725,Z1725⟩,⟨(R u116 Z2674 116),(R (R (R Z7663 u21 21) u85 85) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3661⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6126 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1957,Z7137,Z1957,Z1957⟩,Z2979,Z3882⟩,⟨⟨(R Z1172 u21 21),(R (R Z6481 u21 21) u85 85),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u74 Z2181 74),(R (R Z7392 u75 75) u119 119),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3166,Z5143⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5559,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1531 32),Z6793,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2437 112),(R Z7563 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3467⟩,⟨⟨(R Z588 u10 10),Z5825,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u51 Z1775 51),(R Z7065 u75 75),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7685 u21 21) u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3706⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z6280 u75 75) u119 119),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1992,(R (R (R (R Z7295 u21 21) u75 75) u77 77) u85 85),Z1992,Z1992⟩,Z3005,Z4895⟩,⟨⟨(R u96 Z1229 96),(R Z6544 u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2249 48),(R Z7420 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3226,Z5192⟩⟩,⟨⟨⟨Z300,Z5603,Z300,Z300⟩,⟨(R u32 Z1579 32),(R (R Z6826 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2479 112),Z7610,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3551⟩,⟨⟨(R Z639 u9 9),Z5869,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1846,(R Z7088 u105 105),Z1846,Z1846⟩,⟨Z2782,(R (R Z7717 u89 89) u105 105),Z2782,Z2782⟩,Z3826⟩,⟨⟨(R Z1015 u52 52),Z6364,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u48 Z2035 48),(R (R Z7325 u75 75) u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3047 u115 115),Z5058⟩,⟨⟨Z1314,Z6620,Z1314,Z1314⟩,⟨Z2308,(R (R Z7446 u77 77) u105 105),Z2308,Z2308⟩,(R u112 (R u96 Z3309 96) 112),Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5362,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1420 32),Z6710,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2360 48),(R (R Z7503 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3372⟩,⟨⟨Z380,Z5706,Z380,Z380⟩,⟨(R u96 Z1647 96),(R Z6929 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2558 113),(R (R Z7649 u21 21) u85 85),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3619⟩,⟨⟨Z739,Z6026,Z739,Z739⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7113 u21 21) u85 85),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2924 113),Z7809,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3869⟩,⟨⟨Z1140,(R (R Z6454 u21 21) u85 85),Z1140,Z1140⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7349 u75 75) u89 89) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3132,Z5101⟩⟩,⟨⟨⟨Z185,Z5524,Z185,Z185⟩,⟨Z1482,(R (R Z6772 u75 75) u105 105),Z1482,Z1482⟩,⟨(R u48 Z2405 48),Z7541,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3439⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5794,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6979 u21 21) u85 85),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R (R Z7668 u21 21) u85 85) u105 105),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3668⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6164,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1966,Z7147,Z1966,Z1966⟩,Z2988,Z3886⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R Z6486 u21 21) u85 85),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2202,(R (R (R Z7399 u21 21) u77 77) u85 85),Z2202,Z2202⟩,Z3180,Z5147⟩⟩,⟨⟨⟨Z262,Z5568,Z262,Z262⟩,⟨(R u32 Z1535 32),(R Z6802 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2461 48),(R (R Z7570 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3496⟩,⟨⟨(R u74 Z606 74),Z5836,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1796,(R Z7069 u77 77),Z1796,Z1796⟩,⟨Z2764,(R (R Z7690 u89 89) u105 105),Z2764,Z2764⟩,Z3733⟩,⟨⟨Z944,(R Z6290 u75 75),Z944,Z944⟩,⟨Z1999,(R (R Z7305 u75 75) u77 77),Z1999,Z1999⟩,Z3018,Z4903⟩,⟨⟨(R u96 Z1238 96),Z6564,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3236,Z5217⟩⟩,⟨⟨⟨Z310,Z5645,Z310,Z310⟩,⟨(R u96 Z1603 96),(R (R Z6832 u89 89) u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2483 112),(R Z7623 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3560⟩,⟨⟨(R Z644 u9 9),Z5879,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u116 Z1852 116),(R (R Z7095 u21 21) u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u51 Z2792 51),(R Z7734 u105 105),(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3830⟩,⟨⟨Z1023,Z6390,Z1023,Z1023⟩,⟨(R u48 Z2045 48),(R Z7330 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3052,Z5062⟩,⟨⟨(R u74 Z1353 74),(R (R Z6640 u105 105) u119 119),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2313,(R Z7458 u77 77),Z2313,Z2313⟩,Z3319,Z5265⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5283,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1372,(R Z6676 u119 119),Z1372,Z1372⟩,⟨Z2335,(R Z7480 u77 77),Z2335,Z2335⟩,Z3326⟩,⟨⟨Z346,Z5671,Z346,Z346⟩,⟨(R u96 Z1608 96),Z6854,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2508 113),(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3569⟩,⟨⟨(R Z694 u10 10),Z5956,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1866,(R Z7100 u105 105),Z1866,Z1866⟩,⟨(R u51 Z2804 51),(R Z7749 u105 105),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3848⟩,⟨⟨Z1036,Z6412,Z1036,Z1036⟩,⟨(R u112 Z2061 112),(R (R (R Z7335 u21 21) u75 75) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u116 Z3080 116),Z5067⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5459,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1432 32),Z6734,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2375 112),(R (R Z7509 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3393⟩,⟨⟨Z405,Z5727,Z405,Z405⟩,⟨(R u96 Z1654 96),(R (R Z6942 u77 77) u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7655 u21 21) u85 85),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3637⟩,⟨⟨Z749,Z6092,Z749,Z749⟩,⟨Z1932,(R Z7120 u89 89),Z1932,Z1932⟩,⟨Z2959,Z7847,Z2959,Z2959⟩,Z3875⟩,⟨⟨(R Z1145 u85 85),(R (R Z6464 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2144,(R Z7375 u75 75),Z2144,Z2144⟩,Z3154,Z5127⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5538,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6779 u77 77),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2430 112),(R Z7549 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3449⟩,⟨⟨Z531,Z5809,Z531,Z531⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6997 u119 119),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2724 113),(R (R (R Z7678 u21 21) u85 85) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3679⟩,⟨⟨(R Z904 u17 17),(R (R (R Z6248 u21 21) u75 75) u85 85),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1974,(R Z7163 u119 119),Z1974,Z1974⟩,Z2994,Z4773⟩,⟨⟨(R u32 Z1212 32),(R Z6516 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2223,(R (R Z7407 u77 77) u119 119),Z2223,Z2223⟩,Z3190,Z5173⟩⟩,⟨⟨⟨Z289,Z5580,Z289,Z289⟩,⟨(R u96 Z1561 96),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2471 48),(R (R Z7576 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3515⟩,⟨⟨Z626,Z5855,Z626,Z626⟩,⟨Z1819,(R Z7077 u77 77),Z1819,Z1819⟩,⟨Z2774,(R (R Z7705 u89 89) u105 105),Z2774,Z2774⟩,Z3761⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6330 u77 77),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2016,(R (R Z7313 u75 75) u105 105),Z2016,Z2016⟩,Z3032,Z4932⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6588 u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2279 112),(R (R (R Z7431 u21 21) u77 77) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3264,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5298,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1380,Z6688,Z1380,Z1380⟩,⟨(R Z2345 u77 77),(R Z7487 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3333⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5684,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1633 32),(R Z6874 u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3578⟩,⟨⟨(R u74 Z715 74),Z6010,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1896 u33 33) u53 53),Z7105,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2843,(R Z7763 u119 119),Z2843,Z2843⟩,Z3860⟩,⟨⟨Z1114,(R Z6436 u119 119),Z1114,Z1114⟩,⟨(R u112 Z2071 112),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3105,Z5071⟩⟩,⟨⟨⟨Z158,Z5499,Z158,Z158⟩,⟨(R u96 Z1450 96),Z6739,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2385 112),(R Z7514 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3399⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5743,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u96 Z1658 96),(R (R Z6959 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2671 116),(R (R Z7659 u21 21) u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3653⟩,⟨⟨(R Z774 u77 77),Z6120,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1948,(R Z7126 u89 89),Z1948,Z1948⟩,(R (R Z2970 u50 50) u57 57),Z3879⟩,⟨⟨Z1158,(R (R Z6476 u21 21) u85 85),Z1158,Z1158⟩,⟨(R u74 Z2177 74),(R (R Z7388 u75 75) u119 119),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3158,Z5139⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5554,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1521 32),(R (R Z6789 u77 77) u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2434 112),Z7558,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3455⟩,⟨⟨(R Z538 u9 9),Z5814,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1765,(R (R Z7057 u75 75) u89 89),Z1765,Z1765⟩,⟨Z2749,(R (R (R Z7682 u21 21) u85 85) u119 119),Z2749,Z2749⟩,Z3701⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z6268 u75 75) u105 105),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1988,Z7170,Z1988,Z1988⟩,Z2998,Z4858⟩,⟨⟨(R u32 Z1219 32),(R Z6532 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z7415 u77 77),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3211,Z5185⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5585,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1576 32),(R (R (R Z6822 u21 21) u85 85) u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2476 112),(R Z7605 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3536⟩,⟨⟨Z633,Z5864,Z633,Z633⟩,⟨(R Z1843 u52 52),(R (R Z7083 u21 21) u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2778,(R (R Z7713 u89 89) u105 105),Z2778,Z2778⟩,Z3810⟩,⟨⟨Z1001,(R (R Z6354 u21 21) u85 85),Z1001,Z1001⟩,⟨Z2025,(R Z7319 u75 75),Z2025,Z2025⟩,Z3041,Z5028⟩,⟨⟨Z1309,(R Z6604 u105 105),Z1309,Z1309⟩,⟨Z2302,(R (R Z7439 u77 77) u89 89),Z2302,Z2302⟩,(R u48 (R u32 Z3284 32) 48),Z5257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5306,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6700 u119 119),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2350 48),(R Z7494 u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3341⟩,⟨⟨Z377,Z5700,Z377,Z377⟩,⟨(R u96 Z1643 96),Z6887,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2554 113),(R (R (R Z7645 u21 21) u85 85) u105 105),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3616⟩,⟨⟨Z736,Z6018,Z736,Z736⟩,⟨Z1911,(R (R Z7109 u21 21) u85 85),Z1911,Z1911⟩,⟨(R Z2866 u52 52),(R (R Z7799 u105 105) u119 119),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3864⟩,⟨⟨Z1133,Z6448,Z1133,Z1133⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7344 u75 75) u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3121,Z5091⟩⟩,⟨⟨⟨Z164,Z5508,Z164,Z164⟩,⟨Z1472,(R Z6765 u75 75),Z1472,Z1472⟩,⟨(R u112 Z2390 112),(R Z7524 u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3434⟩,⟨⟨(R u74 Z498 74),Z5749,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6974 u21 21) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z7664 u21 21) u85 85),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3663⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6128 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1958,(R Z7138 u105 105),Z1958,Z1958⟩,Z2983,Z3883⟩,⟨⟨(R Z1174 u21 21),(R (R Z6482 u21 21) u85 85),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u74 Z2182 74),(R (R Z7393 u75 75) u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3175,Z5144⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5562,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1532 32),(R (R Z6794 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2456 48),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3488⟩,⟨⟨Z590,Z5827,Z590,Z590⟩,⟨(R u51 Z1782 51),(R Z7066 u75 75),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7686 u21 21) u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3708⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6282 u75 75),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1993,(R (R Z7299 u75 75) u77 77),Z1993,Z1993⟩,Z3006,Z4896⟩,⟨⟨(R u96 Z1232 96),Z6552,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2254 48),(R Z7422 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3228,Z5197⟩⟩,⟨⟨⟨Z305,Z5624,Z305,Z305⟩,⟨(R u32 Z1580 32),(R (R Z6827 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2480 112),Z7611,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3553⟩,⟨⟨(R Z640 u9 9),Z5870,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u116 Z1847 116),Z7090,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2784,(R Z7724 u89 89),Z2784,Z2784⟩,Z3827⟩,⟨⟨Z1018,Z6372,Z1018,Z1018⟩,⟨(R u48 Z2038 48),(R Z7327 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3049 u115 115),Z5059⟩,⟨⟨Z1316,Z6624,Z1316,Z1316⟩,⟨Z2310,(R (R Z7449 u77 77) u119 119),Z2310,Z2310⟩,(R u112 (R u96 Z3310 96) 112),Z5262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5368,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1425 32),(R Z6716 u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2361 48),(R (R Z7504 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3375⟩,⟨⟨Z392,Z5707,Z392,Z392⟩,⟨(R u96 Z1649 96),(R Z6932 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R Z7650 u21 21) u85 85),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3620⟩,⟨⟨Z740,Z6052,Z740,Z740⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R (R Z7114 u21 21) u85 85) u119 119),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2930 113),Z7811,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3871⟩,⟨⟨Z1141,(R (R Z6456 u21 21) u85 85),Z1141,Z1141⟩,⟨Z2136,(R (R Z7355 u75 75) u105 105),Z2136,Z2136⟩,Z3133,Z5104⟩⟩,⟨⟨⟨Z186,Z5528,Z186,Z186⟩,⟨Z1485,(R (R Z6775 u75 75) u119 119),Z1485,Z1485⟩,⟨(R u48 Z2407 48),(R Z7542 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3443⟩,⟨⟨Z518,Z5795,Z518,Z518⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6980 u21 21) u85 85),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R (R (R Z7669 u21 21) u85 85) u105 105) u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3670⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6168,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1969,Z7149,Z1969,Z1969⟩,Z2989,Z4751⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z6488 u21 21) u85 85),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2203,(R (R Z7400 u77 77) u89 89),Z2203,Z2203⟩,Z3181,Z5152⟩⟩,⟨⟨⟨Z263,Z5571,Z263,Z263⟩,⟨(R u96 Z1556 96),(R (R Z6806 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z7571 u21 21) u85 85) u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3500⟩,⟨⟨(R Z616 u75 75),Z5845,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z7070 u21 21) u77 77) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2768,(R Z7692 u89 89),Z2768,Z2768⟩,Z3756⟩,⟨⟨(R u51 Z945 51),(R Z6292 u75 75),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z2004,(R (R Z7306 u75 75) u77 77),Z2004,Z2004⟩,Z3026,Z4904⟩,⟨⟨(R u96 Z1241 96),Z6566,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2261 48),(R (R (R Z7426 u21 21) u77 77) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3258 u119 119),Z5221⟩⟩,⟨⟨⟨Z322,Z5646,Z322,Z322⟩,⟨(R u96 Z1604 96),(R (R Z6835 u89 89) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2484 112),Z7630,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3561⟩,⟨⟨Z671,Z5934,Z671,Z671⟩,⟨Z1853,(R Z7096 u89 89),Z1853,Z1853⟩,⟨(R u51 Z2794 51),(R Z7737 u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3831⟩,⟨⟨(R u116 Z1024 116),Z6400,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2047 48),(R Z7331 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3073 u52 52),Z5063⟩,⟨⟨(R Z1355 u89 89),(R Z6644 u105 105),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2314,(R Z7465 u77 77),Z2314,Z2314⟩,Z3321,Z5266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5284,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1374,Z6680,Z1374,Z1374⟩,⟨(R Z2342 u105 105),(R (R Z7483 u77 77) u119 119),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3327⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5679,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1627 32),Z6858,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2515 113),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨Z695,(R Z5966 u75 75),Z695,Z695⟩,⟨Z1871,Z7102,Z1871,Z1871⟩,⟨(R u51 Z2805 51),(R (R Z7750 u105 105) u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3849⟩,⟨⟨Z1095,Z6420,Z1095,Z1095⟩,⟨(R u112 Z2064 112),(R (R (R (R Z7336 u21 21) u75 75) u85 85) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u116 Z3092 116),Z5068⟩⟩,⟨⟨⟨Z141,Z5463,Z141,Z141⟩,⟨(R u96 Z1440 96),(R (R Z6736 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2376 112),(R (R Z7510 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3394⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5728,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u96 Z1655 96),(R Z6943 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R (R Z7656 u21 21) u85 85) u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3639⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R Z6112 u77 77),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1936,(R (R Z7121 u89 89) u105 105),Z1936,Z1936⟩,⟨Z2962,(R Z7849 u119 119),Z2962,Z2962⟩,Z3876⟩,⟨⟨(R Z1146 u85 85),(R (R (R Z6466 u21 21) u85 85) u105 105),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2159 u10 10),(R Z7376 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3155,Z5133⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5539,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z6781 u21 21) u77 77) u85 85),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2431 112),(R Z7550 u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3451⟩,⟨⟨(R Z533 u9 9),Z5810,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7019 u105 105),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z7679 u21 21) u85 85),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3684⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6252 u75 75) u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1976,Z7164,Z1976,Z1976⟩,Z2995,Z4779⟩,⟨⟨(R u32 Z1215 32),(R (R Z6520 u89 89) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2232,(R Z7408 u77 77),Z2232,Z2232⟩,Z3207,Z5178⟩⟩,⟨⟨⟨Z293,Z5581,Z293,Z293⟩,⟨(R u32 Z1573 32),(R (R Z6819 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2472 112),(R (R Z7577 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3528⟩,⟨⟨Z627,Z5859,Z627,Z627⟩,⟨Z1820,(R (R Z7078 u77 77) u119 119),Z1820,Z1820⟩,⟨Z2775,(R Z7707 u89 89),Z2775,Z2775⟩,Z3762⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6338 u77 77),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2018,(R Z7315 u75 75),Z2018,Z2018⟩,Z3035,Z4985⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6592,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2280 112),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5303,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1385,(R Z6692 u119 119),Z1385,Z1385⟩,⟨(R (R Z2346 u77 77) u105 105),(R (R Z7489 u21 21) u85 85),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3335⟩,⟨⟨Z353,Z5686,Z353,Z353⟩,⟨(R u32 Z1636 32),Z6875,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3613⟩,⟨⟨(R Z721 u77 77),Z6012,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1897 u33 33) u53 53),Z7106,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R Z2861 u52 52),(R Z7769 u105 105),(R Z2861 u52 52),(R Z2861 u52 52)⟩,Z3861⟩,⟨⟨(R Z1119 u21 21),Z6440,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2074 112),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3108,Z5072⟩⟩,⟨⟨⟨Z159,Z5501,Z159,Z159⟩,⟨(R u96 Z1452 96),Z6743,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2386 112),(R (R Z7515 u89 89) u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3424⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5744,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨Z1712,(R (R (R Z6971 u21 21) u85 85) u89 89),Z1712,Z1712⟩,⟨(R u116 Z2672 116),(R (R (R Z7660 u21 21) u85 85) u105 105),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3656⟩,⟨⟨(R Z775 u75 75),(R (R Z6122 u21 21) u85 85),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1954,Z7128,Z1954,Z1954⟩,(R (R Z2971 u50 50) u57 57),Z3880⟩,⟨⟨Z1167,(R (R (R Z6478 u21 21) u85 85) u119 119),Z1167,Z1167⟩,⟨Z2179,(R Z7389 u75 75),Z2179,Z2179⟩,Z3163,Z5141⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5557,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1522 32),(R Z6790 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2435 112),(R Z7561 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3456⟩,⟨⟨Z565,Z5815,Z565,Z565⟩,⟨(R u51 Z1771 51),(R (R Z7061 u75 75) u105 105),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨Z2750,(R (R (R Z7683 u21 21) u85 85) u119 119),Z2750,Z2750⟩,Z3703⟩,⟨⟨Z920,(R Z6274 u75 75),Z920,Z920⟩,⟨Z1989,(R (R Z7293 u75 75) u77 77),Z1989,Z1989⟩,Z2999,Z4863⟩,⟨⟨(R u32 Z1221 32),Z6540,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2240 u75 75),(R Z7418 u77 77),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3222,Z5186⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5586,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1577 32),(R (R Z6824 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2477 112),Z7607,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3540⟩,⟨⟨Z634,Z5865,Z634,Z634⟩,⟨(R Z1844 u52 52),Z7086,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2780,(R (R (R Z7714 u89 89) u105 105) u119 119),Z2780,Z2780⟩,Z3816⟩,⟨⟨(R Z1013 u52 52),(R (R Z6356 u21 21) u85 85),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z2027 u119 119),(R (R (R Z7320 u21 21) u75 75) u85 85),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3044,Z5053⟩,⟨⟨Z1311,Z6612,Z1311,Z1311⟩,⟨Z2303,(R (R (R Z7440 u77 77) u89 89) u119 119),Z2303,Z2303⟩,(R u112 (R u96 Z3300 96) 112),Z5258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5309,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u32 Z1418 32),Z6704,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3351⟩,⟨⟨Z378,Z5701,Z378,Z378⟩,⟨(R u96 Z1645 96),(R (R Z6889 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2555 113),(R (R Z7647 u21 21) u85 85),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3617⟩,⟨⟨Z737,Z6020,Z737,Z737⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7110 u21 21) u85 85),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R Z2890 u119 119),(R Z7801 u105 105),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3866⟩,⟨⟨Z1137,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1137,Z1137⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7346 u75 75) u89 89) u105 105),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z3130 u53 53) u57 57),Z5097⟩⟩,⟨⟨⟨Z165,Z5510,Z165,Z165⟩,⟨Z1476,(R Z6766 u75 75),Z1476,Z1476⟩,⟨(R u48 Z2402 48),(R Z7527 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3436⟩,⟨⟨(R u74 Z501 74),Z5752,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1734 u33 33),(R (R (R Z6975 u21 21) u85 85) u105 105),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z7665 u21 21) u85 85),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3665⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6156 u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1959,Z7140,Z1959,Z1959⟩,Z2984,Z3884⟩,⟨⟨Z1180,(R (R Z6483 u21 21) u85 85),Z1180,Z1180⟩,⟨(R Z2183 u105 105),(R Z7396 u75 75),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3176,Z5145⟩⟩,⟨⟨⟨Z247,Z5564,Z247,Z247⟩,⟨(R u32 Z1533 32),(R Z6795 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2457 48),(R (R Z7568 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3493⟩,⟨⟨(R Z591 u10 10),Z5833,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u51 Z1785 51),(R Z7067 u75 75),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7687 u21 21) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3710⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6284 u75 75),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1996,(R (R (R Z7303 u75 75) u77 77) u119 119),Z1996,Z1996⟩,(R u51 Z3008 51),Z4897⟩,⟨⟨(R u96 Z1235 96),(R Z6556 u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2255 48),(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3234,Z5203⟩⟩,⟨⟨⟨Z308,Z5636,Z308,Z308⟩,⟨(R u32 Z1581 32),(R (R Z6828 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2481 112),(R Z7613 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3555⟩,⟨⟨(R Z641 u9 9),Z5871,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1848,(R Z7091 u119 119),Z1848,Z1848⟩,⟨Z2785,(R (R Z7727 u89 89) u119 119),Z2785,Z2785⟩,Z3828⟩,⟨⟨(R u116 Z1019 116),Z6384,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u48 Z2039 48),(R (R Z7328 u75 75) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3050 u115 115),Z5060⟩,⟨⟨(R Z1330 u10 10),Z6628,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2311,(R Z7452 u77 77),Z2311,Z2311⟩,Z3317,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5414,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1426 32),(R (R Z6719 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z7505 u21 21) u85 85) u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3384⟩,⟨⟨Z401,Z5712,Z401,Z401⟩,⟨(R u96 Z1650 96),(R Z6933 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R (R Z7651 u21 21) u85 85),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3632⟩,⟨⟨Z741,(R (R Z6054 u21 21) u85 85),Z741,Z741⟩,⟨Z1924,(R (R Z7115 u21 21) u85 85),Z1924,Z1924⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7812 u119 119),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,Z3872⟩,⟨⟨(R Z1142 u85 85),(R (R Z6458 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2138,(R (R Z7366 u75 75) u119 119),Z2138,Z2138⟩,Z3140,Z5110⟩⟩,⟨⟨⟨Z187,Z5534,Z187,Z187⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6776 u75 75),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2411 48),Z7545,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3445⟩,⟨⟨Z519,Z5801,Z519,Z519⟩,⟨Z1749,(R (R Z6981 u21 21) u85 85),Z1749,Z1749⟩,⟨(R u116 Z2680 116),(R (R (R Z7670 u21 21) u85 85) u105 105),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3671⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6240 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1970,(R Z7153 u105 105),Z1970,Z1970⟩,Z2990,Z4757⟩,⟨⟨(R Z1199 u119 119),(R (R Z6492 u21 21) u85 85),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2204,(R Z7403 u77 77),Z2204,Z2204⟩,Z3182,Z5160⟩⟩,⟨⟨⟨Z267,Z5577,Z267,Z267⟩,⟨(R u96 Z1557 96),(R Z6811 u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2466 48),(R (R Z7573 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3510⟩,⟨⟨Z620,Z5846,Z620,Z620⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7071 u77 77) u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2769,(R (R Z7693 u89 89) u119 119),Z2769,Z2769⟩,Z3758⟩,⟨⟨(R Z957 u17 17),(R (R (R Z6302 u21 21) u77 77) u85 85),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z2007,(R Z7307 u75 75),Z2007,Z2007⟩,Z3028,Z4910⟩,⟨⟨(R u96 Z1242 96),Z6568,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2269 112),(R (R (R (R Z7427 u21 21) u77 77) u85 85) u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3260,Z5224⟩⟩,⟨⟨⟨Z326,Z5648,Z326,Z326⟩,⟨(R u96 Z1605 96),(R Z6844 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3563⟩,⟨⟨Z679,Z5942,Z679,Z679⟩,⟨(R u116 Z1854 116),Z7097,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2795,(R Z7741 u105 105),Z2795,Z2795⟩,Z3832⟩,⟨⟨(R u116 Z1025 116),(R (R Z6402 u21 21) u85 85),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2048 48),(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3075,Z5064⟩,⟨⟨Z1360,(R Z6650 u105 105),Z1360,Z1360⟩,⟨Z2315,(R (R (R Z7470 u77 77) u105 105) u119 119),Z2315,Z2315⟩,Z3323,Z5267⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23720 ok23720)
