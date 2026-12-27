import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s33592 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3178869) (lf 7305649325995941199894) (lf 286731)) (node (lf 3288719401) (lf 9371864818334892130348) (lf 1099005860615454824) (lf 3288719401)) (node (lf 5167947789) (lf 1044919784603189274) (lf 5167947789) (lf 5167947789)) (node (lf 13724936103172250435636) (lf 6125012663782550487052) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 82209907429036952849055752) (lf 1080959575597105187) (lf 9076545766473557393434) (lf 82209907429036952849055752)) (node (lf 30239992635415) (lf 9298086856935755857978) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995624981) (lf 1157559257807093828) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153060609204125884) (lf 107761669537812) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127663781805736280076) (lf 8043618164838932889616) (lf 801730901813116964) (lf 85837127663781805736280076)) (node (lf 4094124085) (lf 17247862817) (lf 4094124085) (lf 4094124085)) (node (lf 6376087635) (lf 1098956383531728904) (lf 6376087635) (lf 6376087635)) (node (lf 3424537) (lf 891820487888912452) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241189) (lf 8043744272225569259548) (lf 1098969576329019430) (lf 57727112241189)) (node (lf 1613893) (lf 97866065387570) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 801715507845021704) (lf 1827025) (lf 1827025)) (node (lf 3260741) (lf 90168141053972) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40134926016521) (lf 3244411) (lf 747680009703178262) (lf 40134926016521)) (node (lf 11879653521) (lf 8043744282121173909550) (lf 11879653521) (lf 11879653521)) (node (lf 7449862223) (lf 945846087204503585) (lf 7449862223) (lf 7449862223)) (node (lf 1684415537923153974) (lf 6567788564747913576460) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1243039680132513813) (lf 918844280247222307) (lf 9002893898167406329882) (lf 1243039680132513813)) (node (lf 135802505322675) (lf 9150512912042392404040) (lf 135802505322675) (lf 135802505322675)) (node (lf 1098999269854716100) (lf 1157559258746617938) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1056895) (lf 1044917586452348950) (lf 1056895) (lf 1056895))) (node (node (lf 10551960982613844549654) (lf 7895963151853741735960) (lf 8560235096289913225252) (lf 10551960982613844549654)) (node (lf 16980091061) (lf 882794046778015752) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 74774978134024) (lf 8389369947) (lf 8389369947)) (node (lf 3260709) (lf 115458251276370) (lf 3260709) (lf 3260709))) (node (node (lf 97318121808009) (lf 8043618172535514284062) (lf 882803391687327794) (lf 97318121808009)) (node (lf 179226167279687) (lf 10805690490) (lf 179226167279687) (lf 179226167279687)) (node (lf 66528037642281) (lf 891787501197901832) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293515) (lf 1098976173398310932) (lf 3293515) (lf 3293515)))) (node (node (node (lf 24740152582155) (lf 981863889644052496) (lf 882787998524538902) (lf 24740152582155)) (node (lf 33538661834789) (lf 8043618185729653817398) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448841) (lf 945847192018108454) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445950812216) (lf 7305793435686459179020) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13745439023113) (lf 1080981565829988387) (lf 1044919783193903130) (lf 13745439023113)) (node (lf 3825639465) (lf 8043744299713359953998) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631447) (lf 141303619682414) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293443) (lf 1107970180258906138) (lf 3293443) (lf 3293443))) (node (node (lf 1319065) (lf 9372080980121890029592) (lf 7748434242956652068902) (lf 1319065)) (node (lf 12819325103) (lf 1157507577001721868) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 7305604282303086018568) (lf 14832738461) (lf 14832738461)) (node (lf 3506477) (lf 1108019658282156148) (lf 3506477) (lf 3506477))) (node (node (lf 12483674284) (lf 8855220874082240544808) (lf 9076843017243103920178) (lf 12483674284)) (node (lf 57729796874249) (lf 10805428244) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930637) (lf 747675612864626700) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539287) (lf 108859839004692) (lf 3539287) (lf 3539287)))) (node (node (node (lf 112161730035853) (lf 837756396002107422) (lf 7305649328194964455450) (lf 112161730035853)) (node (lf 134702591025317) (lf 9371909859828724056118) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 891810587452260385) (lf 1728595) (lf 1728595)) (node (lf 69827243499579) (lf 945832894810177548) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50031738740763) (lf 8043465042451602014224) (lf 7231871364596804927524) (lf 50031738740763)) (node (lf 1531963) (lf 8855419057754612645974) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 7748263089678137262088) (lf 8120901705) (lf 8120901705)) (node (lf 3408145) (lf 945847190743040038) (lf 3408145) (lf 3408145))) (node (node (lf 12081004709) (lf 7379472334386467536924) (lf 8560181054193896308774) (lf 12081004709)) (node (lf 1564861) (lf 9529729044) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 9002749773083725561864) (lf 14967038159) (lf 14967038159)) (node (lf 3473719) (lf 801725399422943252) (lf 3473719) (lf 3473719))) (node (node (lf 103915460010125) (lf 8855364989270316662824) (lf 107760327704644) (lf 103915460010125)) (node (lf 8560262142083443769540) (lf 141297311383574) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856946281) (lf 1044912086343385100) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211625) (lf 135248118464532) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1368201) (lf 3252619) (lf 738672809643114518) (lf 1368201)) (node (lf 3288702993) (lf 9298140892434703007788) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 88521021702170) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664330421) (lf 693631315676971020) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 97316510998665) (lf 1135006070465789987) (lf 7748434236359582302234) (lf 97316510998665)) (node (lf 65425170161703) (lf 9298122885732774887482) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135043605) (lf 1044943976006484038) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975227999) (lf 9530343444) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 846764701413228684) (lf 9372080975723843518480) (lf 882795694166409252) (lf 846764701413228684)) (node (lf 4094074925) (lf 78074452647944) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694811) (lf 693629111150739464) (lf 67626072694811) (lf 67626072694811)) (node (lf 3244315) (lf 107761669881924) (lf 3244315) (lf 3244315))) (node (node (lf 57727112224777) (lf 9371927859933582409756) (lf 1107976775717994534) (lf 57727112224777)) (node (lf 178126521434181) (lf 141300532887622) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810641) (lf 7305793433487435923464) (lf 1810641) (lf 1810641)) (node (lf 3211591) (lf 1044926379994693652) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188989886728962057) (lf 3416479) (lf 8560090973405255712790) (lf 1188989886728962057)) (node (lf 32439284441139) (lf 9371927869829187059758) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439662223) (lf 1157559255659610148) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204444672183) (lf 747674511205515276) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447000599) (lf 954875276826345507) (lf 8560181047596826542106) (lf 47832447000599)) (node (lf 135802505322663) (lf 8855419050058031251528) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470535) (lf 141301338030162) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105599) (lf 1107967981235650582) (lf 2105599) (lf 2105599))) (node (node (lf 7010483411371519295630) (lf 7600869289869380583448) (lf 9076743930354720194596) (lf 7010483411371519295630)) (node (lf 1564735) (lf 945844441561317384) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 6567716504954852261896) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 127552879165544) (lf 3260711) (lf 3260711))) (node (node (lf 128104447385737) (lf 8043681222930297585694) (lf 891810590136778802) (lf 128104447385737)) (node (lf 14430052551) (lf 88521021014036) (lf 14430052551) (lf 14430052551)) (node (lf 1621361844068098088) (lf 9002956938666584981512) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3490125) (lf 945863679390810132) (lf 3490125) (lf 3490125)))) (node (node (node (lf 42334217805837) (lf 900803493189935128) (lf 9002902903167637831702) (lf 42334217805837)) (node (lf 31339638464533) (lf 9371846809433940754486) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 1157552658723962918) (lf 5436416017) (lf 5436416017)) (node (lf 136905775456473) (lf 882782500161093644) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84628054252200188107194376) (lf 1080983764853276707) (lf 1044919784133427226) (lf 84628054252200188107194376)) (node (lf 8120639529) (lf 9371909873022863589454) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068439) (lf 141303619731572) (lf 135804653068439) (lf 135804653068439)) (node (lf 3416479) (lf 882795696448110628) (lf 3416479) (lf 3416479))) (node (node (lf 417827) (lf 6862900449926877265948) (lf 9002812839971183280166) (lf 417827)) (node (lf 12819292319) (lf 1157522970164740108) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 693629116787933192) (lf 8523604059) (lf 8523604059)) (node (lf 3457327) (lf 738672804676943892) (lf 3457327) (lf 3457327))) (node (node (lf 59926403915789) (lf 8855256902879259574312) (lf 1107983372787761202) (lf 59926403915789)) (node (lf 128106595147973) (lf 141303753916436) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639378441600868428) (lf 945833996469288972) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3440993) (lf 1098993765584617492) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13892722831) (lf 918826688060915747) (lf 738675008666370074) (lf 13892722831)) (node (lf 1098981675520925874) (lf 9150666024534118629430) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 185823505580115) (lf 1157540564901183538) (lf 185823505580115) (lf 185823505580115)) (node (lf 1702429936633724986) (lf 1044912086612508684) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 120409073885339) (lf 6862891436130552741904) (lf 747687705345048612) (lf 120409073885339)) (node (lf 11584834534455804051482) (lf 9150666042126304673878) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564384969) (lf 78074452541448) (lf 14564384969) (lf 14564384969)) (node (lf 3522833) (lf 1098969578073915430) (lf 3522833) (lf 3522833))) (node (node (lf 1324083581899038754) (lf 8043600157037493141532) (lf 9076689888258703278118) (lf 1324083581899038754)) (node (lf 2105535) (lf 141297311662102) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 7231871349203642138632) (lf 14966972575) (lf 14966972575)) (node (lf 3506491) (lf 1044919782924828692) (lf 3506491) (lf 3506491))) (node (node (lf 61027123585063) (lf 8855401018067335692328) (lf 9076743949046417866822) (lf 61027123585063)) (node (lf 8560262142083443769480) (lf 88520753365014) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140753663492304) (lf 5682272791614206427148) (lf 140753663492304) (lf 140753663492304)) (node (lf 3195245) (lf 7231817313704694988822) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1630351) (lf 3408249) (lf 6567788570245471715350) (lf 1630351)) (node (lf 7583703057) (lf 9150404811357684154414) (lf 7583703057) (lf 7583703057)) (node (lf 114362968211596) (lf 88521021800474) (lf 114362968211596) (lf 114362968211596)) (node (lf 138554908508340) (lf 6125057699778824273932) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 7674638256168252833928) (lf 1144014369366392867) (lf 9002812833374113513498) (lf 7674638256168252833928)) (node (lf 93696104730989123407855638) (lf 9298140900131284402234) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785989) (lf 141300532625478) (lf 121510330785989) (lf 121510330785989)) (node (lf 115457138711701987074490430) (lf 9530458132) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1302559) (lf 7895909108658213191704) (lf 882795695105933348) (lf 1302559)) (node (lf 8389107757) (lf 74769005445128) (lf 8389107757) (lf 8389107757)) (node (lf 122060556427474) (lf 882780298318872584) (lf 122060556427474) (lf 122060556427474)) (node (lf 3440925) (lf 945864782929084486) (lf 3440925) (lf 3440925))) (node (node (lf 89464347826477860678565896) (lf 7895963155152276619294) (lf 1107976775986495526) (lf 89464347826477860678565896)) (node (lf 116561924391109) (lf 10805690476) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105561) (lf 882780301137838088) (lf 2105561) (lf 2105561)) (node (lf 3342663) (lf 1107976775717404692) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490266249) (lf 3359103) (lf 9076599807470062682134) (lf 13490266249)) (node (lf 1378133375436873762) (lf 9372080992216517935150) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 122059751022734) (lf 882796797234806822) (lf 122059751022734) (lf 122059751022734)) (node (lf 139654621749430) (lf 7231925394598193938444) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1252047979033116695) (lf 1144026463994478627) (lf 9076689881661633511450) (lf 1252047979033116695)) (node (lf 9076653869361651925158) (lf 9372081006510169096264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907479) (lf 1157560359734657128) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162371) (lf 801725405597155354) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843072142) (lf 8043618169236979400728) (lf 90168141643812) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 141296371875848) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 8559964864919107715080) (lf 14832853205) (lf 14832853205)) (node (lf 3424553) (lf 127552879280232) (lf 3424553) (lf 3424553))) (node (node (lf 8560081976655523119240) (lf 8043735266125826129950) (lf 8560235103986494619698) (lf 8560081976655523119240)) (node (lf 44535120453701) (lf 97865192325140) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803241) (lf 1044909888528777224) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227987) (lf 1107993268392067092) (lf 3227987) (lf 3227987)))) (node (node (node (lf 95118293082253) (lf 981868287690563608) (lf 9076743922658138800150) (lf 95118293082253)) (node (lf 93091568025198314593337380) (lf 9150512902146787754038) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948559) (lf 141298385141798) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302812360920) (lf 7748524300655548481548) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7969822190145161576584) (lf 1135039055815114787) (lf 84670583504922) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 9371927887421373104206) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061472918) (lf 630578715964833800) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3547567) (lf 90169483821092) (lf 3547567) (lf 3547567))) (node (node (lf 10773132750418941878306) (lf 7895918118056491204636) (lf 7748515307749944885286) (lf 10773132750418941878306)) (node (lf 17114325151) (lf 1157540562351046668) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 6125057697579801018376) (lf 6376054815) (lf 6376054815)) (node (lf 3277107) (lf 891795194289242132) (lf 3277107) (lf 3277107))) (node (node (lf 11068532865974057410572) (lf 8043618178033072422952) (lf 891820485607211076) (lf 11068532865974057410572)) (node (lf 128106595147913) (lf 1157516373765963798) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574767) (lf 1098956383800164364) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539297) (lf 1099005860212703252) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13892837519) (lf 918828887084204067) (lf 6567788572444494970906) (lf 13892837519)) (node (lf 1499191) (lf 8043681238323460374586) (lf 1499191) (lf 1499191)) (node (lf 14363033811) (lf 1157559256599134258) (lf 14363033811) (lf 14363033811)) (node (lf 68727329366077) (lf 1107962482066817036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 981886983952629915) (lf 6198817656675055681552) (lf 747687706284572708) (lf 981886983952629915)) (node (lf 103916399648923) (lf 9150666044325327929434) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885013) (lf 747675612596191240) (lf 16711885013) (lf 16711885013)) (node (lf 3277077) (lf 891810592284262450) (lf 3277077) (lf 3277077))) (node (node (lf 11745435815) (lf 8855274910680699322396) (lf 945847188595556390) (lf 11745435815)) (node (lf 2105533) (lf 90170759168036) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 747672312316477448) (lf 778321) (lf 778321)) (node (lf 3440961) (lf 1107970178647539732) (lf 3440961) (lf 3440961))) (node (node (lf 11879702695) (lf 9298239969427482083368) (lf 108859839316038) (lf 11879702695)) (node (lf 6107553803) (lf 801729254693158938) (lf 6107553803) (lf 6107553803)) (node (lf 2007157) (lf 7231799293808627335180) (lf 2007157) (lf 2007157)) (node (lf 3285391) (lf 693636813235109910) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 891803995751956616) (lf 3506553) (lf 747680008763654166) (lf 891803995751956616)) (node (lf 16174686383) (lf 7896134300734210031662) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 747687706754334756) (lf 1695823) (lf 1695823)) (node (lf 69827109511223) (lf 8560027917512914272268) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46732801187861) (lf 981886979388424227) (lf 7748515301152875118618) (lf 46732801187861)) (node (lf 135802102669491) (lf 8855355999663247949896) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206597) (lf 141300532723782) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153061708849987774) (lf 801723206573899798) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 52231030431767) (lf 7895918115857467949080) (lf 891802893555384356) (lf 52231030431767)) (node (lf 12685107357) (lf 693629118063001608) (lf 12685107357) (lf 12685107357)) (node (lf 120960977617050) (lf 74774038609928) (lf 120960977617050) (lf 120960977617050)) (node (lf 3522847) (lf 1098987170259959878) (lf 3522847) (lf 3522847))) (node (node (lf 128104447402149) (lf 8043591150937750011934) (lf 882803390747803698) (lf 128104447402149)) (node (lf 1630279) (lf 134149949104244) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 891787500258377736) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162443) (lf 945853783786012692) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1812045835) (lf 3506559) (lf 8560172038198548529174) (lf 1812045835)) (node (lf 12215287987) (lf 9298086853637220974644) (lf 12215287987) (lf 12215287987)) (node (lf 5436465229) (lf 891803996489564198) (lf 5436465229) (lf 5436465229)) (node (lf 139654554370230) (lf 801717706868277260) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 12282224791) (lf 1135020364117164067) (lf 945840591525789722) (lf 12282224791)) (node (lf 3825655861) (lf 9371927886321861476428) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415315) (lf 141303619682412) (lf 135804250415315) (lf 135804250415315)) (node (lf 3227907) (lf 1044919785475604506) (lf 3227907) (lf 3227907))) (node (node (lf 270361) (lf 9371873814539030609944) (lf 9076897052742051069988) (lf 270361)) (node (lf 4228243487) (lf 88520216641548) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 6051225685288554807304) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 9530458220) (lf 3375405) (lf 3375405))) (node (node (lf 12550791341) (lf 9298140884738121613342) (lf 9076743938051301589042) (lf 12550791341)) (node (lf 44535120453641) (lf 108862456250388) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355549880488) (lf 78074720976908) (lf 136355549880488) (lf 136355549880488)) (node (lf 3391829) (lf 108858899480596) (lf 3391829) (lf 3391829)))) (node (node (node (lf 94568470151309) (lf 981870486713819164) (lf 1107967979624972310) (lf 94568470151309)) (node (lf 134702591025331) (lf 8043744286519220420662) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432081) (lf 91270270631974) (lf 14027432081) (lf 14027432081)) (node (lf 9445854496202495295672) (lf 9002902897670079692812) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50029859676187) (lf 1144052852273938467) (lf 9076897047244492931098) (lf 50029859676187)) (node (lf 16711622837) (lf 9372062995410194464846) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 6124949611188743929864) (lf 5973401625) (lf 5973401625)) (node (lf 3293449) (lf 90169483935780) (lf 3293449) (lf 3293449))) (node (node (lf 99517413531813) (lf 9297870667660967264284) (lf 9002893904764476096550) (lf 99517413531813)) (node (lf 499761) (lf 88520082178060) (lf 499761) (lf 499761)) (node (lf 14967070935) (lf 7748371176069194350600) (lf 14967070935) (lf 14967070935)) (node (lf 3424565) (lf 1107967979624251412) (lf 3424565) (lf 3424565))) (node (node (lf 12684992677) (lf 7896107275837910876200) (lf 945863682075279428) (lf 12684992677)) (node (lf 119310502109321) (lf 1157533965952270358) (lf 119310502109321) (lf 119310502109321)) (node (lf 1648386740367253550) (lf 693631310173995020) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3260771) (lf 8188166164) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1187857) (lf 1135001672419213347) (lf 8560036932408750424090) (lf 1187857)) (node (lf 31339772698647) (lf 9371864826031473524794) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369477) (lf 1157533969039278148) (lf 48933972369477) (lf 48933972369477)) (node (lf 140754468896988) (lf 84671925010452) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 15944730714125) (lf 8043537100045640073232) (lf 8560090981101837107236) (lf 15944730714125)) (node (lf 12819325083) (lf 9298276037806919712880) (lf 12819325083) (lf 12819325083)) (node (lf 16711884953) (lf 945833996200853512) (lf 16711884953) (lf 16711884953)) (node (lf 3277079) (lf 97866065231922) (lf 3277079) (lf 3277079))) (node (node (lf 1384489) (lf 8043681221830785957916) (lf 1044926380397887526) (lf 1384489)) (node (lf 1450145) (lf 91268995620902) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 7305712368694143107080) (lf 663585) (lf 663585)) (node (lf 3547567) (lf 891802890870751252) (lf 3547567) (lf 3547567))) (node (node (lf 12819226767) (lf 9371765739143089799212) (lf 9003056058540317540434) (lf 12819226767)) (node (lf 181425459019786) (lf 1157533966220705818) (lf 181425459019786) (lf 181425459019786)) (node (lf 1675407239156768852) (lf 675616917167456268) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3457393) (lf 693636814174634006) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 17314365450) (lf 3277173) (lf 7748371183765775745046) (lf 17314365450)) (node (lf 3288719377) (lf 7896134299634698403884) (lf 135247849963628) (lf 3288719377)) (node (lf 7315496973) (lf 1157552657918656538) (lf 7315496973) (lf 7315496973)) (node (lf 139104933028053) (lf 7231817308207136849932) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724190736521) (lf 1135002771930857507) (lf 747682208726433818) (lf 79724190736521)) (node (lf 65424633258023) (lf 9371873833230728282170) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158341) (lf 107762945048644) (lf 64327135158341) (lf 64327135158341)) (node (lf 2089087) (lf 108861181181972) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663781805736230924) (lf 9371864802941729341456) (lf 7305793448880598712356) (lf 85837127663781805736230924)) (node (lf 4094124077) (lf 141303619682337) (lf 4094124077) (lf 4094124077)) (node (lf 8255168603) (lf 1107963582786486280) (lf 8255168603) (lf 8255168603)) (node (lf 3473689) (lf 945863683417456708) (lf 3473689) (lf 3473689))) (node (node (lf 26940786663433) (lf 8855419025868775440412) (lf 1107976775717978150) (lf 26940786663433)) (node (lf 46734412161093) (lf 141299190710322) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 9002812823478508863496) (lf 2105567) (lf 2105567)) (node (lf 3293509) (lf 882796790993436692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134926082057) (lf 3277179) (lf 7231925400095752077334) (lf 40134926082057)) (node (lf 16174686377) (lf 9150548926545760272430) (lf 16174686377) (lf 16174686377)) (node (lf 61029271330887) (lf 945846090358997028) (lf 61029271330887) (lf 61029271330887)) (node (lf 1684412239320891446) (lf 7231871351402665394188) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1237015) (lf 981894675969933347) (lf 9076680874462378754074) (lf 1237015)) (node (lf 100617327796375) (lf 9371873840927309676616) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 1108000967859552338) (lf 1761367) (lf 1761367)) (node (lf 1056893) (lf 82472902426646) (lf 1056893) (lf 1056893))) (node (node (lf 87421577519247) (lf 8043537104443686584344) (lf 945846088949710884) (lf 87421577519247)) (node (lf 12684992669) (lf 1157532865501102088) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 5682272789415183171592) (lf 6241869853) (lf 6241869853)) (node (lf 3309861) (lf 1098993767329726546) (lf 3309861) (lf 3309861))) (node (node (lf 128104984289445) (lf 9150422816960100646942) (lf 7748524321546269409330) (lf 128104984289445)) (node (lf 179226167328839) (lf 9530515578) (lf 179226167328839) (lf 179226167328839)) (node (lf 62129453998121) (lf 8560235080896750436360) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342667) (lf 1107983372787269652) (lf 3342667) (lf 3342667)))) (node (node (node (lf 24740957921293) (lf 1080943082922598416) (lf 7748524306153106620438) (lf 24740957921293)) (node (lf 29140480991253) (lf 9297996782744185028662) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965261) (lf 945847189870624806) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955258445145505848) (lf 7748515293456293724172) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31337759301641) (lf 1117010363385823267) (lf 1044919783328120858) (lf 31337759301641)) (node (lf 3825639449) (lf 8855401038958056620110) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 141303753916526) (lf 135804116164807) (lf 135804116164807)) (node (lf 3318163) (lf 84671925796890) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 6346391615862070296604) (lf 8560090982201348735014) (lf 1319057)) (node (lf 12819325087) (lf 725164211797442572) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 7748326140072920563720) (lf 16980353181) (lf 16980353181)) (node (lf 3359023) (lf 134149949046900) (lf 3359023) (lf 3359023))) (node (node (lf 1417261) (lf 9150368779262130241576) (lf 97863917731890) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 17247879188) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68727060930605) (lf 801718808393170956) (lf 68727060930605) (lf 68727060930605)) (node (lf 3318163) (lf 1044950569250865172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 918828892453732493) (lf 981871586225446942) (lf 7748371185964799000602) (lf 918828892453732493)) (node (lf 134702859460773) (lf 9150566945342316298294) (lf 134702859460773) (lf 134702859460773)) (node (lf 50033618231379) (lf 891810591411847218) (lf 50033618231379) (lf 50033618231379)) (node (lf 1702429936701104218) (lf 945832894944395276) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 10404369013426366930954) (lf 9371630615761105649680) (lf 7305658340891777351716) (lf 10404369013426366930954)) (node (lf 67624059232307) (lf 9150566962934502342742) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973286937) (lf 630578721870413832) (lf 5973286937) (lf 5973286937)) (node (lf 3440913) (lf 1044926382545371174) (lf 3440913) (lf 3440913))) (node (node (lf 1368103) (lf 8043555121041219354652) (lf 891803992932794406) (lf 1368103)) (node (lf 1564857) (lf 10805690388) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 9076536749378697986056) (lf 17114587351) (lf 17114587351)) (node (lf 3522871) (lf 882790193923571732) (lf 3522871) (lf 3522871))) (node (node (lf 846773498580074636) (lf 9150512894450206359592) (lf 8560235114981610897478) (lf 846773498580074636)) (node (lf 7969930299079227113608) (lf 141297311399958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 111225898279995991998988336) (lf 76973061865484) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3309929) (lf 6051225692985136201750) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1630345) (lf 3277175) (lf 9002749780780306956310) (lf 1630345)) (node (lf 7583703085) (lf 9372026947921477763116) (lf 7583703085) (lf 7583703085)) (node (lf 121509793800333) (lf 141297579835418) (lf 121509793800333) (lf 121509793800333)) (node (lf 138555110105300) (lf 693631315811188748) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 6493974569610265067656) (lf 981884780365135907) (lf 8560090975604278968346) (lf 6493974569610265067656)) (node (lf 65424633159703) (lf 9371909862027747311674) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400518164) (lf 1157552660871446598) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 115457138711704186634747966) (lf 9530359828) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 990895282853224602) (lf 5829873772398985314328) (lf 882795694300626980) (lf 990895282853224602)) (node (lf 4094074909) (lf 88520216608776) (lf 4094074909) (lf 4094074909)) (node (lf 8255135771) (lf 738665108095533064) (lf 8255135771) (lf 8255135771)) (node (lf 3293467) (lf 1098986070748332100) (lf 3293467) (lf 3293467))) (node (node (lf 89462576903014139050622984) (lf 9372026939125384740892) (lf 91267653287974) (lf 89462576903014139050622984)) (node (lf 178126521466949) (lf 115459526606930) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105565) (lf 7748515291257270468616) (lf 2105565) (lf 2105565)) (node (lf 3227975) (lf 91266713174036) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11342585993) (lf 3473789) (lf 801723204292198422) (lf 11342585993)) (node (lf 11289668611578937106466) (lf 9150666020136072118318) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 122059751022790) (lf 801732003941990438) (lf 122059751022790) (lf 122059751022790)) (node (lf 136905775308983) (lf 747674511339733004) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447049751) (lf 981896874993221667) (lf 891797395863027738) (lf 47832447049751)) (node (lf 135802505322647) (lf 9298239987019668127816) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003847) (lf 141302814310504) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105597) (lf 82472902541334) (lf 2105597) (lf 2105597))) (node (node (lf 8191075032088930599054) (lf 9297969744653746339864) (lf 945846089889234980) (lf 8191075032088930599054)) (node (lf 4228341815) (lf 1044923633363648520) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 7231799291609604079624) (lf 8389369933) (lf 8389369933)) (node (lf 3309863) (lf 127552879181928) (lf 3309863) (lf 3309863))) (node (node (lf 128104984289417) (lf 8043699237328807100446) (lf 9002902918560800620594) (lf 128104984289417)) (node (lf 14430101703) (lf 91270269943828) (lf 14430101703) (lf 14430101703)) (node (lf 1621357445551554600) (lf 9076743914961557405704) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490127) (lf 1044942872669356052) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9887797112474236461066) (lf 918817891967852568) (lf 891795197779296278) (lf 9887797112474236461066)) (node (lf 33538661720085) (lf 9371864823832450269238) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965201) (lf 91266713174049) (lf 7583965201) (lf 7583965201)) (node (lf 136905775456441) (lf 9002893890470824935436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 828750302635278472) (lf 1117012562409111587) (lf 84669778198554) (lf 828750302635278472)) (node (lf 8120639513) (lf 8855419053356566134862) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 135250735743094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 891802895702868004) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 7379409283991684235292) (lf 9076599816266155704358) (lf 1351717)) (node (lf 17114325175) (lf 882794047046451212) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 9002704737087451774984) (lf 6376087583) (lf 6376087583)) (node (lf 3506479) (lf 747680004065902612) (lf 3506479) (lf 3506479))) (node (node (lf 59927477723149) (lf 9150404808059149271080) (lf 9076897060438632464434) (lf 59927477723149)) (node (lf 110514274869385) (lf 10805526548) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639371844329504812) (lf 1044913188271620108) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3473761) (lf 1108000964973576212) (lf 3473761) (lf 3473761)))) (node (node (node (lf 96217938927759) (lf 927833887449874467) (lf 9002749782979330211866) (lf 96217938927759)) (node (lf 1098979476296319140) (lf 9372026953419035902006) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 185823505596499) (lf 1157552659529269298) (lf 185823505596499) (lf 185823505596499)) (node (lf 2072701) (lf 1044912086746726412) (lf 2072701) (lf 2072701))) (node (node (lf 120409073901723) (lf 7379400270195359711248) (lf 747687705479266340) (lf 120409073901723)) (node (lf 11585104751533025091634) (lf 9372026971011221946454) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885015) (lf 675618018558132232) (lf 16711885015) (lf 16711885015)) (node (lf 3178773) (lf 1107976777328672806) (lf 3178773) (lf 3178773))) (node (node (lf 1324087979945549858) (lf 9371765730346996776988) (lf 891803993872318502) (lf 1324087979945549858)) (node (lf 1548473) (lf 88521021964314) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 7305658325498614562824) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 84669643309076) (lf 3350935) (lf 3350935))) (node (node (lf 1360121175547961382) (lf 9150548923247225389096) (lf 945864781586907206) (lf 1360121175547961382)) (node (lf 8560262142083443753096) (lf 738678859909857306) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140753663492272) (lf 6051207673089068548108) (lf 140753663492272) (lf 140753663492272)) (node (lf 3244397) (lf 7305604289999667413014) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1368215) (lf 3424633) (lf 7231871356900223533078) (lf 1368215)) (node (lf 11879702701) (lf 8855337970971087274030) (lf 11879702701) (lf 11879702701)) (node (lf 120960239378572) (lf 141297579933722) (lf 120960239378572) (lf 120960239378572)) (node (lf 1135043461982617780) (lf 6567779557548658819084) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 29139004497941) (lf 918836583665713187) (lf 9076599809669085937690) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 9371927876426256826426) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206611) (lf 1157559257941311558) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310257855) (lf 693636815516811286) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 34636696870935) (lf 8043483061248158040088) (lf 7748524313849688014884) (lf 34636696870935)) (node (lf 8389107741) (lf 141296371138568) (lf 8389107741) (lf 8389107741)) (node (lf 999920078253867162) (lf 891787497707831304) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490077) (lf 1044943974731415622) (lf 3490077) (lf 3490077))) (node (node (lf 97318121824421) (lf 8043537107742221467678) (lf 7305793456577180106802) (lf 97318121824421)) (node (lf 13691846853) (lf 17248141420) (lf 13691846853) (lf 13691846853)) (node (lf 1777825) (lf 9002893888271801679880) (lf 1777825) (lf 1777825)) (node (lf 3424585) (lf 91267652698132) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 801723205231722518) (lf 110512261177481)) (node (lf 102816619602099) (lf 9371765743541136310324) (lf 102816619602099) (lf 102816619602099)) (node (lf 999913480378695822) (lf 882796795087323174) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1144050661371592886) (lf 7305712370893166362636) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 100615985504407) (lf 963883575726948387) (lf 891797396802551834) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 9371873843126332932172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 127554154348648) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 882790198889971738) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 8043699234030272217112) (lf 1098968476817408036) (lf 1318945)) (node (lf 4228309039) (lf 1157559253780561928) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 675614718278418440) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 9530359916) (lf 3457321) (lf 3457321))) (node (node (lf 8560118005452542083208) (lf 8043744273325080887326) (lf 945853785531105330) (lf 8560118005452542083208)) (node (lf 48933166964805) (lf 107756703195156) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789159081) (lf 74774173548552) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277139) (lf 107760327360532) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112710479126669) (lf 1143997876691820568) (lf 945838393307840534) (lf 112710479126669)) (node (lf 93091568025198314593337364) (lf 9298086854736732602422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448465) (lf 1157559255793827878) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302812360888) (lf 8560181039900245147660) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 972878685320454280) (lf 1144046255204073507) (lf 1098962979259269146) (lf 972878685320454280)) (node (lf 16711622839) (lf 9150666037728258162766) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 5534653800828964536328) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 90169483837476) (lf 3383707) (lf 3383707))) (node (node (lf 1315075283132653602) (lf 8043492070646436053020) (lf 8560172046994641551398) (lf 1315075283132653602)) (node (lf 516153) (lf 1157552656979132428) (lf 516153) (lf 516153)) (node (lf 8523604047) (lf 6567779555349635563528) (lf 8523604047) (lf 8523604047)) (node (lf 3309875) (lf 945838390622994452) (lf 3309875) (lf 3309875))) (node (node (lf 90673421238059478307602444) (lf 8855274917277769089064) (lf 891820486546735172) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 1157522970835828758) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856700463) (lf 1107963583054921740) (lf 62129856700463) (lf 62129856700463)) (node (lf 3162467) (lf 127551536955412) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13892968591) (lf 927836086473162787) (lf 7231871359099246788634) (lf 13892968591)) (node (lf 31339772796967) (lf 8855337977568157040698) (lf 31339772796967) (lf 31339772796967)) (node (lf 14631469267) (lf 1157560356110778418) (lf 14631469267) (lf 14631469267)) (node (lf 114852675792889672658288700) (lf 76974002110476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 119859250954395) (lf 7600770206279531741200) (lf 7231925407792333471780) (lf 119859250954395)) (node (lf 12685107355) (lf 9298239996915272777818) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 801718808124735496) (lf 14564368537) (lf 14564368537)) (node (lf 3293461) (lf 945853787812806706) (lf 3293461) (lf 3293461))) (node (node (lf 12282306727) (lf 9150422815860589019164) (lf 9002956955159259398182) (lf 12282306727)) (node (lf 1515697) (lf 90169483993124) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 9002758780282980319240) (lf 761945) (lf 761945)) (node (lf 3473729) (lf 84670582833172) (lf 3473729) (lf 3473729))) (node (node (lf 11879702671) (lf 9372026945722454507560) (lf 1098987168917782598) (lf 11879702671)) (node (lf 181425459019852) (lf 801725404724740122) (lf 181425459019852) (lf 181425459019852)) (node (lf 68727597867093) (lf 7305586270103599759372) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375473) (lf 693636813369327638) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1122313) (lf 3539321) (lf 747680008897871894) (lf 1122313)) (node (lf 11879686313) (lf 8043708253324154880046) (lf 11879686313) (lf 11879686313)) (node (lf 5436465223) (lf 891802890870751265) (lf 5436465223) (lf 5436465223)) (node (lf 66528440148023) (lf 738667311950757900) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1243022086335823893) (lf 1080966172666970147) (lf 8560172040397571784730) (lf 1243022086335823893)) (node (lf 135802102669479) (lf 9298077857433082495048) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 1157552661676752978) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140754602934462) (lf 882787999866716182) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 10551960966121102983190) (lf 8043492068447412797464) (lf 9002902910864219226148) (lf 10551960966121102983190)) (node (lf 16980091067) (lf 738678858701897736) (lf 16980091067) (lf 16980091067)) (node (lf 122060489244826) (lf 74774172827656) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178789) (lf 1107994369514717254) (lf 3178789) (lf 3178789))) (node (node (lf 128104984289447) (lf 7896026205547059920926) (lf 882803390882021426) (lf 128104984289447)) (node (lf 47834058006599) (lf 135250735906934) (lf 47834058006599) (lf 47834058006599)) (node (lf 2900002) (lf 891787500392595464) (lf 2900002) (lf 2900002)) (node (lf 3195211) (lf 1044932977064558612) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 3539327) (lf 882787997585014806) (lf 106507)) (node (lf 12483723443) (lf 8043744285419708792884) (lf 12483723443) (lf 12483723443)) (node (lf 5436465225) (lf 891803994342080550) (lf 5436465225) (lf 5436465225)) (node (lf 2039929) (lf 9002812825677532119052) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 1144027563506122787) (lf 9002956948562189631514) (lf 118209782210711)) (node (lf 3825655849) (lf 9372026965513663807564) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 141303753916524) (lf 135804250415255) (lf 135804250415255)) (node (lf 3252619) (lf 84671925682202) (lf 3252619) (lf 3252619))) (node (node (lf 270353) (lf 8043744270026546003992) (lf 1107975676474867748) (lf 270353)) (node (lf 8523341871) (lf 141296774774796) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 6125012661583527231496) (lf 16980353237) (lf 16980353237)) (node (lf 3391789) (lf 134149948997742) (lf 3391789) (lf 3391789))) (node (node (lf 1433773) (lf 9371927861033094037534) (lf 945853786470629426) (lf 1433773)) (node (lf 48933166964745) (lf 141300532297748) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957033337000) (lf 675618018826567692) (lf 131957033337000) (lf 131957033337000)) (node (lf 3539285) (lf 108859033698324) (lf 3539285) (lf 3539285)))) (node (node (node (lf 112160656195725) (lf 1116978477548199964) (lf 6125057707475405668378) (lf 112160656195725)) (node (lf 103915996995749) (lf 8855401025763917086774) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948553) (lf 91268123148326) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979483) (lf 9076689873965052117004) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 32437539397643) (lf 5756068777307456864272) (lf 1098962979661971482) (lf 32437539397643)) (node (lf 12416524441) (lf 9372081009808703979598) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 6567671468958578475016) (lf 5973385289) (lf 5973385289)) (node (lf 3326217) (lf 801732002666922022) (lf 3326217) (lf 3326217))) (node (node (lf 98967590600869) (lf 9371657643955939688476) (lf 9076680881059448520742) (lf 98967590600869)) (node (lf 401441) (lf 1157559254048997388) (lf 401441) (lf 401441)) (node (lf 14967070927) (lf 8560027915313891016712) (lf 14967070927) (lf 14967070927)) (node (lf 3359031) (lf 82471559544852) (lf 3359031) (lf 3359031))) (node (node (lf 11611185293) (lf 8043681228427855724584) (lf 107759522381892) (lf 11611185293)) (node (lf 128106595131529) (lf 1157540563022135318) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648379043718479918) (lf 738667307118788620) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3309923) (lf 134148204118036) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10035244966473436856328) (lf 927837185984806947) (lf 747682207786909722) (lf 10035244966473436856328)) (node (lf 65424767508519) (lf 7896134307331279798330) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972369429) (lf 1044942876494856260) (lf 48933972369429) (lf 48933972369429)) (node (lf 140754468896956) (lf 90169483231252) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 33537051025429) (lf 7379472327789397770256) (lf 801730900873592868) (lf 33537051025429)) (node (lf 12550824091) (lf 9372063014101892137072) (lf 12550824091) (lf 12550824091)) (node (lf 1794139) (lf 1044913188003184648) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 1098976175143682098) (lf 3293463) (lf 3293463))) (node (node (lf 26940786663461) (lf 8043699236229295472668) (lf 9003056034351061729318) (lf 26940786663461)) (node (lf 2105521) (lf 141298385403942) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 7748434226463977652232) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178821) (lf 945846087204503572) (lf 3178821) (lf 3178821))) (node (node (lf 855780697969049742) (lf 8043618180232095678508) (lf 1044950570459005010) (lf 855780697969049742)) (node (lf 1679437) (lf 945844442769276954) (lf 1679437) (lf 1679437)) (node (lf 1675407239156768820) (lf 675616917301673996) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3482023) (lf 6125057705276382412822) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1171593) (lf 3309941) (lf 8560027923010472411158) (lf 1171593)) (node (lf 7583703087) (lf 8855364991469339918380) (lf 8188182636) (lf 7583703087)) (node (lf 59928551661581) (lf 88521021685786) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028021) (lf 7305604284502109274124) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 97316511015053) (lf 1144009971319816227) (lf 7231925402294775332890) (lf 97316511015053)) (node (lf 65424633258007) (lf 8043735281518988918842) (lf 65424633258007) (lf 65424633258007)) (node (lf 46734814781461) (lf 945864784204152902) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243729007) (lf 115458251046932) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 103914386186381) (lf 8043708236831480463376) (lf 7748515306650433257508) (lf 103914386186381)) (node (lf 4094124061) (lf 10805583994) (lf 4094124061) (lf 4094124061)) (node (lf 8255135827) (lf 78074453377032) (lf 8255135827) (lf 8255135827)) (node (lf 3490073) (lf 1044942875219787844) (lf 3490073) (lf 3490073))) (node (node (lf 31338833174537) (lf 9150566931048665137180) (lf 91267653271590) (lf 31338833174537)) (node (lf 1459212463857270853) (lf 107762945212484) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 9076599799773481287688) (lf 1826977) (lf 1826977)) (node (lf 3342661) (lf 891803990382395412) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188972293469110281) (lf 3309947) (lf 7305712376390724501526) (lf 1188972293469110281)) (node (lf 16174686353) (lf 9371909855430677545006) (lf 16174686353) (lf 16174686353)) (node (lf 12322920488879407095878) (lf 1044925284308811812) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 1684415537855774774) (lf 7305658327697637818380) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 30238650343447) (lf 1080973869248479267) (lf 882790197547794458) (lf 30238650343447)) (node (lf 135801968418983) (lf 8855401035659521736776) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587207) (lf 1157560358258262098) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056889) (lf 82472902443030) (lf 1056889) (lf 1056889))) (node (node (lf 105014032031887) (lf 8855193843688383250456) (lf 945846089083928612) (lf 105014032031887)) (node (lf 16980091053) (lf 891801246032773128) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 6051207670890045292552) (lf 6241820749) (lf 6241820749)) (node (lf 3326245) (lf 1108000966584483922) (lf 3326245) (lf 3326245))) (node (node (lf 101716168319113) (lf 9297996769550045495326) (lf 8560181060790966075442) (lf 101716168319113)) (node (lf 118211393167559) (lf 17248141434) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500509225) (lf 945830695786921992) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391821) (lf 97864722563092) (lf 3391821) (lf 3391821)))) (node (node (node (lf 42333143965709) (lf 1134986279256350736) (lf 8560181045397803286550) (lf 42333143965709)) (node (lf 64324987412517) (lf 8855337975369133785142) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 1157540564095877158) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955257345633878072) (lf 8560172032700990390284) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107210772) (lf 1135024762163740707) (lf 9003056027753991962650) (lf 84628054252200188107210772)) (node (lf 8120639541) (lf 9150548944137946316878) (lf 8120639541) (lf 8120639541)) (node (lf 118211661586583) (lf 10805526638) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 747687707626749988) (lf 3326211) (lf 3326211))) (node (node (lf 303139) (lf 6641539521041959993372) (lf 801732000385220646) (lf 303139)) (node (lf 17114325179) (lf 747686058225090572) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 8559982879317617229832) (lf 1826911) (lf 1826911)) (node (lf 3408175) (lf 135249460674678) (lf 3408175) (lf 3408175))) (node (node (lf 59926672416805) (lf 7379517376979811090472) (lf 1098976173398786098) (lf 59926672416805)) (node (lf 114912455614661) (lf 141303619682324) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722466349) (lf 882783601685987340) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375457) (lf 115455969345556) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10671497359) (lf 1134993975837745182) (lf 8560027925209495666714) (lf 10671497359)) (node (lf 846777897163571364) (lf 9298140897932261146678) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1522266157846528083) (lf 1157533967831318578) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1702429936701104186) (lf 9002956940865608237068) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 102815008792731) (lf 5829873768000938803216) (lf 7748380198661611896868) (lf 102815008792731)) (node (lf 67624193450035) (lf 9298140915524447191126) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901657) (lf 630578722004631560) (lf 8120901657) (lf 8120901657)) (node (lf 3457297) (lf 91268995448870) (lf 3457297) (lf 3457297))) (node (node (lf 30239724216359) (lf 8043591149838238384156) (lf 891803993067012134) (lf 30239724216359)) (node (lf 1564849) (lf 17248141332) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 738665113867026440) (lf 14967038111) (lf 14967038111)) (node (lf 3359035) (lf 891797393312530452) (lf 3359035) (lf 3359035))) (node (node (lf 1433647) (lf 9371873823335123632168) (lf 945864780647383110) (lf 1433647)) (node (lf 8560226109437932765320) (lf 1157559254720086038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 111225898279995991730552880) (lf 1098955282677137420) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342697) (lf 6125012669280108625942) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1237135) (lf 3309943) (lf 9076536757075279380502) (lf 1237135)) (node (lf 3288670225) (lf 9372080991117006307372) (lf 3288670225) (lf 3288670225)) (node (lf 120960239378628) (lf 1157559254988521498) (lf 120960239378628) (lf 120960239378628)) (node (lf 138555110105268) (lf 9002704739286475030540) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 7674638256168252850316) (lf 1116992771199516707) (lf 801725403315453978) (lf 7674638256168252850316)) (node (lf 93694038668630720082395158) (lf 8855419042361449857082) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307530437) (lf 108862456561734) (lf 119311307530437) (lf 119311307530437)) (node (lf 115457138711704186634616894) (lf 134149948997652) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8117414157133615939724) (lf 6198808653873847435288) (lf 9002893903664964468772) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 78074453434376) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439131) (lf 747672307484491784) (lf 121510733439131) (lf 121510733439131)) (node (lf 3375389) (lf 1107993270003089476) (lf 3375389) (lf 3375389))) (node (node (lf 89464347826477860678582308) (lf 9372080982320913285148) (lf 9076897053841562697766) (lf 89464347826477860678582308)) (node (lf 117111747322053) (lf 141301338194002) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 8560172030501967134728) (lf 1810593) (lf 1810593)) (node (lf 3260743) (lf 91266847391764) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13490069641) (lf 3506557) (lf 801723204426416150) (lf 13490069641)) (node (lf 1378131176279400482) (lf 9372026949020989390894) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 999913480378695822) (lf 1157522971909570598) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140204310192311) (lf 9002758782482003574796) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1252030385236410391) (lf 1080976068271767587) (lf 891797395997245466) (lf 1252030385236410391)) (node (lf 135801968320663) (lf 9372026963314640552008) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 141302814326888) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105593) (lf 738675010813853722) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843104918) (lf 9371765728147973521432) (lf 1044925280886259748) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 1157552656710696968) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 7305586267904576503816) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 1099005861957632104) (lf 3326247) (lf 3326247))) (node (node (lf 6789194545579406164104) (lf 9371864810638310735902) (lf 9076689894855773044786) (lf 6789194545579406164104)) (node (lf 117661570236615) (lf 141298384551956) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621361843598065704) (lf 945830696726446088) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3162451) (lf 107759522054164) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9887797121270329483274) (lf 927825091356811288) (lf 8560235088593331830806) (lf 9887797121270329483274)) (node (lf 64324987297813) (lf 7896134305132256542774) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448525) (lf 91268123033638) (lf 14027448525) (lf 14027448525)) (node (lf 136905641238745) (lf 9076680866765797359628) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972865490711134344) (lf 1135026961187029027) (lf 1098962979259252762) (lf 972865490711134344)) (node (lf 12416639157) (lf 9150566958536455831630) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 141303753949302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 945846091231412260) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 7526983236581629083676) (lf 801732001324744742) (lf 29140078370853)) (node (lf 12819226783) (lf 1157532865769537548) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 9076491713382424199176) (lf 6376054863) (lf 6376054863)) (node (lf 3162419) (lf 801723200399654932) (lf 3162419) (lf 3162419))) (node (node (lf 11068316686594672459788) (lf 9371765736944066543656) (lf 1098976173801504818) (lf 11068316686594672459788)) (node (lf 128107132035271) (lf 725164212468531222) (lf 128107132035271) (lf 128107132035271)) (node (lf 1639378441399271468) (lf 78074721697804) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3490145) (lf 115456908869652) (lf 3490145) (lf 3490145)))) (node (node (node (lf 113811198713999) (lf 981877083783626787) (lf 9076536759274302636058) (lf 113811198713999)) (node (lf 1098981675319574692) (lf 9372062982216054931510) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 120410953392339) (lf 141299190431794) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732084845) (lf 76973196804108) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 102265185861787) (lf 7600761199080276983824) (lf 9002758795676143108132) (lf 102265185861787)) (node (lf 11585104751533025091610) (lf 9298276023513268551766) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384921) (lf 693632417067646984) (lf 14564384921) (lf 14564384921)) (node (lf 3195157) (lf 91268995563558) (lf 3195157) (lf 3195157))) (node (node (lf 1324087980348203042) (lf 7379535384781250838556) (lf 8560235097389424853030) (lf 1324087980348203042)) (node (lf 1548465) (lf 141297580097562) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 7748380183268449107976) (lf 778333) (lf 778333)) (node (lf 3375425) (lf 84669777526804) (lf 3375425) (lf 3375425))) (node (node (lf 11142328850567662002214) (lf 8855419032465845207080) (lf 1044943972449714246) (lf 11142328850567662002214)) (node (lf 5302231051) (lf 747686059164614682) (lf 5302231051) (lf 5302231051)) (node (lf 140753663295664) (lf 6124994649384040972300) (lf 140753663295664) (lf 140753663295664)) (node (lf 3211631) (lf 7748326147769501958166) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1630359) (lf 3449251) (lf 7305658333195195957270) (lf 1630359)) (node (lf 11879702697) (lf 9150485876150976970798) (lf 11879702697) (lf 11879702697)) (node (lf 120960037978252) (lf 747687700647411745) (lf 120960037978252) (lf 120960037978252)) (node (lf 2023543) (lf 7231862344203410636812) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 927843783054671907) (lf 801725404254978074) (lf 46731190542357)) (node (lf 101717107957927) (lf 9150666026733141884986) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 1107994370789785670) (lf 134704470319301) (lf 134704470319301)) (node (lf 140754603131102) (lf 738672811790598166) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 52228882915351) (lf 6198817661073102192664) (lf 8560181053094384680996) (lf 52228882915351)) (node (lf 12685107381) (lf 693629111620550664) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867162) (lf 945830694041583624) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3359007) (lf 108861181493318) (lf 3359007) (lf 3359007))) (node (node (lf 101716168335525) (lf 6862963501421172195358) (lf 7748515314347014651954) (lf 101716168335525)) (node (lf 14228717765) (lf 17248141422) (lf 14228717765) (lf 14228717765)) (node (lf 2105553) (lf 7748524298456525225992) (lf 2105553) (lf 2105553)) (node (lf 3457353) (lf 882803388063301652) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110512261243017) (lf 3408255) (lf 7305793441184017317910) (lf 110512261243017)) (node (lf 102266796671155) (lf 8043618184630142189620) (lf 102266796671155) (lf 102266796671155)) (node (lf 122059683840142) (lf 1157532867514368038) (lf 122059683840142) (lf 122059683840142)) (node (lf 136356019486902) (lf 7748434228663000907788) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 12282175639) (lf 981897974504865827) (lf 8560235090792355086362) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 8855419052257054507084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 141302814425192) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 891797398144729114) (lf 3195139) (lf 3195139))) (node (node (lf 270367) (lf 9371864807339775852568) (lf 1107975676206366756) (lf 270367)) (node (lf 4228309023) (lf 1107974028146950152) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 9076473698983914684424) (lf 16980353243) (lf 16980353243)) (node (lf 3506473) (lf 134149948997740) (lf 3506473) (lf 3506473))) (node (node (lf 8560118009301034123400) (lf 8855419026968287068190) (lf 945853785665323058) (lf 8560118009301034123400)) (node (lf 57729259987013) (lf 107760797122580) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 74774978871304) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293523) (lf 945864778902454292) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112711552868493) (lf 918820090991108124) (lf 9076843001849941131286) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 9371873831031705026614) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432137) (lf 1157560355305472038) (lf 14027432137) (lf 14027432137)) (node (lf 9445854497302812229816) (lf 891789699281633292) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269787) (lf 1135043453861691427) (lf 1107970178648227866) (lf 1269787)) (node (lf 12416622761) (lf 9298239990318203011150) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 5682227753418909384712) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 1098968478562287652) (lf 3178761) (lf 3178761))) (node (node (lf 1315079681179164706) (lf 8855148809891132719132) (lf 882796793678037030) (lf 1315079681179164706)) (node (lf 516145) (lf 88520082161676) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 7231862342004387381256) (lf 6375989279) (lf 6375989279)) (node (lf 3326259) (lf 1044917583901540372) (lf 3326259) (lf 3326259))) (node (node (lf 11879686309) (lf 9150422822457658785832) (lf 945863681135755332) (lf 11879686309)) (node (lf 114912455598217) (lf 882787994900373526) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438094895) (lf 78074721812492) (lf 69826438094895) (lf 69826438094895)) (node (lf 3195235) (lf 134148204101652) (lf 3195235) (lf 3195235)))) (node (node (node (lf 113811198828687) (lf 981879282806915107) (lf 7305658335394219212826) (lf 113811198828687)) (node (lf 31339772796951) (lf 8043699252721969889338) (lf 31339772796951) (lf 31339772796951)) (node (lf 14631485651) (lf 141299190546482) (lf 14631485651) (lf 14631485651)) (node (lf 114852675792889672121417788) (lf 1107962482066833420) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 119859250970779) (lf 7895918111459421437968) (lf 7305712384087305895972) (lf 119859250970779)) (node (lf 12819325107) (lf 9372026973210245202010) (lf 12819325107) (lf 12819325107)) (node (lf 16711885001) (lf 882783601417551880) (lf 16711885001) (lf 16711885001)) (node (lf 3326229) (lf 1044932979615137842) (lf 3326229) (lf 3326229))) (node (node (lf 12282355879) (lf 9297996768450533867548) (lf 945847189400862758) (lf 12282355879)) (node (lf 1515681) (lf 91268994875425) (lf 1515681) (lf 1515681)) (node (lf 1056857) (lf 747672313121783816) (lf 1056857) (lf 1056857)) (node (lf 3506497) (lf 747687700647411732) (lf 3506497) (lf 3506497))) (node (node (lf 12819226791) (lf 9372062974519473537064) (lf 1044950569519480914) (lf 12819226791)) (node (lf 181424653697034) (lf 882794047985975322) (lf 181424653697034) (lf 181424653697034)) (node (lf 68727597867061) (lf 7748308127873434304524) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408241) (lf 9002704744784033169430) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 22541666230281) (lf 3187075) (lf 9002758787979561713686) (lf 22541666230281)) (node (lf 11879686289) (lf 9150512897748741242926) (lf 11879686289) (lf 11879686289)) (node (lf 6375989319) (lf 891802896977936420) (lf 6375989319) (lf 6375989319)) (node (lf 69826975031351) (lf 738667312084975628) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1243039678521868309) (lf 1135009369000722467) (lf 882790196608270362) (lf 1243039678521868309)) (node (lf 105015642841255) (lf 9371864833728054919240) (lf 105015642841255) (lf 105015642841255)) (node (lf 990910679573217476) (lf 141301337915474) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153061708849987774) (lf 891795199121473558) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 86441664369572614550798358) (lf 6715371531134182948888) (lf 9076689887159191650340) (lf 86441664369572614550798358)) (node (lf 12685058221) (lf 747686057956655112) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 1098953083653881864) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 108861181608006) (lf 3195173) (lf 3195173))) (node (node (lf 128105521160359) (lf 8043600158137004769310) (lf 9002893911361545863218) (lf 128105521160359)) (node (lf 1468220762757857351) (lf 141303754113142) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1908841) (lf 9002902895471056437256) (lf 1908841) (lf 1908841)) (node (lf 3244363) (lf 97863783038996) (lf 3244363) (lf 3244363)))) (node (node (node (lf 221195) (lf 918813493921341456) (lf 882787997719232534) (lf 221195)) (node (lf 12483739827) (lf 9372026952319524274228) (lf 12483739827) (lf 12483739827)) (node (lf 7583965263) (lf 1157533967026012198) (lf 7583965263) (lf 7583965263)) (node (lf 66528440393833) (lf 9076599801972504543244) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429905047) (lf 1135023662652096547) (lf 9076743924857162055706) (lf 14429905047)) (node (lf 3825655833) (lf 9372062994310682837068) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 10805526636) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260675) (lf 84671925698586) (lf 3260675) (lf 3260675))) (node (node (lf 1319071) (lf 8855419023669752184856) (lf 7231925408891845099558) (lf 1319071)) (node (lf 8523341855) (lf 141296639574028) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 6567734519353361776648) (lf 14832803997) (lf 14832803997)) (node (lf 3440941) (lf 135249460641902) (lf 3440941) (lf 3440941))) (node (node (lf 1532077) (lf 9372026940224896368670) (lf 1044932977467654194) (lf 1532077)) (node (lf 57729259986953) (lf 141302814277652) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355079848104) (lf 693632417336082444) (lf 136355079848104) (lf 136355079848104)) (node (lf 3359063) (lf 1098987168514752532) (lf 3359063) (lf 3359063)))) (node (node (node (lf 112161729937549) (lf 1134992876326117404) (lf 6567779565245240213530) (lf 112161729937549)) (node (lf 134702859460787) (lf 9150548930943806783542) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027399313) (lf 141298385240102) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979451) (lf 891789700221157388) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50029725442059) (lf 5829855753602429288464) (lf 1107970178916728858) (lf 50029725442059)) (node (lf 16711622825) (lf 9372026969911710318676) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 7231754255613330292744) (lf 8120901717) (lf 8120901717)) (node (lf 3178765) (lf 882796795959738406) (lf 3178765) (lf 3178765))) (node (node (lf 11544101029) (lf 6862945485923151052828) (lf 882796794617561126) (lf 11544101029)) (node (lf 1056817) (lf 88520082276364) (lf 1056817) (lf 1056817)) (node (lf 17114587355) (lf 738665112927502344) (lf 17114587355) (lf 17114587355)) (node (lf 3408183) (lf 738675003700232212) (lf 3408183) (lf 3408183))) (node (node (lf 12684992653) (lf 9371846801737359360040) (lf 107760327688260) (lf 12684992653)) (node (lf 128107132035209) (lf 1157552657650221078) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648386740299874350) (lf 747674506507747340) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3342691) (lf 8188182548) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10035389090458612408332) (lf 963865983540641827) (lf 747682207921127450) (lf 10035389090458612408332)) (node (lf 34638307680295) (lf 8043708259921224646714) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995625029) (lf 1157552660737228868) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153060609204125884) (lf 91268994875412) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 51129237069845) (lf 8043555114444149587984) (lf 801730901007810596) (lf 51129237069845)) (node (lf 855787295844221082) (lf 9372081028500401651824) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241869907) (lf 78074453262344) (lf 6241869907) (lf 6241869907)) (node (lf 3326231) (lf 1107983374398439474) (lf 3326231) (lf 3326231))) (node (node (lf 31338833174565) (lf 9371864809538799108124) (lf 1044926381203193894) (lf 31338833174565)) (node (lf 2105505) (lf 97866064740385) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 8560090965708674318344) (lf 1827037) (lf 1827037)) (node (lf 3195205) (lf 90167335747604) (lf 3195205) (lf 3195205))) (node (node (lf 1450033) (lf 7527172396562072010796) (lf 115456103776338) (lf 1450033)) (node (lf 6241755205) (lf 1157540563290570778) (lf 6241755205) (lf 6241755205)) (node (lf 1675405039931916340) (lf 9002686724887965515788) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3506545) (lf 6567779563046216957974) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 1237129) (lf 3211639) (lf 738672809508896790) (lf 1237129)) (node (lf 3288703017) (lf 8043744281021662281772) (lf 3288703017) (lf 3288703017)) (node (lf 100344827939109294114897932) (lf 141297579819034) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905641074869) (lf 7748326142271943819276) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697059469) (lf 981883680853491747) (lf 7305712378589747757082) (lf 114908697059469)) (node (lf 34638307581975) (lf 8043744288718243676218) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135158293) (lf 1157540566243360838) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827243728959) (lf 127552879132692) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 121506572230797) (lf 9372026932528314974224) (lf 8560172045895129923620) (lf 121506572230797)) (node (lf 8389107771) (lf 1157502079175065608) (lf 8389107771) (lf 8389107771)) (node (lf 6107586587) (lf 675614712372822024) (lf 6107586587) (lf 6107586587)) (node (lf 3522841) (lf 107761669865540) (lf 3522841) (lf 3522841))) (node (node (lf 57727112241161) (lf 9298140883638609985564) (lf 1098969576329035814) (lf 57727112241161)) (node (lf 178125984563269) (lf 108862456840262) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810649) (lf 801715508650328072) (lf 1810649) (lf 1810649)) (node (lf 3162439) (lf 945847186716147732) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188989886728896521) (lf 3391869) (lf 7748434234160559046678) (lf 1188989886728896521)) (node (lf 1466419) (lf 8855419035764380090414) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 1157552658589745188) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672215) (lf 7748380185467472363532) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47830836387863) (lf 927853678659469347) (lf 7748524308352129875994) (lf 47830836387863)) (node (lf 135801968418967) (lf 9150548940839411433544) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 115459526443090) (lf 65426915254343) (lf 65426915254343)) (node (lf 1056881) (lf 1098960781980893206) (lf 1056881) (lf 1056881))) (node (node (lf 122606218076303) (lf 9297915701458217795608) (lf 9002956954059747770404) (lf 122606218076303)) (node (lf 16980091037) (lf 1157533965012746248) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 6124994647185017716744) (lf 8389369941) (lf 8389369941)) (node (lf 3211559) (lf 115458251374674) (lf 3211559) (lf 3211559))) (node (node (lf 128105521160357) (lf 9371783745845017919518) (lf 891810590002561074) (lf 128105521160357)) (node (lf 13893181639) (lf 141297310679060) (lf 13893181639) (lf 13893181639)) (node (lf 1621361844068098120) (lf 945830695921139720) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3457357) (lf 891820483057057812) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42334217707533) (lf 702645107102547992) (lf 891795196839772182) (lf 42334217707533)) (node (lf 64324987412501) (lf 9150485880549023481910) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965257) (lf 1044926383820439590) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554793) (lf 882782500026875916) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107210760) (lf 1144031961552699427) (lf 9076843004048964386842) (lf 84628054252200188107210760)) (node (lf 3825541145) (lf 9298122896727891165262) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164759) (lf 17247977582) (lf 135804116164759) (lf 135804116164759)) (node (lf 3350935) (lf 801730903155294244) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 6715326497336932417564) (lf 801732000519438374) (lf 319523)) (node (lf 12819292335) (lf 801729253753634828) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 693629116653715464) (lf 6376087639) (lf 6376087639)) (node (lf 3440943) (lf 693636807732150292) (lf 3440943) (lf 3440943))) (node (node (lf 59927477723173) (lf 7896026211044618059816) (lf 1098976173398802482) (lf 59927477723173)) (node (lf 119310502125765) (lf 135250735710228) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792233005) (lf 891790800940744716) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408225) (lf 115456103563284) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11745239183) (lf 1144001175226703902) (lf 738675008532152346) (lf 11745239183)) (node (lf 9002857885867424759972) (lf 9371927874227233570870) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 185823237144659) (lf 945853786940391474) (lf 185823237144659) (lf 185823237144659)) (node (lf 1702428837122097210) (lf 9076743917160580661260) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 120407194837147) (lf 6198808649475800924176) (lf 8560036937906308562980) (lf 120407194837147)) (node (lf 67623924949019) (lf 9371927891819419615318) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 9002641686692668473352) (lf 14564384981) (lf 14564384981)) (node (lf 3490065) (lf 91268995465254) (lf 3490065) (lf 3490065))) (node (node (lf 10846928735012546469922) (lf 7896026204447548293148) (lf 9002902911963730853926) (lf 10846928735012546469922)) (node (lf 1564833) (lf 88520753528854) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 6567788562548890320904) (lf 17114587343) (lf 17114587343)) (node (lf 3391803) (lf 945840589646282772) (lf 3391803) (lf 3391803))) (node (node (lf 61026184060967) (lf 8043744278822639026216) (lf 9002956972751445442630) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 1157560354231730198) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 111225898279994892218925104) (lf 76974001389580) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3178861) (lf 6567734527049943171094) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1368207) (lf 3375481) (lf 738672810448420886) (lf 1368207)) (node (lf 7583703081) (lf 7896026214343152943150) (lf 7583703081) (lf 7583703081)) (node (lf 990906280989720716) (lf 1107974029354909722) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136355885252788) (lf 693631316616495116) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 7674638256168252850312) (lf 1135007169977434147) (lf 801725403449671706) (lf 7674638256168252850312)) (node (lf 93696104730989123407855654) (lf 9150566947541339553850) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771155) (lf 141300532609094) (lf 134704738771155) (lf 134704738771155)) (node (lf 115457138711704186097745982) (lf 135249460641812) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 990895282853224588) (lf 6862891440528599253016) (lf 9076680879959936892964) (lf 990895282853224588)) (node (lf 4094009373) (lf 141296774742024) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 801715503818244104) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391773) (lf 107761669980228) (lf 3391773) (lf 3391773))) (node (node (lf 89464347826477860678582280) (lf 6715371534432717832222) (lf 1098969576731738150) (lf 89464347826477860678582280)) (node (lf 116561924391109) (lf 141302814589032) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 882780301003620360) (lf 1777873) (lf 1777873)) (node (lf 3293511) (lf 1098969576328445972) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11342651529) (lf 3539325) (lf 9002812831175090257942) (lf 11342651529)) (node (lf 1378133375302656034) (lf 9372062977818008420398) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 114363102445710) (lf 882796790993436705) (lf 114363102445710) (lf 114363102445710)) (node (lf 139654621749462) (lf 747674512145039372) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 1252047979033067543) (lf 1135019264605519907) (lf 9002902905366661087258) (lf 1252047979033067543)) (node (lf 7010591510958326464662) (lf 9372062992111659581512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 1157559260223012968) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105585) (lf 747682210068611098) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843104910) (lf 7600896311467144855576) (lf 90167336337444) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 141296371859464) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 7748308125674411048968) (lf 8389369885) (lf 8389369885)) (node (lf 3375401) (lf 1108013061212389480) (lf 3375401) (lf 3375401))) (node (node (lf 8560118009301034123428) (lf 8043708244528061857822) (lf 891810590942085170) (lf 8560118009301034123428)) (node (lf 1646665) (lf 97859890585620) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 1044909887723470856) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195219) (lf 1098986069003108372) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9887797121271134789642) (lf 954846689523687448) (lf 945838392502534166) (lf 9887797121271134789642)) (node (lf 93089501971846011145191444) (lf 8855364996966898057270) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027448521) (lf 141298385125414) (lf 14027448521) (lf 14027448521)) (node (lf 136905641238713) (lf 882782500966400012) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 972878685320454294) (lf 1144034160575987747) (lf 1107970178648211482) (lf 972878685320454294)) (node (lf 12416639145) (lf 9298140911126400680014) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 639588122027458568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 1044925283033743396) (lf 3514795) (lf 3514795))) (node (node (lf 10773132750418941878306) (lf 7822131141761518780444) (lf 7305793449980110340134) (lf 10773132750418941878306)) (node (lf 17114325167) (lf 891801246301208588) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 693629117593239560) (lf 8523604055) (lf 8523604055)) (node (lf 3195187) (lf 882787994900283412) (lf 3195187) (lf 3195187))) (node (node (lf 11068532865974057410596) (lf 7379535391378320605224) (lf 1107983373056262194) (lf 11068532865974057410596)) (node (lf 128107668906183) (lf 747686058896179222) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826572574799) (lf 78074721714188) (lf 69826572574799) (lf 69826572574799)) (node (lf 3514795) (lf 127550597431316) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11745353871) (lf 1080956277062172707) (lf 738675009471676442) (lf 11745353871)) (node (lf 1098981675520925860) (lf 9372080996614564446262) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119861130461395) (lf 141299190448178) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727329366109) (lf 1098955282677858316) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 119857371906203) (lf 8043483056850111528976) (lf 9076545771971115532324) (lf 119857371906203)) (node (lf 12685107379) (lf 9372081014206750490710) (lf 12685107379) (lf 12685107379)) (node (lf 14564368585) (lf 738668413341433864) (lf 14564368585) (lf 14564368585)) (node (lf 3227925) (lf 882803393029505074) (lf 3227925) (lf 3227925))) (node (node (lf 100617059377319) (lf 8043618171436002656284) (lf 945847188461338662) (lf 100617059377319)) (node (lf 1548449) (lf 90169483231265) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 747672312182259720) (lf 778329) (lf 778329)) (node (lf 3408193) (lf 1098962979258581012) (lf 3408193) (lf 3408193))) (node (node (lf 1360147564766560303) (lf 9150566937645734903848) (lf 1098987168515063878) (lf 1360147564766560303)) (node (lf 6107537419) (lf 801725399423000602) (lf 6107537419) (lf 6107537419)) (node (lf 1153054011328954544) (lf 6567716507153875517452) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3244399) (lf 8559982887014198624278) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1630375) (lf 3473785) (lf 7748380190965030502422) (lf 1630375)) (node (lf 11879702673) (lf 9371864819434403758126) (lf 11879702673) (lf 11879702673)) (node (lf 990906280989720716) (lf 747687708901818404) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69827109511255) (lf 7305649320498383061004) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46732801155093) (lf 963872580610506787) (lf 7305793443383040573466) (lf 46732801155093)) (node (lf 101717107957911) (lf 9372026955618059157562) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 1157560357452955718) (lf 134704738771141) (lf 134704738771141)) (node (lf 140754603131070) (lf 747680011045355542) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 52231030431771) (lf 6862900447727854010392) (lf 891802893421166628) (lf 52231030431771)) (node (lf 12685107373) (lf 725164211529007112) (lf 12685107373) (lf 12685107373)) (node (lf 122060556427418) (lf 1044909887320129544) (lf 122060556427418) (lf 122060556427418)) (node (lf 3490079) (lf 108861181509702) (lf 3490079) (lf 3490079))) (node (node (lf 92919941079177) (lf 8043555122140730982430) (lf 8560172053591711318066) (lf 92919941079177)) (node (lf 14228750533) (lf 134151224279156) (lf 14228750533) (lf 14228750533)) (node (lf 1712289) (lf 8560181037701221892104) (lf 1712289) (lf 1712289)) (node (lf 3539273) (lf 891810587452260372) (lf 3539273) (lf 3539273)))) (node (node (node (lf 900812294652559497) (lf 3473791) (lf 7748515298953851863062) (lf 900812294652559497)) (node (lf 102266796671155) (lf 9371864822732938641460) (lf 102266796671155) (lf 102266796671155)) (node (lf 1712209) (lf 891803990382395425) (lf 1712209) (lf 1712209)) (node (lf 1144050661371592886) (lf 801717706734059532) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118209782161559) (lf 1080977167783411747) (lf 945840591391571994) (lf 118209782161559)) (node (lf 1515577) (lf 9298140910026889052236) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 17247879276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3219847) (lf 945840593673273370) (lf 3219847) (lf 3219847))) (node (node (lf 270365) (lf 9298086838244058185752) (lf 90168141660196) (lf 270365)) (node (lf 8523341879) (lf 88519813840904) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 675614719083724808) (lf 14832853149) (lf 14832853149)) (node (lf 3522857) (lf 135249460641900) (lf 3522857) (lf 3522857))) (node (node (lf 8560118009301034107016) (lf 9150566932148176764958) (lf 9002956961756329164850) (lf 8560118009301034107016)) (node (lf 40136939708425) (lf 141300398063636) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549880520) (lf 1107960283312078856) (lf 136355549880520) (lf 136355549880520)) (node (lf 3342675) (lf 1044943972181000212) (lf 3342675) (lf 3342675)))) (node (node (node (lf 112711552966797) (lf 927827290380066844) (lf 82470754942998) (lf 112711552966797)) (node (lf 101716973740197) (lf 9371900852629469298742) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948557) (lf 91267652698145) (lf 16174948557) (lf 16174948557)) (node (lf 9445854497302006923448) (lf 891789699415851020) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 32437673631771) (lf 1144050653250650147) (lf 84670583521306) (lf 32437673631771)) (node (lf 12416622745) (lf 9372026966613175435342) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 6051162634893771505672) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 1107975677817045028) (lf 3211529) (lf 3211529))) (node (node (lf 1315079681447600162) (lf 9150296715071022415900) (lf 882796793812254758) (lf 1315079681447600162)) (node (lf 516129) (lf 141296640294924) (lf 516129) (lf 516129)) (node (lf 8523603999) (lf 7305649318299359805448) (lf 8523603999) (lf 8523603999)) (node (lf 3391797) (lf 82470754238484) (lf 3391797) (lf 3391797))) (node (node (lf 11879686285) (lf 7600959370658021179432) (lf 9002956971651933814852) (lf 11879686285)) (node (lf 128107668906181) (lf 882787998994300950) (lf 128107668906181) (lf 128107668906181)) (node (lf 1648386740367253582) (lf 675616911396077580) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3228003) (lf 135247849947156) (lf 3228003) (lf 3228003)))) (node (node (node (lf 927837191354318991) (lf 1080958476085461027) (lf 7748380193164053757978) (lf 927837191354318991)) (node (lf 65424767508531) (lf 9298077849736501100602) (lf 65424767508531) (lf 65424767508531)) (node (lf 1744981) (lf 891820489163980868) (lf 1744981) (lf 1744981)) (node (lf 114852675792886373586534460) (lf 82472901722132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 8043492064049366286352) (lf 7748434241857140441124) (lf 1286173)) (node (lf 105015911276699) (lf 9372063002007264231514) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564270233) (lf 891790800672309256) (lf 14564270233) (lf 14564270233)) (node (lf 3211543) (lf 97866065215538) (lf 3211543) (lf 3211543))) (node (node (lf 100067236446375) (lf 9371783744745506291740) (lf 1044926380263669798) (lf 100067236446375)) (node (lf 2105529) (lf 91270270795814) (lf 2105529) (lf 2105529)) (node (lf 729121) (lf 7231925392399170682888) (lf 729121) (lf 729121)) (node (lf 3522881) (lf 882795691481792532) (lf 3522881) (lf 3522881))) (node (node (lf 11745419407) (lf 9372080988917983051816) (lf 1044950569653698642) (lf 11745419407)) (node (lf 181425459003402) (lf 891801247240732698) (lf 181425459003402) (lf 181425459003402)) (node (lf 66528305913909) (lf 8559964867118130970636) (lf 66528305913909) (lf 66528305913909)) (node (lf 3441009) (lf 9076491721079005593622) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 40133852274697) (lf 3219847) (lf 9076545764274534137878) (lf 40133852274697)) (node (lf 16174686381) (lf 9371873826633658515502) (lf 16174686381) (lf 16174686381)) (node (lf 7449731143) (lf 891802894830452772) (lf 7449731143) (lf 7449731143)) (node (lf 1684415537923154006) (lf 9002749775282748817420) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1243039680132481045) (lf 1144016568389681187) (lf 882790196742488090) (lf 1243039680132481045)) (node (lf 105015642841239) (lf 8855365006862502707272) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269854716114) (lf 141301337931858) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2105473) (lf 945838394650017814) (lf 2105473) (lf 2105473))) (node (node (lf 10551960982613844549658) (lf 7379454317788934766616) (lf 891802894360690724) (lf 10551960982613844549658)) (node (lf 12685058205) (lf 1157516372826439688) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 1107960283042840584) (lf 6241869909) (lf 6241869909)) (node (lf 3227941) (lf 1044950571801182290) (lf 3227941) (lf 3227941))) (node (node (lf 128104447402121) (lf 9371765731446508404766) (lf 9076680887656518287410) (lf 128104447402121)) (node (lf 179225630408775) (lf 9530458145) (lf 179225630408775) (lf 179225630408775)) (node (lf 66528037642313) (lf 9076689871766028861448) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260747) (lf 97863917256724) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1155085) (lf 927820693310300176) (lf 9002893895968383074326) (lf 1155085)) (node (lf 1482805) (lf 9372080995515052818484) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 945847186716147745) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950943320) (lf 801717707673583628) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 963870386419859607) (lf 981902372551442467) (lf 945840592331096090) (lf 963870386419859607)) (node (lf 8120639543) (lf 9372081008709192351820) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068499) (lf 17247977580) (lf 135804653068499) (lf 135804653068499)) (node (lf 3285391) (lf 1098962981004148762) (lf 3285391) (lf 3285391))) (node (node (lf 1319069) (lf 9372026936926361485336) (lf 7305712385186817523750) (lf 1319069)) (node (lf 12819325111) (lf 725162012774154252) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 7231817306008113594376) (lf 16980353229) (lf 16980353229)) (node (lf 3457325) (lf 9530458222) (lf 3457325) (lf 3457325))) (node (node (lf 1532079) (lf 7379481348182792060968) (lf 9003056040948131495986) (lf 1532079)) (node (lf 57729259970569) (lf 17247862804) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621220008) (lf 738668413609869324) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3424599) (lf 1107994367903711252) (lf 3424599) (lf 3424599)))) (node (node (node (lf 918828892453732493) (lf 1144000075715076124) (lf 7231862351899992031258) (lf 918828892453732493)) (node (lf 134702322573477) (lf 9298122883533751631926) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948497) (lf 882803394304573490) (lf 16174948497) (lf 16174948497)) (node (lf 68727731871803) (lf 8560235083095773691916) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738724379) (lf 6862873421732043227152) (lf 6567788577942053109796) (lf 50031738724379)) (node (lf 16711622809) (lf 9372081013107238862932) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 7305541231908302716936) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 891803995214495782) (lf 3326221) (lf 3326221))) (node (node (lf 12080971941) (lf 8043537106642709839900) (lf 7748524314949199642662) (lf 12080971941)) (node (lf 96718788214909369626001440) (lf 141296640409612) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 738665113061720072) (lf 14967070879) (lf 14967070879)) (node (lf 3424567) (lf 747682203089190932) (lf 3424567) (lf 3424567))) (node (node (lf 97318390243469) (lf 9371864816135868874792) (lf 1098986069003452484) (lf 97318390243469)) (node (lf 128107668906121) (lf 88520753250326) (lf 128107668906121) (lf 128107668906121)) (node (lf 1974385) (lf 801717702841499660) (lf 1974385) (lf 1974385)) (node (lf 3178857) (lf 134148606820372) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10035389090458612408328) (lf 981880382318559267) (lf 9002758790178584969242) (lf 10035389090458612408328)) (node (lf 65425170161715) (lf 8855364999165921312826) (lf 65425170161715) (lf 65425170161715)) (node (lf 64327672045651) (lf 141300398391364) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754468700348) (lf 97866064740372) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 85837127663781805736280084) (lf 9371765723749927010320) (lf 9076599815166644076580) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 9372081032898448162936) (lf 1548349) (lf 1548349)) (node (lf 8255152219) (lf 78074453278728) (lf 8255152219) (lf 8255152219)) (node (lf 3408153) (lf 97866065330226) (lf 3408153) (lf 3408153))) (node (node (lf 22542605918217) (lf 8043735265026314502172) (lf 91266847965222) (lf 22542605918217)) (node (lf 9445588753034933305504) (lf 97867340562482) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 801715507710803976) (lf 1827033) (lf 1827033)) (node (lf 3227973) (lf 1107975676205760532) (lf 3227973) (lf 3227973))) (node (node (lf 3288719405) (lf 8043699245025388494892) (lf 1098993765987549266) (lf 3288719405)) (node (lf 7315497029) (lf 1044919782924886042) (lf 7315497029) (lf 7315497029)) (node (lf 1675407238955171892) (lf 9076473701182937939980) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3539313) (lf 7231862349700968775702) (lf 3539313) (lf 3539313)))))))
set_option maxRecDepth 524288 in
private def p33592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x303635486af14d61ab453685a1139a1aac1bd837103c630340ac8612a61b1aac3548a6f0d5a29b452b85f30d5e29ac1bd837116ae2d6c2e1861313f205640f1530b8d521abc535844b0d5a29b427281390d5629bc01f80810dc21b8c37286c90d961b34387873b0e021dcc3e580c7023225ac02b89f90b860c440e8411981461aac3548a6f0d3e160c1be83690a5e0c4c2bd810106be046406a812d133d0f4635486af14d61aac53785950b160f442e08a4b26264c2c986840ca6271aa43568a6d0b220df41bb82cb26324bb2985c6a90d5a29b452b86ab14de17cc985860b16654c2e35486ad14da295c26e86ab14de17cc34f8645102e1b3439988130d961b8c3578a6b07a2170452585c313f216542c5837b06e24c4426b841703c60f6c0a58caf0322184c0ac89cc89af00fc02a88ff02764c2a1e8c6a90d5a29b43578a6b0d5629bc34f8b2f19560f441ed931126261fdc36588132632135c52b85f309ba191226bc6a90d5a29b4597931919560f441ed8c7f191e0ebc23b931709ae0e841c4931ba45a1e1a98cc2c90596273401a892ca62f2cbc65583d107b61aa43578a6b26224c4c3fb86cb10261ab4536869f0b22162c32293158be21282989c6a90d5e29ac34f85950b16160c2f38443087a112c5258a5511fe105c0418432a623083c10889cd006623fa987c59106fa0ddc069530d8d521abc53586ab14de0e3452585c1165e0f6c655530b88960202984c30d0ced4c1e4b58057021d4c16189852f0c8a19dc981c811260320a441352ff8d8e23fc00e92ed81a624b2363c59506fa0dec02a8090829f309c63e86c7029d31c639187838f861e0a392d2ff14651b1e39286c7071530a62fa8c7125da30a2606c6ab0d5229bc3568a6d14ae17cc60652ff82b209ba383c6d10e0d299e65a86a90b16160c2888c9b0a0a299a5e4cbc90c7a2ef297ec38725f7166c3bd92f9903a1f4a606c6a906e2162c1be810f12d62d6c5e280f9181a0ddc97a892d012628cc13492f785f608f297ac59106fa0ddc067800701a54bce2c5837d06e2043a978c2fb04694bbe1b8836905f94bb61218bc4a5d7326420f8cc68d7b000c3d987f10d791b5640e86d4a51f498c0b6472d8e5a4a3c1d052e98502495a973c24d02ad4b9610d815903594b8e26b86a5057e0ccc30d835f0c864b869658770a5b3115496c52df827e042a961c57b2586122a96dc57b25b61a3296ec57b254e4b6e41887c4a5b30e341f152cf8ab64b4c96745ef8d5e116c2f74b4d96962d341bf52d78b0616141bf52d58d5e17ba969c5310a660e5a3b7c76f06bd4b462f085daa59f113c9678598a5834b041af52cf878e10b2966c6d10fa14b2e3658812a59315ec38788290f8d4b1e1af81cd0ede4b16414873aa5871f1c41487b88f9b1b3c3e6857a8f5314ac2e381d3080e1d043e787a8a5831db4418c83310611bde40f86f6a57f141c89552bd90521d5a95dc1b5002e0fa295cc35f0eae20a43b7470990121c2295bc5b50cb14ad60a092ab0b220dfa388c10304aa1c443acc8150eb14ace0ac831d04cd4ac618e821b06fd032e0a080ca825304f409446818a7e1a02957c13d02822452956c14109ee0342955c14101a14aa609e834302511ec63ce87b08e17199c38588258f8620923b2c8330ec91a4635085530d214a9e3508690a54b20a43fa52a38f624a864048820a53f0f241d6529d83b601623dec8330f791f9e40e87e6a5371acc3f385c8a533498c0b452978d6e285e3ea859a8e531ca437cc7f10df1275635786ab0d522b6c2e88ad493a71abc35586a9146228b42e08a16939f1abc35689d5139e167c4e952958f861e3a942c6af0d5a4a12363c6c70f094a4e363872ca5231cb41d1928f8d8e1e4292bc14724ae05b2946c1470d5e1ab42db85b9075e05e41cf816925171e3c3e1872aa5131d4435f92878d7a000a534c6af0d5a168c2d28a68a50b168c2d28ae8a50712ac940c3a308d649fe3c4881f0f5d1e76404879ca4fb00e493dc38b24f31dec35986b18d62000a927c147249d49de3638724a4eb48b43d6404f8072013a914c0032452055a375c81d0dd549ce0bc815ca4e317542e88a4ea4df0a0c2559260a4db167c65647b58f861ed2934d2690b3549ae2cd846924d31f64933c7f10f6549961e485b682cf059c931c59b0e4e207c3ea526188d608c492fc7b50f861d4a92ec18102d5496e661841f192d48fe2cd923f0461496635686a906ee0da43178631098e0aba92bc7270d6e1d3c118525581f20282929c22d0e9e1adc393816aa4a30a045f3524f850608c2926c7d90b35492e40e871aa48f491c91f859aa493051c35d5247848a08ba36ec81d0db94916908879ca487091c920c59b045e48fe3ec923d8fe21d42517c61d145d48ee30d8ad8a4731ab4355825f0c1948de91983f8a46b1f0c3d046bb87ee1e7435d86b98d72000a919d2190f3948c690e879aa45f1e64916c81d0ef548ae0b69223a4461c9a361c59b0fb61b0636186c1000548a638d881d0d61013e07c804ea44f16dc2dc83db035948961d1878924471adc35ac6b5000548862cd83a3243f1f5490ec81f0f11486e6058507193d486635d92178fae166a90acad10ba22b2a909c62f054e1332908c8090fad483e40f8726a41b051c0b6520b854a18c2115c149045548260a4822ca40f16542c883a507c1) (ReplayFast.packedGroup 6 0x2afc3578abb0b22162c1be837706e21adc2cf85a1153a277c4cf8903139a04ec4b58159146e0c34087897d006a034c49a8093178617845df4035858a006c01a893509ca024c0648255257a1bfa4e9c5950b220dec1bb8031257525ae35486ad157a1abc55d86b70b3e2a742d089df133e240c3558abf0b160df41b88a010b862d5c021896a939b1aa43568abd0d5e2aec35b859f153a16844ef899f12061aac55f858b06fa0dc42fa8a3702b2280426b896a933f16541be837b006602424b5c10f12f9205e35686af0b711ade40b86a90d5a1abc2c5837d06e2043c4be85b90d521adc51b88170d562afc3578abb0b2a0df41bd81590352280404884d7120524b635786ad033216e23d9c7b3189d1ade35686ab047e183435488b10d6e166a3d9c2b10ea30a0c08c46b78faa1adc3c487270fa61acc3bd86ad0d522af43558abf0bea2c0c186881711621abc55d859506fa0dec2dc85b702f206a40cc83af0122314c481816902d608441c392e319020e841e48c92845b1d443d9822d0c36119a40bc81716a523fe97d838a91231f4c2cd48178d521abc55d86ab157e32ac2e18a01116206ec4e98cad0ba600ec2cd924507e91fe638788290dfd1fd636687f88f2b034c49a4793801e023a39bca790cbe2ae226bc0f70386170c021806316ad12c65938b23076a2cb21e8c6450786205c3fd8794829f0dec1bb80050369046635786ad0d561aa434f85910b1629bc5358a6d07a2292422384e10b3e12c40a7811913f2082c2e185e70fee1b2c3c9873709ae0f0a39bc737007e1aa497a892d07a229242ca837d06f6006c00f809111fd1cde35486af14d60f4452484470d5a29b42cf86ab14de04644fc85c30d3e082c2f387f50d921cec0a78cb90bea28cc188837706e2074c392c14b04dd0466354814f0d5e29ac3568a6d07a229242cf86ab14de0ddc1b887250bea28cc08c8a4b0b8232ac13786c78d5e1ab40ac85be89af0e0425041198d521ab453692f5125a0b2c09c83d1149213843578a6b088e1b1c39b803f00ae01544b588ff0422135c37086e30dca1b2436586cd0e1e1c043b987cb0232031a39bc6c70d521ab453686ab14de1c942fa8a3325ea24b416586af14d60f44524859f09c2111c2ca858b06f60dc420b81e30702052c0ac83c3139a1e5c10781910da21cda392c6a90d5a29b497a892d0596053c3578a6b07a229242cf84e1088e1aac537869f0b2a162c65c86450b82205c52586cd0f2a1b1c1e187250702105a363c6a925ea24b41e88a490036007c36388fe8f4b06a40ae414f8d5e1ab41e885b7029d1c9601f86a90d5e29ac3568a6d07a229242cf84e1088e1a7c165864510261b2c39281390dc625ac02888ff04220202392c03f0d521abc53586ad14da0f44524859f09c21aac537869f260a29542e088ff00aa292a0a7c5f1096211dc35486af14d61ab453683d11492167c27088910d5629bc2ca858b1956170c2e089f914961c9420b803f00aa23fc52a82c9058a27345198159029d1c9635486af14d61ab453683d11492167c258849514cd14ae2ca858b082512c61e883950d52295c2c585950d521aac53786af14d60f4452484b1081a292a258c5c1070631fa1e8c59507a2006c2c8899f07d2167453083810d521abc53584b11496110c3558a6f0b8214ac3568a6d0d3e0ddc1b89207007e101c3d287a70d921b343fa882b0bce0d64105820f0cee27e44e685f10bea1c9297fc1db00b9481e35484b114960f4400d859506fa0dec048930b11fd29861e8801b0b2216541f1899f8d521abc53586ab14de12c452585c107a2006c2c1837d06f60ddc1b88369002200541d48131256a2f84530899f014e24b2258c3d100361abc35685950b2212c4903838d0b720faa903c6a90d5e29ac25889cd07a2006c3558a6f0b220df41bb92070b864bfc4fc52078d561aa453786ad14da295c2f9930d197112c6258920719724c1c986c6ad0d56182a983c5950b164bb61c6840ca40f1aa43568a6d0d5629bc2c8858b0be217cc52b8c0d871a1282258c3d100361aa43578a6b0d5629bc2ca85910b16170c98989f90d8e23fc258841707d600fc2ce8c0d14ae481c98a8a54a40f0f4400d86a90d5a29b42c8837d06ee13949764a558d521abc535844b042204ec3568a6d0d3e2952606c6ab0d5229bc3578a6b0896084409d86ad14da1a7c2f984dd14ab191440986cb0dc601f2258c6a90d5e29ac3558a6f0b8627e498983d100361ab4536869f0b22162c1be837706e20e041c68a570be6137429384b10b3a191440886c90f72122c069892d012a4c1a258c6ab0d5229bc1c68a570d5a29b42f986af14d60f4400d85c313f20dec1bb81b702b2184c65785e119810f4635486ad14da1abc53586ab14de16542c8837b06ee0f442ce85a1139a12c459783eb036e170c2e089f9149605641c68a330c2617d459944b18d521abc53586ad14da0f442d089cd0b3a1aac537869f26224c6401a8033125a23fc09c84e508963034525852b0b824c2c01f80810dc21b8c37286e70d921b2c36686cf0f4a1c043e587fd080e031c2bd85e30702108452a920714c218cc2588cbaa6171aa43578a6b0d5629bc2e08b57008a4c5a606c6a90d5e29ac3568a6d07a216844e6803311fe00d44969319262216542c5930b082e0e349868c0d13f2010c98bd2f312d5)) (q (ReplayFast.packedGroup 6 0x2bec97a893f0596139409c86ab15fa1a7c2c5837d06ee0dc44e9859d181a0034007807115ae10fc03d8a2d00de26f42aa807306aa082450592e5147a17d404986451316203c08586d301aa295a039c6a90d5a1abc57d92f5127e0b2c2728139007e1a7c1bb836900fa1b8c36686cb066a01ca03dc6a90d5a1abc57d92f5127e0b2c2728139007e1a7c1bb8369040601f437186cd0d960ccc039c8130232190c30a82b480e33034007870513a6167435486af25ea24fc4838aeb016a1ab457d82cb09ca04e401f86ab15fa1a7c2c8807100e626f4516833904061b3403e807b0ae21114060802f02424b6438a8add0da617cc40786448d9b1aa435686af15f60b2c27281390d562bf434f83770dc61b9436586cd10261dcc322835f0bea0c4451e92e51415303635486af25ea24fc57585950b0610b435486af15ae2e5420f8b88965f0dec1b48b0182e207ea575c6af0d52160c1be8369002a004409889bd165e2bac0538b688e0b1aa4357890725ea24fc09c803f13e6007410687050f262c0436586e300f52c06106801d0d521ab43578afb0596139409c869f0b2a164438087311026031c0518b0107d216740c7864302c618545e14b0180222c3a382c6a90d5e241c4f9820d25ea24fc00e86ad15f60b2c2728139007e1aac57e869f0b2a16442c5858306fa0ddc1b88369000a001c0058009006e04c44de870501021b8c36587011026031c5e180a7014a185457581190c86190426682af0b3a17cc2fa83e115ba28f41c6846d0466016c07a810a8e0b1aa43578595160102d635486af120e02d4606843f08922b5c55683a70b2a160c21540b58d521ab43578afb25ea24fc16584e502721a7c1bd8377040608341048a2d13e6282c0b880b501922c4c382800700161b3c5d3881903b62f0c0d786150b3a190a606c6a90d5e241c3568afb25ea24fc16584e5007e1aac57e85910b160dec1bb8c290036007c00e8aad13e6274c2ce8c79035a02d4505805d18fa17c42f98c0d15b931f635586a90d5e2bf4188814b0d5a2bec97a893f0596139401f869f0c8a2044364873b039902d600d837706f61aa4357801d13e631e40d6814b003e2ab44e9859d0d5a2bec16584e50d562bf434f8c7d25ca28f42fa80b504a931f635586a90d5e2bf41bb830d147a4b9463cc00f16c930a609c80c901021c0440a86e2984f16542c8837b06ee06d41f4879297871abc35485910b060ddc1b484d1056a2bac054811896a7142c57a4b2f8d5e1aa42ca837d06f6002c1d4808f155a241c581c01f161d2c062c1843f085a2b5a3b1c81b05261b443b1475b90661d6a55ec51708e92aee1be83770b22033a55cd2c902012a7640c8a798f9e1c12536cc8b083e32b2524c3130205240e2fa93088963240c2588c79077a31f24eec6af0d5227742cf8a4893bb1abc35489dd15591ade2d086b694d715ec03e8a610f95299e38088150f91298636686e494af1c5408f4a5590661c52403c81f100d292e0a39252920712c41df89029403323c64e84ab1975099e35786ab0d52099c5008afc8f6731b465d837706d21eca524c5a513e527762d089dc946f1aac35486ad15fe1abc57e85950b220fac558859f003e2cb2519c6ad0d561aa457f861b15dd28062e28a0c93f328c42e98ada84cf1abc354826692fb0dec1bb837106d2002400992b492070edc64547938d5e1ab42df86a915f624fc4f98aad0b4a008c59645e798e6494462a42678b82171c50540358d5e1ab42ca859107c616da017c02f04ce17c426b803f0bce167401a86ad0d522af43578abb0d3e4bd449a813909ca191440986cb0dc625f43c9890313bf0844225807c92fb205c2f3402f8d521ab455e82c9005e277a133c267044e00d435486ab157e0dc42f3859d0d5a2af434f858b06fa0ddc97a826f126a28dc11d84e505960bec4fc810b012625f23c9c59506fa0dec1bb802b0f2606b24fcc5f5061a094c05ac6450eae20a4408402f8d5a1aa455e859106ee0b2c15f8935023200bc05a92aa84cf1aa43558abf006a1ab455e837706e2099c6148a36939b0f6c1c949ad871631c40aa419f8d5e1ab40cf85b889af00d435786a915761aac55f837106f6078c500899f1206135c979897c933f0dec2ca837d012225ae002808c8f2b1b4437445e7806a1ab43548abd0d5e2aec2f389df0b42309c3ca8c4902fe2cb40028b8e8f2b1ab43548abd0d5e2aec2f389df0b42003c5c746b7803a2cb22f3c03506f60ddc0e9c1b7001206ba01ac1d302ba076c01a439d873a15b690f859a83a700d401f814b0d521ab455e86ab157e1abc55d869f0ada2a74223859f03a628040ac8a370bea179c2db8cae8bcf1ab4355860c83a7082c2e1831103a6179c952873a8adb1aa42b680330d6e240a2b6c0350d521ab455e86ab157e1abc55d85950b220df41bd83770ada17d451b81591402170c59780d3177e24d4060805d17c21c46006808e8adb00d401f814b0d5a1aa455e86ab157e16441be83770d6e240c2b6897d00c214bc1898159146e0b1438880930f291c4609b87108adb16541bd837d011e00d401f814b0d521aac55f86af15761a7c2c8858b06ee0dc40288a010416170c1888b01165e074c39c873f0da61b3438a882b01a62efc0858677126a030406a856d17c2046c09189ac8d6f01e497f803582961ab43548abd0d56) (ReplayFast.packedGroup 6 0x4bd44a086ad15fe00bc1be85950b220dec1e88ab113a60fa44fb80110d6e023c48444b19562167c5c743d18d521aac97a8941088e0e043568aff059617c4017869f06fa16541bd859f07a22ef400f80c112121c445ee44478d561aa41be85950b220dec1f58a37156224242588011011d0f46223859f09c20f4226bcc8b19362f742568aee888b18cc12ac6ab0d5228cc12a8aee84cf1f3c389425581522f9a07fc0ff131225dc070895a81ff03fc4d380d9152508b6368871881ff037c06b89ba80e300bc35485e10ba6301c65f850b15a101966248cb1050631aa017c6af0d52162c1be837100ca00bc087898a805f019435486af0b2a0df41bd837706e20da403880a301fe024495a8907127e09540178045160e030459e40ff80ca16542c584d7026e1aac35486af15fa14bc18986cd01fe0404032859506fa0dec022896b120d03fe03285950b16135c35486af003614ac56e85910b1603fc2f884a100ca0fec1c9822d088a2d5a116c6a90d5e1aac57e801b0a562b742c8858b0be212841fd839300ca19b42228b5e81ff1c4c367882d0e1e1b2440886a90d5e006c2958add0ae224fc3558afd0a5e0c4c36686ad15f6139416580ff012628f403288d30d3e16542c5837b06ee0dc41b486450c8219dc2cd84130fa61f6401786b30d7e099c3bd81e302b227cc4ee85a507121b4c5ad8b4d247212545a4822d16a11b4e032858b0b2a104c222802e81ff04dc07f46cd80e2028c35786a90b16160c1be83690d9914ae03880a30d521abc2c5858306fa0da429586cd81aa04b44de80d90dc114ae35486ad0d5e2bec3558afd00e2028c189852f0b220df41bb852b09ba04dc165809501ff03243fc80fe8d9708cc17e457180e2028c55d452b819e24fa038c07104ab0194295407180e2019435786a906f60dc401781e31416099c0248b5680e301942ca858b08261b2c12a802f00ca1abc35486ab15fa01c42228b570cda2d7a222c6af0d520114016890680e31114364802f104e1c3c35586a90d5e2bf4189852f0d3e19cc33b84030d561aa43578afd062614bc09b806506e20da40808b5b01aa48e417e80711691095622286c9104e1aac35486af15fa0c4c29780650d5a2bec34f85950b162ab412a8add0be619dc1ca8417005e0e0c1338c810c26056436942558d521abc12a86d30ae228f404986cc8dc3145c57a46d38d961abc35486ad15f627742df800717b915c6365814b088a1b2439d86a90d5e05640cb81a91416053c35586a90d5e2bf418980650b2a0df41bd808d120e010c10481cc84ab1b2c0a584450d921d5c35586a90d5e2bf418986ad15f6095451e86d30be21b840d486ad0d5216442c5837706e22e9c134849f0ae2131c15386328dc31abc35689dd0b7e2ef2369c6a90d5e1aac57e84450d921ab457d83130eae052c12a8a3d0da61b1c0ac89dd17791b4e35586a90d5e2bf418984450d92209c297869f0cee01942ca858b04ce135e20984d684ab17d416282548d971abc35484450d921b4c56e870f0dc21b2c35486af06fa0ddc2c880d3127e024c51e859506f601940488907155a1e4c37281590086282a370c6a90d5e16541bd837d00ca024448386ab15fa14bc09b858b1492011426b8417071a2ab435486af0b2a0dec1be80650122241c2c8837701a62c4c00f893e8da71aa4357859506f60df40328091120e1ee438786ab15fa14bc09b86ad15f6162c2f984dd0dc22924245804507021b4a370c6af0d5216441be8377012a1b82372c6a90d5e16541bd837d00ca0244483859106ee2c1c00f86e181a624fa365c6a90d5e16541bd837d00ca024448384450d921c3c3558afd062614bc09b858b0b061b2c1c6802f008a040406a8b5f0a2e2d4a365c6a90d5e16541bd837d00ca024448385910b160f8c36580450da7105c26b46cb802a2d02222c6ab0d521abc57e8313026e01943568afb0d3e16542c8858b06fa0dec37f88110d9628f497a893f09ca0b2c06380c5003602540488add120e007400f89f3155a1b840a581591416010c22283eb0da61282222c20907020e3401784450f511b8634f837b06ee0dc413781b70da717c42ce86448d971aa435786ad15f61bfc36586cda5ea24fa365c2c5026e139404980c48ae32f245e245558d5a1aa490543558ff61cca05ac6ad0d561254305407b902a1c02039c77106bd01c61738a9680df4b841af40658d521abc0378071002200340348ad700ca2f6420f8be280cb1aa4357806f25ea24fc0388065137a01a456b855500ce28b419c8011000a003c613859d001a1ab457d82cb09ca04e401f86ab15fa1a7c2c5837d06ee0dc41b48bc3014a185408c8643055e203c40886d30d921c54387811f01aa042c4c5852f01ae292454b8093046628f2038c6a90d5a1abc57d859506fa0dec047802d005627742df8b8e80df1aa4357837b06d2241c382806f00360014003800b001200c4556844900e2167403981fb145901ce35486af0d5a2bec97a893f0596139409c803f0d3e080c0408b690dc62f0c36586151026190a038c6a90d5e241c382806f00622ab4224800900360dec1bb81af02961aa435792f5127e04e401f86ab15fa076c505831104120734040873b10521b82037c7050d521abc48392f5127e01bc556801f161e1abc356800f0b6e053a037c705016a1aa435789070d5a))) (q (q (ReplayFast.packedGroup 6 0x242652686191589241e35786ad15d2186452d4827990e12bc5ec4811895612cc5ed47d98d5e20422f3c7d917a2179c1428c2c8e031e5c35786ad0e0219744e78a950b4a29ca380c6af0d5a1aac3804813994a12b45f3481193d24a1455247978d5a1aa401789dd0f2e168c557480f8cd24a8c23547f98b42168c50a47f7945627042d28a128fdb0da41bb82b1172a2dec5ce8b830ea31a143a847dda4d211aa3e9c6af0d5a1f4c5348a450b42291a3ecc5e705060a2c5e947d38d5e1ab44e489cb0b3e27123dcd26302d51ea64f089e30b3e275a3cbc6ad0d5227744fa4793830e001459847578d0a17721f3c6ad0d520f9a39dc4b317b91cce56485d115850f9e1f387330c32185c50747338d521ab41f381190c362892396c81f0fd91c661bb83690562019408c47158b3e27aa389c28318d11c46572865d15cd1c3e3ee859a8e0b1874334470195f227c42d28aaa8dff313c65d828318d91ba635581191482196c521465f8cc2197c01646e78dc22b4432e8ace8dcb32dc20f8c8e8dc31aac3548a7d1506196c54046d393f6197450446d18baa174c01746cf9816142c66346cd828e4a62363c5950b16104c2c185170d5e1aac59d8b6d174a2e4c28584030d8d1b2601785d314511b1e55b8ab50b8627fa359ca9b13fa170c54c469d826e025416380c88cef087404646758aba1a721f3ca11145e288a1f2c3e50b1e0f9a309c3270cfd15c622a85330b3114b635385e489af117404644478c1214ec33e44458d560b643028654821f04fc0874407862619d21e8c57d0b02104a1e1c4e90ac2113c2cc40d187061104203406982760114296810280a709141268f9680630b2c272857b14ce0312016c069000a00c401686ab0d521ab457f837d0b2a16442c5837b06e2014c048890902760344051930f12820b2c27283c3102a1c0406284a1021e19da068c6a90d5616541bd837d00a60244484813b00621ab457f869f0b220ddc06889410596139451b859d0786205440987010c8a1114558801f16460f4406444458b2a00c42c886b307c510f60f181c087871aa4355859506f60df40298091121200c4017813b0dc615c44ef405380d2001435586a9005a1644018858b09422b7c034837d0b2a0ddc069894100a6263404a8bb7162600441f18bbb076e2ac2029c02d06ee1aa435585910062162c2508adf0d5a2bfc22285f7147e0df40698941087a01a401f85950022111c1f18ab10d8e0f0c506890900a6135a222c6a90d560df41bb859101a62504016806916662f14060800d17c900c635486ab06fa0ddc034800d0b2200140688941001e00c430988d90d5e1ab41b4844504e20ad42dc85b7096205e41d784a30d921b3435f8bd101822c7a366cbd901822c9a364cbad17761afe396816a888b1aa4355837d06ee01a40068591000a03444a080310c261ab453784450d5a1aa42c885830c62134235bc00507d100c603486ab0d5200c45de8005001a4bd45968bdd01822502018c6b30d561aa43568aff005e16542c8859f0b422ac44fb803107d11ace00880688cef2b7c04a898c8c271abc3569264887b00b435586a906fa16442c5837706e209bc069843d094228fc4a08bc5012e2b7a2b8c03f0d561aa42ca858b25e6105c4c68045157d14ae164819087871aa4355837d06ee16440698941005a1ab457f802f003e0f0c59983d116250f0e272844b042204ec2cf801f01020f0c37487790f2d135e35486ab157e00b401785c5197231fc5df83d1805a1aac35485910b160e0424483d0887b00b435586a90d5a2bfc2c8858b06ee0dc413784a1147e17dc56f43d189422b7a034c58306d201a4004800b0b2a0dec21981fb07a101a635586a900d22ac41be85950b220dec1bb808f121210f400a80d11606250221ec02f0d561aa43568aff00d22ac42cf8b8f0b2a0dec03486af0d5a160c1b485bf08662c041e8c6ab0d522b6c0178a310ba62e52034c5950b0610f435586a915b601a45ca42558f9e1b9a034c6ab0d5200bc35685910b060dec1b485d3146207ec4be81750026005c4a08a6f0c620952016c6ab0d521ab457f802f0d3e17c41e8859d25ea250409c82cb09ca191440988150dc61fdc26b803f00d200b4484821108961794040801f003a2ac44fb852b15b62cbc33b452b8b2a160c21ec3a7086500b635786ad06fa16541bd808f005a00ac2df406989ae00fc35586a90d5a2bfc2f892f512820b2c1e8859d0d3e13943228813102a1fdc3718139005e277c484806700d228c456d8205087a174c2f244d78d561aa43568aff0be24bd44a082cb07a2167434f84e50c8a204c40a86e3027200bc1be85910b160ddc1b8810f131a267c48482110896135c2958011001e01f403f8043008a007c00e8a0d157e2ac44fb92e525b2184a295c02f0d521aac4cf890904221a7c3568aff0be24bd44a082cb07a216742728645102620543fb844b0bca16542c1837b06d214ac2b88015002610cc0fd89f88cef174c518457196ca03045b4452b8d521aac4cf8909161e135e01782110d3e1aac35486ad15fe17c497a894105960f442ce84e50c8a204c40a844b0dc604e400d807e89631ab4354862e84ab134412a43d18d561aa43568aff005e0f4400284b107a2001c00586ab0d521ab457f802f0b2a16442c183e1006202d44fb84cd0b42135a1e8c6a90d56) (ReplayFast.packedGroup 6 0x145c3578a0b13aa01c42e8865b1595053e03286ad0d5218bc2c186310b16145c2518271028e32446568c0b0d9e00f40a789c9252e051c3c487270742168c0b5416d8d561aa4373414f996e1abc35686ab037a08cc3068cc10cda1aec50485c515e501960b186af0d5a16542c1837706d21adc21580650562053c6638c75199a4bac372828324e227c20a7c0650d6e16542c1842b02c605b43728685104e058c0a746e5805e1c642f087b282db058c1b4837705621adc0a38cad0bce166c3ea881f0f121c9c0b58a690742204c0a7c00d0fd901962ca858308561adc0b6806502c61abc35686ab06ee0da417d80b9047a13ec13882b5029e331c6668cb5197e4bac37285e115a6185c31e8ac3199211b4305414f8b2a160c21586af0d56053c3748cb11976107c2f0802f0dff29fc32e8ad48dd316542c1842b02c6051c342802d005e1b942cd8a6d19561f6c2e087c30f420fca372c02f0d5a1aa41bd83770bc2107c56c863d0b4232e44f29239035d053e0a38cad0b361f5440f872702d6061c0038b3080cb058c35785950b16160c1bb8369029e0ac4977842b0a2e01946638c75199a32d465f92eb0506178452740658b2a160c215816306d20ddc15886e900ca179c37f85e1005e2724342925b1389179e63782831985053e0b685910b16160c28b847509a2053c05e823c829f16542c1842b028e1abc35581bd029e304c6638cb5197e4bac01e85e12466281456a85c707e9053e0b681bf0b0616442c5851708ea13440a7800d173a02f43428119171e00bc2c585830a2e165421580710bc21b944fa414f8b16160c28b859502c61ab42c88cad0d9e2e54002814f07d22cc44bb818713b505b60b185950b22162c2c184cb0a2210ac35b85e70172256c0b687150e26276497587328e27058c1b4837705621c444c487130dd11c560b1836906ee0ac42ca85830856164426582e1037a25044ec92eb137d02e61bb836905f608f407a80b90569179e35b858b0b0614442c884cb02c60ddc1b4898b0bce273c15892ef12b61ba44e480650bc21bfa35bcc91192e322c64c89f70d0a00ba2f3c58b0b0614442c884cb1316273c2f38711139227a43fc85e11401179e0b1898b139e16542c1842b0b1614442c884cb028e1ab435582e1037e26242f382330c1a1adc2558a010fae328235bc9e114421b444f545e78b2a160c215898b0b1614444c4859109960dec1bb87d907ce48e44f181af0da229b438a86b7172905b60b1836906f607940fd800d028e058c2f3816d0e561f0c3c7836906ee0ac42c8858309961ab44088a5d0d5e296c08c89bb0742173c93646b78b2a164435b49418b16160c288816312b60da41bb82b11312272c1f381190da21c4c4a047d98b06162c28a859109961ab42ca842b1316273c4c483e713c629b436887d9198218f45714a0f86f60ddc00381ac8c6f1ab435485910b060ddc1b482af099a18da389c4ab0e2526ee2f3881113752836137823a94171ab435486310c5e09c425189ba940705144eb49ff89660e8a4fed2130c611c5638a879693f31ab435489f9247604624fcc6170c3a29424fbcc910bc2323a4f9c813096617845f049f193e626ea3d4c6af0f5227c42d285a1153d27c635786ad15a6168c550471593e21c524fac6ad0d52287c30c8a1c93e7185c528480b8fe2202a0abc14502ad208e3f8882293e318743e949eb8d5a1aac6618cad198232dc31e8aed0cda331a484c909159127a63ec8cc2937f1ab43548ac9158a29344df86191975250635686ab0d522b244598ac5158e1ccc6618c6f193e331c30c894093c7160c2c585150b22132c35786ad0d5207944f089d9139e2b345658ad10c2e174466149e18e66278c66347f78d5a1fda3d4c6af0d5a1ea24eccc9913c233324e1c9d918a926fe35786ab15862b1c2e18a028ff3322c65884ab19351fde3fb87f91386167c4df49db93de167c4ed49e38d561aa42c5858315922b1c4d3865d0a2a0bec53d49d9987a12ac62247158d5a1c544ec49e1895632a23eccc910956327a38ac6ad0fb24a1438a4231829208c24eec81f0f120e7a4ecc7d9154e16844ec49d782ae1c6e2cd92f90e3526b60a289ac93971a146288c6f193e051c14189ca939f14142858bfc8fdb1fb45d246e98dd2197c4e749d38d5a1aa4342861b15ed273e35581190dd2197453249cb82321ab4355850514ca298c32e861724c1272635786ab005e2bcc32e8a8c938b1abc355802f0cb62b523ebc66d0b36199c95087d69383051c91049bd98a2327c605921b028e11ac01e86bc93774a4490649a78d561aa45638ac90cb62b02388c6ab0d521c4432f8a8b0cb62a224cfc8090fdd26362838ac093131abc3548cc3194a107c282898893174bac6668ca91826141c9414989a42a286a388c6ab0d521c4454348218cd24864410497d829248fa4bbc6af0d5a2aa457885a513d91fde35786ad0fed25ae0a3928e92b70da41bb82b10d56331c6288cc318de327c0a382830956046452f865d1283196c930493f86d20ddc15885e702321aac6638c5118de204c52f865d24ad209e1b483770562179c08c86ab199a330c62a8c73083e24fc32e8a528ea30da41bb82b11922326464b8c3d0ea23192409ccc309662f8a408c811104e325a408c811102524fe357893e8e671abc3548733143124fe92b92710231)) (q (ReplayFast.packedGroup 6 0x4b9232ac6ab0d01194e16a92b28123050c048408b8286022a047c143011d02360a1808c821304fc084410d827e0432098c13d026104b609e812c8bdb1abc2f645eb8d5e17aa2f4c6af0bd1034e0a080d2819b050406640cf8282033a328c6ad0cb1179e35686568bcb1ab432a45958d5a194a2c5c6ad0ca104ae09e812a825f04f409745558d521a6a21ac6a90d3110ce3548696885f1aa434a43e78d5619fa1f0c6ab0cf90df6355867a86e31aac33c418f831e0ace1af8771033f2054398417386be15ec9668776829f150420641198eda0d7a05cc35f0ef21dda05ac14724b901c625586e880cb166c90887ee805f10d42c0842e805b00b401786ad0d5218c4357807100ca1ab401686a90c6209c401786af187a051c2dc81790f710196356802d0d5218c401786af00ca01c60b985b880cb16542c1842b0d5a00b435480650c6209c401784b109461abc35585b70b720ebc0bc81af18ba3144627841f07461e1c3c4881d103e1dec3ea807118a602d43058c3508ee0e22038c59b0cda22e201ac3ff0d7500b6032802f017201c46488c99192e1a140168035016a324c3368c8e80e302e4009814f06ee0da41598070806b067c01a40718b06165408c84330b2213445ca841f00e22e720a7c02f017224b4032837706e2067c01a86b7016a283208cc00f017302e43a8814f1711042e03886d107cd02e605c87ed0b0602e42ca842b005e16742c8811881731ab401786af0b72162c2c1837b06ee0da40a781fb0172145c17d823b047a070415a8159141d02e60a780650d5a00bc35785b902f216dc1d78475094602e413881af16f502e60a7858306fa019405c859108ea134423986ad005e1abc2db858b06e208f40de800725b2042c03086c6829f162c2c1837706d2053c28b82fb047a05b600682b4829f01942c8858308ea00342684119801a13440a78cc3198e0da41bb82b118a2179c08c86870d3e0034038893f1026106c48382050bca07bc3f9816790661d0a0a7c36906ee0ac40068827083e01c2032c0651712003c0a783e102d9053e0a780651932324464b8685190e1aa42ca858b0b0610ac288850517122b440fb86c8829f019461e81471932324464b86850b22160c2658c870d5216542c5842b0a2214145738ad113a61b440a7817902cd053e40b802e80cb1ab435485910b06053c03241af828e1afa032c0650cbe01945ca841f0b22160c265858b0a221654215837b06d207ec39989d9131212ac5c640658b061ab4354859100ca053e3178631017a1332032c00f0b22160c265858b0a221654215837706d215542c1858b0a22165421580b900ca053c373841f035d197e5d286e1172915564ad82b10aaa317463a8ccd0506197a2aac41f0b22160c26589a7001a20420d7c5950b0610ac01789e3251901962c585830a2216442658cc713d21c4417d81ae805f00bc0328c3d001e2e22017c0650d5a1aa42ca8583005e1c4c31784a30856155492c86cf001e107c1d18789103e1f5438c8b828d9f00bc38980650b2a160c21585550dca49622aac6af0b16160c2aa8c511892317462785e1083e1b3c4e282fb0a2e2b2a38cc1490b351c4e01780650d5a1aa42c885830c6218bc25184cd055a314462e8c450e03107c374c50525010f8635686a90b22160c4fe402f805e019462e800f1749053e2ca858308564bac2c1858b0a2616442658ca913b22634609407193f21ab43548908805f1c04032814f0dd216542c1842b07c21644007841f00e2128c2688b8f005e1a146398149244101c63748065029e16542c1842b07c2003c20f871300e22e3a38ac8250f4101c638a802f8d5a1aa42ca8591005e2b642cf807115451c4e38986a915921c563428b9c8e0301940a786e90b2a160c21583e10b221adc11e82a309a2107c36787010e2a1cec65847158bc227cc65d4713973a12cc5b447018d561aa45638a7b0cba2b221f0c6ad0d5216542c88c4918aa1a1420f802f15b218f42cf8c53154602d41f046ff89f611d2374c06518a21b960078b948d6f16442c5858305f6145c23a801309a1053e2ca85910b16160c26586e50856144435b87f91402053c2f081bf005e1a144c446b78b2a160c21586b68dcf162c2c185110b22132c4e186b68dcb162c2c185110b22132c35786ab193e27a465b87110a0a06f45708ae50b86281a370c5910b06132c2ca842b0dc2004c40846e18b16160c28886b7883e269a32fc119198e1abc35685950b0610ac93892eb13e118de3428820835f27a44de4071800e0fa2032c16300ca01c492c816d8c6e1ab43548631017a18ba0a7c58b0b0614442ca842b083e1b8432f816c80e301940a386ad0d5218bc251807119324bac910407180ca1ab4354862f0b0618c42ca842b094609c40a3807105f6053c0d78c8b13ee1adc367c02f0d5e1aac37f41af8d5a0194354863104e218bc251814f0d9e1ab4354862f094627020a7cb95000a32b4648814716621e4c1de86be80e316542c1806508561abc2c58517029e01c46458bf913ee142c56589c90da206fc51340718b16160c28b85950856164435686a90c5e18c415384cd02c61aac1bd83770dca183405a923904660f840d78071180629b4285816c80e301c43cb85cf0e011b9635686a90c6209c43678a0b00e22754655866d195d1b3e0a386b78da24a3a038c58b0b06) (ReplayFast.packedGroup 6 0xb42cc426d805a0dfa135c26d06d609aa54bca8b137125d606c897494171e0c40247a98f521a424e3c477047e17fa4cbc5ff08d21ed440247a98f5214b24cac5ab1416172a4c7c17902bd25ee2ab833d25b5250e37c80ac923b155c19e817286ef0ddc1c54911942e1a6c40e46d192a2029448846af92f626ac06b8a748d5b250c4cb80df1329164623685128b07052436144b1895e1cea1bdc1450d850dde0a292fa86d3051c3dc410b830e05a2016c02d0216005c0088b7a82171abc356837b0b7216dc016801500220e9c1d48b2f09622e741bb836902c612c415a810b17290dee01681630b22160c1bd837706d200540058011255604c40da86d1075212c415a8b8f16d22c3c5ce818705161f4e4c789c7014e2472368c011171e058c3e984b107560dec1bb800b036a00443688b948fa70dec1bb8163001606d4008801506d20ad45c787d3173a0a2c5b44a9585024822549c3af073d2a2e54880d7130d2a2692581548e371c6c0aa4a838a0e11a2540c03d07f1293691983f28da32934368406580ca1d5a53fd24d14f748f49044a7383861c5a407c685101d1f7625787dc873b185c1ce4a6f83b605723aac2850ea929b600b84d094d30044218492d925a1732533c18102d129960cb815c94c709340aa4a5fa5261f9252ec27114b708fc11c49eb82f227aa524c1451491295e23b83848c3f18f430f4a5398e2055a528d27702ad293e0e18152949b0dec1b48011002e07ea334c8230cd1292697d83888cff4c0433f4a47a5264832522c50508d5290e01d83f4947f051c90b497d850225f251ec71d146f483c0b54a33a44605aa4f1d20f13c527761fa89dd0f351fde36d87908f531fd441b46d18fee1b443d44a31876a240a517d31b073d240e1cf89030f0d28b61da92fc94570b4c2f34a298a62145a513c2190bd9289627784e707590f1e24b83c70729288e31e85a894430ebc2dd4a1f883e0fd236fc6df0f45287633993010edd286e257846693130ffc4c44a1988ee13ec2394a15850605aa509c28b02d528462518a0f88ee11c2506c39708ee17fa505c1c324e528261b6837304d1281e1428230940b0c74109837e94032ff45fd837e9377359c4dd913c93fb0a0c90449f982ba05e40b445ef8bde088c1c9845725a927de20183ff1c6127d62418f8e93e713cc06749f1843e17b24f5c23f02bd27a6141882982d605e4414815e93cb3acc1db8cec93c709c40b549e1876e35124efc4ab0741276e29c84128d1f4b0434749d9877e1c624eac2d50369274e12f82388bdf17bc111821f02b9273e93c877484c3069c130815e8cef116433b49cb89121cfa4e4c63b0c15271600b80111dc1270e25187f8938311dc39f49bf86420f824dec2d30bc91f2e1fd87ca93770edc38c49a7876a0e1a4c6c3b3094e0e824c4c3f709f626224c5c4a3074126262398477071525de0c3816a92b712541cb494185ba179249fc3c9072524b63f38890921312542384907810a0162481d22d070d20ce93c8386905308fc904482788a217b2412c3af071d20861fc87b108d1207e94a83a0903b17842d54817a142121c7b14815890e119a409c2850fad20461ed839490130f2c1ca4803859605ca400c17f02a515b62b687f88ff711341c947f9883e0e8a3f8c011002a3a523f7c011002a3a6a3f6c28b24191da637887688fd70fec23b83968fc34bec38c47df872a0e4c27385390b311f6e27585e48fb348bc1fa47d7848a48223eac3af0fa311dc1ca47cf8c4616940b547cb89f60fda3e4c23f02c11f1e1da83a08f8b0ef41d047c3877e35023dfc63d0bf91cee39d859a8f670e4c1cb83af08ee0e8493f84668f5702bc37c92868f4f1b043a992088f43482404b84668f2f091c904479388b2023a3c7c6970e991e2620583968ef70d240984779847e183a3bbc3b707411dd61ff848507151dce0c481528ee31ed4391476d88ce497c904476b87ea1d9e91783868ebf1dfc34f85cc8eab285c3a8c8070c451d263e688388e8719ac2ef85c88e7f0ffc1c5473b8f6a119a399c40307e91cc611887278dd21e8a38cc3ff070d1c5e11f81568e2705249214031827200c2388c14724dd1a7626f869c81a3149406844078d46101a37ec6a512051bee16a92b08deb1ab495b46458d4a1912321c6a50c8518fe352863e820304dc0804103826e040a346c6a10d191a3e350868e8d171a8434546418d4a19020a9c14502a505560a2815482a305140a840818276020203ec13b00f9032609c80c8818b04e406240c78272031a339c6a30ce5178e35385e28de71f3c3d546f18f9e1c5a001c76b00051ba63b587548dcf1dac37e46e58ed61bd236fc76b0dbd1b6e3b586da8dc31f0c37d46d98f861bca36bc7c30db11b3e3fd87a68d931fec3a446c78ff61cfa362c8150f7d1afe40a875e8d6f20a43b346ab8fe2200a354c7f10de11a7e40487ea8d37207c3f04699903e1b5a34bc81d10011a5640e87de8b371f6c2cd457b8fa215ea343c7cb0af51a063e4857a8cff1f1c2bd467d8f8a15ea1afc77506bd19ee3b9835e80071b14001411b826a046a08ec1350239047e09a811e80ff04ec03f422f829208ba0b5c14702d505a60a38168824304d409046758d5219d2223c6ab088d184e35586128cef050c33b44d78286135a33cc13b13bd197e0a292e68cb313bc96c465785aa)))) (q (q (q (ReplayFast.packedGroup 6 0x20f42dc88d30b7613d453788470292212c43b81770012003c009801702ba057c955802f03aa234426b826d06520aa41a589bd0c0e215c593883e90af00bc0a4839707c61624087883f907e213677c841f1de120fe41f88951176215c45b886b109a04ec10883050d422b8a425cacf009a06640dd815c907b2b3c0268873108e2b3c026819914de05240ec81d5037617b40bb80090b12163c22f845b08ae003c0098ac50726057c169826d25560aa44de8607021e29a4434883d1142215442588a9004202546874a69829227dc77b48d383320b640af48d183b206640dc8177067e057c166826c9137226c469865d11a1221632e866111992206442887b90f622042ea88b690f717442e7887a910b22ec46985d3110926ee27a84f10729223e462861b111d26561a5843487870f0c2b0839509ce0dfa2b8c5590ae1229e2008386809b01340a4814715fa451a410c1db14de2c0c5968160809b051c0a4882120e200048a68aa5009a1a5c3cc48218292051c56788a703b6211c00088210f320fd41fd805d00c2041408389950382451430982f915fe29bc581822304d926560a4814700ce3b6a410c1470292453434b804d8292051c4109141159e229c0ed804d14d205848a28995047e12548a488ad8cda17fa410c149028e0134000914d0a0a2082453c04d0292051c56780011c421f6489e8995228a100c1fa87990f3e1f9c34b9267115a070c0b0823f1662452445385fe915b100c0a481470b9a2cbc456467f8cfe19ca456d149114f19b48a6476b8a0a11a2026c477132a2ccc0a38149227a3884200876b00020fd43cc86970fce48b436e83af159e451420888a7009a44fc1da89bb228606a40ae81c30b9621262ef85ba809b05240a39145075e388423b8b3b001601340a48147159e45140ae81610346209c11f88710292051c4568aff0b6e170c31d86050bf64522026c149028e359c1d78001038601342e5801f0bbe212447d85b6967705240a39143077e002c6b34b3388ee26545344b2d862a2cb2534c149028e2b3c53781db02c244f45998b3b228a2cf494e82210292051c5678a6f03b6058489e8b331676451459e8a6925392cf62a0840d0c26113422b841494d3051c0a49145159e29bc0ed8161227a2ccc59d8459081a17b42be853f082a29a42154b3b959e05240a381db114e01740308221063e45144138aff0a860f9a599c149028e0ffc8a2476b80021daa4cac149028e00041ca8397075e0fec1fa879b0f32487434d87e7073e44fc0a381490792450c1d78acf228a26542f091468fb3000420087d907152cc623b879f24ce2cbe0a48147092a4504234850522992bf60a48147083e2bf476d4b2d842a09b2593c541021d2c8e29e810e963f058416a815c962706940ae4b0f834a057a583c3bf070d2c0e0ed8a6f05aa0582532c4e709a101b6532806d159e0db41b08149028e21dc8a381fb083e2bf6008913e94cb2b3c532817110ed2bee8d283b7232d211643c885d00862112574c7870d2a2072532c15d063a057a439c19902b901b656781d906da052403688270bda21cc22b845f114e2bd441f80471c6e171c57b8321117101b6567806d10ef07640e0831502c101b60f28acf03b200040a4814715fa29940fb9147229a2ba41fa83fb10ee100c58083271c4201b494e4ae98292051c3cd879f243a1cb493387570bba452c341863909460e8c89f84c3148a4502532cafd159e07641b6836103f6299457d8af515ee0c8457f83d115d2105643988b70b8622e2208c4150b121042580c873116e17144534aff90ee22b443885c3115d2bd60ec8af495f70db457d4afd8292051c8a281f71ded2bee045808f08b2058418f806095eb4a7418f816090ef21dc2e285c110f121de57a887695f317844694af782c22b3a57ac5c711a12bce318863915e313ac3284aef8ace1552576c6db0f092bae35f807295d31134218405f83ba041402f48d7876e0e1a461c55d0aa9223644688c30c3a235a573c0c100512abe31e8aaf0b592b961d18aa9015d2b8e0a28147003a0b1c159c2b303152b8622f8adf844a17b22b8c4e90ae12b7646488d30cc2226a18cc8650cba219a074c31901d24b7a56dc2cf062d2b661a480bb0aca04c2567c14502922b3c7634ad7802e00ba56ac1f503812b4e0f281c095a34af41284acf829205140a3800f21bd0c5e10d831704d92b2e2448388958b06642de48478292051c4238c2b001e2dfa423c143027e2b0c562929d108d2b1e5f680f91755211e09f8141028e2b1c5f68bab168a03e44238ac9179e030458e800516ed2b260068b76958f003c009800916ce2dac09f814116722c2c5b180f90182211a562c145028e305c0078b70958704f409f82fb01d92b0655a838a9577010c41e4ab5a4ea11a2558c4ad25012abe94a87e2955b116c2f44aab81620e8c554c6e70f212a9e1a1855f01d604b2552c50b07f128ce0a3828114652a8e31589bc943b13ac2f345778ae615d42bb865d06622872550c4c708e11bd616e86f4953f0b142fa86409537158c1a5862d0869258619283e691f713e416f80d291d723ac022804911f523ae4b0804711d5213e27c80ce9093212c4248383109d2a66299853908e52816030805b043a023a016c02d14091f7e01687de8ae300b42b843c3805a0f0a37dc02d259d166601686fa86ff) (ReplayFast.packedGroup 6 0x1d9405c87bb105e036c423836f0b1a194c1f085f10c1226c42948068820704cc19780d70c5a0c14039807b073a024c08180c880d3025403488330915194e197830501ae030c09e813f074a26e420386730bea170c2f889990d5a194c11382ea8b67165c1bc85b325a91a2e00f844901921a0607c80808c5b04f435386a5136a16c44db4103827a0cbc06b859706f2040c35385278bda26d2081c32f027a035c423839d028623dc06d80030f0a007c4d48093060a030c099813f06be099c03486af020626c41c2838d1905040e2cb858d0a52040c01f8412893700741068add01910cbe2c6836f027e0cbc1f38986865f04f409f8953065e0e741838527130a0b2c27286a3027e050c477813d12a6030c2c281330b2e0de41b38cbd093610d407f85570c5a167496a898304221784347462d827a04fc4a985570d46050c47781330b3e260c108844b017205cc40d866f0c89167e2cb83790bd9126e351813f028623bc09985970c2a126c2ce8643103602e4104821112c627c44c1449b8c2a030c65e86a3027e050c4778593027a04cc2cb858d06f24b5465989830bc208442cf85a10b82170c05c897912be1abc4b1883b10361a2c3208b8d153e03fc2f8897f12ca194c1c6849b047a18b423a4527860e1a8c09e813f12a60cbc0a188ef073a030c2c983750266165c1bc868101fe32f43fe92d50bce194465989830c2a17c42f082110d1620d441d9301017219cc161852712ca181c4bf47fd818604fc0a188ef0d8a2cdc00f801d12f216d44af46c5800a2e82340c58506ce10d409e813f12a60e7406181410c52189c4b480bf014a2fa2061c58506ce155406144b58d021b1425a4749827a04fc4d180d912e51b4e09e813f12e9185e09e813f0282243c06c89168a5b19e407c80c4874b035c29789b8873b04f409f81411236035c48940c38b1a0dbc1f38143027a04fc2cb80ff152e269448080c3073a082410886d313e22a321cec13f12de16341b783e7152214bc189813d1342155c19e81411262050c48086a10266165c1bc852d06be02e441d881b254e18543a48a8d25aa16741ce8a8f0b5e29c422484e302e50e7609f896f0b1a0dbc1f38a910a5e04f44d08557028224c40a189010d42211c099861709ca2a1c3e68645089210fc3368a71073a29f41d28c8c8e9304cc05c87ff028224c40a189010b260dd422588a102e6167427285e7151d14b609e89a10aae0cf40a0893102862404350859306ea04cc16382bd05960b0c4e88a41151e28d42d88a8d089614b42f38b7b0c2a18ac54292a7150e134c3a4452d8b3a16d42968a710ffa138c3e645b18b2e0de42d892d4818716341b783e7027a04fc07f8a97134a25bc548852f062626842ab833d028224c40a189010d421614099859706f217b454682110896173c53e842b175a1a1c33e817314c2295403f80c302412eb626c84e3150e0e945384a97827a04fc330865d152d269609e813f0cb625d64ba89a49753050c09f836f06f2016c0f14ba79686100c6024ba5859a0ad25cec4ab10292e565b68791073d2e4e29b92de8d7b1af423442f185e208ea5c7c2d709e6034a5c6c4dd0be619025c4c53702192e0e05d85650259015e02b8b2696f70b643038650812308740484499892e12641bf4b6d828e000a5b4c53308251c7634d871c96cb1e049338b4896bf15ac21a4b5b84be18425abc05701d907ce0fc81f304d92d4e11d82cd04792b6e19f816115b6057a5a8c03d083e1fe49188aa4969b12341ca4b49890a11a25a0c6a90e412cf690b899f25a11da619782ed0ed2047a59dc3c90b752cce59c803916d52cc612f815e958312145604b2f8cda265a596c3af164b05e42de4af984862ea257bcaf7027a04fc01e8b6b01da2b0c1708b7f00762ce40a1813f253a2dc40008b630486490257bcaf70b0a050c09e813f0b2e00442158077001e003402d813d027e00ec01e8b4301da2b0c57c4b01848608ba57bc5850b1a2bdc28b4afd8c8e183257cc2e1028604fc0f281b900b22be257bc5970b1a2bdc2094af9967e2d149748b4695ef04fc09e80ed028601641fd84fb037201dc20c8ae580022932496c66d1259074e1ba837903a52b7603d8072959f16142c6851094d3191c2de4a27a5961b8a481d28904612346916924b0712025c0aa48bb8aaa18c245bc3bf076a2c922c8c5310ab21642284c50908d522a607688a58a6e043a450c211089614b244dc4e909952256165864090f7225411e92a9068604bc260887a912b0d2456c812f10f7157c23a41e18afa162421841df83be078413644478642111a3f1c7830fc5162e275858a90ef1b540134843895a119a26bc457144d10562a192de80db12cc572404d9086013400b806c855306ec0ad406d8552013426b81f10bd601b40fb8acf029200bc42681bb02b61054580832110df14fc1f3406d809a135c0fa81f1159e211c0ca816f00da09b2435c3510ad604ba434c34904d9215e44d8add109714d41f344d790860aa456784d703aa17ac0268017001e00bc0a48ef91dea21342f088b6908701340a4800f1ded135e0e0804d159e06f40ae8193159e06f402681bf10862c7c18a82a9108e17ac1368345002e003c01784d6908706f457b483f876e240a41ec84310de008445244d782923bd477b8ef910f62be2194c1d511a10aa6567804d0332)) (q (ReplayFast.packedGroup 6 0x11a2346c24515291a2e17d823a8d1348240bf8a890e991a060c0824502a919fe1ff83768ce700f4758465b848a171e0a2924d0e1e0ddc35592770bfe171c0ab46538cda1732316cb6d0e1d18a61ff88fe8c4f051c30bc50524d5184e31d86348c1349fc1cf46038a2a00c206fc13901bd16d6350891c8b67052453f45b182921d522d7c145248d15de09d8ae281930b840644575868220822b9c14524990d4e0a286c0836711341a9410389ca040a02bc31f00ad06c60d98373036115be1eb8b4c8a97139444a4549807a2a92297c2fb01e914b61a288c28a570d245c1452989e22dea293c35116bd148627a86f48a3713ac551451985be213a271c53f12c1137e2a1861289b313ec24dc4a308e9122e1df8388880f0bbc12d8236864b0c9429d83e6874b08f418a826e873b055412282431d190d4e2278392855f0d941b982ae865f0bbc0f942bd8a3615f428c4267890e49aa108c4b3074106461538238822f14d41f041159e26107c79541038596190a07fc16f03f503c634b85fe808b050c09f88fd008a258a070c4c308e9037e272880280f71a143124069889601fa018c13d027e03c40188c11027a04fc078803100f601a42c2836f0b1a0d9c1f380df0aaa03260648ab70cc22afa06fc58506ce29dc2aa80c881b70bb43b2870c81931cdc32d865d14e9030e32385b6812b191c2dc407b8b1a165c09f8413028601640e1813d01e200c494e8beb108e01ec5f88af913ad01ee2c68597027e104c0a18059038604f40788031253a2fac423889124961c5c11d4069828604fc1fd8ba700c64a745d44031812a04fc018806901c2050c09e80df11ca167c4aa844b04221a9c0a0890b01860dbc2cb858d00f60f844ac8521060e040c07f8331197a17044a680c909be138c4a792ed1295032609e8141027e242c2c981330cfa05cc41882bd05961a344a389570c2a26f203dc095027e00c403480e1028604f406f88e50b3e255422582110d4e050448580c3026617c403d89590a420c1c339882d0f9a137c26c84e5129e25444ab860706a6251407f82c30aed0256018813f027a16141b385490aaa03fa034c031027a04fc034894901ba211c36140698b1a0dbc1f38143027e00c406c88e90b3e25c42258211027a040c07f86a100d2152c30b80c302661b4c2908cbd198a178465980950e920b2c27281730f9a19c440c8644812b050c09f88e90d8a2cdc00f801d12da16d44ae4069827e04f419e8266806301a42cb8379006217b45464031828201a44988095151e032409f896f0286240409e89a102660dbc2c6803107ce2a2a018c21109ca0b2c1898031022e04541af825514f214b2018c3130a5e112c10884e5059605cc2bd81130f2a19e407c8030812b03240348141126204fc4b78143120204f44d080c30b260dd4099836f0b1a0e7404a82c7057a0b0c4e88a41146a16c42458a8d01fe112c2ab80db07c2179437a8a8b0c2a29c429784e312f5036e0a08931027e25bc09e89a1026617c43038605150a2a2c29484df0cfd03260618b04812b01a41d2839d01920504498813f12de050c480813d1342030c2c9837502660dbc2c6837906be1dbc039825514f20cbc980819f14e202544e8801d0d3a2a1406d83e10ca22a2c2ce85af0a5e101c0c88a8d0296112c2e1808113f600fc0f1409580d20e941ce80c90286240406185b1012a112c54643a5827a268409f833d066a03fc2458a40873b04fc034896f027a26841b7858d06160c4c51a8629151502560a08931027e25bc0a18901027a26842c9813306be1dbc53c9301065e29c437a80db150a14a426f809502e60454062432f94f20954271868a81b717c43018a8b0a5e19ca064c1431202083410889d10b622a32034c0c3028604f4099813f073a0cbc06b830511ee01a42b785750ae6137c26c84e309ca26c44d989a9136e03241a980ff01b60e9405c820d0422264c2d989b4874b164c09e82c70586264c4cc86070de9036e2c98375027a20ec417868d0c2a17942f8860301b50d4e2c283670c4e10d2064c13d027e0cac198899d091603fa034c13d065e035c0a188f7060a0e741ba8133027e0dbc0348993003a0834163835301fe167c4da86a708960e94195899d091626dc2d080c91852020404986e313324b2c0cf86450a5617c439240c9858e083400e813d027e0dbc1bc803f008603e435680c903c61c0c0a583550a550e96163820d003a0d7c24d82550d010d4e1ce82c7028604f406b88f7041a007418281330b2e0de4350833109360d7c07c82550102112c2934069827a0cbc06b814311ee0e740618133027e0dbc2c6862d00d20d4c15e82cb058626744db89990b6226d4225848b01fe182430a862b1366153c34688390f9a0e94314c60507c1182609e813f01ae122c07f814311ee112c182859306ea04cc22285e7137a0e944dc859d0be2332c339882b105a1fd43e686891141122e2c283670c5210d2034c13d027e01a4198826781fe040e2c283670aa901ee1b7858d07cd01a619780d7028604f447b859706f201a4108852680d30cbc06b862d028604f447b8305073a030c2c98133017201cc1af882f00f6095434589a90206266403489b70dea17c430283a501b719cc4dc4069865e035c09e810313320e740a188f7026618b4182807300f60d7c12a868b135216cc4da82670232) (ReplayFast.packedGroup 6 0x21d41b681fd082a047444382c102322954090411d86da21d40fe8841082a047442c891d021104762ab833d027601340a28043039a1ce49628a550ede047415d80d711161cbe1198898882b0c4418788cd082a2162163c04d028a05240a3801d058e08340c5830906061cbc44388990eb608cc379c28d111510fe43a804d05f614bc44c81310aaa0c0c467823d066202cc1068850810315f421f857d042e210410c88c908960854109836d01024b7c02c40818afe15f443a886d06e60db40fe8145021a2164021830f039a1d0412a80810036007406988508d2315f41b692de887f30d410a8a6f1879109621f81fd028a051c19d85d503da1d2c36482550de620dc03e84250d22010c255887503aa3b3261ec36d009a0bec08780f2986b05140a381f11d8930b617d81c08f9b120423d87cc886b0bd421a4adb84be08e456d823a91a31b540bf88d1005115c62b88470985748243a7921d042130a61a3821904d924c6298846d1261309e29884e70ab20dfa2b8c5710729304e01d840107ed30362828662930b183431a831f130915de16682d30c1915c61cb857108e508361068576979312147b24a4b82c2292c0ae4a8d82922a32510c45b13e11e9e0a487a693fb06a40af49c9883e0e7a44acbc91129263e3c68791247a4a4c4f444678956119a44ad21d241e0e7c51081688b4f17844e485a688cf225423387af0f6e483c374898f13f91d963b282ec98170ebc603c63b0b7920a61408828931f08fc114898e912b12ac44a924e980b04d409c80ac956b141455a4c0388ae2fc25fec6a10d4619925fcc5bd17e3088c2f64ab5956a1cfa5f3c4ab08cd2f9611f80a097c7191c3054701895a1c025f0c41f00e12f76342866294e312bc5384bdb828e05148744bd9828e051482d4a818a0e2a025e9c221011d2f462b1842e94e30a2c5384a2182f22882525c23f02f2292a5e4c5df0bb529c6282807b14e211aa5e2c0c1015d240e0a48902978720d41344bbf847e25fc30747b982920a040bf87b8977b05e453747bd8f7a12da5ddc48324d5180e1b3858d06de0bf430145cb8b96054a5dbc06f0c8127264e485c8975b09345974ba78ac61552527ca4f03812e3614185b295230a14548449d8c8e2bb4306853b09391c6e0a2871a970708fc5764a5394a618ba2e6c23f0b992dee323860f0c160c8413241ef8d9207ba3bcc63b0ef12d969268b5f901601ea5a6c2fd00612d0601d8dc08eeb1dd42828b6495db191c3074a05820e2812245c3bf030e122c5768ae6960b076c0b04af98c8e18ba574c50b07ed2b8e323816115bb183c192860c957f0f342f64ab784da07cc17cc2f903812a9617981dd03812a8e251807a953f091c456498f931e05aa54bc14924c62a5a54ec50b257d272633589c8952f0a042d989eb02d52a56308860b05b22872548cff705024202547c1c303812a36140922a9517091c88d4a898ad210c2543c14724f51e9e14087a6950b0c541344a7f85163e8a481c281120529f612385b294f7030404f4a7983122672214c429084e0dfa40ec18910391a3e3c187b50d1d29de07b80a094eb1cac0b54a718f6a2032529c63506962bba528c28500f529062438468947b0b4c3284629828a18a2517c4ad145d28d61f8846a945f166c94a87b5129611ac1f886c282071a9c35285a8818f040c54e80c693f71e8c50f4629890618a24ebc1c914a1274612691c49373101493e474d8dd61d324dbc6970e0526d624284831bc926c61218de49353121c42149a5947a26724d1c66d21e12686244824d0b8d2676121815493330a044c9c17f130f28f40aa4985859a09922e6c66b0b99260e4ba8f6092ff18ec2d6497b830205524bcc2cd0c6925d60c08973850205aa4b8c23f02a925be0c0881c8cb7120c32d496d876a356a4b4d0f9030e437a4b2c18114c523a6574839e855b0ab431a45cb91d2172a4b1d2951295252612185b28e1b0934243894886a70d4c3864949813e2d0453147738ee625241c3495f876e2b2a4aec3b7073d25661ff8a308d7b141c01e86bc92af0ffc91688d692ab15f42c4842a92a70edc3624951830206246b6494f831203041df848b15da00a24a6c2a50c69252e25683a2929317142d54947895a0e824a2c2f504d924c6273849c923b016402e854125bd245e2ad8a28921f06040bf8cfa8f2701643c9806092170b643284901827e050c02c47ff876a1ffa47ec315047920d618f831d106a23f247fc6ab0bfd23f61b6831f063a023c02c48f7854a05da477c505165d16d609a85b48ccf19b433345cd82ae1734474c69f0e3d239613688a1868e08f244ad25f08cd213e529838a90771e441d04839869e18c241ac06108b20162419c33f04d90c6e18d8414906312cc76b482f82f226b2250c57d0afe1282416cebd083e3ad2410c471104211d2415c34d02611eee3dd8e8d04863bea1cec155073a1eec77d48218a62128240dc15514f61c8240cc34f0aa908b6116881a900714d41b847ff876e33ea3fec6830c611fd635585fc8f7709141268e7e8f1f1e3c2ff4795854a08e23aad2fb0ee91d2601e86c28e6f0edc1c4472589561cea38bc59b0e1e1e0c935838b07de000a386c72302a91c0e31d85fc8deb0ffc1f946e3807a000a369c67f1dc91b1651783888d5f1a2c76d46ad8dee02ba34ec507007a1aea347c38b07de))) (q (q (ReplayFast.packedGroup 6 0x96c12b81f310fe02cc12f814502b221d40e082f504da0df411188cd11920c442e181ce816708040ff886d02b221d2045c88b003a0134423840701660bd404080ff10a204243a3808b10fe07cc0dc82db02b5022e423814703d6022c0fe826c821303fc428888b0166020444382b90292051c35f828f0c2a042416f8129119605be4318619023b149c4674109911602cc04081470292221c15c86bf051a028c07f8851009a0bd4203884704da07540ad81a1019503fe44580b30102013417a88870572101c00e8847028e04e407f81f304da21fc0fe81d503d621d40ad81670612088c08c86a7119103fe44580b30102013417d8887057205140a480470ec21d7436492bd011621fc0dc887502b60c2416e824f04a2232c04985f510b20c6c466408b86e6051c0f58201040a080c43688c91082069c22f92d48103013417a8337066a233c431856b0aa9011e02682f505f605240a38129051a218c05180a9025a159445f401d809a020407f840701fe04ac040801d008e013442382f5037209b412b815b032a0b6c4288047108e013417a826d010200740dc825702b60694443887505f6051c2ba808b1082042442c80430126377207fc047003a0d1c423804d010203fc136811384ae0b3c15440ff868e096c07f82a8816708dc0264081809a05140a38ec50102047456c82a3054a11d445f8e951dae12bc7664081828a051c762808100263a52040c145009a14bc756886316e6051c7628b6f0166020400e8047108e044c0b7826d056e0a5444580a510a20b7c16b82db1196221c436820b06020c2444c81b910e9082e0a28149028e19ec3b7807306aa4af435f818d04a218f414741ed828a052418685f515a21dba0b7c145009a14bc756886305de226406b8859063e08ea08ec04d047a013417d8013255104362a183e0816700740268145028e0bd41a681f5069e2264297886317b2233c06b885909be2214878408d8a7a4b7a040c0811082082443a81bb00390206023808d1192082c107887510da02040ed802b0115020600e81b9009a211c040816f03ea166411b4081808e05140a3802b011606b432b805105b6221c42c885101263dd200ec87f003a081410188c9011a210200ec87f021a011c0268847028a051c04088410166218c0f58747033e1afc08e82ef05ea09b415b812911160b3c168886d10a200740c54129856e01340a48147051a0a3c05580a50c2a22fc42882df1196186446785630869047643f8147021a020442080b310c607ac3a286b702ce04ec02388470292226410c88590242137c46686a3060e046415b811d04d9048619181c0823b04ac44c80b310c60134297814706960a744678eaf1dda035c1638884816721fc0868081108204ec023804d108e047405980f3185a0c8c11e8b5310d102ce0a3886b119e02cc0f685d10baa232445a8451151102ce43588cf0d422264026884702921d1c3a281670d7e1adc090812b069204a4097826d01660a9c2bf82ff10a2046417582cb058622144658445110d04ae11e804c824301340a4814706c60adc09480a3052e1bca08ec10d008e01344238149028e0bec17782f5255209b405182b7052e0484445410d809a0cec1968339119e226443182fb10d50206086887f028e02040f6408d808e0232086c047021a21fa040c87f008e0204086c11d1192023622f85ec810301340b387f30e8a4b140238081021a023c046805500a2077400388ab10b22b84464812b026b0bec079412b82ce1fcc3a286b7009a211c0a486a70886178c2e088cd06fa0f9c2be812b10c604d44a288990433035c18282e8826b04dc02682b704b204641858886821b162421b845908be22ac46485e30b8225844664081809a011c423814510ea30b40e082e105de0bd41368081011a022c2c4845908be2c4c1f38aff225d02060a28001007e2c0c0e69069226e0c44187870b01c5011e026814706ca07f41b68081008e2104112821d044230b44368219021a218c09480131dcd04360268c2d10ea21fc0a28147026a0ce40f68745021a4b1401f81cd06220c3c46682c789be216210cc04710820894464808110fe04762e885d3119e22d422985670861043646486a710ea05143a28167258a02dc42c830f023207340e782c1059201242e18887119622ac46686050ca902de43a8145021a15042a188cd15fe0c440e74047810221fc1b681fd009a051c05b886d0436088c43a8c2d11920474431833903d61d2c12a8679007e010c02388591156150408640b786e602dc1598145028e0864762800919dd0ace00e873910a108660bc821783aa0572109c2c1023102de040887f06da07f40268145028e004c76281d510ea30b408e886316f202da090c28d0ec21b240f540b7882a02da08ec08110fe0d94026887b10d604bc46785450ad2159434888b5117e109442c40b7814604ec0a3833903d60b1c3a5816710a21bc408c81210576154444580b7117d02061b28081023a1554467420da1de43c434290ea823b0d940408213042e210410a886d04322324353843f025e218c19e8875009a047405182b310a20294106888b06120c0c39788868567084c1b2821710820854436821911921a9c040843f027621d41b9836d03fa105439c82b30592146446542b3828a051c15947398036008495688a2823b155c19e88410276) (ReplayFast.packedGroup 6 0x854110822300ee22040c98ee683170074026804305f60af2094c2a50c71048e0a288b3118e21f42ea8ed2823b2314463865d112d02ee11e8ba50475010e0218123031605140a38ec5009a010c0fa81f1108e02ec1368295047902ee095804303ea007405d8123031601341528675023a0c7c12e832101da073c0f081e3039a04a20f1c1450396069446c41e1863221820e7c1451db107360a281cd0cda3b520e6c1451da1072e833866d20d50696836868520d1062e026823b009a062c11e419f831a45448ac84871f0506360c689f51f0d0636244848522e5062e026825704b6211c1a3826d005a05b20b7c86710a6029c4634123808602ec0fb804d108e05140a3811d024643c411e82cd03e60c7c12e832121d203b4876866d17b22194094c89d01ae2172091c04d108e01fc12b81f2823b08ec02640e7828a051c10640bb808600740268847025202ec03f80e68177013442380bb01cf2d4c0f940bb809a08f41b58145028e07dc035834d0abe013442380bb025a039c11d8bdb005a097419090ed21e219b442280591c2102ee2af812301760472094c043069a00742af8131025207ec08981d502db08540ae4129809a0496151823c822705140a38ec4808700740268847028a051c0218113185a08ec11e8b53063a04942af834904da15540eb821f025204c415182a721e243a48758e1121de22042018685086211344584129809a044c6168b53003a08ec18e8847047a04941a4826d043e075c2af85550b32070c02181450002051c091800f056a43c487490eb1c22215c20185e107ee439c3cc80950fce194c8764125809a30b411d831d16a608f40218145028e03b40948125001e01dc87490eb000a00442ad842b0cae3544228844f107a16ec2f090e68253087402881e2824b04940268145028e0a747624125863a211c13681d71149044e089801c824305140944113809a08f411d82cd022604840218847028a070418e826d043a087c09281490253156c2ae81288293051428b855503c204a64408ed2824b01dc008855b12aa145a090c23d0abe14ac08ec2bd145211c2089c04d047a0d241b08043009a05140a3823d06960a741508bd921e243ac877868510ce227c06b8b9310bd01a657f888122fd010e034804d108e051c0e0807f03aa076c021826d114a042411e834b053a047428b85810ab6044a08ec1470b120784089c9f1021b2204773410981da02de1a4823c80d3013442381c100fe07540ed804304da01a409288a880d307040ed82bd047a0d24150829f000a00440348a290a2e11c42c384d080d316042ad809100ed011e8ae866d22a9010e12b823a803b01340218047003a01a412b82cf02bd0076026801d008e01fc0218847022607ca03fc1d904b60582034c0691132011c021804d108e21fc0e081d503b209b41a588cf00fe022e0ac823a80ff0cb40268149028e21b4598820106fa07ac46688850e8a0c1c35b82ea80d3011c021804d108e0bbc17a808b00d201fc13680b38326085a045c04d04660bd417788470532020613681d502c101fe021804d05ea00740b68069837e21fc034833b06720422034c043059e21b40df887f04020b44428813905a6232c35282b7009a08cc443814703d607b40b388cd0232137c1858858808f013402180690466221c17a82ef011600744238145028e011c153829904da01fc43a90e9016623241128223010221b2059c5c30b8a233443788aa810321040a28147056600146a8407f83fa211c0a28147062e087410f886d1082232416082b30896062c03f82550e69011e026806905ea022c0a28147008e43ba034c08b008601340a2814721d601a41a582a1016501a6026823b00d2022c021801d009a211c0a28147059a07cc12e808080d322640a281470116306460a8043009a211c43f81c1065a011c87782a7053202dc436820103d61d2c0b3825501fe221c18e826d043a087c42088c9056601a207fc301042502de02680430116051c0a2804721de0a640e088470b32086c345826d17b23dd409081dd10b203e4708408b801e0072021c01d001e022c0268043046e0bd405b80478c2a051c0a290f121d610cc02340b7911602dc43f83330086221c15c8149028e0a3c3b086c903d607fc0de8874816f010c02681bf046d02ce87790f1008f1a1446740438116222c00e804d028a051c02181f7182a3064023823c81030c8487690e913462332023c01d009a211c1778081065e06e415b82d704b20b5443a885110da011c103875b02320c4418788cd021a2162021c01d001e007404580b305aa21fc02181fd03fe080c0d6887510820c7404181e28087022c0a3801d01660b54445887f066601340f5874b0e8a095496280ff00860bd4095404385aa013442381450b3221d461681c1039a0bbc01f826d0446088405b88410086216207fc08b009a211c0a2814705fe04ac17a831704da21d4111822121d2232442081cb0cf102ce445887f066605140a4814710da080415d81eb0e8e067c35f818b051a003c07f82d7016503fe051801b028a051c06580b39eea0304428408b911600740268847028a05240a3808b04b6095c12f81f310fe0ccc05981eb0e8e1d140cf86bf258a03fc43682bb03160634146828f0036167405186150196165442888cb014a05ba084c11d10c503fe00e8847009a)) (q (ReplayFast.packedGroup 6 0x22a02bc147028a007407390f1009a0bec00084fb01e6020418f8047108e14bc034834904da30b487481d70116137c708847508062a6c02b80c91125039e02682fb000213ec0798081063e011c423852f00d20d24136801d028a07c415182a5185a149c10f800f09be2b5c56c8017110244dc089811c808f011c026408ba1e2141487240818d160132023c2fb16a5007600e804d04ae057c1678238803b0134423801d0102011c17782f504da02cc1f3800109f6051c29d80e6808f013400e80470115039e2398042811701fc1be4081800213ec02682fb09be03ca00ec00109f60134423801d0a5e01fc034834904da07540b68c2c80d34bdc026401d809a01a400e808b010202cc095829d00fe4b5a040c001028e010c0458069003a160400084fb009a11d411e85610ac602041a381c113e2051c44080e6811701a400e8001009a211c0a382ef05ea09b40598043009a000427d82f5108e0bbc13680b303aa051c23a85610ac615940e6408188ea130425f82b480d30134423825f008e0bbc17a8080808f013412f823a803b211c00e81d503b209b40dd804d05ea0754000808b009a011c14e8176808f13ec02681470086039c23a8473047a139c14f851b15360a8426883ab075222042de85ea803b013403f801d009a211c059826d05ea2b5200ec00109f6211c0a3801d008611d4239806909ce0dfc023844d08ae057402681470002211c073810d037e0854472410d809a070444082f50aa9039e8c5850b20f9011e03492df0002051c0308047230a38bc57f840308be062a034c00109f6051c0218473153214f42488061008e38bc8c290831f26457420280f910a9011e0a3850b20f6380433681488087010c8ba850b20ed010e2828507210500760008147231e142c83f4001809a211c0a3801d00860bec17782f501ce04840e7815b1712011c0008069021a09b40ea81e103c638b48c09159080a2bfc112818a83c70784090804d0086039c17d801d14522d6a0f0c04d0086039c17d801d022f14d428b410d809a04340214069839e28a41cb40478242013402182f505de211c059826d007f095c14a82388003013402182ef003a17c408b82fb02b62e2407381cf028e000401f8047029219b4841840300d221520a4c85d115e012443c4047800200fc090801d009a010c17d80e7039e0bbc2f8811702b62e2417a884703aa09b412b8a29072e08e402382d3111222f42fb88d4808f051c3368047080a2154841806981f23e4a000c04300d2056c20c82e10002051c7178e290292199a0adc01d009a010c17d80e7039e048417781db1726018201fc01d009a010c17d80e700d217c401f815b14520af428b895508e2161c26185e482b700fc026812104ae0b4c11c403f809a010c17d82ef003a039c03481cf0be2045c20c815b007d062e4388abb10a9056e0a38a29072e45543ec84010be622ba01fc04d00860bec177801d007e2e2442d814720f603e47c54069809a010c17a82ef108e01a4136810d8242095c11c82cf037a056a034c12101660dcc034804d003a010c17a82ef021a062c15a823904be045c0f1418b81ce013402182fb003a145c026804305f6043409080b3003a0af40a3853108e2128c2628eaf1dda3b9c5a88ede821b00740218069009a0bec07382bd1452145c2388587001a00442684069803a013402182fb01ce0af409082f505de211c0a381e104da0754059810d065e28a428b884b0a5a2a842c48533154e062c034410d8242013402182f505de211c0f0826d03aa04320f0c257053208e2086c01d009a010c177884b0086013400e852d03c207b4086812103c6097c57e816f044617aa0f6c04d0242010c17a82ef108e02cc15286310f2a0b6413641e3803a010c0f0852d028e3bb47748ee71dca19b444188d90baa22e20e7c5330a2d04360a3810c82df097c0ad4121828a051c090816f1d89064e55084c7054e06440038b8f017d05be0a38145009a010c09090f105f62f64073801d21d628a415e847109462d4400890e282931c541fc41218292003c0904149808614b400e4121808606fc009801702de0484073804d00860bd417782fb003a211c26882a50f2a18c40bb82d904da088c0a4416f81ce013402182fb003a048e2c385168243039c0268145002604a4090843108a2005c0b781231dad05be0a288c710fa23042e88ed28247051474a814509663b2a090c04d0252004c0a280170245039e026804305ea0bbc00e8847028a156c2ae855f0ab2064c090823901ce003c00b801302520a5413681f10247048c76588311d29044e804913509664462073c043003a156c2ae855f032616040268847039e039c197811281cf010c00e855b0aba157c2ac8193009a048411c8145028e0a5c14c82d11ff6039c0b741cf828a051c0e78ec503172b7c03b4121809a062c00e855908e2010c22382330ab615742af8193028a051c09082d904b20b5431981e102ee43c487690ef111a223c33690e883c306fc0214121808600742ad855d0abe064c02682f505de211c136812103c20cbc61a41e1828a051c0bb81cf044a01dc76241cf828a051c44090ea8243157c2ad82150442088c03b81208327013417a82ef108e051c0c9825704da075405981cd82ba0854110822300ee04320c9c04d05ea0bbc4238147047206f40ad82cf04da) (q (ReplayFast.packedGroup 6 0x4c1ba801b0b3606b40a1813f253a06d420b85d1085b10b42b3c059027a064c0a1813f253a2b0c0068b3302a20ebc2c983750b2e0de410d872b02d609c411c825f0bca114e2f685b6885b01640a1813f06f2004c1ba801b035a4a74561800d166605442c28597085a2e2c229839b16da1edc2b345d180b22b0c209459b8b2a01645618585028604f409f858d0b3605440a1813f0282007c48685d1253a03e60068b3901f22d8a2e8c00d16e1167e57b8143027e239c06e88f88b2b05440bf837900b2004c1ba801b029606b45618585028604f409f858d0b2a007c2cdc8e711e2036428b88f88b2b01645618585027a04fc2c68141121a164648a80d90a2e248a2bac6d714e905460a880150adb00345c345458712117e3c182548563145c0184151827a050402c82b104e200340038b0b00262ddc05f84a307421e1c9258239047e050c09f845f253a24040a88b708563004c56482b100b22b0c2c2858d0a8a128c0068abd1715151628481af02fe0e843c8800d00b22b0c0a1813f16e24a745998b6c8a13001c0068b0a88bf0164561800d166612c2160c059158600345b542b180b22b0c0068b6b07320b0400682b1001a0e843c692670acd0b0602c8ac3027a050430a82a7017e001c25185450f1a499c1608b1708be142459b42c1827a01640c9800d05822e2a2b2c17f02a90b0609e80590326050415380bf094615143c692670aca1e1c925921d001a064411f8ac30ace15b459982c08adb01645618143027e4a744808beb02a3070c0a845678a122e822b2c05900262b0c5f68c410a1231622a2c059027a0a9c0a0898b017d101e20381688a43050c09f805a80b301640068b7e88a7050c09e813f11da23cc06c8904882f2ee407c8b4e843b105c10e8c46882f05fc0c38c24880f086c39542b1973612ac5c3415182fe054210bd2670529052690e8250817b13b42354059801a00545c3837500b2101c00a80bd000e004c10b852115ee089c09e83670282052425180bf04e20ac455084770436000c3958785071230c463d89771641052602c8015017a001c10b852115ee12c205ec0070a4201642038015027a0504009800d017a02fc263846d0b2e164c1f1837506de16341bc859f0b7616dc0d685e501160524480841708a6151458540bd8026101c02c8593044e16141ba8367017a0ac441086470abf15543174545876e2e1202cc00d00b11486018822706de0d9c17e8415827a04fc07744138b0a163428b4059880e01641d78143027a04fc5b18413092a0e345cb84150ea6086c57b805b01de2cca20ac247080e04f40a08797045e09c41708415017d104e203822706ea04f41b381411542104c00187910742128c29080be88272bdc2394059844e04f41b783670282016420980bf169a16441ca441380b2004c20382270b0a0dd42c683670562131c55e4059827a04fc0768393037a050c09f85970b1a01642094533837a0582295c41f13b913ae0bf8168880f101c2754527946e0b02275c22709d5148600982b08a370f241ca44ed80061eda275c5850c051306011809e8963000c41d445f966a131c594445988060892229c143027e2ce45c888eb0d65111e25684b31945085e223821718ed112e0cc8176888f085c63d83bd16411116405829488870e7c0018790887f0e4c1d78b94884b31042838bec882b11b401844078b0a04f409f858d0a2203ba01ac21b0e450006000803487c300043f043cb80021c921d5c0010ad90df6000871686ab00045b2434d800218b219cc0010c2d0cde0008748866b0004258432f80022eea196c0010fb90c8e00089b8863700045174319800228b218bc00124510c46000869c861f000435e430d80021b8a185c0010ea9099e0008266860f000449642ff80021b0a175c00124d50ba60008b3c85a7000491b42d180022442165c0010e75019600080648593000431b42c780021eaa161c001139d0b0600086b4856f000435842b380021ae2154c001250d0a5e000870e852b0004926428f80022242146c001242d0956000859a84a3000450b40038002000a127c0012449089600086ba843f0e042cb858d081908760c48187182d086e00086c08433000493d4217916e2cac1db8c88842701dc008842a841f0004526420d8ec6190a105c21b036908164dd85210792242c0af420387960f240da420189e603320fec539093d07de1d785bc83db0fdc3ce86ee83c70d0c05b40cf82b6033a0f0caa9074101b6060806c839f0a9447e8794839b157423a41bb802605dc1528a6c8343062c3ca852904be2bc4238418b8bce28740b6c4f108e1022e1be884b01160f9a0adc4ed09e611c2094c63102520566275890a829305643084147868e0d041b18361047a09920a2c2b90452094a095c12b23d6142c853412b8a0e14148594121867e0ad208fd3030c89043608686ec823b076c0e0411383aa043e0d0815c821b1bdc05640e7863e043a064c31f1645022e249847281030ce408f4069859a20ca026c807241e487425582830f9e277a023c5310aba0dfa00ec01d0a0e142c8ec401da14a141484c4001809a003c0a28047003a3ab4000850b028a007476c4057953a41bc2829062809b011c00e8001028a051c5ec850b21e1011e00e800109f601344238145028e0bec29780f301020c7c023806901ce015c0f98ad908ea) (ReplayFast.packedGroup 6 0xca61948d531ac2091c68543298652360c1268d0e865309141218d1c85631134136c3d3072508ce238891708e9087624a81b684070e4c20480a683e7139c26541df8a0a0b4a0e9c3b5070906fe27d846e8033006456d41bb803230a20dbc0190ae1011e00c8046828700646134069803201a20a0c019156d04fe00c8428827b006424c40f98032077a06ec01903e5036600c832881af00641e1402d803200b2053c0190fbd029600c86fa812700642cc406380320dfa022c01904d900c6153823c8043117c1c5401f8a1e11d200cc13f0286008402d83fb003e000c3d1801f05620062010c019158600845a3801f00c604f409f80ed05c22ce4007890316890086010801f0032105427d82b30f3a0fe400c813d027e03b40a18419037e01da010c019082a13ec00f80030f460fdc2018b90803f2bdc20a801980c600842c985850b1a006402284d10a2e11d400f8c9517ee04ac642803d0679007e03185850b1a145c00c859300420114268803108ea0b84223801f1822303c5fd8505101e302200fc5850b1a145c00c859300420114268847500c6111c04980450b0a163428b80190b260084268836708ea018c2238375027a04fc0a080f9001e0ad400f86d112cd007e02285850b1a145c00c8593004213441b3847501f200140a1813d001e10941ba82b500c6111c0a080dd01b2029c4cd891911ea007c1458b3481270d9c1b785850b1a145c01882fd0032164c010804509a2018c1ba813d027e050449d89b31302029452c82b50466003c51d809316c5029e03184470961011606b8045082600c2022c045014e002c00c859306ea165c1bc81bd02c2057412f85e5002e080c22981b4814f011400580190042164c2c2837506f20d9c0db84cf002e0ad40d681d3014e06ec03141d38b0a00842c984cf008a002c1ba837906ce0ad40d681d3014f08741e480a70b7a146c3038238843b08745958b1b03022c720e9c063027a05043e941bb837602ac05492ae8377018c09e8141124202944c841b7808a002c00c80210b2616141ba836f0b2e16341bc83670bda145c018847308ea06fc24a85e504de499411c81b703760ad207dc7d508c90066022801901f606fc0e98b6b1716105e18887eb061d087e0a4894a81c7107c2a440198b0a0d9c209855501ae00c40228473092a087c23a84c3094600842cb8379037a06fc0e985ed082e08cc3158161085a00640718901075e2ccc2588b86885b01141ba8379244d105e010837506de18c411c852904de1e9400c421f86ea0dbc152879504de04a40df844a842714141fb41d38b0a050c09e85970425038e0a1814103a600da053c59306ea0de42f285bd0016005c0d640498a0a2b02022c5970b1a10340228049014e087c07140f98a162e82071cb5d16720c343d1854900222d6420f8b4e814f012402280f91586087c5a14049807616142c680e30a2e011420b800f009230445f68401044a14145fd847308ee2a1a024c0e3008a04f42c2858d0a2e018c0a0840100920b046538507017a26ac0538932882f10041ba836f06f20d9c20b842d1822280421ac505044910b61888b8a882f16142c6851700910b06285822481c72b0c07c404988e611dc10c4045858203e4561852116962fd401c8c830b0a050c09e858d0a2e142c0188b8500060acc3d1870907f20fdc0718419009201dc0dc8044867b12bc05e42c18b0a1634170833c81f72b3c01840f981ae04f409f80f901ae105c07d82c107fe14845aa441781ae03ec20082c085630ac41fb42c1844a0ac609e813f09f603ba07dc0d700c6317c1588c3101f60b0417089028563003c5c240d78b0a0dbc2c6836705fa0ac2031c021082e0fec0a1813f00c62f7c5d4840301ad018e010841707f6050c09f8063167e100c5ef421f843e148220bc02116ce00845f48417001e2f3c2168af7044910b60108415179a00f49244417804213ec285841517990eee93b8296867b00c428b82c1827a04fc07641518a6608ea099c4a308e103f61d7839481f704f409f80f995ee03ba06bd29d167d016601d821a809700ec39940218a12054402c8013158616140a1813d027e16340a080d717da012c010802311b6237406c851711c1012e0a8837900b2004c1ba801b009606b407c8ac301ae2fb460b8bab01f6007c049859f06a503ee0a880f900b2004c5618bed0b0a04f42c681410b21012e02c80131586035c5f68151075e050c09f929d168a2eac5638039002a30e41db82b718621b743758393072a0fec23b804b003e027206bc2c1002a035a07cc143027e0504473801f1219035e0a88059158616140a1813d027e16340a0859501f200840c280230306236c46e80d901ae238446f8515032610d44718557067a03ec60e929d082d03ee350815102660eec1dc80fb027a01640c98bcb17821a145e340fb81fa03ec0b940f98036004c1ba8143027e0de42cd81ad253a03e40a8842d003e01641bc801306ea006c2cd81ad028604fc94e83af158615b41db800d16660adc3758b63170a1f4404e442d80b20de400983750036166c0d68143027e4a740a883af0ba210b45dc8b4f0072086c15b872b0dba1bac02583fb02d60e4c1388c7704720e0c5f2442d86f2016400983750036166c0d681b5158616142c6842d0ace144a216c3750036004c1bc859b036a10b40d645d186f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ca271c5390a290c8627183e7064205823f9cfb91f8219b47de45678ace1eda316c161163e2a12273c4e70c5914d654a85350c891f8620483928e73124439c47df80c61f7624887888dc320343708bc48fa716242c787d28fb3297c3d547d3893e1f3e1e283948f6f0f2429b43d587aa018a289c1810ad50b2e16587d50a251bbe24480f181e20a3a33bc7a30ced1a1e37786870f6e06248a947c7847a0c5411c47c388be0e1a3dec48900411ede0bf86868f57061c2d5443d868e0cfc1b2836108791ea613180448b9b2bb42e68be28f4318bc3ccc9b7051d07f61ca81fd07251e3e0c8803104ae0bd40224771928e1f54421476787fe1d9c37a476f807a36f231ec1810ed106ae31e81aa83e307c417780448ed30a3c14b924b0ecb4a4c0aa8a5d02d51d8e11d823d0ebf02ec166875b86c209ba3aac64b04dd1d3625186048e97091c53d47498e7e0ffc3af4747869611d2064c47304760324079420d857e083201ac035100119de3c2898883bb07740fd405580aa19da31ec2cf05aa08e2274c013033a192c31a85630b7a133627484cc888b18f422286208e8b107c4ff41ab8356011219ec33d015d1d0e140828521dd08262828487165d0106020820914d51d0601e8eae8e77298c3b888148e73102c1c84643a596190a39ac3bb1339184e25186128e671cb42ed4689848a1a222e7c2a90d5229ea2dfc505042d15e62de8c030b6d14de5fc85b689df0ffc39f838708ee0ebc371435d8c7616fa1a5c64715f218d41a588c286b70914392435989de011a03eca6100f90d5e2bc835b06ae173c3d440e98a6e03a209bc13706ba0d6455c43e38c8e02542de845b07c5074e1da81d314220e82392c18902a90d0e26983428dfb1c9437e472f800e1ae2232c03d058110a6214846482530a94094472581462a4217bc03d15d1042617b8108834300fc0d0471d8c8e182c1908aec8ac718d42b186308e2f11740198bd28e2b011407c81a302b9030e1c984570186191c2c08bf88287199c0a1470ba43a1c2c1d0470f8c9e0112385d20f0dee02bc011816a8e1307244004703880600ec21a4217842e11aa378c41f1e6519f622885ba8cd30a0c142901a8a3f12141e540c785020a0c06340538de246ac02990f48687147c1a1438b8d8219a41c58e128a9b153433e46fd9fca0a0c7fb46fb8d2a16a2379c76502311bc63788243048a3ef2378ca8b1ef119f626a839b08760d063de867c805b0d040164449889201f2377c6871b1a06046b446e397c61d0c06146dd89860eb2368c78f045d1b3e40f82548d970a9c01884c70d9314b431c41238ab2048c26846c384b2097402246c1844e19a412382451bb51af61d782d08d770a3c2f0929a85af00dc16b89f28d73001474b4413875e104a1a7c08303b60d3a35ac63b14a51ace1de84128acf13c42b3460d89be1832358c3c90b6e13c428d46a7a0163ff41238f488d47121c2418f4e88a7062422946a18d424b722bdc4151e99154e35085530af51a1e6aa9107030e43822f3c149042113e6350833b00e5136e1a4804485bf13e416f85e681a3149426d86870d9e034234ec245051e1a5c2fd46919f323e842418f948ceb3dec7e482451f3119a670f89b11c75199e2c0858f0999195e01d82248cab00ec17f46538302261a111c647018616f411181ac8c8b125423946378c6a18c41a28ba68c5b1244031458d8b1a1efa264c4871759115e1ca80c308ae04f225dc6470c6a12ec26480628ad30ed41c487c680eb15a403a882a8c57115c05346178a1e14ca302c97f0c69180e29c80628bef0ffc6a345f58ab2145a2c3c3b5082510ce1428c2a869f2bd448e41b983720d3c01f8555174e10cc2bf82a5129a21cc4e9865083730d3c01f81b9005a08dc152843289ef0d142aa44f389862082207c4f709e6163c2c38395081d01a618a80688be713d42f245eb8b7a2afc2dc40a58792130c1d6851b014a11d229dc64715da14ec30645e3a4120c043b445d5a4121d3453d45d1852a208c33345cb82c2057411f817914f61f54573459f850625da2cdc59b076a27822cdc7c3215104c6077813101e5166638e85ac8713128c50783888b2f0ffc18c4595883e104a2c9c4770e0516462fe858d8d2e0a3a2c2c0390551064e4ff84b30f1a202c52840eb81d621ec0c9455788060c1a1a8c3510aad156e18a833f0d9510c62ad84308ae3090c123906a8adb00f428582d28ad70a0c4d2456787ae0e5225ac2c50c890d0e2318547096904c61a181308aaf15ac096454389f20b7c2f24533897e11d2290c1c9080617842e54515891a018a1d3c3a7089e0fa2289c14913bd142614584b3015d07ee1b6836103f60702265c669052912664b4817f0312450a232cd77076a35e2229c1811ad20ed46b544479aae25b46aa414586020512216cafb08530ef41df9192884b06046be441585020a0c7ac441382920e7a1fcc251243a0d341f6839e830b05fc0c292c6878741ac1238f5c871709346ef437f86fe090c12691be86ff3f441228f9a823f0b1437e85f5023d0de61bc824313a10de67ce82451fa90dd67d282451fbd04fe1ff8e1481970b5c06540a58ab614c4246813f00c602943fd410d94f6030408640eb8326131c01880eb08e902c6906872901610dbe2b583510aa90d9e0eb81f103810cf63a787af0f410c9e2a1832725bd) (ReplayFast.packedGroup 6 0x49dc6a78a6307b620440bc84770d9506960d2906f113a41845f090688ccb41ac1338f5c8beb2cec93286b1128102f625580bc8a6b125448486450a6a17d20d2d063015e069482e82831132087483141a5a0de087483581cb052a1aac4119069034a2f7433284fb05c211cc4e3823a8c530a5c93b8a631ee118665318f6084f7215c6a240af815e417c839827b214a1414851828f052e0a54925929324ce18a469f800b0c32425a314c17f10ba055450a8271047e421411a82e10592427a13dc0af214641cc82f827b212e426485190a504a2487484e862909f611d425187f9213d18a612a9235052a208c128872d213e1706342841f17ba175c2e083f284f700547f4828b10ba002c69f40af815e09ec445439b84aa48d414a9267051e48b428283ff0dea0e1c1cd8a4484f702bc230827b00860a549338b491ebd09ee057827b0c5222f2423c477067118a6282829524ce2d241088f648c3312ac522458b890a0df213dc84704f602ba144c6190c3a27bc2c589e684f722f4282828f052e0a54925929324ce2d240058d0902fe2854144908d0c5209ea144c505052a499c5a4800b10ae342213dc17f10ba15944008a150d9a09ec144830904a607fc5f98bef257122f6868830b1ee5211e44280ae842312ac2df40af815e084442390b086330ed41fc8318908f433c1ff828f245a235c6a680051d811bf60c085f7852e49dc4ce8f708423004476040af815e41dc108905b04e2420c2fb907a842302bc83b907b07fe084483a82550f06235c69d80051d5d084682d907b210608442fbc67f08ee11c4251835520f9084682d907b2106084483880150df9084611e82e10cfe11dc23984fb059241f2057c21104e202bc831885d115d02be05788470bee001c455867f08ee22c6239812308e122ae0028eba9123001476145f7851e48b4138885d1a82351c2fb867f070e279423b847308e20034091484784e221744554301802233b2099d061076a165483440af851e48b444b828f245a0a5c373827120ce002c69c8369002a3f8c1f0873f004611dc09980ae8423084442388bd04a2483c46188b1112202d418048c3852e49dc11c823f12f61594460cd45117f001475c48bd917a22ee45d818106d2005444848bba1160a0c42e88ba917b0a5c93b8239047e25ec2b288bb8016351245cd0950ad63dca45ac0b51a89211e8329067108e4194147922d20ce27640058d389133226483548af9a8618960028eb689f3422414189491ecd12d60058d428423227c457859d042222c4180c251241e22d444882970dd20944403920f0dee4874447888111462634906816b09661a34503817d02f618942d88c050b660c0427c92cb096922c6128920f116a22041418007116122d60bf8a15210e4234311c3b707c1084614b9277047208fc2b288b504a2487444788a309660a2c3118210916f001c6a348b5852e49dc11c823f02ae159411e82e1052a208c128872d111e001c6a78d471a921a1420f85d70b861992459cd4b13423422457c8af002a224442e800b1a7a22c62d982431a1122be14b9277047208fc2b288ab8022002c67648a39d260014691489f851e48b444b889d80223ab244cca7d1eb9225e83090671d5a0ffc00288d71a71224e8668ff10d1a4232448c28305163f9a32bc4010cae28641bb488f9d6a00146a0448389060df2446d0bb13423d9a445c37d090a3dc2444ca350745221e1858f64910b419c1858f5c910742a48578681210d220669e80051d6121fe1228b8c90fb06041b4487b92f63da242fc23f1325210e257807a8ccf08fc42f8842899b18d42b18013014f199c26680a6859712ac16546e196be1e3203dc6e100f521e614b828f149249dc34a8477177e055243acb8302a9025604a8647144216f2183c3070cda0fec506472582fe0a5c1b4927704e2296c392487185020da2437c2451331088e32382230b7a0d8c167856311751d5631b86470ea921b6121876c90d70a2c1b44869830e0da2233c98f08cd219e25583bd155e1f123fac28306d1119e233873b8faa277a390c487049a298c39d89870e42186c3fa4865895e0a2c5e287298e52284a431c6470c6d21860bc8c0690bf11dc576485d82fe0da242dc1d500891016202802090b30eec2b2485782fe0944147920f249605ac52e856490a711d440786389027117c4af479982fe1cd2365c7990b791b2623a86c904791ab636584748867091414284b3102610cc40d874f00461ab22e3c47510a611c227bc2450b65112e23b85c6805b112c016887282b3056427b4493a43a483c1d08b2d02d50f7624983dc8a13030428443dd87ba018a27bc23d09ee18c208bcbe3022e11ca311c3af052a1da44058179180e188a42ac2850b65214e2508a2890a311847ae805704cd211e2cb906087b3128c256847120c50f561ec83d4908b06dc82f41af830e128c26384c31fc6418414083bd035d210617d80308c071134301483d8aba18e22bdcce30802363a268c8a901e9109e2b0858f084e134220ac41514fe15ea41dcd79050234b241bc6a5048a09045db4833a52205aa418c3af1491207e282850b211120561fb87b10ed5056e0ad80cc901f1574514480386e2200c24884728c5f18bc51e863886b318bc1ac8474901b35b46d181811ab11fee10a81b48a730b9c117449f8afa15fc24f451594ee)) (q (ReplayFast.packedGroup 6 0x21ea390c63d219110760998461009a107400e87970e4242823cbc71121491c861338f62883b04cc02687210632141412a87b516921072390c8bd0e23095414687b5254219ae19c8a4508ee128c5f18af90cd61a0c606451da12a353c3dc8ff8883b0cbc7b743198906436a119d06f20d21c443808fe282670134099905f213208cc84d8181063242141b4827105023fa455084c710a50c66099804d20be08cc31e909a8467426482f8319210a107411944b58486482220ec29724ee05fc42e8155050209147f4828921410c6682f8857046734fc0028eb2826708cc0999063216a060418c908906af0a3c925899d1ecd0c663908857096904ce119804d02660c641f5835707fe09542cb878311ae23021abd0a9215a178444783bf13b21f8c3d54319a1821e5c846831904a242ac907801512ea3fc2099d06507d604ca119c04d0466418c85b8255051e1e0c3f384ef111908ce0268233113d0cc65b689fa846708cc198835707fe107412a828f0f061f9c46b84ef0a391a866918d4b0d1a34f228ec67f08ee2a8414a923d1102228c34687a1116510768438255051e0a5433f87830fce48f423b84ef154242bc3468fea86af0cc4855908d051e0a54925923d06ae224c86682450aca22da1abc255252a432c3fc84a30e8d0cc63cb83ff0b3a185412a828f10ae0a5433f92950f061f9c41184770e92223c1c384ef08e211cc1d883b3094612fc27d87f90746145c20e851d11661e842e8866d0cc617241ab83310d411e860028ebe8f2f215c4558d468467130c119476d800619da3a4c8911a9d1c8618c90a68e2300c4153863687d7130c1f546fd88ee11d440787a0846f059411b423388e208cc23b88310db91ab6261834b01c10fae23a8471046628a436e8a250b02002c1f5431783920c5a314c7351ec5189e11b82508c3f165c4434619890643122fec18112f629741b445f78c7617e22e6c45f0e7d13961f689a686bf0eec4414327898e1ab217ec77d0fd213ba16fc3ff0b9a11dc3a4884f0cd608fc57e4289898e1d1a11bc72d112906961338f5e81f70ce4057c6bd0fa1026623b851a809b0134840809920ea095414b929500061d040068fe50e8a41f204cc2ff00221d02026c0af009a41b404c909301f61bf486340fba1ba424c07d90bd0a0a06946a6881108ee0baa0d2d09302fe17da07dc59d01f6436412288591a9a204423b8f710b220a5c53e82bf0dca027c063c4e5018d03ee24a88111ee21e646a64099809a41b4057809921b203ec86381810c5103ee7b8824d10ae35341ed881108ee0a5c2c892770c762c940aa4099a1ba087485e82bd0a0a03ec8638f7103020ce414b847724ee055411f8099012e183c30882df064e244a07dc8571a9a204423b8626809b02bc0d282fd046e03ec45d804d05120b2c30c42898a0a06040be817b17fe30048458f6921520a0c388824300e212ac17182e50eda106c20e87cd06bd013684a90b32192013412840fb851217f42df84ab01f61b3c6a040fb8a0a05fc30c829524ce03ea30cd0870ad63d922fed09521660a0c255889d1a9e204423b886d1ee50a26005828909f3211c28d4289913a353a11bc2fd08c20af40d280af0c3213e43cb82370e420a5c2828251052a49dc949880724ce0a2430f8181142617f230fcf6921522e748624289836235046a588b51a8a12ac0c082890c3d1c8686481810e4108de00d817f0362219c14b850510ba49dc1388155047e0a2426582e1046d219e86d90b310ce43223cbc1a50c3202bc17e84f90f2e0a5c93b800b0a851e5e0d28619015e0bf427c829710ba49dc14580150a6913e63cb84f90a0a230a21ac4350fd60ce2461c29524ce03ec31e90a88f2f0a5c93b800b10ae35146a7818102aa0ce411f84770472183c1e38a2a8d9f211c40840fb895603ec3674721a1b61c847b94619815e0bf40d28301052a499c42b84f90672291423b84ab1022350227cc2cb21650c06005885706010bf60d280af05fa13e430c8251052e483c93b86e910fe0a0c0b581811ed21e5c862487fa11642444b28f608c33069405782fd09f21862358d0b521760a5c0c088c28c33094414b8857241e49dc2a18619016a22fa30cc28b0bfb001c29a45439a8a352c4b28d088a6b3fbc7fa89651e8d13e605781a505fa13e429a90b5211206043fa4535815e069417e853489f314d431e90b485fb1ac427c82fd217621fc84442fd85fa0f6c30c42fd852a1aac14b929324ee186440889cd0ade11dc2fe828302d605e42de85430bca00dc1b1836b000a015417e88c795a648322fed0911ec2093453188610bf913e610e84f891730a0c4a4489d82fe22e230cc6191a7a352c684888b850629f230cc17f11160a5c42e927705061862445c17f1ede15ac84846b18d62222c46390bb052e0a5414792770d561f9c85b866d113a350c1ed8811139a11dc1fd85f90b9218ec2ef85b6913b05fc44e48c7852a215c35588c507b620444e68477000a15e473c8ebf0c7609342c848c59a9634246a3824d115f19b42ff889988ee06da445c88b1132215c4574899892a191448488110ab2128c28b8a99071e0ebc42b86cf1a81222e358888b113217d2461d277113b298c7b348998bbe002c14788570fce351c6a5866d0b920fec49f488b80160874365c8571a851ac685f8f73043a436c126829710ae) (ReplayFast.packedGroup 6 0x77c83f820120ea094412a8295052e0a3490e86ab24ee1a7c83d866d1ebe093453185fb0b4a16841cf85c907da086a100c037009a02ac82d9077028a046a0efc21d01550516841832f014a41fc83a8f5f049a41ec336907d083e095414a92950d5617fc07ec47701fa0e7a05ac41f03bd02ae01b907320f602ac05a907481f71cfc50585fe816b3abc00286231a7502ae0088eae80af1f9c2774037828a02d401b80ab009a080411680570302094414a920f0d36499c07d87351eda3dcc7b5816b0bc2291413886130b5103ee84a908d01f6423a02bc46120c241bc02b9069083e0ce4107859508ee0fec412422da15243248618505083e0bac1078477071d08060558145016a118401b800b03620af4100822d0302094490780150a3a0ce428284770f9e17a44f6823712ea3fcc2f08ff0846f42342f0908e845b417469c818706d200541408fe28403004475c41cb8d3609420acd0a92192430c3808fee828b072c0558159009a02d401b88bf040206040038251052a0da434d926704e208b419c8a4508ee128c1ca81450c6908b68598ff9022e435a100c0051d59072e0058158835f0fec23b839082b3013405a8037036205640e5861520ca418469c8851030e0ef40d7415982b2072e31e827a835f094417f86990d3600ec01480270b5616b42a58a270cf1056623090651a72061c15e80570cca34e400a8fe31eba030449188fb0196080430740b5806e056405a822d20c502d605a8159006e02ac0268237035e072c1fc88be83974174837828f0d2e41ac1c081cb108a11dc1e185fe835f06bc23f83f989f20fe455084c70922123423a841b0a2d13e6147924b10fd134e1dd835a88ff351484587991ed106be832905d20c234e40c381af077a09441b4869b04e218121fcc181051e0da492582810a690d5e1dd8a62846f0874055422da16a42240c0835682b300dc055804d045a02d411b86b1006e01341fc88bf03020da413886c9047212fc0ac441d84e20da220dc55d0c5d0fe601b827b0e4a0a3c9258542878f0ef4119430184e2217a11bc21d216a429c0c090b70c4a350c1de90b90467107c47440b5809a02ac01b822d04661ac426180b501c108ce10e8015001642d40d88951217208747f6800b1a863d9c06090b5216e17842908e07078e03344928aad0fc217a2116d06320ca046c83090690b2a0ef475680051a71046e26180e1043a02d6238880f091a18ba01bc0370156013405a811b04660c0411682370a0a1b3c19c829508ee48f49338a4509a6107412285af04ce11fc3eb82e305ca09cc7b284a908360e3e1fd838f075e0fe220dc28f24961414107841b02aa05fc0bd8b19162a05ca20ed0af095a0d7e75f800d1fe908de1808237216508b62309095103e08b2180c01500161074180828109f2436c3448d4e860313e484a4233819e08cc3888237a12a3dcc86b82430e6a107c12882370b6508b684882671ec1046e01b804d0156118415e80570cca41bc2ce86150be2191c067906120d21c0420f9281094612942548af914a60dbc56689af0c7e08b408d40b5806e013405a835f052a499c18081910a3214145228559095a42bc1338f648ab33fd41338f468a3342cc7b98ff91352436a272ca451ee5107627c8ff886bf118402b8664816b013405580370c8e033c0c880b504660a5418d9267104619ac7fc4233a16604ce2b99267104619aa08bc41f043d02d61199060806f02ac0268133006e02d4844811721760a5491e868d1fda3d9c3cc80071a85045e20e90a7019f002c1e48222816b04cc19780cf051e0a549258697247a045c1268a63016a05e40bf86a107b620442c985bc822f3d84122868d016a3d1a067d0911ede1e6427240b59542131c37e4037809a02ac099835f022e00dc85f90a721760944147921d0d2e42dc33690b9083e0e7c1d78395072611dc2fb8578806f0c9c05a82710532033c147885706d21a5c0bc8749118a0f6c01b8ae10b7513963d08d4a822f04cc08b90a703223fb47b390b9083e3adc00280c31a860ebc0bf839f0fee2b9a18ac637047906460c88031054e0c543aa441d84a2487485c841f073e0f661d780c2822f125432289090ab2045a1afc00b014a1b2a099d06f20c63d74099905d065e41ac2b881cb052a16cc35582810bfe3f8c1a8c47715410cbe24a83198e3a2f8c425847282670294830906f064e087405a8fe320d609c40e59069052a095420f86ab06d24a541d1839f02f20f641d784770bee16f205ac239047a1f1c3aa40ab8266107405580b50a320cbc18c8619051e0a5c1af922d16da13942c3431986a20c6205ac0ab083a02d428cd05f213642140c08628828b0ebc4bf40b5809a04cc055841d110a02d42828351051e0a549259267169214640c0897b0c3e054c52284a30612060412a92351826094490785f114ce0da40ff827103a218e439e86830eb205142654519a1520e6c86043518a0a094414a920f24ce2d2400a8f6913063d1a05ad095219206044388ff9002a187c86840ab883a04cc23082bd009a1c8482f801d214a426c0c0828f249602ac4b8819081570a549338251241e3fa405a8a4504e202a405584a30c7218d41a8851912350cbe2308057065e41aa390c41d02662214390850510ae0a3c12882952496483c9338b490f2e08e41388769116a060445f4797847e))) (q (q (ReplayFast.packedGroup 6 0x4741378ee50c160ffc1bb8ec48d6302ac315c2fb0d1610f405d80c904b62294084443d85f64bdc21e80ba86b706241df88788157005c05543598d0a11120dfc477037d02ae055835b06b23b7410e800b040a00ec6e084c583b62c0c5e1816081573b6c1ad809b1dd60a5c17f86e9007602ac5038dc105c229bc08e8b0300161fea1acc09b1dc609543c1800b1dca2764678420589861bfc00187a309860b4c1fb841907f61b741cb8205078a0d621adc62b098a130c3588edb1dba3b14776800b043a33c47748189048a0d6c40d871f04e24a8431c80e11dca1a0c27d866d0cc51ac62628015098618ac74b8ec508e2002c23b8cf1129e39f2262c6c90c561ac4262829724ee3b6c76e8ec500162424678835b1dd11b2635884c504aa3b943c186a5941e1cfa04dc017013515f6052857c89cb0f241c9821d0ade13942bc457d803210c204dc09b0157005474b409b8156002c17f803b19e237040ed8a6f02c2068c11f879301ee39f4060809b0acf1b6412a454388020bda055c59d0155037e35280de8a7b15f429e453f8296150a274c58f0acd0a6e14d84e8819f005c06741f183ea07c2190c53f064111b6004872e857f00ec3b7414388da050a0c2c1830309031e15f80c68c57005c77180ab81561b2425ec0a5043a17d425e862a8d931b24055462b879218ac49f46c9814a242494f893f089a15bc359c5f50f6e209c1b985e48157005405540fb8cda03ea332c3cd079e192a055c0ab002e1994358cedb1d2e3b1477582850b66090c73e46a18392155a055c0ab002e3b8a0fdc26f063a07ea33cc015043a1d6c05d40ab8156005c33c8689866e013233cc0a5002a19ae17d868b01762d4c1b0821d04dd02ae00b8ec50156199635684308cb71dec07640ab802e02ac0268eed007a142c76e80011dc9194e01e8652815702ac23884770da63b72055c4a31dda3bac0558ee68ca71db48bf40ab81564bda29ec50d0a7a11ca325c0630a1a11bc29ec53d02610dde23b8376820f15f4083850d02610cf63c6921d0df20cf2309c00d0c2500d601d80348c8b0014689463f81820092314c0051aed189e0028d788c4b0bac3f582248c3f00146be4619800a345a129c25317622ebc95c42178956085a309c0051a59183e283803d05a5181620f86268bef05e41f142198076000c3d184011826286410c45e987b6030a2d6c18110e116ae0f286cc8b4f005474f45a59d0616860058ce88b33141c01e8593883e0b4a2b9c41f150113ce94a87c48863130c07084f308e2163c2188a248ae30fec50f4559807a0d322a5c0891239034622080d08a87058c0bf880c8a6b09c411f89868a330ef428c452190ee0ada28ec83f1aa514660c382d08a2f1a0c2d484f58c7618ca276c3bd0f5513361d785a688ff001468844698e762f9a219c4ed08d10fa642b8cf6874b12142008020871f0ef42ca435d847e09c4329432f850a252208fc11f0c4108b62ef835c839f0edc4ae88d10f0d051601d8e02819b05244ae404d809a03340078517028a002475a8eb9051e1a5475e8ced1d760ef440e413380120a9411c83150a520e541cb845509ea0fa2066c057009a005c28c800f099a3ad202bc1cf044e146402b804d045a0cbc1358133001e02941978227001215bc066802f105a3a4c6768e790f76030449441cf8a32015c026822d039e005c1c782a509d2106c1d28238871f42547f39089210e1c0484741cf8a32015c0268009045a029419781cf210e424469e905d1fce3d8484782550182093420f92950db203f404f422d809a051423f838f0a2e11fc0a28057009a08b428c8009043a10cc75f45198026013228bc47f1d5908b60268009045a0514026800f1d6a3ae4676882d0d6508b6026801708fe3ac4026822d071f3ad4009838e899b3a4c18d8eb6871f3b04128921d1d7a107c3fc89ff09563fb2116c057009a0e3c116848d1d6a13942668ebc89cb17944de82d90471133620f8251243a0e7c1d183af094614dc23a8581145111fe007804c88673b047498eb5086633b220dc64709990f2e25685be857b09342e7423789660d52116c495071d066e2578a4482b3062439a4057809a0af41168237009a106c1e5839902b2003c02b4159854a08e411e87c70012004c18a823f05ea18ec16c81f1008a23dc0bc819b02aa166c2cc815880af015c23f8ebc80af3ac475d82550cb60a3c3c180571d7d11fe20f85871d71106e11b814508350f2e4428236845b08dc230847f045a428c255801d042d08b6026822d095609541e587b5090a139227cc4ab075511fe11b8145212e106e8598bc906710dee164828f05c2492c527427b8a0a0cb211bc04d04f6426400b823684f709ec02682bd801e3aca13dc04d002e09ec1bd82bd001e0ffc4168ae507f3286433f41cf854a073c11e831505ea192c1e1c04503e2066c47b439189b20b4a1c7c01311610af60078eba84f709543c18017112d08de85382550f0642dc1ff88d70012350a116d0cf07fe4354004841f107e3532100c75104a1077e25180aa834b05243a24145802e0132099c00f1d5902ae1388354809b013401b90830156051409981df034a420a0efd0790a0a41ec83e828f05d61a543f38477072a0e5c1d783fb0b4d04ce8418133034b41fc28281a48267420c099905a828b02ac01b908320b6013483b814520f2) (ReplayFast.packedGroup 6 0x34c223cc90f06d10a166d885131a41066e1428842818b169c1cc85f30022066c23c8621018a3d1223cc5a70b16002c141885d19d1066e00885f30b4e3c34008800b19ea05fc50a872b0f6a1fbc0cd8f0e818b0df423c858b02fe1414147885d04aa0a5436686d5249609f414082730f6a208c2b28801148a090411481ff09962ff42a784b70f821c1c05c80c502760092310c00b0b16347a2f9c0170b4e004400a82550f6a3bb4775819b1d2d16c62c58d0c8b4f0004278857d80223b32278c57d09e2169c2d8817f00021b3442e829703ca09c493b85651002267412281c3038218dc3238fc88b6305fc000885d052e0a0c93b899d1f95169e000800b002233e22bec0011389157e3c189cb1f0d14fe00885a689e313c429f80010abe3c7c42e800d050241322afc4f10a7e000442e8297050249dc53c80151ea514fe000800b0a7e0a5c93b899d1a2913c600580010abe35b4278916c8abf002c000800f19f23c7c0ac8e8489e305647c344e5867238fa261c03b1b8512f623b809e88df19547214451890a0ce21e6c03b1b9100060088000867f097c11d89d3067e0f320a2c03d028910c6145807a86ab0a2c1aa442f830e1b32100c29725260a2c509886104010fae0f28a8e814b0a142d987790b61026e04d824301490f3e0ed87c8879b00fc1f541cd97a2073421743c5848614e21d6c24305ce0dde117923d05290dae2f985b886b30a044a4420b878a1f8208dc2e10239029612390ec81373dd41228f8e80af0a0c00fc36913d616ca000c001003e015c1054001800200ec08d801f0136058c1ac80151b76076c005836b014a08741bb8a6e86d70d64261811b002a11c423b8ea30b9a3a6a1acc0010076046c00f809b002a3aa46dd8e9903b608161418a4a8003046c00a800106b23a6a000c001003e087410243598236005404d82550f0628fc3ce89891d450006000820b802a026c00f811b1d5239dc1058e9b036e00640a884771d4e0eb411f858d1d41082e0b18ea304163a9c180c2550f06272a000c301043a0002180c09b0236000400a83ad1d323a947548eab1d4e0d647504001802a026c08d8e991d4a3a8c7548eab1d360a0c000411b8236028c00f809b02c6015c105801f0236015c17f803d0136058c18084e5036e054423b823f079e3afc75c858d1d810c0601d8255052e1e0c949836b079a10c44e58f0d06023712218cf37060237321e6ce8f060236e21b5cf411ba20c065de8a128417274c12f823b067e0ad41b5808b0aed046e105801f0136058c08d82ff0076370c0ed800b0602029410e815d06ef058450489d486033bbc21884510d5a3bd2000c001051e0d5427d922d09462704237420b8136007c08d8efd05160bfc1b4803b02f229bc6e1411b81362a5c00f40e183b6292a055c15f0416058202bc0190afa046a01bca3302f2057c11f87a6803f00dc00f84c301c211c4055801f01c2029402b843081570ddc055411b898602ac238843102361234529862f0ca20d8c577405789860d2a00fc01f00ae3b3c14b87f125263b5c04d828b12ee002c6774057803e015c01b809b0c7a3cba02bc01f006e015c00a809b0c7a3a8202bc01f01360a2c1b4800b121d007e04d801506023b5c7698ed91d2a1a1414b828b04a20c341b4880700ae05e4310863b003d0c0625e821d006e0f34786809b00163cdc681876d007a015c345830125ed0f3601b8015013613c442b83cc89e3026c01b8251052e483c93b830d0fda015c0f2868b14e630b225ec037002a026c0b18297061a015c34582fb087a0774245cb5304dd0f3e00a855e806f026c01b84f1002a08741e786ad1d323bbc77a84519cfe130c238800b08ee122c67943cf813613c401b86ad002a114427880370d5a026c25e83ce88a3114474a44bd8302005414b84bd24ee267473b44f189e23bf4763809b0c56005474c462b851621740058cf28b4300ec6df44f1806e026c10e84f11d923b5c7698ed905063b4412a83550f0614a625186a489e3026c00a84bd1d520a0c42e83cc897b026c140885d0b66090c2d0435985060d621e7c0150136114475043cd801633aa01bc037079a005474c809b051e492c7508ea70d023a521e6c3cd006e005474c809b002a00dc7548ea7050629f473b43ad897a17d427483ad253d00de04d803709860f3c278852904e218d431d8ef51df23bdc763828f0302167e2f086fa8a53026c77a887d1d8d13c61e7809b08a30a0404d829706d24a4c005890f19de25dc76743cf806e0f360528430806f002c01b43a98b660bfc01d86c0806f026c01b83a90a520da414b9293121e3b1c767859f19dd00de04d83a9006d0eb622886b287530a041458efc806f026c294809b0146058c1b4829702f20c3401b801f0c760804251847508e2143428784f100c6199433e83ac803f16f41e683cf0752007c32545299dfa3d04681886f1dad026e00b809a87d702cc03f804483170bec297807f1151046e23a8471075a14c42878a2500c60f14410409b802a026a055c11b07d5026e04d874105fd026e055809b0a52062a2afc2fb0d164bdc31580bb16a60d1c08e8678831702ac0c582fb0d164bdc31580bb16a60d1c08e86791db9062e0c580ab013614a626180e108e20dde287868b25ee14a4150855e83171ac4055809b05f61a2c97b80bb16a6077404583470316)) (q (ReplayFast.packedGroup 6 0xa8430485a109ce3b440ee83ff008a28c404481d71d9e30b402e81ab0376103422a85ba82eb01b4023805101263b2417d81750176078c29784fb060e3b420bacec9083e0024273413f8a1e196a049c051008e107c764800709cd0146023800d02ea0b9c20f8047030a01b4345823f075201442fb803b012600143408d611aba19b43778d0a812701b497b82a105f62d4c345809304ba1b0c06e8c2d03ae386c09f8a311c3101460368185001e0bec5a98399017610f41b0836503c607e40848005035a050429780510a1e01dc2158827089e109c2dd847108ee1b141db8446875301b4007868b047e4bdc13882fb16a6107c0238fff21c244242d6910f054200141d48093221a0a5412a866d06d21aac94a85fb02f2302c1cf43a99aaa1a1c1e3910682eb107c88880050751024e12e80dd185a024c04a4047830a01b402385f7007a168475682fb25ee1a2c10e8b53019209bc0ba8aa483f74bdc02640c985f61a2c5a981fa808f06140368005001e107c2fb803b007a003402682fb25ee1a2c138866b008e376c11f8deb0192335c28680e701da04440868a11155517de30481848b7f12544ad87cb08e503be19b906880db01b4769806d01de164e88580051abe0edc1f0912e81df01b4769806d21fa061400790eb001a4024140821d226629f47be406d81de01b40c28ed10a3b0c1c24dc25509f64a5424d87f889cf3b442df8cee81df01b4077841f21f60ffc002851c895f0edc200803b0a5511e6285859281df003c0068005083e01b41c081850b0e094414782ff243a48b401e895d0ff201346ae8d511a1634946ad84b313960a046b180ef1ac10ea689885bf1ac90e462598a50849f0e5422a8b6880db107c036824f22220e442b6804c872301b41278ec9030a01b412790f3083e00140068fff001e438414084af220e03bc8868a7d1eed03be1cc80ef094612e42fb8832849f061431281850722011c1274391830a0034002800f0722011e10e841f036e12341018255252a1fe41cf84a3075e11d431783930812011a101c1b7091a080c23a850f0fbe09b6204826c840712fc27382028723107c2f9803b1c2638446f58cd705020ea423c890880db107c03686cb0cc901b60c2806d072208747638ed71daa39ec4458ec48723107c0098678849f168420f8391049d1896026803d0c13107c2f9406d830a001420f800f001a01b486f910121fe16b47fe406d883e18243a1806d03263dfc53e821d227101b689d8d6500da3e02304d00d1e923fec80782830bc629f425189092015082614a866d048e23fa0c2c1850411140697b8688830b06142808ecc830b14040c2841f22460ffc41f80051ab1178e37087f88b7f0ffc41f4307883e0c1a249c4930e9e1ebc33392088a9f10045214501830a107c12a837d07564a5491a8463073e0e0c1f9430787fe083a0c2c185041344941049009095a16fc89b4209801a3b4a0c2c209030a4414879841f22221c045f08fff221e0a9c97b854e830b082428090f71d9a1b04801912b030a0b9e358804c830b44ac20f800f21ca16b489480051ab24bdc13891230bc6061489085e105cd0616895841f0c12128c891868b047e4bdc1388c211846189427d834b224e0a542e886ab06d2181418381e906060612312c2fb16a61a2c29780f306de0c7c57c826e8c1305241d145e38076100c19845ad89660a2c37089fe86ab12cc1aa4501822e14048078579883e14142bc83fb041d15e61cb839308ee0ebc304876a8a0314042bc82a725ee1b4a2bccffd001a3b1a280c5ad0d6511e625186dc846300f4312420984623b3408b82088463082411886c885cf0ef423c4231800a08c46ac8579046244ac00790e50502140402682e70e62038a280c231000a356400790e50dba128c140822701de449c53e8f7a8463107c5588a9d12961e3491e8ab1095a003c380850121e20a0455585e304611be60a487c48dbb0a043858250841308247ff86cb801a3b22257cd55095e4a2c4bb42098d9208243658ecc8da7166402646cb883e3b64353c505041e1fac1754209844e0034801900f0412013401e80b484130014692841f201e141494084a3071e4014803900f01de3d2480586a7041103be57c834b0c8e0dbc07784df130913d627a85fa8d931b2408b912b2252107c0c9424f8b42107c12746c98d921ace35990028d9316b4360c00d1d9916b62d6800d1dad16b600685ac8d6740345f0900e8d63107c2b646ad876a19f2352c00313f51a061db867d84a248741d08a110a8919e674a8ed91d8e064c76b46659ffe43cc8888193221d19462398a6508e9193618f80ec8c971b0c11c462b883e0332273c3d309cd10c625984308c43131c23a45f385a6136412745ad97c23b622bcc38f2241159601e804c8a9f183c02645138c9a14da265c487153d12de1ed89cd0bd215e4258c64903f9074e12a92950f06074a257c587073e0ef46aa44798fb225da203c039030e0ef45b68b95080e1f942e987aa87130adc258922d07110a162058a04818b11e414280c50b4e004428d88471e8911e62f98285018a169c23c817f142a1cac3da8011002a146c23b8a1b0ed63aaa23cc5a70be6031414283c90016004400a8ceb040312bc10042858be60a1400880151e5e16b475442858be60a0c42e85a70be60a0c0058479050a21f46d78a71001a) (q (ReplayFast.packedGroup 6 0x33aa135c31b0267005c0928f1d08a23a0a092c1331e0604cc0928f0900263a6c3808f0e841b128c4a64133841a04941cc80231e4204cc7938f2504aa4a5491a874501c609ac74f420d824a0e64011820d02670a94099829b047a1f1c17a83c2841b0494011820d1e8a3cf4380841f1d52183c135c2a303f5083609281ad895609543da846b252a0e8c1f882fe824b005c780812500460a9478892f7082e3ad2092cf171e3a3c6c78880230a0a0cb41648e9d05c204920c7c1e5020f070c6164023820e008c02841318f0a1e442b440238012041c0118cf3073221340c781310046041c1cc884d005e087477b8eff1df609543369295246a0e7c02583af1b861ce43dd826b06e228e20c7c0cd1ddd04c60118ef31df2041c77f870100263a62011c131020e08340d6818f0d02095494a829724ee0a543548f09083e0eac1cf82930946090c4ce8471004612f20c7ccf51a0a0a5c93b8295247a2c24586816319d2090c580899d0b66055c17282e3040e0aec0c7859719f906b618b8255252a0ab478181ad1e410ab612a8783252a0c6c17f82ad076e25741f68386855b3c247878e9b071e2f841d58f051e1a128c32382ac862f33e467a8d0508a233a2176c03b1b890a4e74081ad1d150836098821d020e04c412a9295052a202c10682931e423c9c20f838f073e3c7c00983af01863a7c1c88f2485270c6c176841f00261a9c755420d99f234142bc8cfe826304c43448107041a0a4c67f8245051e1a5c79f86811e6622bc7844293883e0914147924b02aa05e40ab81c30b6609c42d782e104a24874146899f038207940c185dd0bbe1a0c1d5839f094618741d785a30c7216ec797420d84a2487468082ff00763cec6e8841f07560e3c4ae8f2d1e16080c0098f4109663a9a098c107026209141068cf91e42107c1c7828f04a216bc78f924b243a0b840ab815512ba0e7c0e181791e060ebc0e085bb09ae0e4a106c1070d1204c4106829305db004c75242938636041a106c24501aa058c08b828f04aa16cc2d7924b252a0cac0ab8155040e0c0c15d8317071e0bfc27c87f900760a4c25287610eba083436386b70d3a074433682ec862f004c67541319e46004c098419b8d623c9a0baccff19d61d14681413186363a9a083c017064a005c7788009002e3c740ba8e8319ee066c00983171b8e041c74e80c1048605641978f1302b60eb410e8130875b3c5478e8f1904d60dc41eb43179d06090c78a826580760c5a0cdc3ad009905d600480171e3a3a0c1d6804d1d063c7467b8f1102b23c4c32a8dc700263a7419781751e02121455a8f1482eb3c747888cf71e2a099478c841b04e2066a098c1310c8e02040ba860a891f12e41f1445599be1c0c6cc42658486121c265866d100a1b444cb86d905c2067627d8514826311cc24786210a660f8c098819d09be04141328afc889f06241df8255052e0a3c3c192770d2a1dca223c40123a110f60238ed2865f3c6c741832f1d39109e0238f7c87c3275c33b43d78cda24aa1d4c41f0ead0e3622f8b0686d7011c87e434b883e012a192c04722310b9e0239124858f011c89b42a98386280a0fbc03d06a507860608943055106ee1268a7a817b141c01e80bc835b107c4ae41838e660942056c1e1178902261b585ba810324c41a5407b8b1e19241eb853680db02342394047808e02040008ecb000a02040008047223e003c05680810002011c6ab90e31ef201b417d92f70d1600345a98271047e4004044803b1c2e01ec88e80ef04de03fe0d58aa480f70204000804700da445c17d900125ee09c45a9868b1aae438c7bc861500f619ac3b180bb10d2128c8818365222a11c41f081ad0c0e07da040c0ff0afa020207fc68901fe06ec008808081df0bec11d92f716a60a8407740ff80da03fc04080110016058c76c801519de3a545388ed725ee09c443480c9019e3b3a07fc08101fe004476240ff802e0202049c2fb024902060289113223e020405680511d9601b40288f7905f61414049823b25ee2d4c15091170e06385c133911b01df097436180dd03ae30b2049c05121c644740068a712001020602880ee80db014403680011d960014036808100020144765408180a201b400090f50126438c88f8081015b0cdc8304081800201446ab8f79183e306c06a800d20020a04060829712fa0da42d986e725260b940c180ad178a483407f855114aa0202049c05100da0004077406d80da002c0368051012506ae14b81e5148d024e0028eca80db024c03680111d8d01b604985a700da06ac0ddcec91cf60c2c76841ab8022024a036c093002a005c0088ed919de169c7628e7b1d2a01b41408ed714fa3b5406788691d9d024e0288f7921ea447c88980932206121455a9116812701446ab911f1d9603bc87180931c2e00348008a710502447453e911b033621a488a419b8186191c0c28477071a175411f8afd0c1a0c9403041858f122f8c0bac71d07cd03be0078eca81271c0c88b406d9cf6066c74a4051808e3b4c0238593008e3b4c02380ef008e061403680051abe3df400690090182056c02890eb226e4bdc345866b04e208fc8978089007638743ee8203043a44b40d89133137e061c3368926811303041638a110b9d0146023800f1da5011e0c28625030a01b40288093083e011c17d92f70a7a2d4c7648175054a) (ReplayFast.packedGroup 6 0xac09181ab03b200e409a82d904690aee0018011057d08d601581230356076401c813507ae029c11a82938256105c250423585460b2c31a82f283e700ac09181ab03b200e409a84171a9e351c3818cd481a72e3c069840f072d042644d81f3072902a601580a923ae47548ec846f021207945de86cc8213076c08e8c2d05c200742e840a9805602a408481a7053e08d401581ed23ca394415d8293038604ac14b8c2d25260a6a084c163021210bc5824109805602a40b1810902be058405581c3059e0aec97882d8857747948f38e510aae47aa084c02b0152058c084815d13aa085461682bb05b300441b342bb85b20bfa084c02b03860aec218825704b6075402282f5052e4a4c4bb8271047902a601580a9034e0a7c0848235960a29bc0ed825b0e2a01b417a891d023a07e45e941098152069c084815f02c2068c0ec804505ea05e411a429f8b1e0f4c0fe41bd83aa06f4022829f0479042612d80a9034e04240ae81a3008a0bd411e83470381042612d802b015200e40d381d5008a042412a834d00b200f470341df83aa06f40ef8044815300ac24f8b050151127e0158163085e02a2218c4311cbd10be12d8a6f03b62754110806d123902a6146879d093e02a472f91f7069647d2054c251243a0a3c34a829725261b6c1de8187085e25dc27687c5073e00a42e980a91e420034827449f99c2369c1a58da4886347e48fd855723e9101666e8e4d1be210c472043d79376242a1c4c257161d069e12b81a702bd0b5e282876b0f620fca0f6c1f70a36276c49f41df854208f20dfc005000e3a7a0d5d2d30a21048e24f83d1072d00e65918b27072d00ae015803902460bec0c592f716a6078c138804503aa05be0d58c2c8247096c178403982de048c0a8823f036e11dc00c802b000206fc85791f31f7a39648f792550072142c20181ec837f06dc23b8001037e42cc07890aa837f00040db847705ae0a3c375869724aa17fc72e866d1ca905be19b812302a208fc00c802b02de1954706416f836e11dc0b7803b0c12435c07890ca82df383c0788e08828b0f5c2c2412380020cdc0918f65212e00ac7028019215e122420290aa82470cdc0158145000a00640918eb302de077c1da90c482df06fc1da8eb8828b00040a2833702de166c33e41df9c1a00ec1c441bf8be2171c25183a10f0e48b456588a71bb105be0ef814500560cdc257816f0e564a543c192350a0e0edc4ae8777083e128c0df8e0a8a0f352466a841f0a9d12be8698d4b095e38320efc145066e17c42e384a30d020eac6a44145866e00ac84f81450c1105be4e9825f04e208ec03f816b05ea05e40b781d50e1e2b72091c00113fa044c12d8257008a0bd411e829f0542171c09181de8943381414990aa805700ac036c2fb00fe2c0c97b811d065e0d1c022402b82a2096c12b806d03b629bc94e802b044201143c982f503f20472036cb9300d9077e23984a103bd13d6030805d020a021402244f39e8a1634798410f808a03e408740f18cda03c216bcfbd0fe603c202ac1a90f4a27f41ed89cd1022015416b44e79b9200346fa44df9a0e003467444d7807610fe20f833107f610fa265c5051481131e1e480c2897b3e648dc8509204d116622c8e611caa378c19ec281095a0cf44a544aba0ae0034799448b9bf600346e744599bf200346e6432186421964305441d9ba6119c6e4441b8e561d4c14e89e91bfe00346e940f3850212b419e80f30539101e01d8002870b100429541bf8802304c0df8384815b0a0425180ac87af1aa492a43c3898e18e21d6c03b1ba50e4601d8dce8237079408d822e86cf0a5c15f8002865f07540ae821503810cb634081d3064b187c77a43178076372a17bc0f902b9038614080e085e73fdc6ff905920aa101c69a42e585ee1c9c29c42d980763942164c41f073e48c41f9407d80fa19ea162c2931ca508a611487d6857736946708da90aae36b2090c239024208ea156ca6f03b6068c0a0422984e209543da866d0ba211ac331822909461a0c27a42a384a20a8c14a4235883a08d2151d267243a1dc214ec72b0ea620a214dc1e513f10a4e01d8458850b163c289426b837620320fbc0010fa507c62c4828483bf000432840c5829603120eed0e50377003c0114175858a20da020c13b008104fe09d8a6a824b0bcc0ee40f38f6a1dc2073c4950309024e000804a80cb095425984f28047005c011804b80a20c92011c02300960a9497b804b00460a9411e86370f2a0b640f888f702f208fc0fb804c8097008c344809300460494344804b1d4a3aa40738eaa8097008c092800100961a2403280a301e6028c12a92950d0200240ba40f38046049434480011e363c5c78e80e7a5ee077c07340659e023c347848255083e024c94a89ff1d35012e0798023024a00040098e9d1d563aa47528ea3083e0a34032879d03ca1524025804d1b76087417d868b154a122a079c0a3024a008c079868881cf008c23a850f08e214c417d92f70d1604fc14e877b0d86039c076413f85f64bdc3458b530ef61934137413388ee06ea079c2fb25ee1a2c29e8b53053a04cc09f80f282670c7c02280e786ce039a092c1250266004c74f4133824a3c8401181251e4e04cc1358f25054a107c2b692f71d6d09ae25983ab1e4104ce09280171e210496092813304d6004c0048ea50c56))))) (q (q (q (ReplayFast.packedGroup 6 0x15e01b801f00ae025401d80ab23aa100419891fc8157025401d821b0ea61cac0558401066202b44f49202815b00ec200833116da1e8c90283f707ea150c27d86f12196188482b8005034e36ca055c03b0c12476a04ac09f1cc2391c736841f012a0ff42c38e69069a0fbc6e68e73000a15ec1db895d0f161e34950923d101602ac73882830bc61a142538bdd023e4822055c2890e8e02b46fc4095883e37340028ce3076e2574164878709f648b452b847280af195401b809f01560ffc0618e63083e20fc5188ce11cbe1e940d4809500ad030e1ff80bf0c46373c0028ce4815700dc00f8e431c92107c2f98e4905da001466e85190156391205fc41f0936083a055c00519ba393c04f800d080a37c418c8ae3050211dc11f85d4806f007c00e8037017e0074055803b0e060b0c8d040bfa3320e9471b4037803e195400e8e371c62007471a876d098600143118cda803f02fc00f801d234e395401d8037208e003478a40bf817e007c06180f3025a135c255412d88c239b420f84588187007409640bf803e02fc04f821d23c902fe04f80bf09ae47f404f895b092a093c23940bf843a398202ac7a30b7e027a00fc0bf025e195406f80bf003e061c061800700a9030e23380c31cea107c21f83ad001a106c4b18dfe8187027c13080c30c8e0f4c571832104c60e5c3d9813d0946158c57c82710d26216c525418789ce398c20f809f053a4a543a2839f07b2399a00fc187035606cc00f8e6b083e001c0de41d5883e15cc3cd879f243a499c1cf87d51505007e1288a97003e487434d872d04e2122c3fc841f0bc2128c17485d702ca145a0d5c05708ce2a5c6ff800d0839015e02b8e66830f061c0d58e6b1b96107c00681bd867a37da0d5ca9709160e3c667800d19a5061e7318e5f0a32338205fc65501be007405f40df843a027a05fc1871c65027e05f80df013e0074080c6551bbd037e04f80db952e095402c8dd7001a36e205bc47701e1027e05f80db016e027c32a8e650b16392a05bc65501b6027c00e80b7020239841808e4281b7036c32a801d1c762a5c06f40db8caa027c0d581b3082e036a0d9ca9709cd06ae32a809f003a38d424384e48203121c18780db890e0ce41238267052a29f438984fd0d521aac13e80a10bfe0c4c06d8100830f0bfc01d84c31c6a003418d8dee81532264078409f830e027c0548a97069a00f41af41878152061c054809f152e0d3415f803d007600346f4409f8152027c0afc3cf02bd061e123815f83b60a5414b923d252608bc170829b0239027e000815f013e195472c409f813e00040af829704aa1e0c2038e55139639020afc09f02be061a0d3c28112062a340f082e103ca04440e081d909a1061e1a6803b1ba2392c73780050c46339a0afc0a9013e031c53e834d050200ec09bc2ed001a37c204fc00102c60074095809f015204be17f8a97007637cc0068dc68257076c5828b030c5a07041348af500ce049204fc0a9013e0d3454b803b01bf37f40068dd0813f02a417f803b048e035414b825514fa2a5c37286e9252a48d413e848b045e107c1d5839f09aa0ebc1c9839507f60f44271847707e610dc2c880a1013e151c1828523026e037a054c0a9017f076c00e8a6f0c5a05e405f4123a33611e484240a9803a048c054803b0699048e00e8001024646ac71d84d7238d048e00e800102460074095812d9c6e135c8e1412b803a0a5c095812d1df2135c6e1412d803a00342038e391c7a38fc1aa8dee825706dc2488371036e11dc00e828f0d2e09540958ef909861822095c005001a056c02c8e391c7e336c6f783ab083e19b406084a30bf21ad449b41238caa38ca084c07b079207f2063c24709120a3c53e85910a8a204c37583b5018e027a069c403088d02de6ef8e351c6e02ae1858e308153377c71d8e371c6227dc3de40a7a19e0c2c851409184be2cc40488160803b006400e409181560b7456e4055800a015203fc2fb00fe4bdc5a980b7056900ae0368090803b00740538039005602a412a82ff0caa26d434740a78072029a05bc1df01ba30b200ec01d071202dc537807f02f2043c17a80bf8b56047205bc01d012200141b340a9852e0bfc01d830d1c0d024608980910315007600e803980fe076c5818a6f00da2474110804505ea228408e401d815200e401580a7003a095410d82eb007a205a053c2fb03160cbc048c07f011f0bec97b8b5309b500e601581630072076c5378b05160601fc217806d053e1c540d1891d011e0bd406e811c807302440ae8161163e05e412d8039034601142d582f5038100e60158123012205840d5825b007204d416c802b024602440b0816302ba27541b282150aaa08840d5825b007204d458f80d302f20da413880a7016e003409780bf15e6042205bc12d05fe01dc15f40a7836610aa048c1d503b2029c0d380450056048c0d58039026a061c05381a703aa076402282f500560a7c04881ed024606ac01c813508560bfc15f80b700ed029e0ec802b024606ac01c813502c604ac0af80ab06c60b6c16e82cf014e07540ec878f001a00540978109017d029e14b81230aaa0aec053863305e60a4a0c3c1f906cd04ae12b81d9037a08d40ea81d904ae011415082710056048c0d58039026a07cc14b83690006061c15f801105e604ac16291ec85e70a8c16582f2846b) (ReplayFast.packedGroup 6 0x3b72074c0a30c2a094490e80e907fe19fc3e184771542457c61f8c43060e0ec41a187f881d3001c6b440cb829606ec065914b01e600048a080e9202209ec8a640f983ca0dea079c14b0376032c8a3913f01d240440a581bb034a452a074c0cb029606ec0068eda8197031406540e7852e1b9412184850e6a13042a240d3a52a270c48440cb829606ec0658f91029606ec06591692312090c20f829704aa094493b86e9246a1cb40ab822f03860b840e081e5230646442ed85dd0b8a19841f940cb829606ec06580d31f0a090c42a901501c3003476f40df9dda2f8477040d381a63e3412185b30cd2036e0068ee681a713e4128872d04aa4a5414b86e924ee1d1405b8f4b2042090c58083a902ae0b841f540b7816e003477040b78296003410e81b71dca3bb404d80b71dd1032e0a581bb019645948ab8f8d0486147c2d991710cd2001c3408d7081970a5c93b80cb1f0a090c4ce85b304ee30dc61d82970dd208bc8a7927702ae0c0c13f82070232059c42a901502f20944396916322d60ffc342800703d61f0c22985d9075e21248b040cb84a21cb414b86e924ee13e40658c33185e3e0c121899d0b6608bc0ab820704ee09fc181811902ce45740f583a88197107c12a92950e8a033406586b91a4d032e06580071ad9032e003851d1add030e92585fc815b007416340ab8c8a3a0a053c48f0e8d02862938a5d06a5025674480051a3101e60c0813124ee1d9200fc7290a11007600f815f0039007e00e801f01b5007600f801d1f3a025403c809f003a007c7ca83ff1f2e165c7cd81db1f3e1e9420f883f1a1d025600f8095003a027a04ac095003a007c7cb80df1f323e7c5f08fa4812b007400f8fa3012a027e0088e7e812b01e400e801f1f3a027c7cb8b0514de3e7c131817900d23e6c11983bd1cfe01546874079803a007c08040378142146c1e48b050416181c29b401f803e025404f8079015a00dc130836106ca076c58280ab018600f410280e1019601a4053801502823aa2065c0010a7d030e5378179160a08fc10d872b0ea6046c0b440ad803e0d3401d80c301960c2c05640cb800200441e640c3869a007c04a809f014200441764079812a007400f8001013e01e401b826106c22c14055834d007a030c0088ef71dfe1dd477940c3a10a0ab477740ab8416146c30387b68143000428d83c9002a24fc24b83d108ae133c301929e812b02840af80948143007c00a801f0016025417f803b014202ac0088316815b00446e640ab90d20a040088dba81432a5c6694095803e005400e801f000201e4005809514de05e40088efd19e63bcc4328e98812b00740b18b0514de05e44ea82af065e18dc31d80111dee3bd477c859f051d01e600f801d05fe00442614069806e191c1b28079160a01a408e4079868e20e2034c06910c500de13080f905ee05840d187a8803f00dc0af801e806f007c04f801d006e01e4582826300aa3bc203cc01d006e46bc00f809f1af2076c5828b0314de469c13191a91de2037408e8079234614141859193082e421c1568141001a46942f78907204a032c2f080e9018224f203cc01d003e027c7788b0504c635e404a8a6f02f22c0c0ed800d055a4094843891d007a01e415b86d50c7d025600e809f160a098c5378b0303b6058c0da821504420cbc94e805d123a03942a0821d1de2103402bc44d00ed00de00f809f003a076c5828b0304c600dc3d2810f00aa213402b80a10f4a00747778ef31dea3bdc77c81d505d202547584057813e2c14131805503b61e9400e805701433bd44ac8ef680af027c00e80aa80ab044c58181db02820d3a01bc01f003a0154056809f003e2c0c582826314de01540d18045006e007402b884d1dde3bcc77f8ef904da183c03887011d623bf474c81f1055612ea02bca6f02f22c141318b0303b60ab406e891d023a01e4043855b17e2028402b803d2112423c84a8be110c6424a02bc521075e16dc303839500ad02866bb8d811a7a07546bd4055803a01546798ef5071e3be202ac01f013e2c140b18a6f13aa0cbc110929d04c6076c48e805d0a820fec07b80e5042a0d9401b823f003a003403b82af08322bbc226842b081a15fc2b083a70c720e5423b805501421bb4375921d0dee1eb41cf84bd08d20ef48e040559b0e0b5c6bd4037803e00740b1803700aa02b6056884d19e625743c389571ded02b604f8a6f02f22c141318b0303b60074156891d00f202b41db80270a421a6401e877d0e324232056cd7f1b0234f41ff803d066101565378b0503b62754110805d07f60cb201bc09f003a00dc02a80ab843a3bba04ac1e505f1015604f8b0504c62c0c00e82ad001a015401e9085211e3f9c84a80e7083e16b48494055803a000c02a80578246468201bca6f02f208748cc919b1aee465c2168232803f00dc00f80ab0caa39541858e50803f00dc00f8057012a02ac04f86551cba395472b85cd147e095412884770d3e1e0c40384ef1cb611c41418aa28157007c01b809523a6007c01b8e4101a602ac0028f008157390401d8d890582425c0d38f01001a40d204ac01d1c66464c8d791a704321dd48d14057803e00dc02b86551ca609543c18dc7000a337c4ec8e5480af1954720403780ae162c02b8037003e025401d80ab23b602d48ee40ab80761c0c201833123c1025618d81370b05)) (q (ReplayFast.packedGroup 6 0x747748027007a3afc004806d0989009e01380411e4610d47a140e98caa3742020c02701d23bec094801d1dd23a3409681b702a2374423b823f0076002468085cf008104b60748efb007204a60748efb004610f47748181014200f40648ebe81d30a5c93b86551ba203a4011843d1dd206044ce8e8c81d3089c00e8ee914de2c1458181971785009e0138f1900023d0c7858f2308a23a32013cf0b01d23c8c0138ee90012095494a8d01076e251c020c0131d4d009e0748f231e162e6400e843d04aa0a5c94a86d70f0649dc0948d01076e05fc3bb8737100225741c38027094a12a423e843900820bfa094cf230636048e0038ea681d33c2c091843d1e6a03a479d41239e1600747748009024504961db80cd0f860fb417f41238d02340208dcf0d1e0a0ef42f380131d3502c611f811b1e1e0524054801d087a08fc05884a3089611c2058c0a9003a10f40008f1d00f23cc411f877707420e8c682843b0766048c33786711406170c0e280071d5602e40008d05000e3aac78e8ba3173e0a344cf8f3f084602c40b981e90bb1048e1ff83af003a10f411f81230e7e26b43bf878102f21a7c35585c9045a1802091c4891d2102c60588552817305f413c8986816302e42da8287067602c208dc0a901e211dc23984fb0ba20b8411e8271051e0a5c949924b003a10f40ab81c3118d02a619b8eaf024604a4092812d087a3b9477480a9047e091435740a99dda048c774811b01523b72096cb03160a01b4134412996820bfa091c11b043a3b7208dc11b09f611cc23b811f8b9a3b9208dc0011dbe3b9c1838ee4805b00fc152879511ee006411e81b9005a04a208cc227016d044e8b181c91c4902b60cc8a6e81330bfc03d80ad003a3a44798803d03021cd402681191dfd01ee089801d00f6033c05680c50132217442b828b002a40ca089c09900160f240008dad0402005469b4099815a002c00e807b019e36dc0628857239d01ee00580ad0132348408980151eb601ec7d283751331026604c800b0022341204cc113002a02b40bf80990776267403d91cc813302b40bf80990e1a03040088eaa8133000400580ad1f9a47fc6d69053049a05fc53187230db2026453d411383ee043e2fa87b70bda0dcc27485e480f701ec056801d021e044c90041198d160d7497b410f803a043c7e9811390fa040608082fe821f0004087801d02c6121c187804d00220322087c01d225647ec7e691ff030209344c38353020309c401e81fa80f70f24000807a81fb0b8c120822e81f7060439a40e78302039a079c2a30e5d039e0bf8d968197089c04dc14b037602dc04d80111db5026e05b9147019644fc07380f30296026c8a0914d0e023b6c00690108137107c07d809b1c4103ee8a28d6701f6080c19b907081f7450c24c83c681e702dc0028eda81cf02dc89e913f01ce45048a2839b2299039e05b9147227e03a48a240b78196016405b800b0296000400880e70792033c03dc07b03f9039e6788e7d02b23b8a06dc1890d7902de02c80cb0296002c2d380b701b6039c7c18d69048645743b587ad0dd6005453d901281cf052c2d380111dca2ad477640db800211dc0cf8aed16f6191c16a83730bd502de0a580590b4e002c05b80db1ade039c7c540db81b6113c2d840db9f121dd48be40b780223b7205acadd0381016605a805922ca406c8c580cb016e455c06d83cb22e1036e8c5829704aa1ba406d91791dce001410e8d7109a6461a06dcf8d078a086c83e803b040638aa05bd17f0c4635c40028ee6813700ec2f94059816a032c05b805922c6026c8af916b0a0a052c14b82950dd21aac41180db0452459a06dd16b04aa1ed452284a3067211dc14787e704a21a6c06d9161086a1a9c1ca83ed0999036e5768b7b0c8e25e204dc05922d6458c14b82950dd2208c10e9167048a19b43eb80f10d3a09c423b863b08e613ec3fe866280b301648109185083e087c8ba8c5718b60a5c1d592770dd2128c484918f1f2616bc3eb8a630cbe0cac13a830d040e071c37940598af2094490e841f00b2036c04d916f22da45cc1cf82450cda03c41d781af0d75026e04d8ee522ee00141c78d6e81b70954069916d1dc20e3c0028d6c80b3052c12a923501c60134128921d01b603cc8b7820300b238a2079c251243a107c04d9173048a03f4078409b82960a5c374809b045e0b8414b9277083e055c0e181c103ca02fc2e2818281b7107c2f48a93044502de05a80cb016e036c8b1916b07fe03cc0248f8481e702dc8b18edf01e6458422780051ad503ce8af80b722c63b7c8b580f322ce091407d84891f0903ce8b183ff0e8e0c640028f85097211dc1f18243105d036e06d9021230a0c6c8ba80e98cfe286418340db81b60e6c18d901881b70a3c3f3841f019a03441ff867f060e1f0c23b84fb075e11cc0c685970dc645b2068cd6f000a3b9205bd1552026453c8ae870107564544251847108ee3b740028d69071e454c3a39159048a03c205ac0db019602dc0749163189a312c8c2841f0a0a0ce405a8251041e00ec90e87f9073e12a406840e9816e185407480e10af2003477640e984aa1ed491a80a301d230ec61b916b229e1414522833907fe11f43e1854d0de903a6074915d0cfe0c1c23183aa81d30e6c07940b7816e003477240b7816e03a407986230cfe0d448af40f3801a) (ReplayFast.packedGroup 6 0x234c2dc408da27e0b9483a40839f0a090c89f4055883e110c15983af0f3a15c41c94037a2de01548af8011006d0156047802d22e22c0c0418af5055a01548b6838f1ad9020e58181db14de088404180cb028100ce58181db14de0e4c02e8061044200cc38b8105055a06d2035c3fb00d645441cb847722de100c7138b05011a08fc8ba80f10055032e7c38d6d02c20db418f82550dae1b642e58793001a405a047d077008600f4112408d87f60e5c0ed8b0500c2098c046404f8802013c36f854280eb054c7ff40318a1e049c07a402b805a00ac32a8e2c805700ac83f8011011e459a015c01122ce461c20f9181005645248c7803122e60034002901d1ae6064c1c78623231a45ec101915880631c04006901c805700b4015801122cd00ae19b907f231e0bec01580cb22b200c411d8b531f1e03241378803230e0034002831d063e107c80e815b1ae630b407680c106de01d449b89390cba24ba018c33720fe463c17d8030818700340164031a2e608448c680310185032e8c0918707fe107c41f80a91ae5023e04791730b32461a047d18f0002459c35891868057023c01c8e2d019600ac6b940cba2b2100401d918f019645cc0cf80db8a0a2052065c03b0002459c1db8385230d00ae015907f007238b4047918122b20c8c01f819e811f00e40479167000245cc716918f0e064602047cf8f019605440db823f04b611dc01c8e2d011e051483f408f85f6062c197808e819700b48b9800d018740748c78701230d02c62448208815b131c08440a9800a00b2050c09b01230144871406b87fe45ba034c06b1055012667a838f1e0900be0e58a22805b00bc0168edc806f00bc76e83ff01523b8473e80491dd900be0548ee11dda3b94056803701523b84050802f087a01a476d80c3012203cc76f4069805e10f401b8ee31dca02a47708eed1cfa2dd45bc8a6f03b62c14773806902f208fc12a828f0bc21a9c19c85b30732002c16886d70db21ed434a85a90876108423d848119e2172c522861b068100be08c80a10be23b6c061802e80d300dc76f8ee301523b84773838f022e02c46784037814217c40548ee1006e032c76f8eed0a0a00bc10b80691dd5032e21e80a10186033c0628eda806f028401b80a9014217c476f802f00d23bac06f8ee68143028401340c39dca030c06580190879032e7768ee71dc602a4770833908ee20241ca80db19e1030e0548ee1002a146c2638e9708ee0cd4775402f9db63b7c0178cf101523b8418d80b1800e3a5a017c0a91dc23b7c0168edd005e0b2c77540ad8e063702017cedf0162009c00d80a91dc200bc05640699dca009c06180cb00d210f2061c0a91dc237043818eec805f3b94061823f04be10f41118265005e0f4c6e08e9703e20a9c25d40c395fa14ec17883e681633b8c1c78ee6815b105c757402f805e3b7a050c0a101523b842438e7c814302a477083391dd900be77380a91dc21c04776402d823e02a477084851cf9004e0008013005e03ac01680a9003a02840138647062a0c643a3849502862b64297804d015a00fc0508027005e004c075800106321d1c0a18647062a2b64297802d015200740268f391e2a1ac479940a1866e17c4009802f005a02a400e80c3005b008c0cc802c807f00f43b6402f800200fc00480a9003a038c026803d005e3c743048f3e805f004c01f800901520074071804d014200bc01384650a160fec2e889cd05c202c411d40e3807e0024054801d005e0322050cf33007e094490e80011e2a3cdc3a2808b800e3a8a017c08b043a0a3c146922d0f3a00bc1c88f0913123cca017c08b043a00040178f0105da1822017c21d003210f4000808b0142104401781cd0cae371c6e98dcd083e1a141ff8ab281433c3c32b8dd4811700fc00c843d0142001c045823b017608fc0a380d385520702045c2ef05ea0bec04580d303ae152a069c0450aee192a056c0011e123c043588f0e807f00fc05680a881130874783403f8026008c01f80a1033202240698ac508b627c40ae40d38fb605b42f240ad800202b400e83e9087902b6056801d087a058c42b828d0f3a33fc68280e30187032402640ad803a10f40008857051a095467b8d051a0633fc4cf8685015a33d43b4867d02f20ebc0098cff000233dc20f88490bad02b600080d319ed010600e843d10ae0a3c0618cfa802702b400980a9003a10f4020821d004e0a3c9258a630bfa3a1a056c0130152007421e80410302087406483371d71004e01181a100260a9418a4013804601040a881b7001211dc11f80a1004e13cc078828f1e521a5c37587bf1a063a3c53d80131d51010602080a90142009c056800901d21ffc3408545091233a2074c0410152008c00480ad03423c1467a86f9041a046a056c0410152028401380011e023c7478980ad04e20a9478d84450d0a3c5a056c0a1004e000411c8009047e33dc74183bf09122b2c3c286e5002629ec74e40a1867e008a020c001003a10f402080798c7a3c4a020c01d087a01e478281810082007421e80791e0a060405680a080f3007421e8079051e0944916921d1e561fe42948f28815b00742b24041803a10f497b85350d15009e0748041003a3ba401380ad1e5901060118041007a3afc06480231dd210f47468efb0f7616cc3cc828102463402020c023069a3ba2013c12901d2))) (q (q (ReplayFast.packedGroup 6 0xc00780168033000c007800303b6005e004803b062e0e44667838f002e371a001c00300720e6404880190135000e17f803b005a000c0158037006200e401982610086141401f8e231c520c1c715403f811e2c12019c037005a00ec001802b0072001401f81db16062c14537803304c606d404380dd065e241c02e80e500ad00fe7118e290c463362019c00503b62c0c53781b506ca241c0a784f4800700ac01b8019006200e400181db16062c14019804304c610242058505005a003406e8141023a0be448382af010a039403b841915de035c0388ab10c72407a001c0310072000c01d8b41001a37b471587010085000e0188003009e1e8c23b839707f6084c0214037808600c401c802d05fe00f4006907d0e023f9200cc02b00321a24016802b003200e41cc805e806300b4018803700560cdc83b868b04ba08fc17d8b53007e02840ee403f8056006401bc031228200e41cc82ff007600f47139077005a00146b68059007200c401b916f0c464542015c03f006201848a8802b00aa077401c8f87049a45c420f8255252a1b641cf83af005a00140068d6d202e1f4453d4055807e00e4018917100b641dc030805522a1019601d86a480c300c401f802b22de157c12a405b807a00fc01891710072035403586a4809f10cc2828042807f00ac0218505007e099c016800d1e9500fe18d803982360cdc83a8039007e438c04d82fb0d162d4c12e805b009e30b202dc23f055100fe02191630062457c01f81db0e06389201fc03f00ca3e1402d874f0ea61a6436c802d000a00346b585cb2029016e01c816104c608fc58f8019227e00c48af804301be08bc71282e1023a013e06e802c807f3e14018804f22bd00e601f8e250072100c8b140398062457c0158039007e389401d803122be036c021404f81960ffc8b1403f8062457c0159163007e438c021850509923e1201fd1630062457c582823f008623bc01cc4871f0900c600080310072087432a8e2500b6018201cc02d000200c48a78039000200c40218f85013600fc712811300ce013c83a4067806200048b18e2500760f8411f868b010500e6000803122c6010c1ff90e300ce44fc01c846520ea062c00681e300fd019e000803122c6010c0028d6b07fe3e142e680b1071a11dc0159161063211c48b484a3014a023202fc0c3012100c6018802b043a017c05b915680bf02a402f8069006200ac10e8001017e0fec01686090076016471181db1606017427a806705f1023e13182ac80d3023c304802d083e017c018802b000203240488069000a359c1db883f228a0fbc3b340c9805a017c018802b0136030e17d868b16a608fc12e80a181ba0aa4616408f8c1200b401d805f008600c4015821d227a388c97b800d01de09c4809823722b501a612f868a80bf00c4015806900be087483986090e82001469d862320f501a6018802b043a455c329907c80630004047809101860284018804d00bf1ac402140318be20bec3458b53005a0034018826f051e492c12a9235047e0bec20f831f063a04d40768c2d09f601a40f282d307e6060c01d83fb02ae017c2e28e288143000404780a0818700040478091005a095436c80051ae21a048ab800d1f1a406c09981b6811f023c2f886551c5600e40958297061a41f2047c08f00761822047c41f011e095494a86d9246a00b400283ab073e128c1d7847508e213ec23b83f307f60e4c7118d690072003489e90130e963e0a05bc02d0d0200146b8408f8432023c054c51d0d020342047ce2b03b645fc1ff862303a635c43d2917880db0654047405980b20242032c11b229d010e054806d0086464405b800122d635d408f915d05fe00ec717820322fa0e3c8c54043816e00048b58d75023e4574061902100ca010a05bd175019202dc01640c9a2ea3e4c2c5915c80b3089c02c407f801e01fa011c0230191047e315918a816f0044006916b05464082021d17d008601b619b90828087010c32a8e2e808709b4021856f0fba018c30b9191052e00b4374800d0062408417082fb140e4532021d175008601b408d916a80db43c4036918b09f2045c8c88191204101b605b914c808745d48c5804300da046c095916b023e45f41c782a308da35d208fcb0504c62c0c156802c808745d484180430461046e008802c82330074025411182fe1092086d21d0d361d341d04109a22600748af4055806e389c01d8054806f00cc1fd80368127007404940f786fe1c6a079c5e1030225bc2d484e10c8103ae43181c081d3052c34440e1a04e0004812409d9a2a1ef46d4403f807e02360069014807f02348a79163007e4592046c21d00b500fe0028d6b1f0a0304051815b011a00fc1ff916720ea1a2c17d92f701de45ac12e8259006202ec4ca91690d0a03740f1893516ae0702046c5f100b700e417f802b007a41d476f868b05f64bdc00680051f0a08fc5a98271202a35ac1378361020a02ec076805b0222453c244810c80c301848718119227d01860ed812b02c22c0c11f916b04d2023418f83fb00c1016e0db8f8508ee016c712809d1ad6038480a803b043a00ac15e85cf21c608fc1238151227d02760028ede80b7185c248848d00c611dc7c280e908120e4c22e805b01ee03846b590150182159c04e40e987aa1f8403140e3803a09ba06fc70322c5032e2428020811f) (ReplayFast.packedGroup 6 0xeac031cef9000a360202ac00300b2018c140805480cf000c140805500b1018e02c8003000246b4778828b10ba189a030c003003a0164000821d002e0194030828b00c6014c77889930c4d018e0308063034a09348e3406586b2000a031c0610516069477c800513263602030d1cb1dfa0d5c002817f1b09017e0538747063229a425f84b907b901767ca80a3003a058c0008629000a030421683e50362056c48f405b80263bba02cc0930005015e2ac804c80ab252400c404f848a22b2022c63d0005010e0068022807f08ec5a9823f04ba03740694039a3e2072472e4033800a360a017c0051afd00b68db91b31342465200bc01900060074213802b002e3f1c7e68fcb005a3ed420f85ad1ea60034742402d89e23e640198002802f00ac001801d084e005c062803f013d005e0018017005600b400e8427005e00e40228251241e3efc021817f006e28547cb404597c215e47d840439f4e3edc3678d12807f000c00e84270732000c00888570b4900e601780031fa63f847d9807b09f23f02017c02f1fc213e47e080c51f4a00dc0058d20806f215c001402f800614140178e8f000a347c42b8fd71f460c1c0628fbe805f14145f0802f0b4a00140088d12805f000c0bf80f90d9900b6001801d084e00ac0168fbb018a3e7c00588571a3500ae015802f1f760044745402f805600647e3802d86363a2c0068f56805700b4017802b0af200b40158505005e107c0018019003a109c01b828d04a20eac3ce921d0952129419c83f3073e0e0c2208525176a2ecc6888039258500de017802d0056141420f828d04a21e7490e833907e60e7c1c180051d0100ae017841f000600b400c8017003a109c7e180371f9200ac7d4803f1a2a01141d78a6902f20eec02140458b2a00ba021c003003a109c00c8155047e12741ef8284807f05fc4ae89530f0e11dc925887480570064001801d084e00b401780171f8600dc7e4841f02c600aa01bc003003a17c43588f67051e492c74280051a2a05fc42e815504e24bdc33a402f8006006400e8427005e3ed42788f990067215c0058d14805f000c00e8427005e00b4147924b0be2006400b8033006e3a0c01f86cf1a2605fc0aa885700a500fe01c8644806f000c00e84270032002c01b8039002233a201cc28f249617c40bf885d02aa09c411f824504721a441be8f94806f0064056402f805e006400b8003003a109c7e18fb51f9213c4323800b019e3e647e28d151f520c5417e817f13c500be00b802f00673edc0088e86805f00b40018251241e0a3c925801d084e00bc36780331f7a344c0bf880110ba05a40e1827103ca03aa019c0cf0022009a017c02f1f4e0044740402f851e1f9c916802f1f7a13bc7dc402f805a000c14787e7245a0074213800b006600540058339005e004473b40338006215c68c84ef1a3900be23b801d084e027c14085b310ba08fc5768328805b006400b8003003a109c7e98fcd005a3f0403d8fb309063f7c00580151fb234847ad83ff05be0bf40bf83110392483c0b58e91009a379c14080ef1f4900b67ee80191f9a045c7ad800d1d2100ae25b8413044500660168019000202aa00cc02d003200ac23f8e80805700b4017802b1a3500be016851d012900b600c8003003a109c016802f0063000c0bf8001051e2174925827102aa08fc12282391f2a18ac7cb402f80060074213817f0002005c0178fb71f7a1da442e8f9705020a0c7a882891f7d00be0018019003a109c0bf8681006200bc42b8f94806300643408faf002e3eac0168fb10e8e128c1d5402f8fea000a016cfad00021a047dd401980060074213821d00323f6c147924b005a346c0bf885d02aa09c411f824504723e7a016c019005700147454019803200ac016801b000a27341fd85a500ca36e2016c01900060074213802d043a000c674828f249605fc42b839c805b0a3c9258003001a00b46688dd702fe2174140815504e2296c6ef402d851e492c001802d1a421c247ec402d851e492c10e8003005a05fc384885706f20552016cd1d0d423462015c003002e00742138de1051e492c01580051a2e1c247e7402b802e3a1a00cc003003a109c00b821d003200ac7488013004e3a2473f87bb051e0a54078924b247a11dc0aa868d102205fc26f402b80060074213801700020064002800d005602ac6908d0706aa107c2b68d1f04060132015c00d0fba15bc136806300060074213800302fe0a3c42e924b04e2055411f82390012105200cc0031d0e1864006885d1eaa0a0442b8f9a802f000c00e842703021b34147924b02a607fc0aa8309038621f415c86950206079419986d5002e095410d81c1007600ac33d801903dd00ae09d813916c200940028b1080330c2415c8003003a109c0c0828f0d2a040c13880730cf61afc36381d105a217842d4863b09c218dc20a80a30032094c017829080330a0c0ba40178006007431e8426801f14b41a28ba708e9002629984bf1079000e17f80030376005c00180b30056002400c8a6f160a08fc007883502e2011408e82e105ea0ddc33940198006005c00c402b802e000c5818019801e0afa00bc0030166005c0cc8a6f0032076406c802b008a07d40bb834909a100ae03688d314422b1200cc00310e6005e00180b30032003c00480170f2604140158b03008900ae0fa82f8802f)) (q (ReplayFast.packedGroup 6 0xc0b1810923d23ed445c91a30047215c0118f1080a70064027cf01000a36240278003003a440c7d38f01000a1e646c4404fa326000c00e88572205012601f8f1b007e000c67b801d087a060443580071d3900fe001800f801e008e0008023000a3652011c00100460eac01f84b3000a36aa01fc001000a00346974023800200146d3400f8032003c011803f17c20b2c0028d90807f001427c8db48047003c0028da10c2629c46cd40198b16005a007c005001d004e2288016801f367c18d800d1a690006031804f0032008c0098027043a003c0008f09007e3a92000c013004e0874000800f017e0eac1ff84a31d361d1c0038048809f008c02740198046006477b801900460004128829504aa48743968823246a3bfc77c8efd0ff213642e040198046013c00c80130002009c79e821d017e0ffc78640198006016445c8018809f004c000800f004e0224340808b19f900fe55084770cfe0162011c00d0046000c000800f00b20064004c243051e1e644a4924b02aa06040b280050011008e00c8023043a00fc8cd800f205a000400386811b0100fe011821d000600040078059083e003481181cf000a34a2011c013001e003481740138006007402b801300460164007803f009e3d344d0902a809f0164009803f009e008c0298489000e343a029c059002600fc02780230cfe001c6bf403f8be2000c00e868b25ee09c41668052802717c4001801d002600fc34592f704e20a64029c26f063a05ba01fc02300b2003c02980028027008c02c8003001e00fc0098053851e492c0218007009e0034679404f851e492c001817f14c6005a021cf4d14c605fc69480051d3100fe01185f1001e000c00e8163007e408c34592f705f61d7a01fc0230be20164001801d0086000c7ca835702fe001c6bb40238046005c02c828f24960004007800314fa031c3cc899d030205940198007207a181481c40339b2218146c6402380b20a3c92580010006006453e8799133a06040b28023000e00c6001800d19fe1814487402380b20a543558001001e000c0048005036e3a8c7558477009d002669986051a61000600b8009001e01640018001004600be1218227051e25249258e9d02aa00140bf883a804700240018059000e1e64000800d19ed002600780010012008c81280070012008c000800300b246940c08f9706ae46ac10e91931af210a4468828e8047003c00180590002008c31e90448047000402c8003005e215c011402f805e08fc11c827100b221f4001402f80b2000c42b828f24960164001800112f6008e0038d9680274bdc34582cd05f6000c00e8163043a038c0118361001a02ea004c00300b200bc004885d0002003c3098012805f0024001801d020100260048001235a000c02c91af001e4094017821d232646a414b9293000e35e40bf84eb03ca469c1fc837a805f002400091ad234e00048d582951046000c8d7866d005e11dc23984fb17ba46a2017d1ab235e00740174009801e00040188271001200cc81291af234e2a8431083c309f628a4341805f235619b414a88230cc500ce0078003003a000419392f7047a412c823804d05c2142c2e88863209100c602c800f0006000442e8031064e34b40028e9c8063000c007801d000240948d791a705122a848d58477005f014c078400f80c6003c000806700060164018827110fa4694017836902f2007401f806100a500c601880590066252400b403380b200bc001803110fa018c00e8297061a0134007803f000200ca018c02f00c6000c00e8297061a0134147924b001e00fc02c8001050200c40a981810067469402f805280630004007806300060a046308c6304f20a1c01782510d3201640a683090d9a07fc33d8a61234e3bc40e486271f2e18fc2248ae6805f018c001801d052e0c34026828f24960a54355800f007e185402c8001017205540ab818102f600bc1388281050e46bc6318c61234a017c8d391ab038e19b407880730bf61374321402f851e492c02c81570386000c0aa817f00c60a5491e8251241e003c000920d03ca0704170822b0c4e3bc2007c05500ce0164031800f0d0200bc01889a11cfe001468740318066009a017c02f1ded003e031800300aa019c02c800f233a016c8cd862902fe0d5c01840638006007414b830d009a0a3c925805900bb1a2c97b823f04e2055c0c7896a801f000c17f803b001e007414b830d009a095491a803f00ce017420f83ab094611d423884fb08ee0fcc1fd80630036273419240638006003c00e8297061a013402a8067007e0164031811101ed018e001801d040638dc71d8e3f071603c202ece39040646f2007c003051e492c128920f243a00fc0338059030221f42fe8a6702a609c40f281c3021a07041de800f0c72128c3fc806280ab195410e8067007e000c02c801d052e0c34026805504e24bdc02f806903021ab402e8eee80d30c94340919680bf0874323831910c618c4040836f01e90156001801d052e0c34026821d00ce00fc02c800110fa0da442e817900aa01a402f832480d303bc0094061843a000402f4055843a00fc000805f1cd6391428e8e68807f000c00e82ff007a0134051805902c60154009868b25ee0bec16680bb06c200fc137405580b2000c030805500ce01a48cf91c91dfa107c00280cd1b0901a614584b310ba) (q (ReplayFast.packedGroup 6 0x14777802f001e004c00280110636408a008c00d003200160008013004a00a4001802b2376319c7cc80110036094412a921d0d32483c91a91b3236a0d2c20f83ab13920ebc26a839307f63bcc1f98005001a13fc2818d7b204e05fc27583b90c7e079c09f402980520034008801b005200140018025002600ac14b927705fe007c18d8043007640cc8168d29205e37bc19c838f08ee06148144029804a004400d80130052213410f8e988053028c0038017004a004c679802b000605fc012801f0c2a004c14b885d0e361b3493b82b90666092c4008b7d17023bdc14881c515d5009601280110056007c12a87b5052e1ba4128921d0006007400b824305fe2524501822f04e2070c170804d038200a4016846b094618e440c836f0aba03d2016c01b08c60fc41d14029852e1ba411782e10dca067417540258056000c00b8065000206fc3cc8d2f001a33e2008c003003a00942d38001002600940088ef2804b000c009800b004a00ac01481110022026419c8ef51df202bc77b4029804a0044001800b0056005c4878734804b007c00080ac80431cd400b401f803e00840128029005a00be008801a805b004c18d800d206100a60098025003e3bf2012c021003e00b400d8029004a0c6c7544025804a00b4001801b002e001c39a8799129205940184029804a00b400d801f0042003400b8003000a00a43cc8d3480530a041a684ad005212d2012c01f00060074012402d803e000c00e80c5004b011c89a40218002007c00991b900023f2c001801d225200843cc8daa80430004001801d2252001c0329050803f0004009802500423bcc00880010026000c00e90f7000a35ec0bf8f990036007c0069026804b00940d6801a804b00840128013001600b40088cf2805b000c14692a104aa1ed414b927704a2483c009817f10ba13ac400886b03ca070c0e082e1005a3bfc0069032805b29142828704804b004c0124021804200ae001801d087a004402540298e9e1d4c90e87b51111008600188b9002d0066009800f1ddd004e009801100420064009800f0047002c67a40218006007442b843c8033004c010802300220062011c0010b1e1604001801d03ee033c00a82b1099e4a7a010c0130022002c0018163002a010400087b7015a146c08786070c9e048200cc00300160102009c003003a006c00c801300420134000819b1e41008634592f7047e09c4001801d004210f2009c003003a10f400d80130c1e166405e8f3d0636011475281910229004e001801d002610f200cc0190006006c00e803700a1006600280188043000c14b896b24ee07940838156803300fc00c803f0006006c00e80211082015a010c00300020d3401d8ce10636334a00cc003003a006414c85008033000c00e8057000603bc34592f701c609c407f400f80320084007802300060074002843c8027004c0264023802603a2007c001000600740078d59002600040078297061a350a009c28f2496004a007c003003a003c21e828f24961a24009c05d0005003e0088003001e006c001801d00260c6c19b8d3710820132010c001003200840118d87002635ea011c00100160014779802300350096001801d06d5008600c8003003a0084028801b0016000c00e80190042011c6af402180060074012828f2496005c45c899d0042162c0144021800205e401087c3090a0ebc04e8dab14d209aa014c00107fe3692012c007000a000400b858b00ca3a7a011ccf30636001c74c4019803204940118025005200ac00a801a8053117c014402b803613c4070402980520004012802300062174147828105161f9c8dc835b236613bc8d8402980020094001802307022174140828b237200b40154025806e008e0008003003a0b9a00dc04f004a00d400180170046006c00e8029235e14143678339052e099c6bc847725262db48d5817f09d600f401d871b03ca0134719823f0c222a943c483e6805300d400180170e6a25240bf82810c26000c00b803512920a0439a817f005e001c67b40258006005c01a802501f63c4c0128003002e00d400280e70e6900960018035002e008c00d8c6118c646bc8d491a50a0a060414b82eb0e363bc436d9293012e092412580051af221740858b6d0052009419981e700760f0403e40358232000a00dc003003a012c00b8035000a3c740278035000a006c01180390d9e012478940398002000c0278035000a12dc03c4035800600d442b8da0806b00d40118003003a095442b82ff0f6a00f4265804d19ee3674077800e806b008c001803510ae115201ace5d007200d46d040238002000c0b18109004605fc6ca80051e21008e000805323d2000c7da81630212008c2b591a28047014c001800102c6008c08440538002000c0b181091f6a014c8f18181008a000402a40538002000c027816302123ed425b8d9502fe014c02ac7352345014e0008003003a058c029804f096e088c1d781091b2a05fc3238fb503220c5482182710aea2b9a029c0010006058c0848fb523ce093438d8001009e000c7da91e700a6058c084817902fe36541ed84b10b79014e00081630212478c0c08356809f000402991e50002013c1ff805500a6000c0b1810923d600741468255052e19fc232869f0f0649dc0268fb50912479c27791e3030225ec4ce823f0d16468a02ac00100a6) (ReplayFast.packedGroup 4 0x19b80010026003c001802b000a00248ca800b206e001c7d487991b15002e0008013001e00240029195005601947d440098016005400d8011000600ac00780050012091438d817f004500260058009004d002e00a801b00120044001802b001e0014005800d1b2605fc39a8fae801b005400d800b000a0044001802b001e091427b871b050205fc0068d2a802b003c0028017002a09543da8f0f09963a0200ac005002e0054007800d20821a8c19c4017802a00240078005207e003401340158012004400180050056003c14084f7022e477a004c0110006007c00a801b0032191c0048281095a124a004c0170032167400a801b00220024003802b0486000c00780050f32252438d8165006500260158005002a006c0088003001e002474d401980320044001802b001e001400b873500ca060400390388033000c0b180110056003c002801d0d0e008200ac0030056003c00281630022007400f8025052e1ba493b82510d36483c2f8861500161a1c39a8973005209cc13e8015207200647ad8bd517ae40ec03a80f301fa0714037402986d2000a012c011003e001400786470fde000c14b86e904a2483c140897d24124834170823f03ca02d200cc0030056003c0028d910f7240f2008c013001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33592 : (runProg 6 (evenMask 217) (s33592,get4 s33592 0) p33592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h7 h9 h37 h50 h51 h57 h67 h74 h85 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s33592 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3842,Z7311,(R u1 Z13 1)⟩,⟨(R u32 Z1206 32),Z5480,(R Z7841 u125 125),(R u32 Z1206 32)⟩,⟨(R u37 Z1931 37),Z6327,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R Z2972 u50 50),Z6933,(R Z2972 u50 50),(R Z2972 u50 50)⟩⟩,⟨⟨Z379,Z4405,Z7421,Z379⟩,⟨Z1374,Z5730,Z1374,Z1374⟩,⟨Z2143,Z6560,Z2143,Z2143⟩,⟨(R Z3210 u118 118),(R (R Z7043 u7 7) u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z695,Z4854,(R Z7521 u125 125),Z695⟩,⟨(R u32 Z1520 32),(R Z5934 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u37 Z2306 37),(R Z6745 u7 7),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3434,(R Z7128 u7 7),Z3434,Z3434⟩⟩,⟨⟨Z993,Z5178,(R Z7624 u118 118),Z993⟩,⟨Z1712,(R Z6127 u7 7),Z1712,Z1712⟩,⟨(R u112 Z2474 112),(R Z6835 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3637,(R (R Z7214 u74 74) u125 125),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z160,Z3869,(R Z7331 u125 125),Z160⟩,⟨(R u96 Z1244 96),Z5572,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u37 Z1991 37),Z6373,(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6960,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4553,Z7450,(R (R Z484 u2 2) u9 9)⟩,⟨Z1399,Z5765,Z1399,Z1399⟩,⟨(R Z2188 u74 74),Z6644,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7062 u7 7),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z749 u7 7),Z4946,Z7546,(R Z749 u7 7)⟩,⟨(R u96 Z1558 96),Z5990,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R (R Z6763 u74 74) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3493,(R (R Z7154 u7 7) u119 119),Z3493,Z3493⟩⟩,⟨⟨Z1027,Z5263,(R Z7696 u125 125),Z1027⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6166 u7 7) u125 125),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2646,(R Z6855 u125 125),Z2646,Z2646⟩,⟨Z3668,(R Z7245 u74 74),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z250,Z4029,(R Z7361 u125 125),Z250⟩,⟨Z1312,Z5658,Z1312,Z1312⟩,⟨(R u48 Z2041 48),Z6422,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3075,Z6992,Z3075,Z3075⟩⟩,⟨⟨Z567,Z4677,(R Z7474 u118 118),Z567⟩,⟨(R u32 Z1424 32),Z5823,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2228,(R Z6692 u119 119),Z2228,Z2228⟩,⟨Z3325,(R Z7080 u7 7),Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5056,Z7581,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),Z6040,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),Z6784,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3533,(R Z7170 u7 7),Z3533,Z3533⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5336,Z7721,(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1837,(R (R Z6218 u74 74) u119 119),Z1837,Z1837⟩,⟨Z2748,(R Z6888 u7 7),Z2748,Z2748⟩,⟨Z3724,(R (R Z7264 u74 74) u125 125),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4209,Z7402,(R (R Z298 u66 66) u69 69)⟩,⟨Z1348,Z5697,Z1348,Z1348⟩,⟨Z2083,Z6497,Z2083,Z2083⟩,⟨Z3121,(R Z7017 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z634,Z4746,Z7491,Z634⟩,⟨Z1466,Z5853,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z6724,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3393,(R Z7100 u7 7),Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5092,Z7599,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1643 96),(R (R Z6101 u7 7) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),Z6803,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3577,(R Z7191 u74 74),Z3577,Z3577⟩⟩,⟨⟨Z1138,Z5393,(R (R Z7765 u119 119) u125 125),Z1138⟩,⟨Z1865,(R Z6276 u118 118),Z1865,Z1865⟩,⟨Z2841,(R Z6911 u74 74),Z2841,Z2841⟩,⟨Z3794,(R (R Z7292 u74 74) u125 125),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3854,(R Z7316 u119 119),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u32 Z1215 32),Z5501,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1963,(R Z6334 u119 119),Z1963,Z1963⟩,⟨Z2991,(R Z6941 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z391,Z4461,Z7437,Z391⟩,⟨Z1378,Z5741,Z1378,Z1378⟩,⟨Z2156,Z6578,Z2156,Z2156⟩,⟨Z3228,(R (R (R Z7048 u7 7) u74 74) u118 118),Z3228,Z3228⟩⟩,⟨⟨(R Z718 u74 74),Z4903,(R Z7526 u118 118),(R Z718 u74 74)⟩,⟨(R u32 Z1530 32),(R Z5957 u7 7),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2314,(R Z6749 u74 74),Z2314,Z2314⟩,⟨Z3445,(R (R Z7133 u7 7) u119 119),Z3445,Z3445⟩⟩,⟨⟨Z1005,Z5186,(R Z7628 u119 119),Z1005⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6136 u7 7),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z6839,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3644,(R Z7221 u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3875,Z7347,(R (R Z165 u2 2) u3 3)⟩,⟨Z1255,Z5580,Z1255,Z1255⟩,⟨Z2021,Z6392,Z2021,Z2021⟩,⟨Z3032,(R Z6966 u118 118),Z3032,Z3032⟩⟩,⟨⟨Z522,Z4593,Z7455,Z522⟩,⟨Z1404,Z5779,Z1404,Z1404⟩,⟨Z2200,(R Z6652 u125 125),Z2200,Z2200⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7066 u7 7),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z771,Z4983,Z7550,Z771⟩,⟨Z1572,Z6002,Z1572,Z1572⟩,⟨(R u48 Z2361 48),Z6768,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3503,(R (R Z7158 u7 7) u118 118),Z3503,Z3503⟩⟩,⟨⟨Z1031,Z5272,(R Z7701 u119 119),Z1031⟩,⟨(R u67 Z1800 67),(R Z6174 u74 74),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6866,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3677,(R Z7250 u74 74),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z267,Z4081,Z7367,Z267⟩,⟨Z1321,Z5671,Z1321,Z1321⟩,⟨(R u48 Z2048 48),Z6428,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3086,(R Z6997 u119 119),Z3086,Z3086⟩⟩,⟨⟨Z591,Z4693,(R Z7478 u125 125),Z591⟩,⟨(R u32 Z1431 32),Z5827,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2234,(R Z6708 u125 125),Z2234,Z2234⟩,⟨Z3331,(R Z7085 u7 7),Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5062,Z7585,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1604 96),Z6060,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),(R Z6789 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3540,(R Z7174 u74 74),Z3540,Z3540⟩⟩,⟨⟨Z1114,Z5359,(R Z7728 u119 119),Z1114⟩,⟨Z1847,(R Z6228 u74 74),Z1847,Z1847⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6894 u7 7),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3760,(R Z7275 u74 74),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4277,(R Z7407 u119 119),(R u67 Z333 67)⟩,⟨(R Z1356 u74 74),Z5702,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6508,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7022 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z654,Z4757,(R Z7496 u118 118),Z654⟩,⟨(R Z1487 u21 21),Z5857,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2273 112),(R (R Z6731 u7 7) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3399,(R Z7104 u7 7),Z3399,Z3399⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5133,Z7603,(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1647 96),(R Z6108 u7 7),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),Z6808,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3595,(R Z7196 u74 74),Z3595,Z3595⟩⟩,⟨⟨Z1166,Z5404,Z7780,Z1166⟩,⟨Z1869,(R Z6290 u125 125),Z1869,Z1869⟩,⟨(R (R Z2887 u118 118) u119 119),Z6917,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3811,Z7297,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3859,Z7321,(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1221 32),Z5529,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z1973 u101 101) u118 118),(R Z6346 u125 125),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R (R Z2997 u114 114) u121 121),Z6946,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z405,Z4509,Z7441,Z405⟩,⟨Z1383,Z5745,Z1383,Z1383⟩,⟨Z2167,(R Z6588 u119 119),Z2167,Z2167⟩,⟨Z3236,(R (R (R Z7052 u7 7) u74 74) u125 125),Z3236,Z3236⟩⟩,⟨⟨Z724,Z4915,(R Z7530 u125 125),Z724⟩,⟨(R u32 Z1534 32),(R Z5961 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z6754 u74 74),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3454,(R Z7138 u7 7),Z3454,Z3454⟩⟩,⟨⟨Z1015,Z5202,(R Z7632 u125 125),Z1015⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6150 u7 7) u118 118),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2482 112),(R Z6844 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3651,(R Z7225 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3880,Z7351,(R u67 Z177 67)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5586,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2027 u101 101) u119 119),Z6410,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R (R Z3047 u115 115) u121 121),Z6982,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4617,Z7459,(R (R Z538 u3 3) u9 9)⟩,⟨Z1408,Z5788,Z1408,Z1408⟩,⟨Z2208,Z6668,Z2208,Z2208⟩,⟨Z3317,(R Z7071 u7 7),Z3317,Z3317⟩⟩,⟨⟨Z775,Z5007,(R (R Z7560 u118 118) u125 125),Z775⟩,⟨(R u32 Z1576 32),(R Z6016 u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),Z6773,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3510,(R (R Z7162 u7 7) u125 125),Z3510,Z3510⟩⟩,⟨⟨Z1038,Z5293,Z7712,Z1038⟩,⟨Z1819,(R Z6191 u74 74),Z1819,Z1819⟩,⟨Z2672,(R Z6873 u125 125),Z2672,Z2672⟩,⟨Z3701,(R Z7255 u74 74),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z287,Z4101,Z7381,Z287⟩,⟨Z1329,Z5684,Z1329,Z1329⟩,⟨(R u112 Z2064 112),(R Z6436 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3099,Z7002,Z3099,Z3099⟩⟩,⟨⟨Z616,Z4713,(R (R Z7482 u118 118) u125 125),Z616⟩,⟨(R u96 Z1445 96),Z5831,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2240,(R Z6714 u74 74),Z2240,Z2240⟩,⟨Z3339,(R (R Z7090 u7 7) u118 118),Z3339,Z3339⟩⟩,⟨⟨(R Z905 u50 50),Z5067,Z7590,(R Z905 u50 50)⟩,⟨(R u96 Z1608 96),Z6076,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2408 48),Z6793,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3559,(R Z7179 u74 74),Z3559,Z3559⟩⟩,⟨⟨(R Z1119 u21 21),Z5368,(R Z7736 u118 118),(R Z1119 u21 21)⟩,⟨Z1854,Z6244,Z1854,Z1854⟩,⟨Z2796,(R Z6898 u7 7),Z2796,Z2796⟩,⟨Z3764,(R Z7280 u74 74),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4333,Z7412,(R u67 Z344 67)⟩,⟨Z1360,Z5712,Z1360,Z1360⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6524,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3176,(R Z7029 u118 118),Z3176,Z3176⟩⟩,⟨⟨(R Z668 u69 69),Z4768,(R Z7500 u125 125),(R Z668 u69 69)⟩,⟨Z1498,Z5863,Z1498,Z1498⟩,⟨(R u112 Z2280 112),(R Z6735 u7 7),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3417,(R Z7119 u7 7),Z3417,Z3417⟩⟩,⟨⟨(R u67 Z968 67),Z5144,(R Z7614 u119 119),(R u67 Z968 67)⟩,⟨(R u96 Z1651 96),(R Z6114 u7 7),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R Z6814 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3616,(R Z7200 u74 74),Z3616,Z3616⟩⟩,⟨⟨(R u85 Z1175 85),Z5413,(R (R Z7790 u118 118) u125 125),(R u85 Z1175 85)⟩,⟨(R u37 Z1886 37),Z6306,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2946,Z6922,Z2946,Z2946⟩,⟨Z3823,(R Z7302 u118 118),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3863,(R Z7327 u118 118),(R u67 Z139 67)⟩,⟨(R u96 Z1236 96),Z5560,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1977,Z6351,Z1977,Z1977⟩,⟨Z3006,Z6953,Z3006,Z3006⟩⟩,⟨⟨Z478,Z4533,Z7446,Z478⟩,⟨Z1390,Z5757,Z1390,Z1390⟩,⟨Z2179,(R Z6600 u125 125),Z2179,Z2179⟩,⟨(R Z3260 u125 125),(R Z7057 u7 7),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z743,Z4931,(R Z7535 u119 119),Z743⟩,⟨(R u96 Z1548 96),Z5971,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2346 u101 101) u125 125),(R (R Z6759 u74 74) u118 118),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3467,(R Z7142 u7 7),Z3467,Z3467⟩⟩,⟨⟨Z1019,Z5242,(R Z7692 u118 118),Z1019⟩,⟨Z1765,(R Z6159 u7 7),Z1765,Z1765⟩,⟨(R u112 Z2487 112),(R Z6851 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3661,(R Z7241 u74 74),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3885,Z7356,(R u1 Z199 1)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5630,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2032 48),Z6414,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z6988 u119 119),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u67 Z555 67),Z4641,(R Z7470 u119 119),(R u67 Z555 67)⟩,⟨(R u32 Z1414 32),Z5810,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2218,(R Z6680 u118 118),Z2218,Z2218⟩,⟨Z3321,(R Z7076 u7 7),Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5035,Z7564,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1580 32),(R Z6030 u7 7),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),Z6779,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3527,(R (R (R Z7166 u7 7) u118 118) u125 125),Z3527,Z3527⟩⟩,⟨⟨(R u85 Z1070 85),Z5305,Z7716,(R u85 Z1070 85)⟩,⟨Z1825,(R Z6198 u74 74),Z1825,Z1825⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6884 u7 7) u74 74),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3708,(R (R Z7260 u74 74) u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4169,(R Z7393 u119 119),(R (R Z294 u66 66) u69 69)⟩,⟨Z1337,Z5693,Z1337,Z1337⟩,⟨(R u112 Z2071 112),(R Z6446 u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3104,Z7006,Z3104,Z3104⟩⟩,⟨⟨Z622,Z4729,Z7486,Z622⟩,⟨(R u96 Z1452 96),Z5836,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z6718,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3357,(R (R Z7094 u7 7) u125 125),Z3357,Z3357⟩⟩,⟨⟨Z920,Z5071,Z7594,Z920⟩,⟨(R u32 Z1633 32),(R Z6086 u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2428 112),Z6799,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3566,(R Z7186 u74 74),Z3566,Z3566⟩⟩,⟨⟨(R u85 Z1126 85),Z5376,(R Z7753 u125 125),(R u85 Z1126 85)⟩,⟨Z1859,Z6260,Z1859,Z1859⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6902 u74 74),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3771,(R (R (R Z7286 u74 74) u118 118) u125 125),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z353,Z4361,Z7417,Z353⟩,⟨Z1368,Z5724,Z1368,Z1368⟩,⟨Z2138,Z6536,Z2138,Z2138⟩,⟨(R (R Z3205 u118 118) u125 125),(R (R Z7038 u7 7) u74 74),(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨Z676,Z4794,Z7516,Z676⟩,⟨(R u85 Z1506 85),Z5869,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2287 112),(R Z6741 u7 7),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3427,(R (R Z7124 u7 7) u119 119),Z3427,Z3427⟩⟩,⟨⟨Z989,Z5152,(R Z7619 u119 119),Z989⟩,⟨(R u96 Z1655 96),(R Z6119 u7 7),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),Z6830,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3620,(R Z7206 u74 74),Z3620,Z3620⟩⟩,⟨⟨(R u85 Z1188 85),Z5453,Z7820,(R u85 Z1188 85)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z6316,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6927 u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3829,(R Z7306 u125 125),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3847,Z7313,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u32 Z1209 32),Z5482,(R (R Z7844 u118 118) u119 119),(R u32 Z1209 32)⟩,⟨(R u37 Z1934 37),Z6328,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2984,Z6936,Z2984,Z2984⟩⟩,⟨⟨Z380,Z4413,(R Z7422 u125 125),Z380⟩,⟨Z1375,Z5731,Z1375,Z1375⟩,⟨Z2144,(R Z6566 u125 125),Z2144,Z2144⟩,⟨Z3211,(R (R Z7044 u7 7) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z697,Z4875,Z7522,Z697⟩,⟨(R u32 Z1521 32),Z5942,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u37 Z2309 37),(R Z6746 u7 7),(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨Z3436,(R Z7130 u7 7),Z3436,Z3436⟩⟩,⟨⟨Z995,Z5183,(R Z7625 u118 118),Z995⟩,⟨Z1723,(R Z6128 u7 7),Z1723,Z1723⟩,⟨(R u112 Z2475 112),Z6836,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3639,(R Z7217 u74 74),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z161,Z3870,Z7343,Z161⟩,⟨(R u96 Z1245 96),Z5574,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1994,Z6375,Z1994,Z1994⟩,⟨(R (R Z3023 u51 51) u57 57),Z6961,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z512,Z4569,Z7451,Z512⟩,⟨Z1400,Z5767,Z1400,Z1400⟩,⟨Z2189,Z6646,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7063 u7 7) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z761,Z4947,(R Z7547 u118 118),Z761⟩,⟨(R u96 Z1559 96),Z5992,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),Z6764,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3495,(R Z7155 u7 7),Z3495,Z3495⟩⟩,⟨⟨Z1028,Z5265,Z7698,Z1028⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6167 u7 7) u125 125),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2647,Z6863,Z2647,Z2647⟩,⟨Z3670,(R Z7246 u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z261,Z4033,Z7363,Z261⟩,⟨Z1315,Z5661,Z1315,Z1315⟩,⟨(R u48 Z2044 48),Z6423,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3077,Z6994,Z3077,Z3077⟩⟩,⟨⟨Z573,Z4681,(R Z7475 u119 119),Z573⟩,⟨(R u32 Z1425 32),Z5824,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2229,(R Z6696 u119 119),Z2229,Z2229⟩,⟨Z3326,(R (R Z7081 u7 7) u125 125),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5058,Z7582,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),Z6042,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),Z6786,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3536,(R (R Z7171 u7 7) u125 125),Z3536,Z3536⟩⟩,⟨⟨Z1095,Z5337,(R (R Z7723 u118 118) u119 119),Z1095⟩,⟨Z1844,(R (R Z6220 u74 74) u119 119),Z1844,Z1844⟩,⟨Z2749,(R Z6890 u7 7),Z2749,Z2749⟩,⟨Z3756,(R Z7272 u74 74),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4233,Z7404,(R Z299 u66 66)⟩,⟨Z1351,Z5699,Z1351,Z1351⟩,⟨Z2084,Z6499,Z2084,Z2084⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7018 u119 119),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z4750,Z7492,(R Z643 u9 9)⟩,⟨Z1473,Z5854,Z1473,Z1473⟩,⟨(R u48 Z2260 48),(R Z6726 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3394,(R Z7101 u7 7),Z3394,Z3394⟩⟩,⟨⟨Z936,Z5097,(R Z7600 u118 118),Z936⟩,⟨(R u96 Z1644 96),(R (R Z6102 u7 7) u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),Z6804,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3579,(R Z7192 u74 74),Z3579,Z3579⟩⟩,⟨⟨(R Z1147 u118 118),Z5394,Z7776,(R Z1147 u118 118)⟩,⟨Z1866,(R Z6280 u119 119),Z1866,Z1866⟩,⟨Z2864,(R (R Z6912 u74 74) u118 118),Z2864,Z2864⟩,⟨Z3799,Z7293,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3855,Z7317,(R u67 (R u65 Z118 65) 67)⟩,⟨(R u32 Z1216 32),Z5505,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1968,(R Z6336 u119 119),Z1968,Z1968⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6942 u119 119),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z400,Z4493,Z7438,Z400⟩,⟨Z1380,Z5742,Z1380,Z1380⟩,⟨Z2162,Z6580,Z2162,Z2162⟩,⟨Z3233,(R (R (R Z7049 u7 7) u74 74) u119 119),Z3233,Z3233⟩⟩,⟨⟨(R Z720 u74 74),Z4904,(R Z7527 u119 119),(R Z720 u74 74)⟩,⟨(R u32 Z1531 32),(R Z5958 u7 7),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u37 Z2315 37),(R Z6750 u74 74),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3447,(R Z7134 u7 7),Z3447,Z3447⟩⟩,⟨⟨Z1010,Z5189,(R (R Z7629 u119 119) u125 125),Z1010⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6142 u7 7),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z6841,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3645,(R (R Z7222 u74 74) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3877,(R Z7348 u118 118),(R u67 Z173 67)⟩,⟨(R Z1275 u9 9),Z5581,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6406,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3035,(R Z6967 u119 119),Z3035,Z3035⟩⟩,⟨⟨Z531,Z4601,(R Z7456 u118 118),Z531⟩,⟨Z1405,Z5784,Z1405,Z1405⟩,⟨Z2203,(R Z6656 u118 118),Z2203,Z2203⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7067 u7 7) u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z772,Z4989,(R Z7551 u125 125),Z772⟩,⟨(R u32 Z1573 32),Z6006,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),Z6769,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3505,(R (R Z7159 u7 7) u119 119),Z3505,Z3505⟩⟩,⟨⟨Z1034,Z5280,Z7702,Z1034⟩,⟨(R u67 Z1809 67),(R Z6182 u74 74),(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6867,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3686,(R Z7251 u74 74),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4085,(R Z7369 u125 125),(R Z269 u2 2)⟩,⟨Z1324,Z5679,Z1324,Z1324⟩,⟨(R u48 Z2050 48),(R Z6429 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3087,Z6998,Z3087,Z3087⟩⟩,⟨⟨(R Z612 u74 74),Z4697,(R (R Z7479 u118 118) u119 119),(R Z612 u74 74)⟩,⟨(R u32 Z1432 32),Z5828,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,(R Z6710 u125 125),Z2236,Z2236⟩,⟨Z3333,(R Z7086 u7 7),Z3333,Z3333⟩⟩,⟨⟨Z883,Z5063,Z7586,Z883⟩,⟨(R u96 Z1605 96),Z6062,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),Z6790,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3542,(R Z7175 u74 74),Z3542,Z3542⟩⟩,⟨⟨Z1115,Z5360,Z7730,Z1115⟩,⟨Z1848,(R (R Z6230 u74 74) u125 125),Z1848,Z1848⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6895 u7 7),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3761,(R Z7276 u74 74),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z334,Z4281,Z7408,Z334⟩,⟨(R Z1357 u74 74),Z5704,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6512,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3158,(R Z7023 u119 119),Z3158,Z3158⟩⟩,⟨⟨Z660,Z4758,(R Z7497 u119 119),Z660⟩,⟨(R Z1488 u21 21),Z5859,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2274 112),(R Z6732 u7 7),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3412,(R Z7105 u7 7),Z3412,Z3412⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5137,(R Z7604 u125 125),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1648 96),(R Z6110 u7 7),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),Z6809,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3613,(R (R Z7197 u74 74) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1169 u7 7) u21 21),Z5405,(R Z7781 u125 125),(R (R Z1169 u7 7) u21 21)⟩,⟨Z1870,Z6294,Z1870,Z1870⟩,⟨(R (R Z2888 u118 118) u119 119),Z6918,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3813,Z7298,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3860,Z7322,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1229 96),Z5547,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z6348 u125 125),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R Z2998 u114 114),Z6948,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z471,Z4517,Z7442,Z471⟩,⟨Z1385,Z5746,Z1385,Z1385⟩,⟨Z2168,Z6592,Z2168,Z2168⟩,⟨Z3256,(R Z7053 u7 7),Z3256,Z3256⟩⟩,⟨⟨Z736,Z4916,Z7532,Z736⟩,⟨(R u32 Z1535 32),(R Z5964 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2343 u101 101),(R Z6755 u74 74),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3456,(R Z7139 u7 7),Z3456,Z3456⟩⟩,⟨⟨Z1016,Z5203,Z7688,Z1016⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z6152 u7 7) u118 118),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2483 112),Z6845,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3654,(R (R Z7226 u74 74) u125 125),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z186,Z3881,(R Z7352 u125 125),Z186⟩,⟨Z1281,Z5597,Z1281,Z1281⟩,⟨(R Z2028 u119 119),Z6411,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z3048 u121 121),Z6983,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z544,Z4625,(R Z7460 u125 125),Z544⟩,⟨Z1409,Z5795,Z1409,Z1409⟩,⟨Z2209,(R Z6670 u125 125),Z2209,Z2209⟩,⟨Z3318,(R Z7072 u7 7),Z3318,Z3318⟩⟩,⟨⟨Z777,Z5024,(R Z7561 u119 119),Z777⟩,⟨(R u32 Z1577 32),Z6020,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R Z6775 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3512,(R (R (R Z7163 u7 7) u118 118) u119 119),Z3512,Z3512⟩⟩,⟨⟨Z1039,Z5298,(R Z7713 u118 118),Z1039⟩,⟨Z1820,(R Z6193 u74 74),Z1820,Z1820⟩,⟨Z2673,(R (R Z6874 u118 118) u119 119),Z2673,Z2673⟩,⟨Z3703,(R (R Z7256 u74 74) u125 125),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z288,Z4117,(R Z7382 u125 125),Z288⟩,⟨Z1330,Z5685,Z1330,Z1330⟩,⟨(R u112 Z2065 112),Z6440,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3100,Z7003,Z3100,Z3100⟩⟩,⟨⟨(R Z617 u74 74),Z4717,(R Z7483 u119 119),(R Z617 u74 74)⟩,⟨(R u96 Z1446 96),Z5832,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z6715,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3341,(R (R Z7091 u7 7) u119 119),Z3341,Z3341⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5068,Z7591,(R (R Z906 u2 2) u50 50)⟩,⟨(R u32 Z1628 32),Z6080,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2409 48),Z6795,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3560,(R Z7181 u74 74),Z3560,Z3560⟩⟩,⟨⟨Z1121,Z5369,(R Z7740 u125 125),Z1121⟩,⟨Z1856,Z6252,Z1856,Z1856⟩,⟨Z2797,(R Z6899 u7 7),Z2797,Z2797⟩,⟨Z3765,(R (R Z7282 u74 74) u125 125),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4337,Z7413,(R u67 Z345 67)⟩,⟨Z1362,Z5713,Z1362,Z1362⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6528,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3181,(R (R Z7030 u118 118) u125 125),Z3181,Z3181⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4776,Z7512,(R (R Z669 u69 69) u73 73)⟩,⟨(R u85 Z1500 85),Z5864,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2281 112),(R Z6737 u7 7),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3418,(R Z7121 u7 7),Z3418,Z3418⟩⟩,⟨⟨(R u67 Z970 67),Z5145,Z7615,(R u67 Z970 67)⟩,⟨(R u96 Z1652 96),(R Z6115 u7 7),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z6815,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3617,(R (R Z7201 u74 74) u125 125),Z3617,Z3617⟩⟩,⟨⟨(R u85 Z1177 85),Z5414,(R Z7795 u125 125),(R u85 Z1177 85)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z6307,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2958,Z6923,Z2958,Z2958⟩,⟨Z3826,(R Z7303 u119 119),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3864,(R Z7328 u119 119),Z141⟩,⟨(R u96 Z1238 96),Z5561,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u37 Z1978 37),Z6365,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z3009,(R Z6954 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4537,Z7447,(R (R Z480 u2 2) u9 9)⟩,⟨Z1395,Z5759,Z1395,Z1395⟩,⟨Z2183,Z6632,Z2183,Z2183⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z7058 u7 7),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R Z746 u7 7),Z4932,Z7536,(R Z746 u7 7)⟩,⟨(R u96 Z1549 96),Z5974,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2347 u101 101) u125 125),(R (R Z6760 u74 74) u119 119),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,⟨Z3488,(R Z7143 u7 7),Z3488,Z3488⟩⟩,⟨⟨Z1022,Z5252,(R Z7693 u119 119),Z1022⟩,⟨Z1770,(R Z6162 u7 7),Z1770,Z1770⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z6852 u119 119),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3663,(R Z7242 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3886,(R Z7357 u118 118),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5638,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2035 48),Z6415,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3052,Z6989,Z3052,Z3052⟩⟩,⟨⟨Z557,Z4645,Z7471,Z557⟩,⟨(R u32 Z1418 32),Z5813,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2225,(R Z6684 u118 118),Z2225,Z2225⟩,⟨Z3322,(R (R Z7077 u7 7) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5042,(R Z7566 u125 125),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),(R Z6032 u7 7),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),Z6780,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3528,(R (R Z7167 u7 7) u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),Z5306,(R Z7717 u125 125),(R u117 (R u85 Z1072 85) 117)⟩,⟨Z1827,(R Z6200 u74 74),Z1827,Z1827⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6885 u7 7),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3715,(R (R Z7261 u74 74) u119 119),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4177,Z7398,(R (R Z295 u66 66) u69 69)⟩,⟨Z1338,Z5694,Z1338,Z1338⟩,⟨(R u112 Z2073 112),(R Z6447 u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3108,Z7007,Z3108,Z3108⟩⟩,⟨⟨Z626,Z4733,(R Z7487 u125 125),Z626⟩,⟨(R u96 Z1456 96),Z5837,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z6720,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3359,(R Z7096 u7 7),Z3359,Z3359⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5072,Z7595,(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1639 32),Z6092,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2429 112),Z6800,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3572,(R (R Z7187 u74 74) u125 125),Z3572,Z3572⟩⟩,⟨⟨(R u85 Z1127 85),Z5377,(R (R Z7759 u118 118) u119 119),(R u85 Z1127 85)⟩,⟨Z1860,Z6268,Z1860,Z1860⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6903 u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3773,(R (R Z7287 u74 74) u119 119),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z374 u7 7),Z4389,(R Z7418 u118 118),(R Z374 u7 7)⟩,⟨Z1369,Z5726,Z1369,Z1369⟩,⟨Z2140,Z6546,Z2140,Z2140⟩,⟨(R (R Z3206 u118 118) u125 125),(R (R Z7039 u7 7) u74 74),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z677,Z4803,(R Z7517 u118 118),Z677⟩,⟨(R u85 Z1509 85),Z5870,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2295,(R Z6742 u7 7),Z2295,Z2295⟩,⟨Z3428,(R Z7125 u7 7),Z3428,Z3428⟩⟩,⟨⟨Z990,Z5160,Z7620,Z990⟩,⟨(R u96 Z1656 96),(R Z6120 u7 7),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),Z6832,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3632,(R Z7208 u74 74),Z3632,Z3632⟩⟩,⟨⟨(R Z1199 u119 119),Z5459,(R Z7822 u125 125),(R Z1199 u119 119)⟩,⟨Z1924,Z6322,Z1924,Z1924⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6928 u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3830,Z7307,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3848,Z7314,(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1210 32),Z5484,(R (R (R Z7845 u118 118) u119 119) u125 125),(R u32 Z1210 32)⟩,⟨Z1943,(R Z6330 u118 118),Z1943,Z1943⟩,⟨Z2985,Z6937,Z2985,Z2985⟩⟩,⟨⟨Z382,Z4417,Z7434,Z382⟩,⟨Z1376,Z5733,Z1376,Z1376⟩,⟨Z2145,Z6574,Z2145,Z2145⟩,⟨Z3222,(R (R Z7046 u7 7) u74 74),Z3222,Z3222⟩⟩,⟨⟨Z705,Z4878,Z7524,Z705⟩,⟨(R u32 Z1522 32),(R Z5951 u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u37 Z2312 37),(R (R Z6747 u7 7) u125 125),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3437,(R Z7131 u7 7),Z3437,Z3437⟩⟩,⟨⟨Z997,Z5184,(R (R Z7626 u118 118) u125 125),Z997⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6130 u7 7),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2476 112),Z6837,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3641,(R Z7218 u74 74),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3871,Z7344,(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z5576,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2002 u7 7),Z6378,(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6962,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z4573,(R Z7452 u125 125),Z518⟩,⟨Z1401,Z5775,Z1401,Z1401⟩,⟨Z2191,Z6648,Z2191,Z2191⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7064 u7 7) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z764,Z4948,(R Z7548 u119 119),Z764⟩,⟨(R u96 Z1560 96),Z5994,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),Z6765,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3496,(R Z7156 u7 7),Z3496,Z3496⟩⟩,⟨⟨Z1029,Z5266,Z7699,Z1029⟩,⟨Z1796,(R (R Z6168 u7 7) u125 125),Z1796,Z1796⟩,⟨Z2648,(R Z6864 u118 118),Z2648,Z2648⟩,⟨Z3672,(R (R Z7247 u74 74) u125 125),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z262,Z4041,Z7364,Z262⟩,⟨Z1316,Z5668,Z1316,Z1316⟩,⟨(R u48 Z2045 48),Z6424,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3078,Z6995,Z3078,Z3078⟩⟩,⟨⟨Z588,Z4685,Z7476,Z588⟩,⟨(R u32 Z1426 32),Z5825,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2230,(R (R Z6698 u119 119) u125 125),Z2230,Z2230⟩,⟨Z3327,(R Z7082 u7 7),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5060,(R Z7583 u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1602 96),Z6050,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2401,Z6787,Z2401,Z2401⟩,⟨Z3538,(R (R Z7172 u7 7) u125 125),Z3538,Z3538⟩⟩,⟨⟨Z1108,Z5353,(R Z7724 u118 118),Z1108⟩,⟨Z1845,(R Z6224 u74 74),Z1845,Z1845⟩,⟨Z2750,(R Z6891 u7 7),Z2750,Z2750⟩,⟨Z3758,(R (R Z7273 u74 74) u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4245,Z7405,(R u67 Z331 67)⟩,⟨(R Z1354 u74 74),Z5700,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6500,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7019,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z647,Z4751,Z7494,Z647⟩,⟨Z1479,Z5855,Z1479,Z1479⟩,⟨(R u48 Z2261 48),(R Z6727 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3395,(R (R Z7102 u7 7) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z941,Z5122,(R Z7601 u119 119),Z941⟩,⟨(R u96 Z1645 96),(R (R Z6104 u7 7) u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R Z6805 u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3589,(R Z7193 u74 74),Z3589,Z3589⟩⟩,⟨⟨Z1148,Z5396,(R Z7777 u118 118),Z1148⟩,⟨Z1867,Z6284,Z1867,Z1867⟩,⟨Z2865,(R Z6914 u74 74),Z2865,Z2865⟩,⟨Z3800,Z7294,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3856,Z7318,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1218 32),Z5508,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z1971 u101 101) u118 118),Z6340,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨(R (R Z2994 u114 114) u121 121),Z6943,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z403,Z4501,(R Z7439 u118 118),Z403⟩,⟨Z1381,Z5743,Z1381,Z1381⟩,⟨Z2164,(R Z6582 u118 118),Z2164,Z2164⟩,⟨Z3234,(R (R Z7050 u7 7) u74 74),Z3234,Z3234⟩⟩,⟨⟨Z721,Z4905,Z7528,Z721⟩,⟨(R u32 Z1532 32),(R Z5959 u7 7),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2328,(R Z6751 u74 74),Z2328,Z2328⟩,⟨Z3451,(R Z7135 u7 7),Z3451,Z3451⟩⟩,⟨⟨Z1011,Z5192,Z7630,Z1011⟩,⟨Z1749,(R Z6144 u7 7),Z1749,Z1749⟩,⟨(R u112 Z2480 112),Z6842,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3647,(R (R Z7223 u74 74) u119 119),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3878,(R Z7349 u119 119),(R u67 Z174 67)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5583,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2025 u101 101),Z6408,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3044,Z6968,Z3044,Z3044⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4605,(R Z7457 u119 119),(R (R Z533 u3 3) u9 9)⟩,⟨Z1406,Z5785,Z1406,Z1406⟩,⟨Z2204,(R Z6660 u119 119),Z2204,Z2204⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7068 u7 7),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z773,Z5001,(R Z7553 u119 119),Z773⟩,⟨(R u32 Z1574 32),Z6008,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),Z6770,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3506,(R Z7160 u7 7),Z3506,Z3506⟩⟩,⟨⟨Z1036,Z5284,Z7703,Z1036⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6184 u74 74),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6868 u125 125),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3697,(R (R Z7253 u74 74) u119 119),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4089,Z7377,(R Z270 u2 2)⟩,⟨Z1327,Z5681,Z1327,Z1327⟩,⟨(R u112 Z2058 112),(R Z6431 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3092,Z6999,Z3092,Z3092⟩⟩,⟨⟨(R Z613 u74 74),Z4701,(R Z7480 u118 118),(R Z613 u74 74)⟩,⟨(R u96 Z1440 96),Z5829,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,(R Z6712 u125 125),Z2237,Z2237⟩,⟨Z3335,(R Z7088 u7 7),Z3335,Z3335⟩⟩,⟨⟨Z894,Z5064,(R Z7587 u125 125),Z894⟩,⟨(R u96 Z1606 96),Z6064,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2406 48),Z6791,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3553,(R Z7177 u74 74),Z3553,Z3553⟩⟩,⟨⟨(R Z1116 u21 21),Z5362,(R Z7731 u125 125),(R Z1116 u21 21)⟩,⟨Z1850,Z6234,Z1850,Z1850⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6896 u7 7) u118 118),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3762,(R (R Z7277 u74 74) u125 125),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z336,Z4293,Z7409,Z336⟩,⟨(R Z1358 u74 74),Z5706,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2110,(R Z6516 u118 118),Z2110,Z2110⟩,⟨Z3163,(R (R Z7027 u118 118) u119 119),Z3163,Z3163⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4760,Z7498,(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1490 u21 21),Z5860,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2275 112),(R Z6733 u7 7),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3413,(R (R Z7106 u7 7) u125 125),Z3413,Z3413⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5138,Z7612,(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1649 96),(R Z6112 u7 7),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),Z6811,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3614,(R (R Z7198 u74 74) u119 119),Z3614,Z3614⟩⟩,⟨⟨(R Z1170 u21 21),Z5408,(R Z7782 u118 118),(R Z1170 u21 21)⟩,⟨(R u37 Z1875 37),Z6298,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6919,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3820,Z7300,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3861,Z7323,(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1232 96),Z5548,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z1975 u101 101) u118 118),Z6349,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z2999,Z6949,Z2999,Z2999⟩⟩,⟨⟨Z472,Z4521,(R Z7443 u125 125),Z472⟩,⟨Z1388,Z5747,Z1388,Z1388⟩,⟨Z2170,Z6594,Z2170,Z2170⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z7054 u7 7),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z737,Z4921,Z7533,Z737⟩,⟨(R u96 Z1546 96),Z5969,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2344 u125 125),(R Z6757 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3460,(R (R Z7140 u7 7) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z1017,Z5211,Z7690,Z1017⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z6156 u7 7) u119 119),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2484 112),Z6849,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3656,(R Z7238 u74 74),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z187,Z3882,Z7353,Z187⟩,⟨(R (R Z1301 u73 73) u81 81),Z5603,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2029 u101 101) u119 119),Z6412,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R (R Z3049 u115 115) u121 121),Z6985,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u67 Z546 67),Z4629,Z7468,(R u67 Z546 67)⟩,⟨Z1411,Z5807,Z1411,Z1411⟩,⟨Z2212,(R Z6672 u125 125),Z2212,Z2212⟩,⟨Z3319,(R Z7073 u7 7),Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5028,(R Z7562 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1578 32),Z6022,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),Z6777,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3514,(R (R Z7164 u7 7) u118 118),Z3514,Z3514⟩⟩,⟨⟨Z1040,Z5303,(R Z7714 u119 119),Z1040⟩,⟨Z1821,(R Z6195 u74 74),Z1821,Z1821⟩,⟨Z2674,(R (R Z6880 u119 119) u125 125),Z2674,Z2674⟩,⟨Z3704,(R Z7258 u74 74),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z289,Z4153,Z7386,Z289⟩,⟨Z1333,Z5686,Z1333,Z1333⟩,⟨(R u112 Z2067 112),Z6444,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3101,(R Z7004 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z618,Z4721,(R Z7484 u119 119),Z618⟩,⟨(R u96 Z1450 96),Z5833,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),Z6716,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3351,(R Z7092 u7 7),Z3351,Z3351⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5069,(R Z7592 u118 118),(R (R Z907 u2 2) u50 50)⟩,⟨(R u32 Z1629 32),(R Z6082 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),Z6796,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3561,(R Z7182 u74 74),Z3561,Z3561⟩⟩,⟨⟨(R u85 Z1122 85),Z5370,(R Z7749 u118 118),(R u85 Z1122 85)⟩,⟨Z1857,Z6253,Z1857,Z1857⟩,⟨Z2807,(R (R Z6900 u7 7) u125 125),Z2807,Z2807⟩,⟨Z3767,(R (R Z7284 u74 74) u118 118),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z346,Z4349,Z7414,Z346⟩,⟨Z1363,Z5720,Z1363,Z1363⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6532 u125 125),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3182,(R Z7032 u119 119),Z3182,Z3182⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4778,Z7513,(R (R Z670 u69 69) u73 73)⟩,⟨(R u85 Z1503 85),Z5865,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2285 112),(R Z6738 u7 7),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3420,(R Z7122 u7 7),Z3420,Z3420⟩⟩,⟨⟨(R u67 Z979 67),Z5146,(R Z7617 u125 125),(R u67 Z979 67)⟩,⟨(R u96 Z1653 96),(R Z6117 u7 7),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2466 48),(R Z6817 u125 125),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3618,(R Z7202 u74 74),Z3618,Z3618⟩⟩,⟨⟨(R u85 Z1185 85),Z5416,(R Z7818 u118 118),(R u85 Z1185 85)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),Z6310,(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨Z2959,Z6925,Z2959,Z2959⟩,⟨Z3827,Z7304,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3866,Z7329,Z158⟩,⟨(R u96 Z1241 96),Z5563,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u37 Z1988 37),Z6366,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z3018,(R Z6955 u119 119),Z3018,Z3018⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4545,(R Z7448 u118 118),(R (R Z481 u2 2) u9 9)⟩,⟨Z1397,Z5760,Z1397,Z1397⟩,⟨(R Z2184 u74 74),(R Z6636 u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3262 u119 119),(R Z7059 u7 7),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z747,Z4940,Z7537,Z747⟩,⟨(R u96 Z1556 96),Z5978,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,(R Z6761 u74 74),Z2348,Z2348⟩,⟨Z3489,(R (R Z7144 u7 7) u125 125),Z3489,Z3489⟩⟩,⟨⟨Z1024,Z5253,Z7694,Z1024⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6164 u7 7),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2628,Z6853,Z2628,Z2628⟩,⟨Z3665,(R (R Z7243 u74 74) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4013,(R Z7358 u119 119),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5649,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2038 48),Z6416,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3054,Z6990,Z3054,Z3054⟩⟩,⟨⟨(R u67 Z558 67),Z4665,Z7472,(R u67 Z558 67)⟩,⟨(R u32 Z1419 32),Z5815,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,(R (R Z6686 u118 118) u125 125),Z2226,Z2226⟩,⟨Z3323,(R (R Z7078 u7 7) u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5047,Z7578,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),(R Z6036 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),Z6782,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3530,(R (R Z7168 u7 7) u119 119),Z3530,Z3530⟩⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),Z5309,(R Z7719 u119 119),(R u117 (R u85 Z1077 85) 117)⟩,⟨Z1828,(R Z6212 u74 74),Z1828,Z1828⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6886 u7 7),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3716,(R Z7262 u74 74),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4181,Z7400,(R (R Z296 u66 66) u69 69)⟩,⟨Z1340,Z5695,Z1340,Z1340⟩,⟨(R u112 Z2074 112),(R Z6448 u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3109,(R Z7008 u125 125),Z3109,Z3109⟩⟩,⟨⟨Z627,Z4734,(R Z7488 u125 125),Z627⟩,⟨(R u96 Z1457 96),Z5849,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),Z6721,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3372,(R Z7097 u7 7),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5077,(R Z7596 u125 125),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1640 32),(R Z6098 u125 125),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2430 112),(R Z6801 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3574,(R Z7188 u74 74),Z3574,Z3574⟩⟩,⟨⟨(R u85 Z1129 85),Z5381,(R (R Z7762 u118 118) u125 125),(R u85 Z1129 85)⟩,⟨Z1863,Z6272,Z1863,Z1863⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6904 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3774,(R (R (R Z7289 u74 74) u119 119) u125 125),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z377 u7 7),Z4397,(R Z7419 u119 119),(R Z377 u7 7)⟩,⟨Z1371,Z5727,Z1371,Z1371⟩,⟨Z2141,Z6548,Z2141,Z2141⟩,⟨(R Z3207 u125 125),(R (R Z7040 u7 7) u74 74),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z678,Z4808,(R Z7518 u119 119),Z678⟩,⟨(R Z1515 u125 125),Z5871,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u37 Z2300 37),(R (R Z6743 u7 7) u118 118),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3430,(R Z7126 u7 7),Z3430,Z3430⟩⟩,⟨⟨Z991,Z5164,(R Z7622 u125 125),Z991⟩,⟨(R u96 Z1657 96),(R Z6125 u7 7),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z6833,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3633,(R (R Z7211 u74 74) u119 119),Z3633,Z3633⟩⟩,⟨⟨Z1201,Z5464,(R (R Z7823 u118 118) u119 119),Z1201⟩,⟨(R u37 Z1929 37),Z6324,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6929,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3831,Z7309,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3852,(R Z7315 u118 118),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u32 Z1212 32),Z5494,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1950,(R Z6332 u118 118),Z1950,Z1950⟩,⟨Z2988,Z6939,Z2988,Z2988⟩⟩,⟨⟨Z383,Z4449,Z7435,Z383⟩,⟨Z1377,Z5738,Z1377,Z1377⟩,⟨Z2146,Z6576,Z2146,Z2146⟩,⟨Z3224,(R (R Z7047 u7 7) u74 74),Z3224,Z3224⟩⟩,⟨⟨Z706,Z4900,Z7525,Z706⟩,⟨(R u32 Z1523 32),Z5956,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u37 Z2313 37),(R Z6748 u74 74),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3439,(R (R Z7132 u7 7) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z999,Z5185,(R Z7627 u119 119),Z999⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6134 u7 7),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R Z6838 u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3642,(R Z7220 u74 74),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3874,Z7346,(R (R Z164 u2 2) u3 3)⟩,⟨Z1254,Z5577,Z1254,Z1254⟩,⟨Z2010,Z6380,Z2010,Z2010⟩,⟨Z3031,Z6964,Z3031,Z3031⟩⟩,⟨⟨Z519,Z4589,Z7454,Z519⟩,⟨Z1402,Z5776,Z1402,Z1402⟩,⟨Z2197,(R Z6650 u125 125),Z2197,Z2197⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7065 u7 7),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z765,Z4950,Z7549,Z765⟩,⟨(R u96 Z1561 96),Z5996,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),Z6766,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3500,(R (R Z7157 u7 7) u125 125),Z3500,Z3500⟩⟩,⟨⟨Z1030,Z5267,(R Z7700 u118 118),Z1030⟩,⟨(R u67 Z1798 67),(R Z6172 u74 74),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6865 u119 119),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3675,(R Z7248 u74 74),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z263,Z4049,(R Z7365 u118 118),Z263⟩,⟨Z1317,Z5669,Z1317,Z1317⟩,⟨(R u48 Z2047 48),Z6426,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3080,(R Z6996 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z590,Z4689,Z7477,Z590⟩,⟨(R u32 Z1430 32),Z5826,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2231,(R (R Z6700 u119 119) u125 125),Z2231,Z2231⟩,⟨Z3328,(R Z7084 u7 7),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5061,(R Z7584 u119 119),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1603 96),Z6058,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R Z6788 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3539,(R Z7173 u74 74),Z3539,Z3539⟩⟩,⟨⟨Z1113,Z5357,(R Z7727 u119 119),Z1113⟩,⟨Z1846,(R Z6226 u74 74),Z1846,Z1846⟩,⟨Z2754,(R Z6892 u7 7),Z2754,Z2754⟩,⟨Z3759,(R (R Z7274 u74 74) u119 119),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4249,(R Z7406 u118 118),(R u67 Z332 67)⟩,⟨Z1355,Z5701,Z1355,Z1355⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6507,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7020,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z648,Z4752,Z7495,Z648⟩,⟨Z1485,Z5856,Z1485,Z1485⟩,⟨(R u112 Z2269 112),Z6728,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3397,(R (R Z7103 u7 7) u119 119),Z3397,Z3397⟩⟩,⟨⟨(R Z958 u51 51),Z5132,Z7602,(R Z958 u51 51)⟩,⟨(R u96 Z1646 96),(R Z6106 u7 7),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),Z6807,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3591,(R Z7195 u74 74),Z3591,Z3591⟩⟩,⟨⟨Z1155,Z5403,Z7779,Z1155⟩,⟨Z1868,Z6288,Z1868,Z1868⟩,⟨Z2866,(R (R Z6916 u74 74) u125 125),Z2866,Z2866⟩,⟨Z3810,Z7296,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3858,(R Z7319 u125 125),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1219 32),Z5526,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1972 u101 101),Z6342,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6945 u125 125),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z404,Z4505,(R Z7440 u119 119),Z404⟩,⟨Z1382,Z5744,Z1382,Z1382⟩,⟨Z2165,(R Z6584 u118 118),Z2165,Z2165⟩,⟨Z3235,(R (R Z7051 u7 7) u74 74),Z3235,Z3235⟩⟩,⟨⟨(R Z723 u74 74),Z4910,Z7529,(R Z723 u74 74)⟩,⟨(R u32 Z1533 32),(R Z5960 u7 7),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2334,(R Z6753 u74 74),Z2334,Z2334⟩,⟨Z3452,(R (R Z7136 u7 7) u125 125),Z3452,Z3452⟩⟩,⟨⟨Z1014,Z5196,(R Z7631 u125 125),Z1014⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6148 u7 7),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2481 112),(R Z6843 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3649,(R Z7224 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3879,Z7350,(R u67 Z175 67)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5585,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2026 u101 101) u119 119),Z6409,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z6970 u125 125),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4613,Z7458,(R (R Z536 u3 3) u9 9)⟩,⟨Z1407,Z5787,Z1407,Z1407⟩,⟨Z2205,Z6664,Z2205,Z2205⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7069 u7 7),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z774,Z5004,(R (R Z7557 u118 118) u119 119),Z774⟩,⟨(R u32 Z1575 32),(R Z6012 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),Z6772,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3508,(R Z7161 u7 7),Z3508,Z3508⟩⟩,⟨⟨Z1037,Z5287,(R Z7704 u125 125),Z1037⟩,⟨Z1818,(R Z6189 u74 74),Z1818,Z1818⟩,⟨Z2671,(R Z6870 u119 119),Z2671,Z2671⟩,⟨Z3699,(R Z7254 u74 74),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4093,(R Z7379 u119 119),(R Z272 u2 2)⟩,⟨Z1328,Z5683,Z1328,Z1328⟩,⟨(R u112 Z2061 112),(R Z6432 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3093,(R Z7000 u125 125),Z3093,Z3093⟩⟩,⟨⟨(R Z614 u74 74),Z4705,(R Z7481 u118 118),(R Z614 u74 74)⟩,⟨(R u96 Z1444 96),Z5830,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2238,(R Z6713 u7 7),Z2238,Z2238⟩,⟨Z3337,(R Z7089 u7 7),Z3337,Z3337⟩⟩,⟨⟨(R Z904 u2 2),Z5066,Z7588,(R Z904 u2 2)⟩,⟨(R u96 Z1607 96),Z6066,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),(R Z6792 u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3555,(R Z7178 u74 74),Z3555,Z3555⟩⟩,⟨⟨(R Z1117 u21 21),Z5363,(R Z7732 u125 125),(R Z1117 u21 21)⟩,⟨Z1852,Z6242,Z1852,Z1852⟩,⟨Z2795,(R (R Z6897 u7 7) u119 119),Z2795,Z2795⟩,⟨Z3763,(R (R Z7278 u74 74) u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4297,(R Z7410 u125 125),(R u67 Z343 67)⟩,⟨(R Z1359 u74 74),Z5707,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6520 u119 119),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3175,(R Z7028 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4763,Z7499,(R (R Z666 u69 69) u73 73)⟩,⟨(R u85 Z1497 85),Z5862,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2279 112),(R Z6734 u7 7),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3415,(R Z7118 u7 7),Z3415,Z3415⟩⟩,⟨⟨Z967,Z5143,(R Z7613 u118 118),Z967⟩,⟨(R u96 Z1650 96),(R Z6113 u7 7),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R Z6813 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3615,(R Z7199 u74 74),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1172 u7 7) u21 21),Z5409,(R Z7788 u118 118),(R (R Z1172 u7 7) u21 21)⟩,⟨(R u37 Z1880 37),Z6305,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2892 u118 118),Z6921,(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3821,Z7301,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3862,Z7325,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1235 96),Z5558,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1976 u118 118),Z6350,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3005,Z6950,Z3005,Z3005⟩⟩,⟨⟨Z475,Z4529,Z7444,Z475⟩,⟨Z1389,Z5749,Z1389,Z1389⟩,⟨Z2176,Z6596,Z2176,Z2176⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z7055 u7 7),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z740,Z4926,(R Z7534 u118 118),Z740⟩,⟨(R u96 Z1547 96),Z5970,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z6758 u74 74),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,⟨Z3465,(R (R Z7141 u7 7) u119 119),Z3465,Z3465⟩⟩,⟨⟨Z1018,Z5217,Z7691,Z1018⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6158 u7 7),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2485 112),Z6850,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3660,(R Z7239 u74 74),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3884,Z7355,(R Z193 u66 66)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5624,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2030,Z6413,Z2030,Z2030⟩,⟨(R Z3050 u115 115),(R Z6987 u118 118),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z548,Z4633,(R Z7469 u118 118),Z548⟩,⟨Z1413,Z5809,Z1413,Z1413⟩,⟨Z2214,(R (R Z6676 u118 118) u119 119),Z2214,Z2214⟩,⟨Z3320,(R Z7075 u7 7),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5034,(R (R Z7563 u119 119) u125 125),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1579 32),(R Z6026 u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),(R Z6778 u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3515,(R (R Z7165 u7 7) u118 118),Z3515,Z3515⟩⟩,⟨⟨Z1041,Z5304,Z7715,Z1041⟩,⟨Z1822,(R Z6196 u74 74),Z1822,Z1822⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6883 u125 125),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3706,(R Z7259 u74 74),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z293,Z4157,(R (R Z7388 u118 118) u119 119),Z293⟩,⟨Z1335,Z5692,Z1335,Z1335⟩,⟨(R u112 Z2070 112),(R Z6445 u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3103,(R Z7005 u119 119),Z3103,Z3103⟩⟩,⟨⟨Z621,Z4725,(R (R Z7485 u119 119) u125 125),Z621⟩,⟨(R u96 Z1451 96),Z5834,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6717,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3352,(R Z7093 u7 7),Z3352,Z3352⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5070,(R Z7593 u119 119),(R (R Z908 u2 2) u50 50)⟩,⟨(R u32 Z1630 32),(R Z6084 u118 118),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2411 48),Z6797,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3564,(R (R Z7184 u74 74) u119 119),Z3564,Z3564⟩⟩,⟨⟨(R u85 Z1124 85),Z5374,Z7751,(R u85 Z1124 85)⟩,⟨Z1858,Z6255,Z1858,Z1858⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6901 u74 74),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3769,(R (R Z7285 u74 74) u118 118),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4353,Z7416,(R Z350 u69 69)⟩,⟨Z1364,Z5723,Z1364,Z1364⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨Z3184,(R (R Z7037 u7 7) u74 74),Z3184,Z3184⟩⟩,⟨⟨Z671,Z4779,Z7515,Z671⟩,⟨Z1504,Z5867,Z1504,Z1504⟩,⟨(R u112 Z2286 112),(R Z6739 u7 7),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3424,(R (R Z7123 u7 7) u118 118),Z3424,Z3424⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5147,(R Z7618 u118 118),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1654 96),(R Z6118 u7 7),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2467 48),Z6829,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3619,(R Z7205 u74 74),Z3619,Z3619⟩⟩,⟨⟨(R u85 Z1186 85),Z5417,(R Z7819 u119 119),(R u85 Z1186 85)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),Z6314,(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨Z2962,Z6926,Z2962,Z2962⟩,⟨Z3828,Z7305,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3868,Z7330,Z159⟩,⟨(R u96 Z1242 96),Z5565,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u37 Z1989 37),Z6367,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6956,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4549,(R Z7449 u119 119),(R (R Z483 u2 2) u9 9)⟩,⟨Z1398,Z5764,Z1398,Z1398⟩,⟨(R Z2185 u74 74),(R Z6640 u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3264,(R Z7061 u7 7),Z3264,Z3264⟩⟩,⟨⟨(R Z748 u7 7),Z4942,(R Z7538 u125 125),(R Z748 u7 7)⟩,⟨(R u96 Z1557 96),Z5980,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),(R Z6762 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3491,(R Z7152 u7 7),Z3491,Z3491⟩⟩,⟨⟨Z1025,Z5257,Z7695,Z1025⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6165 u7 7) u125 125),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2645,Z6854,Z2645,Z2645⟩,⟨Z3666,(R (R Z7244 u74 74) u119 119),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z247,Z4017,Z7359,Z247⟩,⟨Z1307,Z5652,Z1307,Z1307⟩,⟨(R u48 Z2039 48),Z6421,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3073,(R Z6991 u125 125),Z3073,Z3073⟩⟩,⟨⟨(R Z561 u73 73),Z4673,(R Z7473 u125 125),(R Z561 u73 73)⟩,⟨(R u32 Z1420 32),Z5816,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2227,(R (R Z6688 u118 118) u125 125),Z2227,Z2227⟩,⟨Z3324,(R Z7079 u7 7),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5053,Z7579,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),Z6038,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),Z6783,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3531,(R (R (R Z7169 u7 7) u119 119) u125 125),Z3531,Z3531⟩⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),Z5330,Z7720,(R u117 (R u85 Z1083 85) 117)⟩,⟨Z1834,(R (R Z6216 u74 74) u118 118),Z1834,Z1834⟩,⟨(R Z2680 u114 114),(R Z6887 u7 7),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3719,(R Z7263 u74 74),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4185,Z7401,(R Z297 u69 69)⟩,⟨Z1342,Z5696,Z1342,Z1342⟩,⟨(R u112 Z2076 112),Z6494,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3115,Z7016,Z3115,Z3115⟩⟩,⟨⟨Z628,Z4740,Z7490,Z628⟩,⟨(R u96 Z1458 96),Z5852,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z6722,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3380,(R Z7098 u7 7),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5083,Z7598,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1642 32),(R Z6100 u125 125),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R Z6802 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3575,(R Z7189 u74 74),Z3575,Z3575⟩⟩,⟨⟨Z1133,Z5389,(R Z7763 u119 119),Z1133⟩,⟨Z1864,(R Z6274 u118 118),Z1864,Z1864⟩,⟨Z2840,(R Z6906 u74 74),Z2840,Z2840⟩,⟨Z3793,(R (R Z7291 u74 74) u125 125),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z378 u7 7),Z4401,Z7420,(R Z378 u7 7)⟩,⟨Z1373,Z5728,Z1373,Z1373⟩,⟨Z2142,(R Z6552 u118 118),Z2142,Z2142⟩,⟨(R (R Z3208 u118 118) u125 125),(R (R Z7042 u7 7) u74 74),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z694,Z4848,Z7520,Z694⟩,⟨Z1519,Z5872,Z1519,Z1519⟩,⟨(R u37 Z2303 37),(R (R Z6744 u7 7) u119 119),(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3433,(R (R Z7127 u7 7) u125 125),Z3433,Z3433⟩⟩,⟨⟨Z992,Z5173,(R (R Z7623 u118 118) u119 119),Z992⟩,⟨(R u96 Z1658 96),(R Z6126 u7 7),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),(R Z6834 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3635,(R Z7213 u74 74),Z3635,Z3635⟩⟩,⟨⟨(R u32 Z1203 32),Z5476,(R Z7831 u125 125),(R u32 Z1203 32)⟩,⟨(R u37 Z1930 37),Z6325,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6930,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3832,Z7310,Z3832,Z3832⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33592 ok33592)
