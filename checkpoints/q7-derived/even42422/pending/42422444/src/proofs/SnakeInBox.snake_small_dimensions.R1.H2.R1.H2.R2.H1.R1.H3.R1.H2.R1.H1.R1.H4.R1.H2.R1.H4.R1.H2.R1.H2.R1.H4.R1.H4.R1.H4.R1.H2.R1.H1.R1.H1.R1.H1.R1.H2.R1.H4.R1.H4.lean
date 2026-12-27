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
private def s17424 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 9372063002007264231514) (lf 2113570) (lf 2113570)) (lf 3825541145) (lf 1117024664621220008) (lf 711654505380560924)) (node (node (lf 12282175639) (lf 1157560354231730198) (lf 12282175639) (lf 12282175639)) (lf 1548473) (lf 68727732019293) (lf 981902372551442467)) (node (node (lf 11544101029) (lf 1157559260223012968) (lf 11544101029) (lf 11544101029)) (lf 13960339654) (lf 3359007) (lf 9150512894450206359592)) (node (node (lf 11879702701) (lf 801725403449671706) (lf 11879702701) (lf 11879702701)) (lf 14564270233) (lf 3473761) (lf 9150666024534118629430))) (node (node (node (lf 13490069641) (lf 747686057956655112) (lf 13490069641) (lf 13490069641)) (lf 12685107355) (lf 62129856946281) (lf 837761893560287267)) (node (node (lf 1270064576834273307) (lf 801730896981164065) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 14228750533) (lf 2105473) (lf 9150404794865009737744)) (node (node (lf 89462576903014139050622984) (lf 7305712368694143107080) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 16174948557) (lf 3408175) (lf 9150566939844758159404)) (node (node (lf 12483723443) (lf 801730901813116964) (lf 12483723443) (lf 12483723443)) (lf 6241755165) (lf 3309935) (lf 8855419042361449857082))) (node (node (node (lf 112160656195725) (lf 882794047046451212) (lf 112160656195725) (lf 112160656195725)) (lf 12685107381) (lf 138555110105300) (lf 963865983540641827)) (node (node (lf 121506572230797) (lf 1157560355305472038) (lf 121506572230797) (lf 121506572230797)) (lf 128106595147973) (lf 3318163) (lf 8855419025868775440412)) (node (node (lf 8560118009301034107016) (lf 801717706734059532) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 64327672045589) (lf 3440961) (lf 9150548926545760272430)) (node (node (lf 1499191) (lf 801732001324744742) (lf 1499191) (lf 1499191)) (lf 14967070879) (lf 3187075) (lf 9298140910026889052236))) (node (node (node (lf 792721505079361672) (lf 17247862804) (lf 792721505079361672) (lf 792721505079361672)) (lf 12819325111) (lf 1144050661371592886) (lf 1135009369000722467)) (node (node (lf 999903581619609750) (lf 141300398506052) (lf 999903581619609750) (lf 999903581619609750)) (lf 7315496973) (lf 3457297) (lf 9150368779262130241576)) (node (node (lf 846773498580074636) (lf 6125057707475405668378) (lf 846773498580074636) (lf 846773498580074636)) (lf 122609976631447) (lf 3195211) (lf 9371864823832450269238)) (node (lf 135801968418983) (lf 1777873) (lf 837748699420712976) (lf 9372026966613175435342)))) (node (node (node (node (lf 1368215) (lf 9372081032898448162936) (lf 1368215) (lf 1368215)) (lf 12416639145) (lf 68726792233005) (lf 1116978477548199964)) (node (node (lf 14429905047) (lf 747686059164614682) (lf 14429905047) (lf 14429905047)) (lf 2105529) (lf 140754468896956) (lf 1144031961552699427)) (node (node (lf 1324083581899038754) (lf 141303619682412) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1712209) (lf 3211559) (lf 9298239969427482083368)) (node (node (lf 11879686313) (lf 747687705345048612) (lf 11879686313) (lf 11879686313)) (lf 6107586587) (lf 3162467) (lf 8855337977568157040698))) (node (node (node (lf 110512261177481) (lf 141296371875848) (lf 110512261177481) (lf 110512261177481)) (lf 855787295844221082) (lf 140753663492272) (lf 981877083783626787)) (node (node (lf 120409073901723) (lf 1157552658589745188) (lf 120409073901723) (lf 120409073901723)) (lf 118211393167559) (lf 2105599) (lf 9372026932528314974224)) (node (node (lf 97318121824421) (lf 747674506507747340) (lf 97318121824421) (lf 97318121824421)) (lf 16174948497) (lf 3277107) (lf 9372080991117006307372)) (node (node (lf 93089501971846011145191444) (lf 90167336337444) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16980353243) (lf 3482023) (lf 9371864833728054919240))) (node (node (node (lf 3154370577) (lf 141296640311308) (lf 3154370577) (lf 3154370577)) (lf 12684992669) (lf 2023543) (lf 963869282075574307)) (node (node (lf 990895282853224588) (lf 1157552659529269298) (lf 990895282853224588) (lf 990895282853224588)) (lf 8560262142083443769540) (lf 3482023) (lf 7895963155152276619294)) (node (node (lf 1532079) (lf 801730896981164052) (lf 1532079) (lf 1532079)) (lf 990910679573217476) (lf 3178821) (lf 9372026949020989390894)) (node (node (lf 65424633159703) (lf 891803993067012134) (lf 65424633159703) (lf 65424633159703)) (lf 17114587343) (lf 3309947) (lf 9372081008709192351820))) (node (node (node (lf 29139004497941) (lf 725164212468531222) (lf 29139004497941) (lf 29139004497941)) (lf 12819292335) (lf 113643749955258445950943288) (lf 927853678659469347)) (node (node (lf 270353) (lf 141300532625478) (lf 270353) (lf 270353)) (lf 114362968211596) (lf 3227927) (lf 8855256902879259574312)) (node (node (lf 11879702695) (lf 738675008532152346) (lf 11879702695) (lf 11879702695)) (lf 9076798002144061571270) (lf 3391821) (lf 9150512902146787754038)) (node (lf 135801968320663) (lf 2900002) (lf 981863889644052496) (lf 9372081013107238862932)))) (node (node (node (node (lf 22541666230281) (lf 725156514947497992) (lf 22541666230281) (lf 22541666230281)) (lf 16711622837) (lf 69826572574799) (lf 783713199668355102)) (node (node (lf 84628054252200188107210760) (lf 1157540563290570778) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1613893) (lf 2089087) (lf 1144034160575987747)) (node (node (lf 11745435815) (lf 141303753916526) (lf 11745435815) (lf 11745435815)) (lf 7583965261) (lf 3424553) (lf 9371765739143089799212)) (node (node (lf 16174686377) (lf 747687706284572708) (lf 16174686377) (lf 16174686377)) (lf 999920078253867162) (lf 3309923) (lf 8855364999165921312826))) (node (node (node (lf 24740957921293) (lf 88520081440780) (lf 24740957921293) (lf 24740957921293)) (lf 4094124061) (lf 68727597867061) (lf 918828887084204067)) (node (node (lf 119859250970779) (lf 1157522971909570598) (lf 119859250970779) (lf 119859250970779)) (lf 117661570236615) (lf 3162371) (lf 9371864807339775852568)) (node (node (lf 128105521160359) (lf 6567779557548658819084) (lf 128105521160359) (lf 128105521160359)) (lf 185823505596499) (lf 3408183) (lf 9150485876150976970798)) (node (node (lf 134702591025331) (lf 9076897052742051069988) (lf 134702591025331) (lf 134702591025331)) (lf 14832803997) (lf 3252619) (lf 8855419050058031251528))) (node (node (node (lf 148437157003280) (lf 141297310679060) (lf 148437157003280) (lf 148437157003280)) (lf 4228341807) (lf 69826975031351) (lf 981884780365135907)) (node (node (lf 4228112407) (lf 1157559256599134258) (lf 4228112407) (lf 4228112407)) (lf 181425459019852) (lf 3178761) (lf 9150485867354883948574)) (node (node (lf 11068532865974057410596) (lf 6567779563046216957974) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 48934106587159) (lf 3227975) (lf 9371864822732938641460)) (node (node (lf 101717107957911) (lf 91267653271590) (lf 101717107957911) (lf 101717107957911)) (lf 1827037) (lf 3506557) (lf 9298122896727891165262))) (node (node (node (lf 30238650343447) (lf 801729254424723478) (lf 30238650343447) (lf 30238650343447)) (lf 17114325167) (lf 9445854497302812229816) (lf 1135019264605519907)) (node (node (lf 1319057) (lf 1157552661676752978) (lf 1319057) (lf 1319057)) (lf 1695823) (lf 3424537) (lf 8855274917277769089064)) (node (node (lf 3288719405) (lf 738675009471676442) (lf 3288719405) (lf 3288719405)) (lf 8120901717) (lf 3227987) (lf 8855401025763917086774)) (node (lf 9076653869361651826838) (lf 62129453998121) (lf 711652306357305368) (lf 9298239994716249522262)))) (node (node (node (node (lf 1188972293469110281) (lf 725162012505718792) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 67623924949019) (lf 1648386740367253582) (lf 981871586225446942)) (node (node (lf 972878685320454280) (lf 1157559254988521498) (lf 972878685320454280) (lf 972878685320454280)) (lf 178126521466949) (lf 140754603131070) (lf 1144050653250650147)) (node (node (lf 1384489) (lf 141303753949302) (lf 1384489) (lf 1384489)) (lf 14027448525) (lf 3391789) (lf 8855364991469339918380)) (node (node (lf 1378133375436873762) (lf 801730900873592868) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 122060489244826) (lf 3309933) (lf 8043744288718243676218))) (node (node (node (lf 95118293082253) (lf 725164211797442572) (lf 95118293082253) (lf 95118293082253)) (lf 8389107765) (lf 1675407238955171892) (lf 1080958476085461027)) (node (node (lf 85837127663781805736280084) (lf 1157552658723962918) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 40136939708425) (lf 3252619) (lf 7600977378459460927516)) (node (node (lf 128104447385737) (lf 9002758782482003574796) (lf 128104447385737) (lf 128104447385737)) (lf 14631485651) (lf 3391803) (lf 8043708253324154880046)) (node (node (lf 846777897163571364) (lf 8560090982201348735014) (lf 846777897163571364) (lf 846777897163571364)) (lf 8523603999) (lf 3424633) (lf 9372081006510169096264))) (node (node (node (lf 1187857) (lf 97867339808788) (lf 1187857) (lf 1187857)) (lf 4228309023) (lf 139654621749462) (lf 927843783054671907)) (node (node (lf 855771900802187414) (lf 141300398391364) (lf 855771900802187414) (lf 855771900802187414)) (lf 1679437) (lf 3244303) (lf 9372026940224896368670)) (node (node (lf 11879686285) (lf 9076536757075279380502) (lf 11879686285) (lf 11879686285)) (lf 65426781003799) (lf 3424585) (lf 9297996782744185028662)) (node (node (lf 105015642841255) (lf 945853785531105330) (lf 105015642841255) (lf 105015642841255)) (lf 1826977) (lf 711647908310794256) (lf 9298140911126400680014))) (node (node (node (lf 1252047979033067543) (lf 1044923634303172630) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1564861) (lf 69827243499579) (lf 1080977167783411747)) (node (node (lf 1351717) (lf 1157560358258262098) (lf 1351717) (lf 1351717)) (lf 909391) (lf 3277083) (lf 9371846801737359360040)) (node (node (lf 7583703085) (lf 747682207921127450) (lf 7583703085) (lf 7583703085)) (lf 16711885015) (lf 3318163) (lf 8855419040162426601526)) (node (lf 8120639543) (lf 136355549880520) (lf 918817891967852568) (lf 9150666044325327929434))))) (node (node (node (node (node (lf 1237129) (lf 9298276037806919712880) (lf 1237129) (lf 1237129)) (lf 8120639529) (lf 68727060930637) (lf 918820090991108124)) (node (node (lf 118209782161559) (lf 141297311498262) (lf 118209782161559) (lf 118209782161559)) (lf 1548465) (lf 68727732019261) (lf 1080981565829988387)) (node (node (lf 12080971941) (lf 1157560359734657128) (lf 12080971941) (lf 12080971941)) (lf 14899871951) (lf 3408159) (lf 9371873823335123632168)) (node (node (lf 11879702697) (lf 6567788577942053109796) (lf 11879702697) (lf 11879702697)) (lf 16711884953) (lf 3490145) (lf 9372026953419035902006))) (node (node (node (lf 11342651529) (lf 801729253485199368) (lf 11342651529) (lf 11342651529)) (lf 12819325107) (lf 111225898279995991998988336) (lf 918826688060915747)) (node (node (lf 1270064576834289691) (lf 801730904430362660) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 179225630408775) (lf 1056895) (lf 9371765723749927010320)) (node (node (lf 89464347826477860678582308) (lf 8560090965708674318344) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14027432081) (lf 3440943) (lf 9298140892434703007788)) (node (node (lf 12483739827) (lf 891802893555384356) (lf 12483739827) (lf 12483739827)) (lf 8389369885) (lf 3375473) (lf 9150566947541339553850))) (node (node (node (lf 112161729937549) (lf 1157532865769537548) (lf 112161729937549) (lf 112161729937549)) (lf 12685058221) (lf 138555110105268) (lf 981880382318559267)) (node (node (lf 846764701413228684) (lf 141298385240102) (lf 846764701413228684) (lf 846764701413228684)) (lf 110514274869385) (lf 3350935) (lf 9372026939125384740892)) (node (node (lf 12550791341) (lf 801717706868277260) (lf 12550791341) (lf 12550791341)) (lf 102762974726248130400518164) (lf 3473729) (lf 9371909855430677545006)) (node (node (lf 30239992635415) (lf 882796793678037030) (lf 30239992635415) (lf 30239992635415)) (lf 14967038159) (lf 3219847) (lf 9372026965513663807564))) (node (node (node (lf 936845490254913676) (lf 17247879188) (lf 936845490254913676) (lf 936845490254913676)) (lf 12819325103) (lf 139654554370230) (lf 1144016568389681187)) (node (node (lf 270367) (lf 1157540566243360838) (lf 270367) (lf 270367)) (lf 59928551661581) (lf 3490065) (lf 7379517376979811090472)) (node (node (lf 1433647) (lf 6567779565245240213530) (lf 1433647) (lf 1433647)) (lf 135804116164807) (lf 3244363) (lf 7896134305132256542774)) (node (lf 135801968418967) (lf 2105561) (lf 918813493921341456) (lf 9372062995410194464846)))) (node (node (node (node (lf 1630359) (lf 141300398063649) (lf 1630359) (lf 1630359)) (lf 16711622839) (lf 1639378441600868396) (lf 1134992876326117404)) (node (node (lf 963870386419859607) (lf 1157516374034399258) (lf 963870386419859607) (lf 963870386419859607)) (lf 2105521) (lf 1153060609204125884) (lf 1080983764853276707)) (node (node (lf 1324087979945549858) (lf 141303753916524) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 7583965263) (lf 3309863) (lf 9372026945722454507560)) (node (node (lf 11879686289) (lf 747687705479266340) (lf 11879686289) (lf 11879686289)) (lf 8255135771) (lf 3195235) (lf 9371864826031473524794))) (node (node (node (lf 110512261243017) (lf 1157559253780561928) (lf 110512261243017) (lf 110512261243017)) (lf 1548349) (lf 140753663295664) (lf 1116985074618007587)) (node (node (lf 102265185861787) (lf 1157559255659610148) (lf 102265185861787) (lf 102265185861787)) (lf 13893181639) (lf 2105597) (lf 9372080975723843518480)) (node (node (lf 101716168335525) (lf 6125012663782550487052) (lf 101716168335525) (lf 101716168335525)) (lf 1728595) (lf 3309875) (lf 7896026214343152943150)) (node (node (lf 93091568025198314593337364) (lf 1107975676206350372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14832853149) (lf 3506545) (lf 8855365006862502707272))) (node (node (node (lf 5301854225) (lf 1157559254048997388) (lf 5301854225) (lf 5301854225)) (lf 16980091053) (lf 69827109511255) (lf 981883680853491747)) (node (node (lf 1302559) (lf 141299190431794) (lf 1302559) (lf 1302559)) (lf 7969930299079227113608) (lf 3514795) (lf 7896026205547059920926)) (node (node (lf 12483674284) (lf 91266713174036) (lf 12483674284) (lf 12483674284)) (lf 1098999269854716114) (lf 3342661) (lf 9372062977818008420398)) (node (node (lf 93694038668630720082395158) (lf 945847189400862758) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14966972575) (lf 3391869) (lf 8043744299713359953998))) (node (node (node (lf 46731190542357) (lf 738678859641421846) (lf 46731190542357) (lf 46731190542357)) (lf 12819292319) (lf 113643749955258445950812216) (lf 954875276826345507)) (node (node (lf 1319071) (lf 1157559257941311558) (lf 1319071) (lf 1319071)) (lf 120960239378572) (lf 3277079) (lf 9150404808059149271080)) (node (node (lf 12819226791) (lf 738675008666370074) (lf 12819226791) (lf 12819226791)) (lf 8191327264458147414166) (lf 3457357) (lf 9298086854736732602422)) (node (lf 7010591510958326464662) (lf 1908841) (lf 1080943082922598416) (lf 8855419057754612645974)))) (node (node (node (node (lf 40133852274697) (lf 1157502079175065608) (lf 40133852274697) (lf 40133852274697)) (lf 12416524441) (lf 69826572574767) (lf 837756396002107422)) (node (node (lf 84628054252200188107194376) (lf 1157552657918656538) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 46734412161093) (lf 69827243729007) (lf 1135039055815114787)) (node (node (lf 12282306727) (lf 17247977582) (lf 12282306727) (lf 12282306727)) (lf 5436448785) (lf 3457321) (lf 8043699245025388494892)) (node (node (lf 16174686353) (lf 7231925407792333471780) (lf 16174686353) (lf 16174686353)) (lf 999920078253867162) (lf 3342691) (lf 9298086856935755857978))) (node (node (node (lf 42333143965709) (lf 141296639574028) (lf 42333143965709) (lf 42333143965709)) (lf 8389107771) (lf 66528305913909) (lf 927836086473162787)) (node (node (lf 1286173) (lf 1157532867514368038) (lf 1286173) (lf 1286173)) (lf 1646665) (lf 3187075) (lf 9372026936926361485336)) (node (node (lf 128104447402121) (lf 6567788564747913576460) (lf 128104447402121) (lf 128104447402121)) (lf 120410953392339) (lf 3424567) (lf 7600977388355065577518)) (node (node (lf 103915996995749) (lf 7231925408891845099558) (lf 103915996995749) (lf 103915996995749)) (lf 16980353229) (lf 3277175) (lf 9298239987019668127816))) (node (node (node (lf 148439304486928) (lf 88521021014036) (lf 148439304486928) (lf 148439304486928)) (lf 4228341791) (lf 1684415537855774774) (lf 1116992771199516707)) (node (node (lf 6375596055) (lf 1157560356110778418) (lf 6375596055) (lf 6375596055)) (lf 22146564172) (lf 3178765) (lf 7600977379558972555294)) (node (node (lf 11068532865974057410572) (lf 738672809508896790) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 52232641470487) (lf 3260743) (lf 8855419039062914973748)) (node (node (lf 135802102669491) (lf 91267653287974) (lf 135802102669491) (lf 135802102669491)) (lf 1827033) (lf 3383707) (lf 9371909873022863589454))) (node (node (node (lf 47830836387863) (lf 1157522970835828758) (lf 47830836387863) (lf 47830836387863)) (lf 17114325151) (lf 69827377979483) (lf 1144026463994478627)) (node (node (lf 303139) (lf 141301337915474) (lf 303139) (lf 303139)) (lf 7449731143) (lf 3473689) (lf 9150422822457658785832)) (node (node (lf 3288719377) (lf 6567788572444494970906) (lf 3288719377) (lf 3288719377)) (lf 8120901705) (lf 3277139) (lf 9150548930943806783542)) (node (lf 1515577) (lf 66527500509225) (lf 783709901133471768) (lf 9372026971011221946454)))) (node (node (node (node (lf 1188989886728962057) (lf 1157507576733286408) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 11584834534455804051482) (lf 1648379043718479918) (lf 1080950779503992862)) (node (node (lf 1269787) (lf 1157560354500165658) (lf 1269787) (lf 1269787)) (lf 117111747322053) (lf 1153061708849987774) (lf 1144052852273938467)) (node (node (lf 22542605918217) (lf 801715503818244104) (lf 22542605918217) (lf 22542605918217)) (lf 16174948559) (lf 3457325) (lf 9371873825534146887724)) (node (node (lf 102816619602099) (lf 801730901007810596) (lf 102816619602099) (lf 102816619602099)) (lf 6241820749) (lf 3211631) (lf 8855401027962940342330))) (node (node (node (lf 112711552868493) (lf 747686058225090572) (lf 112711552868493) (lf 112711552868493)) (lf 4094009373) (lf 139104933028021) (lf 1135001672419213347)) (node (node (lf 85837127663781805736280076) (lf 141298385125414) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 57730333745221) (lf 3260675) (lf 9371864809538799108124)) (node (node (lf 6789194545579406164104) (lf 747674512145039372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1744981) (lf 3350935) (lf 9150512897748741242926)) (node (node (lf 9002857885867424759972) (lf 801732000385220646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14967070935) (lf 3449251) (lf 8043708269816829296716))) (node (node (node (lf 1140957193) (lf 141300532297748) (lf 1140957193) (lf 1140957193)) (lf 4228243487) (lf 139654621749430) (lf 963872580610506787)) (node (node (lf 999887088878043286) (lf 141300398407748) (lf 999887088878043286) (lf 999887088878043286)) (lf 6241755205) (lf 3293455) (lf 9372080983420424912926)) (node (node (lf 12684992677) (lf 738672810448420886) (lf 12684992677) (lf 12684992677)) (lf 65427317907479) (lf 3457353) (lf 8855337975369133785142)) (node (node (lf 105015642841239) (lf 945853785665323058) (lf 105015642841239) (lf 105015642841239)) (lf 1810649) (lf 783705503086960656) (lf 9371927887421373104206))) (node (node (node (lf 1252047979033116695) (lf 1157552657650221078) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1564857) (lf 1702428837122097210) (lf 1135020364117164067)) (node (node (lf 10773132750418941878306) (lf 141301338030162) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 7449731143) (lf 3293467) (lf 9371864816135868874792)) (node (node (lf 3288670225) (lf 9002758790178584969242) (lf 3288670225) (lf 3288670225)) (lf 16711885013) (lf 3375457) (lf 9150566945342316298294)) (node (lf 3825639465) (lf 136355549880488) (lf 927825091356811288) (lf 9298239996915272777818))))) (node (node (node (node (node (lf 1368201) (lf 9372063014101892137072) (lf 1368201) (lf 1368201)) (lf 8120639513) (lf 68727060930605) (lf 927827290380066844)) (node (node (lf 12282224791) (lf 738678859909857306) (lf 12282224791) (lf 12282224791)) (lf 2105533) (lf 114852675792889672658288700) (lf 1117010363385823267)) (node (node (lf 12081004709) (lf 141302814425192) (lf 12081004709) (lf 12081004709)) (lf 122059751022790) (lf 3490079) (lf 8855419032465845207080)) (node (node (lf 11879702673) (lf 7305658340891777351716) (lf 11879702673) (lf 11879702673)) (lf 1794139) (lf 3514795) (lf 9372062982216054931510))) (node (node (node (lf 13490266249) (lf 1157552656710696968) (lf 13490266249) (lf 13490266249)) (lf 12819325083) (lf 111225898279995991730552880) (lf 927833887449874467)) (node (node (lf 102815008792731) (lf 801730902282879012) (lf 102815008792731) (lf 102815008792731)) (lf 179226167279687) (lf 1056889) (lf 9150485859658302554128)) (node (node (lf 89464347826477860678582280) (lf 801715507710803976) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 16174948553) (lf 3457327) (lf 9150666019036560490540)) (node (node (lf 1482805) (lf 891802894360690724) (lf 1482805) (lf 1482805)) (lf 14832853205) (lf 3408241) (lf 9150666026733141884986))) (node (node (node (lf 112161730035853) (lf 1157540562351046668) (lf 112161730035853) (lf 112161730035853)) (lf 12685058205) (lf 138554908508340) (lf 1080959575597105187)) (node (node (lf 990895282853224602) (lf 1157533967831318578) (lf 990895282853224602) (lf 990895282853224602)) (lf 128106595147913) (lf 3416479) (lf 9372080982320913285148)) (node (node (lf 1433773) (lf 801717707673583628) (lf 1433773) (lf 1433773)) (lf 121510330785989) (lf 3506497) (lf 8855419035764380090414)) (node (node (lf 65424633258023) (lf 9002893904764476096550) (lf 65424633258023) (lf 65424633258023)) (lf 17114587351) (lf 3244411) (lf 9298276018015710412876))) (node (node (node (lf 936845490254913672) (lf 141303619682324) (lf 936845490254913672) (lf 936845490254913672)) (lf 12819325087) (lf 2039929) (lf 918844280247222307)) (node (node (lf 270365) (lf 1157552660871446598) (lf 270365) (lf 270365)) (lf 100344827939109294114897932) (lf 3522833) (lf 7600878305864728363048)) (node (node (lf 7449468967) (lf 7305649328194964455450) (lf 7449468967) (lf 7449468967)) (lf 118211661586583) (lf 3260747) (lf 8043708257722201391158)) (node (lf 105015642742935) (lf 2105553) (lf 927820693310300176) (lf 9372081009808703979598)))) (node (node (node (node (lf 1630375) (lf 17247862817) (lf 1630375) (lf 1630375)) (lf 12416622761) (lf 1639371844329504812) (lf 1144000075715076124)) (node (node (lf 13745439023113) (lf 1157532866709061658) (lf 13745439023113) (lf 13745439023113)) (lf 2105505) (lf 140754468700348) (lf 1117012562409111587)) (node (node (lf 1324087980348203042) (lf 17247977580) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 5436465169) (lf 3326247) (lf 9372062974519473537064)) (node (node (lf 16174686381) (lf 9002758795676143108132) (lf 16174686381) (lf 16174686381)) (lf 122610245066907) (lf 3228003) (lf 7896134307331279798330))) (node (node (node (lf 900812294652559497) (lf 1157560353292206088) (lf 900812294652559497) (lf 900812294652559497)) (lf 4094124085) (lf 2007157) (lf 783720896249823267)) (node (node (lf 119857371906203) (lf 1157560355171254308) (lf 119857371906203) (lf 119857371906203)) (lf 14430052551) (lf 2105593) (lf 6198817661073102192664)) (node (node (lf 128104447402149) (lf 6567734521552385032204) (lf 128104447402149) (lf 128104447402149)) (lf 185823237144659) (lf 3391797) (lf 9150404811357684154414)) (node (node (lf 93091568025198314593222676) (lf 1107975676206366756) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14832804045) (lf 3178869) (lf 9150512912042392404040))) (node (node (node (lf 5301985297) (lf 141296640409612) (lf 5301985297) (lf 5301985297)) (lf 16980091037) (lf 69827109511223) (lf 1135006070465789987)) (node (node (lf 2080595991) (lf 97863917256737) (lf 2080595991) (lf 2080595991)) (lf 8560262142083443769480) (lf 3547567) (lf 9150404802561591132190)) (node (node (lf 1417261) (lf 91267652698132) (lf 1417261) (lf 1417261)) (lf 1098999269854716100) (lf 3162439) (lf 9372080992216517935150)) (node (node (lf 93696104730989123407855654) (lf 91266847965222) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 17114587295) (lf 3416479) (lf 8855401038958056620110))) (node (node (node (lf 1243039678521868309) (lf 747686058896179222) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 17114325175) (lf 113643749955258445145505848) (lf 981896874993221667)) (node (node (lf 1319069) (lf 1157560357452955718) (lf 1319069) (lf 1319069)) (lf 120960037978252) (lf 3326231) (lf 9371765736944066543656)) (node (node (lf 104465417232550) (lf 9002749782979330211866) (lf 104465417232550) (lf 104465417232550)) (lf 9076798002144061472918) (lf 3490125) (lf 9371873831031705026614)) (node (lf 9076653869361651925158) (lf 66528037642313) (lf 1134986279256350736) (lf 9298140915524447191126)))) (node (node (node (node (lf 40134926016521) (lf 88519813005320) (lf 40134926016521) (lf 40134926016521)) (lf 16711622809) (lf 62129856700463) (lf 927828389891694622)) (node (node (lf 972878685320454294) (lf 141297579819034) (lf 972878685320454294) (lf 972878685320454294)) (lf 178125984563269) (lf 69827243728991) (lf 1144046255204073507)) (node (node (lf 12282355879) (lf 1157560360539963508) (lf 12282355879) (lf 12282355879)) (lf 7583965257) (lf 3522857) (lf 9371864818334892130348)) (node (node (lf 1466419) (lf 7305712384087305895972) (lf 1466419) (lf 1466419)) (lf 122060556427418) (lf 3211625) (lf 9371873833230728282170))) (node (node (node (lf 42334217805837) (lf 725162012774154252) (lf 42334217805837) (lf 42334217805837)) (lf 4094074925) (lf 1675407239156768852) (lf 963864884028997667)) (node (node (lf 15944730714125) (lf 1157533967026012198) (lf 15944730714125) (lf 15944730714125)) (lf 48933166964805) (lf 3195139) (lf 9372080980121890029592)) (node (node (lf 128104984289445) (lf 747674511205515276) (lf 128104984289445) (lf 128104984289445)) (lf 14363033811) (lf 3473719) (lf 9371864819434403758126)) (node (node (lf 134702859460787) (lf 7305712385186817523750) (lf 134702859460787) (lf 134702859460787)) (lf 14832738461) (lf 3375481) (lf 9372026963314640552008))) (node (node (node (lf 148439304618000) (lf 90170758299668) (lf 148439304618000) (lf 148439304618000)) (lf 8523341883) (lf 136905775308983) (lf 1135007169977434147)) (node (node (lf 52231030431767) (lf 141299190546482) (lf 52231030431767) (lf 52231030431767)) (lf 22146662476) (lf 3162383) (lf 9371864810638310735902)) (node (node (lf 90673421238059478307602444) (lf 738672809643114518) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 65426781003847) (lf 3293511) (lf 9372026952319524274228)) (node (node (lf 101717107859607) (lf 1098969576731738150) (lf 101717107859607) (lf 101717107859607)) (lf 1827025) (lf 684626310546522128) (lf 8855419053356566134862))) (node (node (node (lf 47832447000599) (lf 1157533965952270358) (lf 47832447000599) (lf 47832447000599)) (lf 499761) (lf 69827377979451) (lf 963883575726948387)) (node (node (lf 319523) (lf 141301337931858) (lf 319523) (lf 319523)) (lf 647239) (lf 3490073) (lf 7600959370658021179432)) (node (node (lf 7583703087) (lf 7748380193164053757978) (lf 7583703087) (lf 7583703087)) (lf 8120901657) (lf 3293523) (lf 9298122883533751631926)) (node (lf 3825655861) (lf 1621357445551554600) (lf 837753097467224088) (lf 9298276023513268551766)))) (node (node (node (node (lf 10268844169) (lf 725164211529007112) (lf 10268844169) (lf 10268844169)) (lf 11585104751533025091634) (lf 1648386740299874350) (lf 1134993975837745182)) (node (node (lf 32437673631771) (lf 141297579933722) (lf 32437673631771) (lf 32437673631771)) (lf 13691846853) (lf 140754602934462) (lf 7895963147455695224848)) (node (node (lf 57727112241189) (lf 6567779555349635563528) (lf 57727112241189) (lf 57727112241189)) (lf 14027448465) (lf 3506477) (lf 8043744281021662281772)) (node (node (lf 102266796671155) (lf 9002812838871671652388) (lf 102266796671155) (lf 102266796671155)) (lf 8389369941) (lf 3244399) (lf 9298122885732774887482))) (node (node (node (lf 112711552966797) (lf 801729253753634828) (lf 112711552966797) (lf 112711552966797)) (lf 8389107757) (lf 136905641074869) (lf 837765192095219747)) (node (node (lf 85837127663781805736230924) (lf 141298385141798) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 57729259970569) (lf 3285391) (lf 9371873816738053865500)) (node (node (lf 8560118009301034123428) (lf 7231925394598193938444) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734814781461) (lf 3375425) (lf 9371873826633658515502)) (node (node (lf 1098981675520925874) (lf 801732000519438374) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 14967070927) (lf 3473785) (lf 9371873843126332932172))) (node (node (node (lf 82209907429036952849055752) (lf 141301337702420) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8523341871) (lf 1144050661371592886) (lf 981886979388424227)) (node (node (lf 8191210140627843104918) (lf 1157559257807093828) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7315497029) (lf 3408145) (lf 7379481348182792060968)) (node (node (lf 11611185293) (lf 747680008897871894) (lf 11611185293) (lf 11611185293)) (lf 65426780905495) (lf 3539273) (lf 9150485880549023481910)) (node (node (lf 135802505322675) (lf 97863917731890) (lf 135802505322675) (lf 135802505322675)) (lf 1810641) (lf 810727101253836816) (lf 9150666037728258162766))) (node (node (node (lf 10671562903) (lf 141297311383574) (lf 10671562903) (lf 10671562903)) (lf 1564849) (lf 1702429936633724986) (lf 1144027563506122787)) (node (node (lf 99517413531813) (lf 141302814310504) (lf 99517413531813) (lf 99517413531813)) (lf 122059751022790) (lf 3391773) (lf 7896134297435675148328)) (node (node (lf 7583703081) (lf 747682208726433818) (lf 7583703081) (lf 7583703081)) (lf 14564368537) (lf 3408225) (lf 9298140897932261146678)) (node (lf 3825639449) (lf 131957033337000) (lf 954846689523687448) (lf 9372026973210245202010))))) (node (node (node (node (node (lf 1630345) (lf 9372081028500401651824) (lf 1630345) (lf 1630345)) (lf 12416639157) (lf 62129722466349) (lf 981870486713819164)) (node (node (lf 118209782210711) (lf 738675009941438490) (lf 118209782210711) (lf 118209782210711)) (lf 1515697) (lf 114852675792886373586534460) (lf 1135024762163740707)) (node (node (lf 1368103) (lf 17247879276) (lf 1368103) (lf 1368103)) (lf 14899863750) (lf 3326245) (lf 9150566937645734903848)) (node (node (lf 16174686383) (lf 7748380198661611896868) (lf 16174686383) (lf 16174686383)) (lf 8255135827) (lf 3539297) (lf 9372080996614564446262))) (node (node (node (lf 110511187435657) (lf 141296371859464) (lf 110511187435657) (lf 110511187435657)) (lf 12550824091) (lf 111225898279994892218925104) (lf 963862685005709347)) (node (node (lf 120409073885339) (lf 1157522971775352868) (lf 120409073885339) (lf 120409073885339)) (lf 179226167328839) (lf 1056881) (lf 9371864802941729341456)) (node (node (lf 89464347826477860678565896) (lf 801715507845021704) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14027399313) (lf 3195187) (lf 9372026947921477763116)) (node (node (lf 29140480991253) (lf 945846089889234980) (lf 29140480991253) (lf 29140480991253)) (lf 14832853197) (lf 3441009) (lf 9372026955618059157562))) (node (node (node (lf 918828892453732493) (lf 141296640294924) (lf 918828892453732493) (lf 918828892453732493)) (lf 16980091061) (lf 1135043461982617780) (lf 1144009971319816227)) (node (node (lf 8117414157133615939724) (lf 1157540564901183538) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 128106595131529) (lf 3449251) (lf 7379454321087469649950)) (node (node (lf 1532077) (lf 747687700647411732) (lf 1532077) (lf 1532077)) (lf 134704470319301) (lf 3547567) (lf 9150666020136072118318)) (node (node (lf 65424633258007) (lf 882796794617561126) (lf 65424633258007) (lf 65424633258007)) (lf 14967038111) (lf 3277179) (lf 9372062994310682837068))) (node (node (node (lf 7674638256168252833928) (lf 141303753916436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 17114325179) (lf 66528440393833) (lf 981894675969933347)) (node (node (lf 270361) (lf 141300532609094) (lf 270361) (lf 270361)) (lf 120960239378628) (lf 3178773) (lf 7896026211044618059816)) (node (node (lf 11142328850567662002214) (lf 7748371185964799000602) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 135804116164759) (lf 3293515) (lf 8855364996966898057270)) (node (lf 135802505322663) (lf 9445732885817342951584) (lf 963849490866135056) (lf 9372026969911710318676)))) (node (node (node (node (lf 1122313) (lf 141303619682337) (lf 1122313) (lf 1122313)) (lf 12416622745) (lf 1639378441399271468) (lf 774706000279396382)) (node (node (lf 84628054252200188107210772) (lf 1157533966220705818) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9445588753034933305504) (lf 1153060609204125884) (lf 1135026961187029027)) (node (node (lf 100617059377319) (lf 141303619682414) (lf 100617059377319) (lf 100617059377319)) (lf 5436448841) (lf 3375401) (lf 9372080988917983051816)) (node (node (lf 11879653521) (lf 9076545771971115532324) (lf 11879653521) (lf 11879653521)) (lf 122060556427474) (lf 3260771) (lf 8043708259921224646714))) (node (node (node (lf 1155085) (lf 141296371974152) (lf 1155085) (lf 1155085)) (lf 4094124077) (lf 68727597867093) (lf 837764092583575587)) (node (node (lf 119859250954395) (lf 801732003941990438) (lf 119859250954395) (lf 119859250954395)) (lf 14430101703) (lf 2105585) (lf 9371765728147973521432)) (node (node (lf 128104984289447) (lf 6125057699778824273932) (lf 128104984289447) (lf 128104984289447)) (lf 185823505580115) (lf 3359031) (lf 8855337970971087274030)) (node (node (lf 101716973740197) (lf 90168141660196) (lf 101716973740197) (lf 101716973740197)) (lf 16980353237) (lf 3277173) (lf 9371873840927309676616))) (node (node (node (lf 5301985311) (lf 88520752545812) (lf 5301985311) (lf 5301985311)) (lf 1564735) (lf 66528440148023) (lf 927841584031383587)) (node (node (lf 6375596059) (lf 141299190448178) (lf 6375596059) (lf 6375596059)) (lf 8560262142083443753096) (lf 3383707) (lf 9371765731446508404766)) (node (node (lf 11068316686594672459788) (lf 6125057705276382412822) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 1761367) (lf 3211591) (lf 9371765743541136310324)) (node (node (lf 101717107957927) (lf 1098969576329019430) (lf 101717107957927) (lf 101717107957927)) (lf 106390194915959185433296928) (lf 3473789) (lf 9150548944137946316878))) (node (node (node (lf 1237015) (lf 1157516373765963798) (lf 1237015) (lf 1237015)) (lf 12819226783) (lf 113643749955257345633878072) (lf 1080976068271767587)) (node (node (lf 1319065) (lf 141300532723782) (lf 1319065) (lf 1319065)) (lf 990906280989720716) (lf 3408153) (lf 7379535391378320605224)) (node (node (lf 1450033) (lf 9076536759274302636058) (lf 1450033) (lf 1450033)) (lf 8120901719) (lf 3195219) (lf 9371900852629469298742)) (node (lf 9076653869361651925142) (lf 66528037642281) (lf 1143993478645309456) (lf 9371927891819419615318)))) (node (node (node (node (lf 40134926082057) (lf 141296371138568) (lf 40134926082057) (lf 40134926082057)) (lf 1531963) (lf 69826438094895) (lf 963857187447529502)) (node (node (lf 7969822190145161576584) (lf 141297579835418) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 178126521434181) (lf 69827243663455) (lf 1135043453861691427)) (node (node (lf 100067236446375) (lf 141303619731572) (lf 100067236446375) (lf 100067236446375)) (lf 7583965201) (lf 3375405) (lf 7896134299634698403884)) (node (node (lf 1378131176279400482) (lf 7748434241857140441124) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 120960977617050) (lf 3178861) (lf 8855392020763685584954))) (node (node (node (lf 1207006484530069517) (lf 1157507577001721868) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 4094074909) (lf 1675407239156768820) (lf 981879282806915107)) (node (node (lf 51129237020685) (lf 1157540564095877158) (lf 51129237020685) (lf 51129237020685)) (lf 57729259987013) (lf 3219847) (lf 9371765730346996776988)) (node (node (lf 101716168319113) (lf 747674511339733004) (lf 101716168319113) (lf 101716168319113)) (lf 14631469267) (lf 3359035) (lf 7896134300734210031662)) (node (node (lf 134702322573477) (lf 7748434242956652068902) (lf 134702322573477) (lf 134702322573477)) (lf 16980353181) (lf 3408249) (lf 9372062992111659581512))) (node (node (node (lf 148439304618014) (lf 91270269943828) (lf 148439304618014) (lf 148439304618014)) (lf 4228309039) (lf 140204310192311) (lf 1144014369366392867)) (node (node (lf 86441664369572614550798358) (lf 1157552660737228868) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 22146662478) (lf 3211535) (lf 8855419026968287068190)) (node (node (lf 11879686309) (lf 9002749780780306956310) (lf 11879686309) (lf 11879686309)) (lf 47834326425623) (lf 3342663) (lf 8043618185729653817398)) (node (node (lf 135802102669479) (lf 891810590136778802) (lf 135802102669479) (lf 135802102669479)) (lf 2105567) (lf 702640709056036880) (lf 9150566958536455831630))) (node (node (node (lf 47832447049751) (lf 1157540563022135318) (lf 47832447049751) (lf 47832447049751)) (lf 96718788214909369626001440) (lf 68727731871803) (lf 981897974504865827)) (node (node (lf 417827) (lf 1157559258746617938) (lf 417827) (lf 417827)) (lf 7449862223) (lf 3195163) (lf 8043681228427855724584)) (node (node (lf 3288702993) (lf 747682207786909722) (lf 3288702993) (lf 3288702993)) (lf 14564384981) (lf 3391829) (lf 9371909859828724056118)) (node (lf 3825655849) (lf 1621361843598065704) (lf 900803493189935128) (lf 9372081014206750490710)))) (node (node (node (node (lf 11342585993) (lf 738678858701897736) (lf 11342585993) (lf 11342585993)) (lf 12685107379) (lf 1974385) (lf 1144001175226703902)) (node (node (lf 50029859676187) (lf 747687708901818404) (lf 50029859676187) (lf 50029859676187)) (lf 14228717765) (lf 1153061708849987774) (lf 7896026197850478526480)) (node (node (lf 57727112241161) (lf 6567788562548890320904) (lf 57727112241161) (lf 57727112241161)) (lf 14027432137) (lf 3359023) (lf 8855419034664868462636)) (node (node (lf 12215287987) (lf 9076599815166644076580) (lf 12215287987) (lf 12215287987)) (lf 8389369933) (lf 3285391) (lf 9371909862027747311674))) (node (node (node (lf 94568470151309) (lf 1157522970164740108) (lf 94568470151309) (lf 94568470151309)) (lf 8389107741) (lf 139104664330421) (lf 927837185984806947)) (node (node (lf 103914386186381) (lf 1157559255793827878) (lf 103914386186381) (lf 103914386186381)) (lf 99135754527527676485861384) (lf 3293443) (lf 8855401011470265925660)) (node (node (lf 8560118009301034123400) (lf 8560090967907697573900) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 51132995510293) (lf 3408193) (lf 8043744282121173909550)) (node (node (lf 1098981675520925860) (lf 9002812839971183280166) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 17114587355) (lf 3506553) (lf 8855419052257054507084))) (node (node (node (lf 114910844559497) (lf 141302814277652) (lf 114910844559497) (lf 114910844559497)) (lf 8523341855) (lf 136356019486902) (lf 1080966172666970147)) (node (node (lf 999903581619609754) (lf 1157560357318737988) (lf 999903581619609754) (lf 999903581619609754)) (lf 5167947789) (lf 3440913) (lf 8855220874082240544808)) (node (node (lf 12684992653) (lf 801723204292198422) (lf 12684992653) (lf 12684992653)) (lf 135804653068499) (lf 3162443) (lf 9371846809433940754486)) (node (node (lf 100617327796375) (lf 97864723054642) (lf 100617327796375) (lf 100617327796375)) (lf 2105565) (lf 819734300642795536) (lf 9298239990318203011150))) (node (node (node (lf 100615985504407) (lf 141297311399958) (lf 100615985504407) (lf 100615985504407)) (lf 2105535) (lf 68727732084845) (lf 1135023662652096547)) (node (node (lf 98967590600869) (lf 141302814326888) (lf 98967590600869) (lf 98967590600869)) (lf 122059751022790) (lf 3490077) (lf 8855364989270316662824)) (node (node (lf 7583703057) (lf 801725403315453978) (lf 7583703057) (lf 7583703057)) (lf 16711885001) (lf 3440993) (lf 9371927874227233570870)) (node (lf 8120639541) (lf 136355079848104) (lf 981868287690563608) (lf 9298276025712291807322))))))
set_option maxRecDepth 524288 in
private def p17424 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf941f183df080a294c38884c30d460aa417782cf005e00f41f586b7058a1dbc17b8a5b019d0bde0a9800f095212b43c283e3051a0a241ba88d0819f12ac2548787047e0e8c2578783062e03a4256878509420a3406742c5895612a43c3823f074612bc3c1831701d212b43c284a1051a10bc1b880cf88de16dc2dc84c5098e13f42bf80bb079e026c0678a410d9d0aa625484af0f0612ac3c384050e22294c0a9800f095a1e1425083e307be0a34144828505220a6c3b7842f06e20e7415483eb08de16dc262857706860264357806b14a10aa625584a90f0e0a6c3b784ad0f0a10bc257878302a6003c202871105160a240a080fd088e2404210890e82a712a42568785095e1e0c255878707ca0f8c1458289058a0fac1f786ed02a6209c1678141080a100c388876101fa0a6c3a78447086220aa0a9c4a9095e1e0c2568785058a0fbc37683eb09561e1c2508a5714be00ac01486af0d46039c1ba831702a61d841cf8403058e00bc02e84dd09be138427184c5098e1324265856909e216042d582e501220f3c211829105ee1db4154877708ba0d6c48542c7895212bc3c184ab0f0e100c423803314a9054e25484af0f0612b43c282c507de1bb401486a300561abc52f8a5707ca0f7c0a982ef05360b1c44c87110062295652386b6913312a42578783095a1e141f786ed09560a2c1428161113203f422342c7895612a43c384ad0f0a1dbc21784af0f060a2c142884710961014223871101fa05820a9c4a9095e1e0c18b84ad0f0a0dd407384ab0f0e00bc02e84dd09be138426284c7099213f428c84f10a86160404880d50d6e00f43888405047a054a06ac06f095612a43c384a107ae0a3413f83a3047e0f3c05d827701aa026c06e86ce858b12a4257878309561e1c1f283df058a100c3b08a53058e29541734a53895212b43c283e3051a0a241028a5f11a10b1e25484ad0f0a1dbc2558787085e0b1c220882a858f12a425687850ede0dc42558787085e128423785bd0992144c2dc84c709be12bc3c182c508061d84202871107ca0f7c145828514ae0dbc1778161058e03e44808127088e03f4376436f805e00ec35180e914a50b1625484ad0f0a12bc3c184ab0f0e128441388fd058a295c52c85a7098e16e452f836f0ede10bc1b8846e86df12a42568785104e297c47e82c5058e236447382b3067629741b782a5052e27cc2a64a5f84060814376802b0d5d297641388fd058a0b1c25484af0f06295c52c85a7098e16e4256878509420f8c1ef846f14b710b41a64a59895212bc3c184a107ca0f5c213830b060a1db252bc17d02fe1bb401486a294ab12a4257878309561e1c14d87610806209c16388fc94a70c5c02e4a518d6e00f40644a4f847e0e8c23784870b6e17342e54a1f89861a8c00888d181321aba261c3e5051a0a2c01d806681f722a446b84c301f5141e527874e8987141c2618298915710c44688a1f1155226625584a90f0e12b43c2876f085e2262527c0fd037d293607e81b88eff241425483df07ae0e3c47883870efd219e433846710bd2266254828507be0a3406486b71096219405a88990512292435780690e9e06f4525c227034529261f1828d051202540018098948f0f7c146828501912916142827f0451287e0d38864897723bc179891280030cc400085730b3e12ea268c5c109a10436260810c8a1b143450f82a49487062407e813a90870dbc25281f904ae113c13b846d147a150218fc31f1085290613f83d701bd28fe07680c490870a6c16548419082210c14743d987ae0f64147453f8a7e09da51ec4c70b7128ee2e685188b07132c2c183ce94730e7c204815505ca14742b6c5850ad9269e1c489a6946f17342964a35827e00341664a3381de28c41f1828e891f090c0c4828e81b303ac06c43818766123a04bc0ef0702025a518c0ef012d28be075826501b1135e26b85c30ac115c62b18570945b11ec27d84d98af217221a9c5b109b10d461a98351079d28ae2e985369453173427e4a278b9a16922e2c5b10b8928960ae803e8b2f17042cb46f389820422275c59f09d51bc625784ab09521f9420987de8ddf12bc25584a90e9a1d2420187348aab12bc25686f30dde0fb4378454b8af21552261c4c30a95288e261850c944314341538a1f8986155a27bc0cd0146015c27b88ad8b86135a08ec119023a04044564a1d85ea2802285c0f5095e12b41fc83fb0566046415181090aaa15e42854781895e12b41f883f30f0115be1aa82a70662153c2e1856e8ac716c42b144b189620002273c5c109cd286e08c81009433105c2098766942b03d450a4a178b3e15ca2bac2c107f114ae19881990aea15e42954a1582ca0432509c91105e623b2506c3e9141a0662508c4ad09520a2413f845908b60d9c0f541c383862202507c58f07d1134e2e084d293cf279c2b14a0d8b1e167c2944a0b80420192504c4510e95281e2288a05889e1f8a501c4ad095606dc2214a0189720b5a4ffc5790acd27f616a84b98972158a4fdc2d713f30a9c4fbc9eb0ac127d62af89f38b8215224f8c4ad09520d8c22c44c193de142225fc3e90b22130425f800093df12dc25ac4b5000127b61f482a70b1627ae2e1854e897312e42c683e893d31f6c20987d493cf16c42c649e58b8614224f1c0f5021927860f0845a85530f941f182a90591) (q (ReplayFast.packedGroup 6 0x20406280690d7506ae1f2828d0516007c0324081886208e40d5846f0a5a17342db4023895a12a43e383e3051208140fc86b1007a008c0408a30837712a425587c9021212b43e38289050a06ec4558750834f12bc256813307f5055619980b0808f042425784a90f8612ac3e482850516058438a81530d4e011c52386ba82a70a2c1f2828d00c5046e25684a90f8e12bc3e181a70df60fbc08488a902a6000c0048825023622e20a9c4a909561f240848155095a1f1c25787c3034e1bec1f782f71126089c3c5823314921ac41ba8195040612841eb828d04fe038436a815304a611bc10d8a2b0b690bde08484ad09521f1c25787c3034e1bec1f788a907ae0a3413f809b073a22e408d882500060bda1cec4ad09521f1c25787c3034e1bec1f7889307ae0a3413f800905ef21ec06e80cd0da906e6008882482ab12b425487c7095e1f0c0d386fb07de232408488a905120a1442f81b902a9069e084828b05120504002813c82ab069c3a8410982aa04040ae810882ab042401780f9095212b43e384ab0f9212bc3e184a105ee1ea418a83ed02aa1c5407e875108620dbc1fc890086df12b4255844282ab05e4202823d02aa109c196ca270a310bde254832d00520bdc353432d89520bdc35383e505160a3403242f780b20e74084c0f9095a12a43e384ab0f9212bc3e183e307be0a34144828502120fb41f787a90df60cb4353836f01d20bdc07e87510472032435d84c301321ac4034886308422182261c1ff001e00ac358837500d2024c0d68a3709dd12de1f283e305160a240128a34873f003409f42f7895212b43e384af0f8604241f687a907de1bec19686a709561f241ef828d050a1c54202884700620bda1b7c4a9095a1f1c25787c302120fb43d483ef0df60cb435384ab0f920f7c146828508621d4407e8715008e0bda196c3e5051a0a2c014806685ef032435d4275895a12bc1fd410984ea12a425684af07be0a3414280c90d760fec25481090ea209d425587c9095e1f0c1f2828d051603f409c871500ce011c35342c7895e12b409683fa858b0b1445d4109895a12ac0d28443095219cc08483e8858b07b40e2803c8213162c25b854f0a1216242598549095a12a43e384ab0f9210c4407823904ea19cc25787c307ca0a3414583fb07f2046409c812d0566019c45f86a70212042c0bf82951086237415282c111d5065e2948573032e113c1964275895212bc3e184ab0f9223f420287150ce6051437788ff082a0fa44f382d282a712b425487c709561f241448285085a10c40df875081f713f42e684ee81ab1cd402687bc808f02cc0a684050062011c42340cf88de0afc2de85a90ab500f625784ad095612a425083e307be1e1c3c1878502a61d7c18a837307da09d407d803d0e2205e420284270b4e131c2ac80cf01aa0afa067c0cf005e12a452486af02a61d7c1f2828d0516003c00980670d45033e25484af0f06054c3af8315095a1e141f684ab0f0e00f43888405094205e421385a5098a146407d890908621d3c11e8289050a055407c81be807b12a407d84af0f0612b43c281530ebe0fb4255878705120a1406784310e9e00f43b0840311fa06fc093c4af095a03f420040d585220d3201ec4a9095a1e1452486af040a039c0a9875f06e612bc3c18315058a049c017803d00761adc351817f06de137426f84e1098a131c26484fd09e2150c2c080d50121049e16284a9095a1e142558787019e10c43a78a490d5e0814257878302a61d7c1f68373062a0f941ef828b050a0bbc0b0829101f203f415f86ed0aba05f409384cd0a29033e25484ad0f0a2924357820501f612bc3c181530ebe0fb41b9831509561e1c25083e507be242423784030b7a1d84264855b058a0afc067829105dd0b162548a490d5e054c3af800f0026130c35140fb895e12b40a983f901f5033e01784a9095e1e0c256878502a61d7c1f68373062a1284102846f0b72131c06780e709be1adc01c86a302fe0172067c02f095212bc3c184ad0f0a054c3af83ed06e612ac3c384a1149e033c20186a300761d8207dc42d04ea0cec25484af0f0612b43c281530ebe0fb41b9865709561e1c1f283df11fa101420187110ec20b14177802f007600f435186b7019e080c0ff86ed0e9e03f407d42c5895212bc3c184ad0f0a054c3af83ed04ea0d1c3bf42a987ca0f7c175427582a60a7c254876f07be0f9425484ab0f0e12bc3c181530ebe09d4173876084eb100c14988d882a70f940a9800f07c60b1416683eb05ee0a4425484af0f060aa43b0831109561e1c201839f095a1e142508289050a0b1c01782e50ad215ac26284c90b4a173c213827502f205f424387110dda10b42188506873b057402142c789520aa43b08153001e0f94146828b00ce0b1c35142f782a6003c1f183e505960b1625484af0f0612ac3c382a90ec2100c0a9800f07ae0a341458289050a09fc00582ad01c228cc43e87770d9e01cc35742a982a6003c25784ad07ca0f8c15482c505360fec16742c5895212bc3c182a90dda054c00784ab0f0e0f8c1468289058a101450f8710858b12ac2548787095a1e143b7842f073a2422154c2a9058a242417b839d895a12ac22042f787ca0f7c14d82e6858b12a4256878509561e1c1f183df085a10bc3b7829b06990aa60a9800f095212bc3c184ab0f0e) (ReplayFast.packedGroup 6 0x9fc07d40bd802e01bc25484af07be0f5c146827f017a03ee04d80dd0db2027c0d640bd895212b425788050956201c00b806f047e0e8c1f1828d051202f41b880e5040a01ac05cc09301f602e2092c01700de109a05ec0950d65005e00b808f805a0aa200bc017005a12bc254828b050a008c0b0872701aa00d44234017805a0f941ef82eb002e02f4011802d095e12a42558807011e03e4423847f109903e625784a900660084354408f811e131401185cb09fa12ac25484af100e08fc1d184a1090a121c17084ab095212bc403823f07460394016828504fe02ec425809b140608a4092883e817b023c26285cb095612a42578807047e0e8c01684ad100a12841f283df0f6a02f43f3842f090e0a7c17780230526035446e844701fa049a05ec4a9095e02f409380f90eaa01a426741ad872a1ff2093c017095e12a4256880504721004001887a81f303e404784c50a3212a425780fd0e4e12ac25484af100e08fc01683e5051a0a2c03186a9006205dc0a740bd802e03e404784c50a5a12ac25484af100e08fc2568805017a1d54093842d035a04e425684a907c60f7c144828510a206f41a584c906ce078c22e41ad895e12b411c840110bd049e25484af0956201c04784c5095a201411f852d01f202f43aa81ad024e03f411c885e835b12ac25484af100e08fc04784c50b960e8c2508487005a0f941ef80d5008f0bac02340bd886207fc0d64017895e12a404784c506261f9c27e80bd059e12a4257828d05120f8c04c86b300d21d541f2828b005a019c35487b5002e137407e80310e4d02f625484af07ca0a2c146802d00ce1aa42558807074603941ef80bd0066011c177829b0f6a12a425783e505160a3401680670d520f8c1448099102e004c3594313895212bc1f2828b051a00b403386a90aee13f4255880707460394256880507be10bc1b884cd017a0d0c01982910625133625784a907c60a34144806b0999137625484af07ca0a2c146802d00ce1aa41f182891026004c266c0990d650b3e25484af07ca0a2c146802d00ce1aa404784c509fa12ac403823f074603941ef83d7059e0a6c01180330176026c426839509b90b3e25484af07ca0a2c146802d00ce1aa41f183df05960b3c019831385de011a167c00b106d023e25584a9095e201c11f80e5005a12b440284a107ca0f8c1ef828d051613bc2db84cd0eaa29243598375040a0244047800f00d6019c3f386a90022004c38587b50a0203e407e872700620c4c16784f106990c4e0bb82910536008c1898a388a0312841458289050a06fc0a084f1885a0fac23744cd895212bc256880509de1334267ca490d6513360ff80e506ea01a404744c990ce2192119c4ad0952278210cc5a90a25065625684ab068e1102092c2190f4d00b625484af14921acc01684a9095a12bc402820506ea12841f283d7051a0a2c144827f00ca000c00380050042007c070823908021b6443d850100e203440668449007a224c23681eb0b6a133c29b8195095612a42578807044e1e9c119821a805b12a4257828b04fe1aa40168003000a04940b68748824b12a425783d704fe0a340708506805b12a425786a9005a04941f283d705fe00b425484af0d521f84263804d0e91131e145827f061b04440b64125895e12a425683d7051a0a2c144827f00160034070813f0db20fe4155804b0fc100b625484af0d52292435980e7005e1c2c008817b005a005c09284c709be017418687e105561332092c17b002212a425684af100a08141ba80e709420f941f184f10a2216e4048806f09920b341f5812508da041c2248500899312bc25483d7051a09fc15587e101c2012c36c402d895212bc354870b02f629243598011095a2014102837501ce00bc255880709420f941f183df07ae0a34144828504fe000c0038005005a038436c84c900ba137c26384f10b720244280807300e211243f9803d08da11ac1b581eb07d610bc21882c90fce1d5414d83330336010405880c4899312a425783e50991145615583e507ae0bf2283c0490db1140625784a907c60f5c144827f06da07c43f98075007913761c587fc899b12a425783e505160a3403286a909930f5c18682ff0fc1130e2e9852e884f0a3414483e3012909d647282f311fd02f611f80bc847312bc254823907da09d211cc4af095208e43da41b987de06e21cec5d30a010bde07980f7114d0b1625684a908b506ae47388f306aa242a06ac4af095612a406a81ab100d0ad6465890b051209fc162427587e61c2a129c2dd11bd08e61f786f8838712ac25484ad101212bc40383e507c60b3c3dc83ed002620920ddc4ab09520f5c13f828d01c21b6c256880909420f941f182c911ae239443d87b901a60ad41e7846f147a15fa0d5c4070e51046e3a684150fc9035625784a901a9005e25784ad080212a440286b30e161ed41f980171049042646981c31181035620184090e4d020625784ad07ca0f8c16583f88047008c040842d008e00bc08d83eb021212b425487c7095e1f0c25083e507ae0a2c1448a490d62039c1ba846f0b72131c26f81bb03561a9c0bf831700ba003c09d800d02220c1406a41bb84ea046a011c4a9095a1f1c10180230df502060dd8195021212a425587c9050a046c1f584ad0f8e12841ef828d051229240df86b10ea206841ba8205044e))) (q (q (ReplayFast.packedGroup 6 0x164c1f441c390061c241f987b2837722ec48581c5119506e6255803d0eae11cc3ac41ad88f211dc00e419782a61f6c23a87d882ab241c17988e682a712ac254878f0f2a11cc3c9412785ba2232092c84905c2241a08dc417082a005a07dc8970716244a07cc0f50de5027e477890d05ea0b843dd86b9013e1b4a073c38b09261f6a06ac7c10f7e101438940d3877e127a067c72d14121d02064c3290326019205ec24d091902de18c82fe815b0c9c0314093887e0ebc24540918956084421d847080cf03b406440418116000c107809880570a4c18782e4805314340854025895e12b42ba401d804a12ac25484ad1012005c14683e507ae09fc01487b907da00ac00780070006038436d8041120221ec06980670d6a0074355804b060a1f92033c0e3095612a4256880906e6005c1f68315004a12841f183df07ae081403987f706da112423685b90b7a16fc2dd85a90b0a15fc2ad84f5079e0afc049834105220d343f44041895612a41eb827f0056001400383e5051600843558305012100ae25584a9051a0f941eb828b04fe0194355802b001a002c07086db009205b43a6402b802e12ac25484ad101200a43dc83ed07ca0f5c01588e505fe0bd43f2402b895212ac1f2828b051a01943558029095e12b41eb827f08020c14186806680530f941eb802b095212ac01486ab051609fc0208009012305b4033c4ab09521f94026874c808312ac25487e500521aac14683d704fe038402586da806716142714029851a0f941458a0a804b12ac25484ad1012005c250842d004a0fac52486b501ce08141ba846f0b7216ec26f85a7005200bc01086ab02fe0c5c212805d002600443dc870f0a2a1f94263803280570aac1824021895e12b414683e505160194010801f080100a600b84a90956054c355817f094212b4404842d14921ad4102802507d60dd423785b90b76169c18b842507ca0f5c145827f005200ac0058009060a05b408d4033882a1d32015c05b1066023441b4029895212ac0a986ab0052005c18b828507be0a3406486c5095a20242168a490d6a081401283eb09420dd423785bf0b0a13d42dc85bb0afe039c1eb827f1026205c04880b700de0f3c07080d30db500a625584a9051a0f941eb828b04fe001c002800301c20c140b686db0fca013c3a64027895a12a422c4025850a0f7c1468027018a10b425584a9095a202400b84a107ae0a2413f8a490d6a039c1028029001e001c002800301c21b6c01287b9062a0fb4067885f10f60a44039807106de06ec01587f70f0e0cfc0f587e903360552012c0290006001c25584a9095a202400b83e507c60f5c1648025032a1c3c1b583ef017900a625484ab14921ad42568809002e0a341f2828b01f21ee425b870f037200ca013c4ab095212b44048017051a0f941458a490d6a009c07c80290f72019c25b86ab03721c3a013c4ab095212b44048a490d6a0814362842d002e128414683d704fe003c003800301c21b6c01387b907da033c42f887b052201ac03980cd00561fa43fb8893066602b2013c3e507c6009c1644029895212ac52486b5051a0f9414580d501f21ee40148065008103e625484ab14921ad406a8291095a2024102842d002e128414683e50516033c009803281ab12ac254828d07ca0a2c0e1803380ca1aaa015c4ab09520f8c1ef834901aa1fa2014c4ad09560a6c2204027895612a42568809004e080c102870f00561ad2013c2c3001e065421684ab095212b4404801709420f8c1eb80270d6a0dd407d83ef0e1e00a4355817f062e0494235844906d21fdc01987c905361fa4035885d01f2216a019c0e5074200cc02e84e509c2151c2d4858709e60f3c1ad8090824b005c18b817f095612a4256880906ea03942dc85bf0b76161426f84f500ba024c019806b0f920a6c3f440fb895612a42568809004e1ad41ba82c3001e0654072842d002e12841f183d710be23c4237806b0b7216fc3f485bb0b0a0a6c2bf84f50f92024418883a100de0d441b587f6804f0b0c007819501ca10b425584a9095a202400b84a1004e00ac355870f02fe0c5c1f788f111ca03e423485b9088216ec14d84df0f9200cc02e40f9895612a41f183d708920d541b487f6819f0c541f68373019d035642f88d7067a23c205ec8e511e221ec1ab87f681730f941eb8302811f02e40114047802e12a42108415112a24341c587da805b22e448181c51191005e25784a907be0a34142802d002e03243614017805a12a425783e5051a0a2c144828504fe005c037804700ce28cc35486b3011e008c0198813011a20ca05cc0d5108d011e01683e507be011c07284ab095212bc40383a3047e03ec05c80bb005a0f94146828b0066018c35440b9805a0f941ef8047095212bc00780bd0fce0f8c1ef80b9085a0d3401682d9053a049407c8846824b12a425784ab100e003c05e87e707c60f7c216834d05b20a74016847f01f2213205cc4ff0996174427e84c50b6e12a4257800f017a1f9c09286b30956201c1d1823f01f612b44028375040a02e40348755005a1a5425083e507be0a2c144828504fe11bc235848707d20bac2c4858f004612cc25e80d50a92058407e870b04720fcc14b8127109621045018347107e065c4224127805a0f7c1f282eb01f2008a05cc0e5017103ee00b806f095e12a41ef83d7051a) (ReplayFast.packedGroup 6 0x3d447f829b07d2162c2e1854f0a12042c3c08351054500b61f283d705fa0e4c092802d020e12bc25684ab051209fc113835503460e140e081f102aa244c48c8905121a12ec0dc84210fba112c23387cd122e0ccc220415587ca0f5c17e84af095605540dd890312160bcc210801705a31e4423a87de83770f941eb82fd020e03d4249801d002e06e41f4827511fa164420185790ace0b420dcc017095a12a4145828908420bcc3f1846707de24243818a030279055607a88ff07d2162c2e185090216047c0018828805b041c25783e507be0f5c144827f02aa07b452282fd072a00b448988d51232241448684bb038a10843b3402d87ca0f5c17e810704fe0a240f681b9005a0a6c0dd8421002e11a42498a13088d0a6e46781c51221055609283e307be0f5c1ca833906da055404481a282ab0f941eb82fd01ea12bc255814702aa244c482890d0976108425c87190fbe10241694155824a05241eb83e307be0e5419c836d05360c4c044815486270f7c1eb839507ca0bf444d835102ca0e2c39c415587ca0f5c17e8493007a055413a81650625055600b83df07ae0e541f282fd008e10840aa84e485370e4c07a80fb1439049608383e507c60f7c1eb8369071e0bf41c9812506aa0dc42368349053612cc25d82c28537041c13f828903da08fc1d0829b03710d26083827f051207b41f283d705fa0f8c1b48217028e0d2425984bb09950d56144827f044e068c058808503e104961c983df07ae0e3c1f18369020e0a2413f812506aa11bc0f68a4506e206e4234802d084206ea1c9c8e911da239447784fd0926005a1aac3df07ae0e3c1f18369024a11bc1aa823f08d21214264842103550d56092846f07ca0f5c17e83df071e0f8c1b480f5095a12ac10b814907420e4c0cd8443099e0d540d5843111ed133e260873f0236133a1c9c3e507ae0bf409283df071e0e841f18369019e0d441c9446d820e09fc145816c86930f7c1eb838f020e0dc413f828903da0e8423680cf007a046c14d834888c30a2c1448003027507ae25684a907c60f5c144827f03d60dac230429b86aa0a6a0dfc1bf0341109625684a908b611640e0834f0849136e2bc84da8a0f0d7415345018d96012c34f44ff9182059448844f1895a12a42788a05007913c622584510ed10c4e47f88e5092613c418944fd91d2108447344f5864e0d74210887c89e300f42d0854b09e1138e271842489e71b3402586a089e312b42548a07054d13be368804b0d490cf6257833d09de0fcc1f787aa89df12bc25687dd07e21eb2272c4ad09521cf4226873a89c7112c3b444e1839221fa26fc59f0b6513762cf85c6899f12b4255891111fe243c48384670fea11fc48944cd895e12b425584a90f1a1f343e987cf0fa21bf41f7847512090d661ac87d2890b121448844cb895a12a43e987cf0ec6132c226890a869312b425584a90fa619d43e787d10586244446788f5122611341a4439387ae0f7c1c983e306d212bc25684a902c61304259846f0fae1f543ed844b08262442260c2c30982244a1a6c4ad06990cf625784ad06790cfe25784ad067d12ce47784b3123112f625e88c0899712bc25587cd0fa2101438b44c991ca240c1aa88f086eb12b41ba44c5916a0bec45e435185f20bd4474434d869a0d4437083ed0db90dd61ba870707da1bda260c4ab09520f7c1eb87d30fa2100423a8393044e1e3225ec8b506aa22da25bc69f00921b2a259c35511f5127e46181c91105121e1eb83e5060a244c474848505ea1002242c8e906aa23d2236c493117a233c47a80f5038a11b2237c387071622420dcc1b9035a12ac01e81b908ea1df2236c03d095a12ac1c3877d0ef611d4225852a88d312bc25580170ff611d43d04447895e12ac00b84730fbd10fe153841b07461542218c47f07d211ec2e2858c884f03d44f644259442278a200c4ab09521f443e984730f9508fe25584a9047e06b43cf84730f390e8e2d8859c811f0e243e5402389520a341f283df050a031c17580d509260bcc38d86bd011e00d401143a1895e12a448888f905e60e1c1d041258976246447d889d071215ba06ac3df07ae0e5425784ab120e03ec09280d4874327a439c423f895612a411f879886eb12bc25687b10ff20fcc382434d895e12b41a6437184fe0a240f684ab122622f448888cf11ea03d40e28355007a1dd423a834988e614aa193c91106ba21fa0e3c1c7069223b20e3c1c7064d0dbe3f1873b08261f72161c4af09520b0c39b43598ec611343e7434991c60d6443a41c786aa0d7443b4109869221bc08481c711610d6e11c84af095a070c23a85550f4a0fcc3c441c3895e12b425581c2864f23e41ab8880847312b4254801704720c9c1f887b686a30fbc1f88730869b1d1c36f83f30e5d0d2e1a789ec868712bc25683430f021d6c1f7875c869304240e281c910e50d0e25784ad0dd21bac1f686e286831304085433f8ee21b9c1f78772867b1bfc38083ed0de90c9e25684a904721c32189c8ff04ea0c36249841c819f12b425480ce85df0d7443d42e588ea1e42167c3d707c60db425784a91226246447784bb11060d74161c7d308261f32067c0cf05861134225872a858712a425680cf007a113c3a142bf8b86166a154c28904fe07b4016803c85370714463424d922a23e40ca88de847f1fb423a87ee8453)) (q (ReplayFast.packedGroup 6 0x2040ca88eb08fe239a062c02300120314144827f03de0352040c1a7010103560168023058e031417b83d701120f8c1b680d505e606e206ac3d707ca0c14488835101f503160168023058e02241448285034e020408e8195037d008e25483e507ae0a2c13f802311d223bc47688b509260bf40b6835102ca1cf204fc0fb0236033a011c02d095e12b41fc82b300460e141a881550545011e2b082d68047008c023827f051207b4256802d095e0fec1fc83e507ae0bf404483e305160a141a8810d01f204240a3800302760b2c0ca81bd0209008e256802d095e0fec1ef83d705160a2413f816d00460e5411381a10346052c0f880fd08c1008e04484ad005a12bc1fd811907f20acc1f283d705fa12a419c8355069e008c0e080291182230c45e888b098a039a011c3d704fe0a34044835501be0f8c19c836d066e0a2c0b684ad005a12bc1fc83e505fa0f7c14281a3028e000c18f80c5008a035404f80230626230204fc89d013e2132086c4ab007a1dac2398764808f09fc14481ed008d023e2e9851e8113022447188ef11d212bc1f283df07ae0bf41c7838706a2049407c87d50826052439c4089895a12a41f183d70112023a014c0f50051023e086808f0279043608682f307c60f5c1b483e505fa00b4145827f02da0b0c25e81650a15022622c845b01120daa09ec02d058e0bdc08682f3027a12cc4f6413d827a0432047c3d707ca0c141f18369051a0f7c13f838f021a04f41798919011e03ec11381df01c202c2086c3df07ae0e3c1f18369090e2442023c8c311aa24640e2810c805b011c01688b5095a12a447783930466116c46281c102a5049647788e309520f7c1eb838f06a20e1c3ed4047805a12b425483e507ae011c22d845903820d3c17e812503760bcc153854f0b86149c2b0858b0356241446480f705ae06b40cc41ab838e06ac46a41c78356232c16b8421088d06ee023802d07ca0f5c17e8125095a12a422d81c11226054c4674125895e0f7c1eb8233117a22e446188bb08420bcc0928447044e0e543ea41ab81ee0fa20a9c0f706a2283425c81ad05ad011e0238153035606ec17988d501ee12e416b838506960ce20ddc153005a011c46183e507ae0bf417983e307ae0da425784ad1232241425980fb0f9e0b0c3e683ef021e1bf2047c3e507ae0bf425d808e835700b402388c307ca0f5c17e83e3123206ac25d811d0346077c1b68883059e0d7439b810f099906ae023891902a600b446183e507ae0bf41f1836905e612cc260808f01f6043c11384cc811f0f5c1ef839107c60da447d84b3011e22720a9c047122503ee27884ad09520d62023c15307ca0f5c17e804705e603e41c280fb069e27ea07dc3d7008e0f9417e815301f6071c17980f9070a06ac0dd88c901ee2802023c1c702a60f941eb82fd07c60bcc11f834f06da011c13a88c8808f011c24988d304eb03dc4f6423f82a603ec1f283d705fa071c1798217035606ec481849306720e1416b847d03d713642b341bb808e124c0dd4047895a12a41f283e3002e1f8c1f680470f5d06ae0d5828904fe07bc27881bb8376234a0e3c02d01f6054c1f283d705fa071c1f1811d0346077c1b682f3024a07ac11f82ef120508fe21084f5121507ae25584a90fa21e3423a87d2838f12b425483e507c622e4460849305e6005c3f1846707da22fc3d781950591054e07d8153119e03dc1a8834b119e06ee07b81b989720b5c1c28338835710040cbc2a7070a05520a9c0fb005a22f41f283e307ae0bf408e81a303be0db419c838506a20c9c33a8a1c823b0f8c1ef83d7044e0e5419c800906d903ee1f283e307be0f5c1b4815305fa0e3c08e84c9035603ec2108149002e124c1d0415593ee0b5a08ec3e507ae0bf408e415387be0f5c1c783e306d212bc25588f5090a241c11f8387028e1fac3f684050e3904f61f183d706d20f9417e813d0012071a09ec3df07ae0e3c08ec2f30801043601e8913095e12b41f283d705fa286425d84e2808f000c166402d820e00b40238a1103d612b4254845b0112116207dc3df07ae0e3c1f282fd05e603e60a981ad0239011e01680f5095a12a422c834f008e23bc25d89ec808f00b425684a908b20f5c22d83e505fa0d3c0e080f5008e089c07c810d11ca13f407d8125802e12bc25582d0821b12b401684a908b6070422c834f01f2043425684a908b20d3c21340f991d20d44213404787ca0f5c01682fd095e0f7c1ca80f9008e239444784fd07161f54234811b02921d12023c3df07ae0e541f282fd07c612b4254845908b6078c1b5810709560a2c144812508860654501819b059204f4023889304ea0e2c08e4047808e08e4208835a824b12b4254845b0382043421280470de223f423f8900821b03d407dc11b0219011e1ef83d7072a12bc21286f1008e104c23987d481f300b425684a908b20f5c22d83df072a0d3c0e080f511d223fc07d80f908d227bc07a854f0a120a941f8810a823b12ac254819681f3241c25784ad0956051c0cd8443121e11fc4fe8723080e1fea016c107095e12b41f283d7051209fc1c982fd005a07b407c891311aa246425d8155038a286427140f9805a0e4c1f283d705fa041c25784ab024a0554249890312160bcc21087df05ca041c0a3811d09fe03e20aac0170552108415a4125820e09fc14481ed0726) (ReplayFast.packedGroup 6 0x49c03a881b1102047c22780a680eb072403b8075105a047c3564127895e12b401e87670dca0fbc3b4403d807a12b417c84f308962442085c28904fe041c01381f107ae0384256828b050a0c1c48180fb039200f4280844b09e5000607a810b13e2009c1a7812711e224141c38000824f041c0858027055e02ee00b809b05160a24003813f07ae09fc00580e1069202ec1a6831f009e1b1a085c28b0512041c003813f07ca0194005827f03e2049c157810b002e026c11c8343032a0be4488419587ae09fc07084ad02ab1134277410b820e03d41458289050a09fc1838903039212d44f2810b142a0c7a093c3d707ca0c0c158411b8b2e157a05dc349064d029e31583408057136c02b4017803a005c01582f9122500ae1598017014e00ac169856113ca001c006882f059e230a053c1c1058a002c053402b921a0b6414e802a814f2464006849e814b0574080409b87d606e419e402b85ba238200bc2b3095e0f941ef802b002e046c0e1847308fe026c05282e70cde27f2052c4af053e029434589fc814b0a441ef83d7071e06541ef83d7071e0cac00b84ad09520ccc22c824d0926243a04dc11b038600ac00b8475095e12b4204809b0f4a051c392409b8386046c204802b002e11cc25783df07ae029404d839508d2051c38f40a5856600ac16c829d002e029424b88db05ba046a052c11b05660b640e1829d024e02ec1b9830f090212840cc80a51452029a05dc2dd1015029e015811b002e070c23984810906029c23f82dd002e12bc25684ab09522374170844101760ccc22c86bf0896094a053c4af0d820b8405d40a58236070c240837309420c3c0aa839d0b060fcc204847f0056005c23982b303f2070c08d82d90056005c23982b3095e0f8c1eb828904fe07fc05280a70dae097c06b829d00de094c226844b0ef21fac0f8800d06d907fe16c811b038611fc015801708e611d415984af095a12ac234829d04a6112c3cd833308821e5c14988dc83f316fc1ef83d7089209d40fc81ff04520d541c74229895e0a24142837508d21c7c3bc8753033629320e1c02b07d60acc0e1801d03730a2c144839f000e007208dc02b095e12ac08d82290ff60e1c47981b906b2005a114c4ab095a12bc015811b1006005c114890b08ce112c48487f106661102114c3df07ae0e3c15984ad095227c44738459056e0ccc14f88d8823700ac00b84af095a12a41ef83d708e600744838493121627c4479838f0d16283c50b8459069e0cc2015c3f107da00ac08d8421080a007415d8911001a22f407a82291446002c270810a857700741ef83d713e20e3c00e89f1095a12a447a83870e4220040a3834a823700741f283d7120e0c0c1a4811a80570fb415984ad09560f941ef83d7059a00ac21084070f8a0b9c14f82bb071e1ffc1c388f485770cec1f283df095612b43e282e70d2e065425881a7086a243a015c3ed06a200ac0dcc355121500ae15983ed05d600bc1a882cd02f212b425586970952202418a83e507be12542498a0f047e06e42d5802b0f8a0b9c14f8195067610d4484402b8ada2034250802b086a24240ca88d905760b6c2c142eb895a12ac1f283df05d6211c3e282df053a2362166c4ad095612a440482cd06a20d5448583598926241a1aac9f100390d4625684ab07be0f5c479838f070e1ffa166c4ad09561a5c2108351059a103a1a8c2d905ba0a7446d433387be0f5c199838e869712b425587ff08ea1e8a1a4c28b04fe00340b6411b823612bc25684a906dd0d0625a81ab07ed046e08d84af095a12a43a384110e950c9e1a6811b06790c7e41488ff023e22f2189c3a507290c1e43d8879051d0c060a68a1a85ef090c0c0828e852f247c14b89b285e70b8416e893c85df063408942e585a6101c20d42d18416042214bc2b9052d0b3e08f810a859b165c25842c98636044a163c2d70ae20cba161c1bb0a7d0ad64fa82d285530bd44fc82d2854b0a344ca429585a627d414a41c5838a04f214dc2b305b20a7214bc2dd05290a3617a82a680570e6c0154277841a123a05dc0e5017509d6252846a80bb03a402e423f894e108a119c5850a0907b629d84ec838f15e427d41c58b5214920dfc5a90a3506f62dd85328377173429c41b98b3e16ba0d6c59f09f106ae2e18594834f17042d641998afa0f3a0aac57b079d054e2a28276827b150c13b40d781c6035a085c0f5021502de1de80b681a712a406940938956024a05ec4ab017902b607880ac824b0834521411d89560e02030c0f100c10196078806480c703c403140c381da030a063c0ed018d038607580e081bb03ac06e4113895e10aa086c4af085102660778098812b03bc04a4109895a11c206dc0eb01b5037e07580de81f312a424e40e78952126a06ac4a909310326255848c818b12ac245408989561222040c0f1019100b613b85410b761442014c53d04ed008e18383d50601007600e802d095a12a422d84af0052008c256801d0952116c0e0802d095e22d407a83fb02320d02011c4ad003a12a422d802d095e008c014c11307f5008e1f283d705fa12b400e84a90112116c0e0802d004e0d3c25784ab07f20fec15981190052230c45e88bb05e60a9c2a6854f0b82170c2a4858b004622fc0ca844111660cec14b402387d211fc33d401d811200b401180c511d223bc4768493003a)))) (q (q (q (ReplayFast.packedGroup 6 0x260c075834f022a0a9c2a8855306a60e8c27581b902c605a40b5810f00ae01544cd843f083a05fc1dc825f02aa258c041806f00f2070c110811e838703cc07b80f5130603ac0e1811f803a075c08f899e838703cc07b88a5114208ac14081ef08aa054c310862b04360814161415381e603d40088201005b00b4090408381e603dc4b188a5114203d44c180eb12a2035c0ea80830a0608cc00e81bb0456088410d81530c4208042fa415581ee03cc0988995069e0454153855106a606e40b1805702aa03344a8408d811a25220dcc0f301ee04c44ca834f022a0a9c2a984df0372008c07b80f3005603d44c186150c7e19f402485e51336104c33c8005010106e61a781c101e603dc248845708a6267a0ccc2fb133505561a780f301ee04c44ca81c101ea260c0f4899f02aa066417882a70aa6137c229811f1335066607980f7132a03dc079802b13360bec153863f0c2a154c02484df0bca114c2098679032b0ca40b2c1930225055607980f701ea260c0f4899f069e04c44ca816313360bec15380a98aa20e8c0544141819a01ec02b835309d104fe17c82d682670e240668618826303dc07980f5001a260a097c1d70039049e345869508f2197a078c61d08ea187a015c0b70055011e1358087078e0382015c115008e1964093802b04d603dc07980f5130604bc07081e901ce03c2097c115008e196409380f701e60f34078412781ee03cc07a898301de03dc07980f51306266c08a802b04d619dc1e080e103d2267c073867d023f124c4d0411581e603dc17c899a805703cc07b899b0196047c1c2802b02c6014617c82d709ae015a015c051008e03dc07980f51306045413d827d022e00140158140823f014402380f301ee03d44c1899b05f202dc32c8677022a09cc078c0f10cf9045600480e081e311e44d040b781e603dc07a80ef130502a618689a0808f03dc0798265008e014406f89a1015203d44c1899b05f202dc4cb83870cee03be0068022816f03cc07b899b05f2011c028826501be03e44d080a901c20ce41b38365133e008c029c4930cf9014607980f713360f2c1e383cd05f219f433a864f08a2118c4cf404781e603dc07a8983022a099410b80f301ee03d44c1899b0196051c4cc89a105f203bc4b180a90442011c07080f903d2021c4cf83390926265c1c38690808f0f441e583cd019219f433b84730cf500ae07980f7133603dc07980f5130604cc0978131019603ac015805301e2168405b84db003a057c0a5816305f2015a015c0f701e603d44c18133123a04bc065802b1262018402d811f024e058c02884db008d049e13c814b049617b407980f7134211dc23a85e90bde0f0407c411f81ee03cc07a8983025e04c4075801d02c2041e0b5814a805703dc07980f5130604bc09880eb0056057c00e8273001a265401189a1008e0bec33e89ff08f20b5a015c0cb0296058c17c802b008d03c607b80f3133203d44c18133025e04c406580eb00a602dc00e815f029618bc0b182f900ae135c17240b782d609cc31e800d0cc6008c20b865880a703cc07b891d1262018402d85e0808f03dc07989a1133216842cc80f5130604bc0988053008e0534205840f05b203dc07980f5130603ac17c82dd05c2264c498829d02be0b0400e802302d609cc31f84130cf9011e06582f90296058c20e805708f222b4023405381ee03cc4d0847500a60be420e81630295014e07980f7134211d423b80f5130604cc48e812f026203dc07980cb01ea260c07582f905ae10642b08403115a014c02d893102be0074139800d0d2219f405b867281df0e2c05181ad038e15942e482d705aa11ec23e8409082e18b2076c12d07fd03ae07b80f501da03c407588af020e2894002883d1046016c07b80eb01ea22bc002882310b203c407785d5011a002443840eb81e203b4093813f144a03c407580ed01ea047c4448857107602d42eb860102aa033443641558006016c410411f81e203b40048005023e213c4348835103202d402d85d6823f03c4077811f10a6207441c808d00b6175208fc0eb01da0334300811f102202d440a411f81d603bc06685f1023e0234418413f824e03ac07780f301ea227c42a888500120014435881f019a02342f8412781d603b411380aa823f03c407580cd00b61762085c0310bc5041e07b80f3114503ee0f68556819f0e2c16b40bb88aa0b42053c405014d02e61b38334814f05e411f409f878a09b422b80e68137092c06440958706085404c40758706025201ec5f90bee0a4c2fe4027874e0eb419b400180020bda012c00104ed008600083e6803b0004147401787ea0c042064001803a000425784ad001a005c01382af055a0fe405d88b8802f000400683e50516001c03283d704fe002c07084af095a0a240f888c100420abc15683f9037222e400b809b047205541a1402180020034460828904fe002c0f880b901f60be445e4001895e12b41f283df00020fec1fc801d0016009415582ad0042131c1738027007a242c488825302ca0be4399403d851209fc083802703e20f5c07080fb019e027c43f81c9007a12da000c01d020e0f941eb828b051209fc005800701c2019409f800105660aac156810b051209fc083802703e201d419f80a7023e20b40e4881a814f1b2437e804b0d3901d6144827f020e07c41f18a31095a) (ReplayFast.packedGroup 6 0x741328267001a008c00b805900ca27744eb832305ea01ca029c14700a5005e0358615002e1762035c06b0bb6013c2f2406b8092005c31f403d8032001c096806b07f603041fe837f014a03ac04680a9022e0014004800d0202040c518802302ae02fc056801d049e079c136826b05a2024421e80cf023e02cc00b803c819f008c07b82a105960f7403380b301a2005c2f185eb080617b2059c5e50cb219f430286790c4a17ec074817f0462128c0a9408d8032001c0968145020101ae00c8007016603ac00c8007025a029407b815b02ae051405f8113022e00141ee83d507c20ca4192832100120034076829d0206082c00e8a3103ce09ac168836d087a0cd4033838f015e023431185e30cca180c2fc866b002a01ac48d408d81ee0bcc046895f02662762060c12d0422040a05fc15b025a050c08b82610206081c00e40958cbe1a5423a869280f311d423c868e80b3016403c8645082e19e203cc413082218fa02cc67d0d2a1054323404b8cfa187c02585ee80ab1a1c2278654807b176c02785d8802f01340258610800f001c07b80f505f226f2009c15d014a04440988104800f03d407b801312e627040678007034e157a009c0f701ea0064009815d01d6005c26a855f05a60b640218045017e030401e814b137602f4112802b014a04440c8801c807b01640b18054802f03d407b89c1034e001e07b80f5007a26dc00c801302ba001c0d581051376005c0d28347137e11fc21c403d81ee03d400389c1070e0b1a009c00701ee03d400c8933033226cc00b89bb05c20b4c2af85650b2e069c50b803d029a04140d28197137e004c21c403d85c203dc07a840f02aa26fc009c47f1381001e19d8017037203d407b89b312660b7c14a82d30abe069c2cb89f309a60acc00c89bb00f219a400389b5056e0a5c4dc813902020534206841f07f9001e07b80f513760acc499833b0386001c00980f701ea00644dd8101020a04d416481a50c6203dc07a866f00560fe42028465087610dc4df401381ee03d448f82b3029a00dc2068013083e00f404a83f8838703dc07a89b9057a001c48f41b98676005c0d54131848204c20d5c0f701ea0064052815d020a26cc0d581b913760724512818f01ee03d400c80a502ba04144d981ab037226ec0e481c3144907261da82e7017a0c641908082838703d407b89bb003202940ae8105136606ac0dc832305ce044c1e883b30606020a0dcc01901ee03d40ae8669008601140c7824513760b2401583b7019106ae07b80f505ba26ea00bc0f701ea0a7c15082b305b20b4c2b0855f13d606ac2cb82a3136a03d407b82c113720acc00c89bb002e10844de419985be0ad414c41978676159450b815581ee03d41a389b7065e0e1c4e041318306007208fc3b500cd0466082820d0201045609b810082230574052820d020902de05b8019050609e40b680a8816f006405b8111015103ee02d892105f6249a068c2f913b902de0808243020502ce09681008153056c0a58241020902364bf82e11259020e3198679080a19ea03cc2ed07ba0ba2039c6330cf2101c334402b805619bc31884050ce100ae0158407080618ea015c02b0c71014e082801880571024349401b86320c0a00cc0f701e603d44c1800d000a265448e8019057201cc4c9401981ee03cc07a898300a60064006899500560454153854d09a2045c08c8005123a002400d895080e703dc07980f513060064006899505360aa200cc11501ee03cc07a8983001a26540048951069e0d5c4cb8339070a0b5c07b80f301ea260c0048951001a26541ab8997069e006419a833b00a6117c2328115000a24742b0855f13d6069c15182b913260d1c4ce8435134211fc4cc402b81e603dc07a8983001a265400489510032014c0b5802b069e0d5c4cb84630672015e1df80f8805703cc07b80f5130604540b18005123a00344ca800912a200ac153855106a6158c02a805700b2016c066893112c6065c058814300860b64169401981ee03cc07a8983133e00640b1899b022a00240068951132a02a4283405f8ca61a142288698803303cc07b80f51306267c002891d00122544029800d132a017c08a82a70a9a134401581170232008c32786150c7e01c4024801880db01242f7405f81ee03cc07a898306ba00244a8401b811a006a029c0f301ee04c44ca899b05f603d44c1805f12a207a40f280b701e603dc4cd899f13420354029405f81e603dc09889950056017c03c80230c29017e04180f301ee04c44ca802b019a258c03c805f044201b416b8385016101b607980f7132a03344b18221005615842af89eb09ce0a941ab8073132e0cd4055833b016601b44a4407981ee03cc0cc405f81ee03cc066896300de020c0988995038203d44c180eb01a201e41ab835d132e267c19a81e703ae0ce41d2801d070a0e344d082d70aca137402f81690be60df40028a3080bf03ac0b1804901f6085c23e849108b20dec01080230bf6179402f8a3081f7052c0c580230bc901e615380fb00f103460688083026201cc33a811f0092179c18e81650d06055434483c90609055607b80f30826266a08fc0f301ee04c44ca82a70aa20d4c04188a5114203d44c180eb0c8201540b4816b021e00744cd8627040e10fc0be81530c9208d411686350286196a041c0f301ee04c44ca81c101ea)) (q (ReplayFast.packedGroup 6 0x442f480e9000e0014075803300b602bc0bd82490346024c05f405b81ea014c348805b02ce104c20b868b0cee0c6c0a6405b80a61a44251865d000a03ac07b85230a42023c0de81bb00b6017413580d901be007403f81e307a608ac2ff8029043a08140fe80790d1a0244325405d8346001202dc00501ee03d413d81f301b201bc0e8805c806700141138223006500fe002825d04a2096c348865d0c32089c0294011807e190c07a801102cd00ee003803a807f001c01f86428023190c0038011007f016c345803b8652044a008c005011e168c2908a3b000e004401f806500c600ec01c815f000619b430381950d1601cc11380ae80e7023c2d185210376001407580f7094e0c4411f84030d1e022406483d101b6186403981350cba0274118821a80e7039400281f3036200a411b864a807f0f741848323065219b4345823f0806026c3474011800a001c07580f30c6e05ec0a58217043e088c00e801100c601841ee832306520454064802b13510046079802f0222053c4b589af047a08ec51680a0800f001407a827d02de0a0c00380110bd2064c0c5818f02f618a4039803f0c3203640d58009079619dc17a800b139100fe002817b0c6e190c07980f501c6096c0b38521007e28ec017814f047a08ec34780bd0c0d01ce00885e903261a2c003864300b7104c20a86910cee0c741e48302807f1a2c253863701e614840478a3b007e181c11d8029029e05440fd8203006a1014325868d0cda1a3c21d811c807f18dc07980c7076a0edc347802b047a0542008c0070c8600140088629031205ec01f804c8023001c13e80050022016c06c80e100e605ec34881590385016e0038643009b012430c404382ae0402008c011000e190c02480850c31004603780070c8605bc07980f701ea194412b81f7039614d410c8121002201242ff807d0c3100fe003864304fa00ce06f83cb009a19da003c27d0066001c07c8690805b263c4c88493131500560618606800f09f40198181030a17a40c18629030e1a2c253803f01be186412f8637000a010c03780070bfe01c408c8651046a08bc04c864a800f060413e81850bd2060c31481870d16129c019803f01d218dc143828302de001c00a802d040601d4346402d81e603d40164015801e005404b86668087097c2f480e90c6e0a0c0b780f301ea001c021864b03f604f410c81bf0242016c0a74043850618dc0b785e9000e02943038043018502961dc825f01d200140798031029e145c51d839d0a7e035c0fb809d0ca202660cd865c800f08f411d868f000e181a033c00501e603dc07a8011040204640908235045e143c325865d0986066c02ec1cb0ca100fe31b8005044e02c432e80e101f208bc34881a304aa01fc08c85fe806700141e8803301620f2c033403387a206142f481870d160c5c0c18181050600cc51f803e80670f4c1e886370c520a1c141816f01e6031c30380310476053c28e803300ba003c00880990bfd019e33b81b90306029403341c3850603d41e883cb0cee019c0638607009a190c0b4818703021a2c31b8411006224da033c283000a089c03380ae837303cc07a816905f2262a0d5c27d030a062c06f817b844e052a073c22301cd04660bd8118834f03d40798960834b03340514197878a03e20bfc0cd02ab124c30f41538716269a0a6c3cb060504e61e883dd05f904d6111801c808700fc02183b5147d04ce23f847a82630074097c269034504b60f0819e824f06140b6411f830e05b208dc2270341046607481528027098c00940b1844e02c202bc26700ad021e1358086815309cc054407384e601ca05dc379017501d610a807481f7099c06940bd876e02f2076c21f0366067206ec39907a20e5a068c1e3033d03161d480c4819f043c0b640c1875628fa05bc0cd12d102ce107837d013102b61d580c6810f021c1e380dc81530f340734095836e1112049c1a1040e068a046c3ab00cd01ce1e680e0807b01cc0d18a2f04ca037c1b0803c80e709ac02380df007b0f0419c403787a20f741814019848e024a003c3b7147d00160038005007a023400c80a501ee2504003803701a205a4030892500b603bc2f2403d800e003401e406b828a03fa01ec03d000e00dc0b4810d011a006407b802300d6051407f808300e6091c1d980c8811b001c01b816b02d20064075812b016e0072035c2f905ea275a029c273079a037a01bc01900d6055c0ad8007000a014c07580f7011a02a405680950166249c4ef82e1006e157c16a8385070e0e2c4ed89810162011c19c403785c2053401b40b380d6023407580070032056c0ab80a9015a025401e810d029a001407b805905e202cc210892305c20b4c2af803789a6016c01b40bf84d60072059c2e105a6046c2064095807a00640ab810d02ba056c02980f7128624fc4a28421012a049c1d480c8815b09b409780d48153023401e801900d6055c086815d02b6001c002805301d603dc0068117025603f40308023003a093c054801704e602b402c8942815b03dc02d80fb124e248c2108678815303dc07a85db0bc217742f585e50bbe05d411684a7082a07d40b388cd0389023600c806b02ba055c003800501ee2504492800d00c20344011805b0bc901ae0a58053800e00640a38101025200640a380070292014c08c8241000a00f407580f7021a) (ReplayFast.packedGroup 6 0x164018860f003e05c4308403192f203344ae401f81e603d430a801f0c1e186c4e989790616028c0e385c908f6101411e80a7065a0542016c00b000a00041118227000e03cc07a8031034e037c01b80dd00ae262c01d802d0006253c0668615003e105c08f86108077187c33e804b009e049c3234037800a0004113800b0062085c01b8006800702e41b381e301a2000c059808a806f0bc407980f5034e0c4c06e8395066a0f7416b82ff0aca0d940d681a5129d00ce0f582d68063002c00280010446089c06f80310002015c003403180020524004800d006600c400580050002088c10f8227000e03ac1b681e1025a116c08b8211003a063c01b4033801600140008227000e0f6c1ca4031801600140008227042e03cc004803300620bc4181831b063a003401e803f007625644b784f7019a187c209861a807b185c32080490bcd00ee079803f007600f44ad403b81e60d744b2817f134900c60028033001203cc0068030801700140008223043e001c07580f3077a0efc1e083bb00a200ec0cf800b001a002401981cf003a05a4018c031007e016400bc195002d00fe4aa89ad06ba268a005c001000e0ef41df83c1077601441e983d5000a088c1138217034e002c02d8165002d00ee002803f000e0eec19a80010032066c1de83bf0782014407980f5007608440d8820d08ba018408b8991131a263c02f805508fe2622030c149000100ee0008007077a0efc1e083bb00a20f4c0028223043e089c10b80eb003a00ec03081690016069a030c11700b6064c00b405b81e603d402c898a80770f040c1818f007501460028223043e03ac02881af003a055c020c041020101460028223043e03ac0cf814701fe082400e80418306063c00b403f800e0014000822701b900ce0f084628063185c33a804f0c81002e07980f513160014075816302da061c018894f001619f401680d103c60102005c0f301ea262c17d800b1309007e30f801f0c2900c606684f70c3e007e208861a80371a1c34484750cb500060198007003e00c400080f301ea00fc4a7898b02c6016c0b68283030e06040dc8051019a258405583ab13120324041802b077a006a02dc12f000900fe00f800101e603d4019898b000a00fc097816c807f001401f801f000203cc07a803302c6068c0dc81e3027e263c2b082bf061900fe00f800101e603d44c88033800a007c0b5816901d600cc00e81cf034500ce02e801f02d6001c018800102c6001407981df03c2034c0198245036a091c055806100c60134032805b007d01960668954809b03cc02680430d35018e078861280c303cc4b8895b135e0334028405b81e6013402d847f12ae05fc4d8405b81e6254c4d580b702a901364b4847f12d9010e4b7849312d5000600281a1000a068c00281af036603ac134801d000200e201fc661013a182a019c1a1000900b607980f5005900c600f826f000e0f04070803302da00c40ab803983060402019c00503be068a018c01f0196058c07980f500a2262a00fc007000a03ac07980f5003e00c40bd81a10346024c1218033078209ac00e80f902b2063407081df03c626444c4898b125e263c02c82e109260c0c18c8672806700140bd81a10486024c0d1801f015600cc0c5803902c100ce019800501e603d413681d903ba26444c5898f007b124c323806d0c3d00ce12180eb003a05640464031800e00140d181a1040e00c401980eb0296090c00e818b006e00ee1de8016806f0e5401b80168067068c1e0808701ba0c4c19a4031800a068c1358279003e001407980f5034609b40ec81dd034e26444c5898f0926187c331809d01821832014c02b00b2273200fc00501d6052c00a815702ba007c00e808d0052037401e8033072a0f541de803080670f7401b803180c6005a014c0ab04d6068a012c9c708fe270a00fc1af034100560ad81b30209004e07e81a0802304a4021400f803a055c0824007800a003c00a80ed002a01740078011000e00140758223028600740d780ff0256084c2ff800701d60014111801d001e00440a181af01fe04dc3258637044e03d400980610bd2030c303803100d224a200ac007002209a40758005001e005400e81af041201aa00ac2690366033c035400f804a00440b18007000a03ac0798033001e073c0ef81e1003a087c32e8015048e03543488079135e256c02880cd019602c44b84015800a001c01280eb0066003c0e7801d043e0682007c033004a007c0088007000a03ac07980f70ca200ec058861901c6096402e821f0286007431b81f300b614d429884c3043206fc51b800f0c9608d4014814f0352221c01780b50029003e0f9825901e603d41078211041a17fc346862900e21294090812300ce003c1f785e901021a2a01dc005034600141138009145d00ce0128011000e05b2012c011000a03cc07a822304de05ac138865d016218640d38691013a181c05e80791321007e00f85e902ee18dc0a28010803f001c01d868b02f205f431b8629004a057400f8060804b00440a1800501d600cc087816b004a0672019c00701e603d400f80610276049401c82130c96181c2ff8069128d0046321801102ea05cc345803b0bd10046321803f002217a4019804c80b707cc00280f701ea072c0e6807700e2112434085ff042a1a342268691078a039a019c643007e))) (q (q (ReplayFast.packedGroup 5 0x5c007800307aa00041c280050672068c1e183c5002609a40a582ef01ea016400f4017801e000c000800501d603d410f8223003a0044003800500020e1411180eb043e00740ab833907860f1c020401386720d841af81f0801f001407581b70016087c111800e801700140db81a0800703ac001815702b600740a280050446055c0008013000a002c0ec811680170e1400280f5000e007c19c833703460ddc0ed80bb013e07741b682af055a01641ff810c8007001400a8003000a03ac008801d0446041a001c001070a03ac07a8003000e0ce419b801706ee008400583190642040400280f5000203ac00f80250292060c0984025800a052c02c822301f1007e4e9838b12f1002e00b8a3f000203d4022800b13a224ec01582e1065200ba00bc001070a03d40038337004e0ec41a28045001624ec4e8897d129a271c17180b50c05002e07a838b12ee24ac23f8034800f001c4e5838b12e9001e1c3838912f9000e00080f513aa0e2c4bd4001800a03ac07a80070002089c10f8223001600b40188029015a007c0018025002e00740ab8033006e24e44e789c505c600ac0c9802e806f00cc01680050002002c113800706260252019c0050002002c113800707520e5200bc005002e0002012c03106260a8200fc02d000a0004111821f01d6004400e81af039e067a001c0050002087c003842d018a089c01480ad001600c407a8003003e009401a847f12fa0b840198602806b182c33880350c750096001801f005a001c0028001044e002c018821f085a031401480ad044603ac0ab801d035e0c4c150819f004a082c326867f08661a5a012c0f508fe0094171860312fa00ce05a894c80070004001802905e2085c07a893b126a00cc0994029800e00140008227001600c4016821f02ba0304022401f800e001400082270016000c216801f00520c4c06e839502720cd41ed8363021100a600f8005005a06bc105819e803f00140008227043e001c0058003006210b406282f10052007a017c6310216180a014c0f506260a844e1819905be10bc338401f800a0004113821f000e00bc056860901ea25dc05a894a800700140008223043e03ac001801d002f00b40d7819f0412051c07f400380c2002c0028001044e001c1ca80050002088c113800b01be00b40088157000e000c07d83a9074e005c07a8028800700b400280010446087c075801f003a055c001401f835e074c0cf40038002001411382230016037c00380dd0006015c00f8005005a0004111821f01d600440f0845b025a084400e401f800e001400082270016018402b822301be085c00b801e80630e9c1ca401f81ea) (ReplayFast.packedGroup 4 0x27c00581e10012003c02182f90c3e191c33e804907860c0c18e85ee802b00041c5800501e60004001800700220e1419c800b03be07041a7895b019a01ec2758553051a00344d24013800a002c0ef81c101e60004001800700220e1419c834f02c6003c009838b12b60be40a04013801600140ec81cf01d605a400e821f01e600040018007002206840da8385066e00640f080d5009a25c2008c15312e20e1c4b34009800e002c008816b00110046003800b00220f5407780f30002000c007805300b2004c004c00901b1004e13e81128023002406d400f935e0e2c4b5400b800e000c00080f301ea069c1c58990800f000c0008385000a03cc07a80b1001e001c02383390021001e002822700020e14057800b048a001c07580b1001e09ac00e800301e605a40ef81e102f602a40c680bd01de011c0068059135e00fc00d4007800e0012008c991070e261a005c11b0009001e11380928007000c00281af020608240cf4003800a03ac00180130016087c111801d00220324000838501ea0ebc003400b800a000c0058014800f0cdc0034015802a0222009c001070a001411380bd015d000e0008385000a03ac00180b1002a003c135801d02ae00e40bd400f94960012001c005001e000c00b8013002201740ec801507b1004e00080f5000e)) (q (ReplayFast.packedGroup 1 0x240cf81a3043e088c009800d022e083400e8191001e065c0118058802700140048149034500260798007000600544b88013000a000400883850672) (ReplayFast.packedGroup 0 0x25f8001070a001407580f30006001c00580110672)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17424 : (runProg 6 (evenMask 217) (s17424,get4 s17424 0) p17424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h7 h9 h37 h50 h51 h57 h67 h74 h85 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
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
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u71 := (R u7 Z300 7)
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
  have good : Claims4 f s17424 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z5867,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,(R u32 Z1430 32),(R Z2680 u114 114),Z4121⟩,⟨⟨(R u67 Z546 67),Z6288,(R u67 Z546 67),(R u67 Z546 67)⟩,(R u96 Z1648 96),Z3166,Z4673⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6664,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R (R (R Z2026 u71 71) u101 101) u119 119),Z3460,Z5394⟩,⟨⟨(R u96 Z1229 96),(R Z7440 u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2286 112),Z3761,Z5702⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5978,(R u67 Z174 67),(R u67 Z174 67)⟩,(R u85 Z1500 85),Z2841,Z4269⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6357,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3264,Z4846⟩,⟨⟨Z1010,Z6830,Z1010,Z1010⟩,(R u112 Z2070 112),Z3538,Z5500⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z7521 u125 125),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,(R u48 Z2363 48),Z3824,Z5743⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z6062,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1546 96),(R (R Z2993 u114 114) u121 121),Z4397⟩,⟨⟨Z706,Z6444,Z706,Z706⟩,Z1847,Z3326,Z5183⟩,⟨⟨Z1041,(R Z6987 u118 118),Z1041,Z1041⟩,Z2155,Z3616,Z5574⟩,⟨⟨Z1360,(R Z7587 u125 125),Z1360,Z1360⟩,(R u112 Z2431 112),Z3866,Z5809⟩⟩,⟨⟨⟨(R Z400 u71 71),(R (R Z6216 u74 74) u118 118),(R Z400 u71 71),(R Z400 u71 71)⟩,(R u96 Z1599 96),(R Z3050 u115 115),Z4545⟩,⟨⟨(R Z775 u71 71),(R Z6568 u125 125),(R Z775 u71 71),(R Z775 u71 71)⟩,(R u37 Z1934 37),Z3395,Z5337⟩,⟨⟨(R Z1147 u118 118),Z7398,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2228,Z3663,Z5679⟩,⟨Z1401,(R u112 Z2481 112),Z4005,Z5834⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5872,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u96 Z1444 96),Z2754,Z4177⟩,⟨⟨(R u67 Z558 67),Z6298,(R u67 Z558 67),(R u67 Z558 67)⟩,(R u96 Z1654 96),(R (R Z3206 u118 118) u125 125),Z4689⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z6680 u118 118),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,Z2030,Z3500,Z5413⟩,⟨⟨(R u96 Z1238 96),(R Z7496 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u37 Z2313 37),Z3765,Z5713⟩⟩,⟨⟨⟨Z186,(R Z6016 u119 119),Z186,Z186⟩,(R Z1515 u125 125),(R (R Z2888 u118 118) u119 119),Z4293⟩,⟨⟨Z660,Z6380,Z660,Z660⟩,Z1796,(R u112 (R u96 Z3300 96) 112),Z4900⟩,⟨⟨Z1016,(R Z6904 u74 74),Z1016,Z1016⟩,(R u112 Z2076 112),Z3559,Z5508⟩,⟨⟨Z1328,(R (R Z7557 u118 118) u119 119),Z1328,Z1328⟩,(R u112 Z2377 112),Z3830,Z5760⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z6088 u119 119),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u96 Z1559 96),Z2999,Z4445⟩,⟨⟨(R Z723 u74 74),Z6512,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1865,Z3335,Z5202⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),(R Z7204 u74 74),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,(R Z2184 u74 74),Z3632,Z5583⟩,⟨⟨Z1380,(R Z7601 u119 119),Z1380,Z1380⟩,(R u112 Z2435 112),Z3871,Z5816⟩⟩,⟨⟨⟨Z471,Z6234,Z471,Z471⟩,(R u96 Z1603 96),Z3074,Z4589⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6588 u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R Z1973 u101 101) u118 118),Z3425,Z5359⟩,⟨⟨(R u85 Z1175 85),(R Z7406 u118 118),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2236,Z3672,Z5684⟩,⟨Z1406,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z4029,Z5852⟩⟩⟩,⟨⟨⟨⟨Z158,Z5954,Z158,Z158⟩,(R u96 Z1452 96),Z2795,Z4197⟩,⟨⟨Z590,Z6324,Z590,Z590⟩,Z1712,Z3211,Z4705⟩,⟨⟨(R u67 Z968 67),(R Z6696 u119 119),(R u67 Z968 67),(R u67 Z968 67)⟩,(R u48 Z2044 48),Z3510,Z5453⟩,⟨⟨(R u96 Z1245 96),(R Z7500 u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2343 u101 101),Z3773,Z5728⟩⟩,⟨⟨⟨Z261,(R Z6034 u74 74),Z261,Z261⟩,(R u32 Z1522 32),Z2959,Z4333⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6408,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R (R Z1812 u97 97) u115 115),Z3317,Z5028⟩,⟨⟨Z1024,Z6948,Z1024,Z1024⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3574,Z5548⟩,⟨⟨Z1337,Z7564,Z1337,Z1337⟩,(R u112 Z2387 112),Z3854,Z5779⟩⟩,⟨⟨⟨(R u7 (R (R Z321 u3 3) u5 5) 7),(R Z6172 u74 74),(R u7 (R (R Z321 u3 3) u5 5) 7),(R u7 (R (R Z321 u3 3) u5 5) 7)⟩,(R u32 Z1574 32),Z3018,Z4493⟩,⟨⟨(R u7 Z741 7),Z6524,(R u7 Z741 7),(R u7 Z741 7)⟩,(R (R u37 (R Z1892 u33 33) 37) u53 53),Z3351,Z5274⟩,⟨⟨(R Z1117 u21 21),Z7309,(R Z1117 u21 21),(R Z1117 u21 21)⟩,Z2193,Z3645,Z5624⟩,⟨⟨Z1389,(R (R Z7626 u118 118) u125 125),Z1389,Z1389⟩,(R u112 Z2472 112),Z3878,Z5826⟩⟩,⟨⟨⟨Z518,Z6250,Z518,Z518⟩,(R u96 Z1607 96),Z3101,Z4613⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6632,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1977,Z3434,Z5369⟩,⟨⟨(R u32 Z1203 32),(R Z7410 u125 125),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2254 48),Z3701,Z5694⟩,⟨Z1411,Z2647,Z4053,Z5858⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5966,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1485,(R (R Z2808 u51 51) u53 53),Z4233⟩,⟨⟨(R Z617 u74 74),Z6340,(R Z617 u74 74),(R Z617 u74 74)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z3259 u119 119) u125 125),Z4725⟩,⟨⟨Z989,(R Z6712 u125 125),Z989,Z989⟩,(R u112 Z2058 112),Z3528,Z5484⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z7517 u118 118),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R (R Z2347 u101 101) u125 125),Z3816,Z5738⟩⟩,⟨⟨⟨Z287,Z6042,Z287,Z287⟩,(R u32 Z1532 32),(R (R Z2971 u50 50) u57 57),Z4353⟩,⟨⟨Z694,Z6428,Z694,Z694⟩,Z1822,Z3322,Z5157⟩,⟨⟨Z1031,Z6968,Z1031,Z1031⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3591,Z5561⟩,⟨⟨(R Z1354 u74 74),Z7582,(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u48 Z2411 48),Z3860,Z5788⟩⟩,⟨⟨⟨Z353,(R Z6190 u74 74),Z353,Z353⟩,(R u32 Z1578 32),(R (R Z3046 u115 115) u121 121),Z4521⟩,⟨⟨(R Z771 u71 71),(R Z6552 u118 118),(R Z771 u71 71),(R Z771 u71 71)⟩,Z1924,Z3385,Z5309⟩,⟨⟨(R u85 Z1124 85),Z7318,(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2205,Z3654,Z5661⟩,⟨⟨Z1397,(R Z7713 u118 118),Z1397,Z1397⟩,(R u112 Z2476 112),Z3981,Z5830⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z6270,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u96 Z1643 96),Z3121,Z4633⟩,⟨⟨Z883,Z6648,Z883,Z883⟩,(R u37 (R u7 Z1993 7) 37),Z3446,Z5381⟩,⟨⟨(R u32 Z1216 32),(R Z7419 u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2274 112),Z3756,Z5698⟩,⟨(R u32 Z1420 32),(R (R Z2675 u114 114) u115 115),Z4085,Z5863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5869,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u32 Z1431 32),Z2748,Z4153⟩,⟨⟨Z548,(R Z6292 u125 125),Z548,Z548⟩,(R u96 Z1649 96),Z3167,Z4677⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6668,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R (R (R Z2027 u71 71) u101 101) u119 119),Z3462,Z5396⟩,⟨⟨(R u96 Z1232 96),Z7490,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2287 112),Z3762,Z5704⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5986,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u85 Z1503 85),Z2864,Z4277⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6358,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u48 (R u32 Z3274 32) 48),Z4848⟩,⟨⟨Z1011,Z6833,Z1011,Z1011⟩,(R u112 Z2071 112),Z3539,Z5501⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z7535 u119 119),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R u48 Z2364 48),Z3826,Z5744⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6064,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1556 96),(R (R Z2994 u114 114) u121 121),Z4401⟩,⟨⟨(R Z718 u74 74),(R Z6448 u125 125),(R Z718 u74 74),(R Z718 u74 74)⟩,Z1848,Z3328,Z5189⟩,⟨⟨(R u85 Z1070 85),(R Z6988 u119 119),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2162,Z3617,Z5576⟩,⟨⟨Z1374,(R Z7592 u118 118),Z1374,Z1374⟩,(R u112 Z2432 112),Z3868,Z5813⟩⟩,⟨⟨⟨(R Z403 u71 71),(R (R Z6220 u74 74) u119 119),(R Z403 u71 71),(R Z403 u71 71)⟩,(R u96 Z1600 96),(R (R Z3051 u115 115) u121 121),Z4549⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6576,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1943,Z3397,Z5353⟩,⟨⟨Z1148,Z7400,Z1148,Z1148⟩,Z2229,Z3665,Z5681⟩,⟨Z1402,(R u112 Z2482 112),Z4013,Z5836⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z5914,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u96 Z1446 96),(R (R Z2756 u50 50) u53 53),Z4181⟩,⟨⟨(R Z561 u73 73),Z6300,(R Z561 u73 73),(R Z561 u73 73)⟩,(R u96 Z1656 96),(R Z3207 u125 125),Z4693⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z6684 u118 118),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u48 Z2038 48),Z3505,Z5414⟩,⟨⟨(R u96 Z1241 96),(R Z7497 u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u37 Z2315 37),Z3767,Z5724⟩⟩,⟨⟨⟨Z187,Z6020,Z187,Z187⟩,Z1519,(R (R Z2890 u118 118) u119 119),Z4301⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6392,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u67 Z1798 67),(R u112 (R u96 Z3306 96) 112),Z4903⟩,⟨⟨Z1017,Z6933,Z1017,Z1017⟩,Z2083,Z3560,Z5526⟩,⟨⟨Z1330,(R Z7559 u118 118),Z1330,Z1330⟩,(R u112 Z2378 112),Z3831,Z5764⟩⟩,⟨⟨⟨(R u7 Z309 7),Z6092,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u96 Z1560 96),Z3005,Z4449⟩,⟨⟨Z724,(R Z6516 u118 118),Z724,Z724⟩,Z1866,Z3337,Z5252⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z7222 u74 74) u118 118),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R Z2185 u74 74),Z3641,Z5585⟩,⟨⟨Z1381,(R Z7617 u125 125),Z1381,Z1381⟩,(R u112 Z2436 112),Z3874,Z5823⟩⟩,⟨⟨⟨Z472,Z6238,Z472,Z472⟩,(R u96 Z1604 96),Z3075,Z4593⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6592,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R Z1974 u101 101) u118 118),Z3427,Z5360⟩,⟨⟨(R u85 Z1185 85),(R Z7407 u119 119),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2237,Z3675,Z5685⟩,⟨Z1407,Z2628,Z4033,Z5853⟩⟩⟩,⟨⟨⟨⟨Z159,Z5956,Z159,Z159⟩,(R u96 Z1456 96),Z2796,Z4209⟩,⟨⟨Z591,Z6328,Z591,Z591⟩,Z1723,Z3222,Z4713⟩,⟨⟨(R u67 Z970 67),(R (R Z6700 u119 119) u125 125),(R u67 Z970 67),(R u67 Z970 67)⟩,(R u48 Z2045 48),Z3512,Z5476⟩,⟨⟨(R u96 Z1247 96),Z7512,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2344 u125 125),Z3774,Z5730⟩⟩,⟨⟨⟨Z262,(R Z6036 u74 74),Z262,Z262⟩,(R u32 Z1523 32),Z2962,Z4337⟩,⟨⟨Z671,Z6412,Z671,Z671⟩,Z1818,Z3318,Z5053⟩,⟨⟨Z1025,Z6960,Z1025,Z1025⟩,Z2110,Z3575,Z5551⟩,⟨⟨Z1338,Z7578,Z1338,Z1338⟩,(R u112 Z2388 112),Z3855,Z5784⟩⟩,⟨⟨⟨(R u7 (R (R Z322 u3 3) u5 5) 7),(R Z6174 u74 74),(R u7 (R (R Z322 u3 3) u5 5) 7),(R u7 (R (R Z322 u3 3) u5 5) 7)⟩,(R u32 Z1575 32),(R (R Z3025 u51 51) u57 57),Z4501⟩,⟨⟨(R u7 Z742 7),Z6528,(R u7 Z742 7),(R u7 Z742 7)⟩,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z3372,Z5277⟩,⟨⟨(R Z1119 u21 21),(R Z7315 u118 118),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2202,Z3647,Z5643⟩,⟨⟨Z1390,(R (R Z7629 u119 119) u125 125),Z1390,Z1390⟩,(R u112 Z2473 112),Z3881,Z5827⟩⟩,⟨⟨⟨Z519,Z6252,Z519,Z519⟩,(R u96 Z1608 96),Z3108,Z4617⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6636 u118 118),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u37 Z1989 37),Z3436,Z5370⟩,⟨⟨(R u32 Z1209 32),Z7412,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2259 48),Z3703,Z5695⟩,⟨Z1413,Z2648,Z4065,Z5859⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5968,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R Z1487 u21 21),(R (R Z2810 u51 51) u53 53),Z4237⟩,⟨⟨Z618,Z6344,Z618,Z618⟩,Z1749,(R Z3260 u125 125),Z4729⟩,⟨⟨Z992,(R Z6753 u74 74),Z992,Z992⟩,(R u112 Z2064 112),Z3531,Z5487⟩,⟨⟨Z1281,(R Z7518 u119 119),Z1281,Z1281⟩,(R u48 Z2359 48),Z3820,Z5739⟩⟩,⟨⟨⟨Z289,Z6050,Z289,Z289⟩,(R u32 Z1533 32),Z2985,Z4361⟩,⟨⟨Z695,(R Z6432 u118 118),Z695,Z695⟩,Z1832,Z3323,Z5164⟩,⟨⟨Z1036,(R Z6970 u125 125),Z1036,Z1036⟩,Z2136,Z3613,Z5563⟩,⟨⟨Z1355,(R Z7583 u118 118),Z1355,Z1355⟩,(R u112 Z2428 112),Z3861,Z5791⟩⟩,⟨⟨⟨(R u7 Z354 7),(R Z6200 u74 74),(R u7 Z354 7),(R u7 Z354 7)⟩,(R u32 Z1580 32),(R (R Z3047 u115 115) u121 121),Z4529⟩,⟨⟨(R Z772 u71 71),(R Z6556 u119 119),(R Z772 u71 71),(R Z772 u71 71)⟩,(R u37 Z1929 37),Z3388,Z5312⟩,⟨⟨(R u85 Z1126 85),(R Z7319 u125 125),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2208,Z3656,Z5668⟩,⟨⟨Z1398,(R Z7714 u119 119),Z1398,Z1398⟩,(R u112 Z2477 112),Z3993,Z5831⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z6272,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u96 Z1644 96),(R (R Z3130 u53 53) u57 57),Z4641⟩,⟨⟨(R Z904 u2 2),(R Z6652 u125 125),(R Z904 u2 2),(R Z904 u2 2)⟩,(R u7 Z1996 7),Z3447,Z5389⟩,⟨⟨(R u32 Z1218 32),Z7420,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2280 112),Z3758,Z5699⟩,⟨(R u32 Z1424 32),(R (R Z2676 u114 114) u115 115),Z4089,Z5864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5870,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u32 Z1432 32),Z2749,Z4157⟩,⟨⟨(R u67 Z555 67),Z6294,(R u67 Z555 67),(R u67 Z555 67)⟩,(R u96 Z1651 96),Z3181,Z4681⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6672 u125 125),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R (R Z2028 u71 71) u119 119),Z3465,Z5408⟩,⟨⟨(R u96 Z1235 96),Z7492,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2295,Z3763,Z5706⟩⟩,⟨⟨⟨(R u67 Z177 67),Z6008,(R u67 Z177 67),(R u67 Z177 67)⟩,(R u85 Z1506 85),Z2865,Z4281⟩,⟨⟨Z647,Z6359,Z647,Z647⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u48 (R u32 Z3283 32) 48),Z4865⟩,⟨⟨Z1014,(R Z6834 u118 118),Z1014,Z1014⟩,(R u112 Z2073 112),Z3540,Z5503⟩,⟨⟨Z1307,(R Z7538 u125 125),Z1307,Z1307⟩,(R u112 Z2375 112),Z3827,Z5747⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z6076,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1557 96),(R (R Z2997 u114 114) u121 121),Z4405⟩,⟨⟨(R Z720 u74 74),Z6500,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1854,Z3331,Z5192⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),(R Z6991 u125 125),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,Z2167,Z3618,Z5577⟩,⟨⟨Z1375,Z7594,Z1375,Z1375⟩,(R u112 Z2433 112),Z3869,Z5814⟩⟩,⟨⟨⟨(R Z404 u71 71),(R Z6224 u74 74),(R Z404 u71 71),(R Z404 u71 71)⟩,(R u96 Z1601 96),Z3052,Z4553⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6580,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1950,Z3399,Z5355⟩,⟨⟨(R u7 Z1167 7),Z7402,(R u7 Z1167 7),(R u7 Z1167 7)⟩,Z2230,Z3666,Z5682⟩,⟨Z1403,(R u112 Z2484 112),Z4017,Z5837⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z5934 u118 118),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u96 Z1450 96),(R (R Z2757 u50 50) u53 53),Z4185⟩,⟨⟨Z567,Z6312,Z567,Z567⟩,(R u96 Z1657 96),(R (R Z3208 u118 118) u125 125),Z4697⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z6688 u118 118) u125 125),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u48 Z2039 48),Z3506,Z5416⟩,⟨⟨(R u96 Z1242 96),Z7498,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2334,Z3769,Z5726⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6024,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u32 Z1520 32),Z2946,Z4313⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6396,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u67 Z1800 67),(R u112 (R u96 Z3309 96) 112),Z4921⟩,⟨⟨Z1019,Z6935,Z1019,Z1019⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3564,Z5529⟩,⟨⟨Z1333,(R Z7562 u119 119),Z1333,Z1333⟩,(R u112 Z2385 112),Z3842,Z5765⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z6100 u125 125),(R u7 Z310 7),(R u7 Z310 7)⟩,(R u96 Z1561 96),Z3006,Z4461⟩,⟨⟨(R u7 Z735 7),(R Z6517 u119 119),(R u7 Z735 7),(R u7 Z735 7)⟩,Z1869,Z3339,Z5255⟩,⟨⟨Z1095,(R (R Z7226 u74 74) u125 125),Z1095,Z1095⟩,(R Z2188 u74 74),Z3642,Z5586⟩,⟨⟨Z1382,(R (R Z7623 u118 118) u119 119),Z1382,Z1382⟩,(R u112 Z2437 112),Z3875,Z5824⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z6242,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,(R u96 Z1605 96),Z3077,Z4601⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6596,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R Z1975 u101 101) u118 118),Z3430,Z5362⟩,⟨⟨(R (R Z1199 u71 71) u119 119),Z7408,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,Z2240,Z3677,Z5686⟩,⟨Z1408,Z2645,Z4041,Z5855⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z5962 u74 74),Z160,Z160⟩,(R u96 Z1458 96),Z2797,Z4221⟩,⟨⟨(R Z614 u74 74),(R Z6332 u118 118),(R Z614 u74 74),(R Z614 u74 74)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3223,Z4717⟩,⟨⟨(R u67 Z979 67),Z6704,(R u67 Z979 67),(R u67 Z979 67)⟩,(R u48 Z2047 48),Z3515,Z5480⟩,⟨⟨Z1254,Z7513,Z1254,Z1254⟩,(R (R Z2345 u101 101) u125 125),Z3794,Z5731⟩⟩,⟨⟨⟨Z267,Z6038,Z267,Z267⟩,(R u32 Z1530 32),(R (R Z2967 u50 50) u57 57),Z4345⟩,⟨⟨Z676,Z6416,Z676,Z676⟩,Z1820,Z3319,Z5056⟩,⟨⟨Z1028,(R Z6966 u118 118),Z1028,Z1028⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3577,Z5558⟩,⟨⟨Z1340,Z7579,Z1340,Z1340⟩,(R u112 Z2389 112),Z3858,Z5785⟩⟩,⟨⟨⟨(R u7 (R (R Z323 u3 3) u5 5) 7),(R Z6178 u74 74),(R u7 (R (R Z323 u3 3) u5 5) 7),(R u7 (R (R Z323 u3 3) u5 5) 7)⟩,(R u32 Z1576 32),Z3035,Z4505⟩,⟨⟨Z743,(R Z6532 u125 125),Z743,Z743⟩,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z3382,Z5284⟩,⟨⟨Z1121,(R Z7316 u119 119),Z1121,Z1121⟩,Z2203,Z3649,Z5649⟩,⟨⟨Z1394,(R Z7631 u125 125),Z1394,Z1394⟩,(R u112 Z2474 112),Z3973,Z5828⟩⟩,⟨⟨⟨Z522,Z6260,Z522,Z522⟩,(R u32 Z1633 32),Z3109,Z4625⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6640 u119 119),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u37 (R u7 Z1990 7) 37),Z3437,Z5374⟩,⟨⟨(R u32 Z1210 32),Z7416,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2261 48),Z3704,Z5696⟩,⟨(R u32 Z1414 32),(R (R Z2651 u50 50) u51 51),Z4077,Z5860⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z5970,(R u67 Z172 67),(R u67 Z172 67)⟩,(R Z1488 u21 21),(R (R Z2813 u51 51) u53 53),Z4245⟩,⟨⟨Z621,(R Z6348 u125 125),Z621,Z621⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z3261 u119 119) u125 125),Z4793⟩,⟨⟨Z993,Z6795,Z993,Z993⟩,(R u112 Z2065 112),Z3533,Z5494⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z7519,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R u48 Z2360 48),Z3821,Z5741⟩⟩,⟨⟨⟨Z293,Z6058,Z293,Z293⟩,(R u32 Z1534 32),Z2988,Z4377⟩,⟨⟨Z697,(R Z6436 u119 119),Z697,Z697⟩,Z1834,Z3324,Z5171⟩,⟨⟨Z1037,Z6982,Z1037,Z1037⟩,Z2145,Z3614,Z5565⟩,⟨⟨(R Z1356 u74 74),(R Z7584 u119 119),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u112 Z2429 112),Z3862,Z5795⟩⟩,⟨⟨⟨Z379,(R Z6208 u74 74),Z379,Z379⟩,(R u32 Z1581 32),(R Z3048 u121 121),Z4533⟩,⟨⟨Z773,Z6560,Z773,Z773⟩,(R u37 Z1930 37),Z3393,Z5330⟩,⟨⟨(R u85 Z1127 85),(R Z7328 u119 119),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2209,Z3660,Z5669⟩,⟨⟨Z1399,(R (R Z7723 u118 118) u119 119),Z1399,Z1399⟩,(R u112 Z2478 112),Z3997,Z5832⟩⟩,⟨⟨⟨(R u67 Z543 67),(R Z6276 u118 118),(R u67 Z543 67),(R u67 Z543 67)⟩,(R u96 Z1645 96),(R (R Z3131 u53 53) u57 57),Z4645⟩,⟨⟨Z920,(R Z6656 u118 118),Z920,Z920⟩,(R (R Z2024 u101 101) u119 119),Z3452,Z5391⟩,⟨⟨(R u32 Z1219 32),(R Z7422 u125 125),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2281 112),Z3759,Z5700⟩,⟨(R u32 Z1425 32),(R (R Z2677 u114 114) u115 115),Z4093,Z5865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z5871,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u96 Z1440 96),Z2750,Z4169⟩,⟨⟨Z557,Z6295,Z557,Z557⟩,(R u96 Z1652 96),Z3184,Z4685⟩,⟨⟨Z936,(R (R Z6676 u118 118) u119 119),Z936,Z936⟩,(R (R (R Z2029 u71 71) u101 101) u119 119),Z3496,Z5409⟩,⟨⟨(R u96 Z1236 96),Z7494,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u37 Z2312 37),Z3764,Z5707⟩⟩,⟨⟨⟨Z185,(R Z6012 u118 118),Z185,Z185⟩,(R u85 Z1509 85),Z2866,Z4289⟩,⟨⟨Z654,Z6360,Z654,Z654⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R u48 (R u32 Z3284 32) 48),Z4875⟩,⟨⟨Z1015,(R Z6835 u119 119),Z1015,Z1015⟩,(R u112 Z2074 112),Z3555,Z5505⟩,⟨⟨Z1315,(R Z7551 u125 125),Z1315,Z1315⟩,(R u112 Z2376 112),Z3828,Z5749⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6084 u118 118),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1558 96),(R Z2998 u114 114),Z4417⟩,⟨⟨Z721,Z6508,Z721,Z721⟩,Z1860,Z3333,Z5198⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R Z7202 u74 74),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,Z2170,Z3620,Z5581⟩,⟨⟨Z1376,(R Z7596 u125 125),Z1376,Z1376⟩,(R u112 Z2434 112),Z3870,Z5815⟩⟩,⟨⟨⟨Z405,(R Z6228 u74 74),Z405,Z405⟩,(R u96 Z1602 96),Z3054,Z4569⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6584 u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z1971 u101 101) u118 118),Z3412,Z5357⟩,⟨⟨(R Z1170 u21 21),Z7404,(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2231,Z3668,Z5683⟩,⟨Z1404,(R u112 Z2487 112),Z4025,Z5849⟩⟩⟩,⟨⟨⟨⟨Z141,Z5942,Z141,Z141⟩,(R u96 Z1451 96),(R (R Z2759 u50 50) u53 53),Z4193⟩,⟨⟨Z588,Z6316,Z588,Z588⟩,(R u96 Z1658 96),(R Z3210 u118 118),Z4701⟩,⟨⟨Z967,(R Z6692 u119 119),Z967,Z967⟩,(R u48 Z2041 48),Z3508,Z5417⟩,⟨⟨(R u96 Z1244 96),Z7499,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R (R Z2342 u101 101) u125 125),Z3771,Z5727⟩⟩,⟨⟨⟨Z247,(R Z6028 u125 125),Z247,Z247⟩,(R u32 Z1521 32),Z2958,Z4325⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6406,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u67 Z1809 67),(R u112 (R u96 Z3310 96) 112),Z5001⟩,⟨⟨Z1022,Z6946,Z1022,Z1022⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3572,Z5547⟩,⟨⟨Z1335,(R (R Z7563 u119 119) u125 125),Z1335,Z1335⟩,(R u112 Z2386 112),Z3847,Z5767⟩⟩,⟨⟨⟨(R u7 Z320 7),(R Z6170 u74 74),(R u7 Z320 7),(R u7 Z320 7)⟩,Z1572,Z3009,Z4481⟩,⟨⟨(R u7 Z739 7),(R Z6520 u119 119),(R u7 Z739 7),(R u7 Z739 7)⟩,Z1870,Z3341,Z5257⟩,⟨⟨(R Z1116 u21 21),Z7307,(R Z1116 u21 21),(R Z1116 u21 21)⟩,Z2189,Z3644,Z5597⟩,⟨⟨Z1388,(R Z7624 u118 118),Z1388,Z1388⟩,(R u48 Z2471 48),Z3877,Z5825⟩⟩,⟨⟨⟨Z512,Z6244,Z512,Z512⟩,(R u96 Z1606 96),Z3078,Z4605⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6600 u125 125),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R Z1976 u118 118),Z3433,Z5363⟩,⟨⟨Z1201,Z7409,Z1201,Z1201⟩,(R u48 Z2248 48),Z3699,Z5692⟩,⟨Z1409,Z2646,Z4045,Z5856⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z5964 u74 74),Z161,Z161⟩,Z1466,Z2807,Z4229⟩,⟨⟨Z616,(R Z6336 u119 119),Z616,Z616⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3225,Z4721⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6708 u125 125),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u48 Z2050 48),Z3527,Z5482⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z7515,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R (R Z2346 u101 101) u125 125),Z3810,Z5734⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6040,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u32 Z1531 32),(R (R Z2968 u50 50) u57 57),Z4349⟩,⟨⟨Z689,Z6424,Z689,Z689⟩,Z1821,Z3320,Z5137⟩,⟨⟨Z1029,(R Z6967 u119 119),Z1029,Z1029⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3589,Z5560⟩,⟨⟨Z1342,Z7581,Z1342,Z1342⟩,(R u112 Z2390 112),Z3859,Z5787⟩⟩,⟨⟨⟨(R u7 (R (R Z326 u3 3) u5 5) 7),(R Z6182 u74 74),(R u7 (R (R Z326 u3 3) u5 5) 7),(R u7 (R (R Z326 u3 3) u5 5) 7)⟩,(R u32 Z1577 32),Z3044,Z4509⟩,⟨⟨Z747,Z6548,Z747,Z747⟩,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z3384,Z5303⟩,⟨⟨(R u85 Z1122 85),Z7317,(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2204,Z3651,Z5658⟩,⟨⟨Z1395,(R Z7701 u119 119),Z1395,Z1395⟩,(R u112 Z2475 112),Z3977,Z5829⟩⟩,⟨⟨⟨Z531,Z6268,Z531,Z531⟩,(R u32 Z1642 32),Z3115,Z4629⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6644,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u37 Z1991 37),Z3443,Z5377⟩,⟨⟨(R u32 Z1215 32),(R Z7418 u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2269 112),Z3708,Z5697⟩,⟨(R u32 Z1418 32),(R (R Z2652 u50 50) u51 51),Z4081,Z5862⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z5974,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u85 Z1497 85),Z2840,Z4249⟩,⟨⟨Z622,Z6350,Z622,Z622⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z3262 u119 119),Z4843⟩,⟨⟨Z999,Z6807,Z999,Z999⟩,(R u112 Z2067 112),Z3536,Z5499⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z7520,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,(R u48 Z2362 48),Z3823,Z5742⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6060,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u32 Z1535 32),Z2991,Z4389⟩,⟨⟨Z705,Z6440,Z705,Z705⟩,Z1844,Z3325,Z5179⟩,⟨⟨Z1040,Z6986,Z1040,Z1040⟩,Z2154,Z3615,Z5572⟩,⟨⟨(R Z1359 u74 74),Z7585,(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2430 112),Z3863,Z5807⟩⟩,⟨⟨⟨Z398,(R Z6212 u74 74),Z398,Z398⟩,(R u32 Z1582 32),(R (R Z3049 u115 115) u121 121),Z4537⟩,⟨⟨(R Z774 u71 71),Z6564,(R Z774 u71 71),(R Z774 u71 71)⟩,(R u37 Z1931 37),Z3394,Z5336⟩,⟨⟨(R u85 Z1129 85),(R Z7348 u118 118),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2227,Z3661,Z5671⟩,⟨⟨Z1400,(R (R Z7729 u119 119) u125 125),Z1400,Z1400⟩,(R u112 Z2479 112),Z4001,Z5833⟩⟩,⟨⟨⟨Z544,(R Z6280 u119 119),Z544,Z544⟩,(R u96 Z1647 96),Z3163,Z4665⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6660 u119 119),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R (R Z2025 u71 71) u101 101),Z3456,Z5393⟩,⟨⟨(R u32 Z1221 32),(R Z7439 u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2285 112),Z3760,Z5701⟩,⟨(R u32 Z1426 32),(R (R Z2678 u114 114) u115 115),Z4101,Z5866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17424 ok17424)
