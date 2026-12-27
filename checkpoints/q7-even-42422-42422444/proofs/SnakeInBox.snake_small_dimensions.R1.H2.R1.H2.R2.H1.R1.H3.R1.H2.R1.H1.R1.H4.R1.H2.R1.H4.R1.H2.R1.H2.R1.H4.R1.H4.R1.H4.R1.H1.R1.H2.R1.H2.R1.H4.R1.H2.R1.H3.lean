import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s32628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963853892469833752) (lf 57349) (lf 57349)) (node (lf 1008894837821472912) (lf 116553870114844) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57730333810761) (lf 918834384642457654) (lf 57730333810761) (lf 57730333810761)) (node (lf 1630363545429098570) (lf 7010483400919983849484) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 756683911430455428) (lf 981884783653765174) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128457) (lf 1026943867054456860) (lf 57727649128457) (lf 57727649128457)) (node (lf 101553901283135817486237712) (lf 1117004865827602504) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147479) (lf 7305604289999667413014) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 954846689523630104) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849705) (lf 9150539916047970631720) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526426882073) (lf 9150593983432754987092) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195163) (lf 7305766428382346068006) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233353) (lf 1008889885857742872) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564849) (lf 1080963973643681844) (lf 1564849) (lf 1564849)) (node (lf 1144034166482518174) (lf 7969714090555602108424) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3178833))) (node (node (node (lf 1335429) (lf 119856096296988) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 1053942375476805660) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410282221763) (lf 8633995060882726027318) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503521126143666798638) (lf 882782499758440460) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 79174300680324) (lf 117657073008712) (lf 79174300680324) (lf 79174300680324)) (node (lf 90068884478223274941366282) (lf 1026913080728453160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1026940568519524424) (lf 6107619411) (lf 6107619411)) (node (lf 8121147481) (lf 7969786155846221561878) (lf 8121147481) (lf 8121147481))) (node (node (lf 46732801155093) (lf 7895963151853741735960) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 9150666016837537234984) (lf 1499191) (lf 1499191)) (node (lf 136903762043033) (lf 9150611998930776129622) (lf 136903762043033) (lf 136903762043033)) (node (lf 3162411) (lf 7969930297422576746566) (lf 3162411) (lf 3162411))) (node (node (lf 972865490711117960) (lf 9150539907251877609496) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14161633475) (lf 125351037042740) (lf 14161633475) (lf 14161633475)) (node (lf 1925347) (lf 7305703361494888349704) (lf 1925347) (lf 1925347)) (lf 3178857))) (node (node (node (lf 2483134469) (lf 1116985075625295912) (lf 2483134469) (lf 2483134469)) (node (lf 10846892702916925472774) (lf 128649974579228) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12248998395249496195084) (lf 8265123229802647207990) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718415) (lf 7010456383720266088468) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433745) (lf 1080980468130512980) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 819747495990444072) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 8634031101774372962380) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 720660609754202138) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 1080947480969183256) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220062870) (lf 1144014369366392876) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794715) (lf 9150612004428334268512) (lf 794715) (lf 794715)) (lf 3391797)) (node (node (lf 1946378261) (lf 9371972893730832941080) (lf 1946378261) (lf 1946378261)) (node (lf 125908377182341) (lf 1026937269984591924) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369535652) (lf 5682263784414951669772) (lf 15369535652) (lf 15369535652)) (lf 3457393))) (node (node (node (lf 1122439) (lf 116557561364532) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 1026937269984591900) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 136347495497786) (lf 7449731143) (lf 7449731143)) (node (lf 132507124760752) (lf 738671709728833556) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5435957257) (lf 1117015861950873696) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 1008898681950765096) (lf 16040452267) (lf 16040452267)) (node (lf 14430134471) (lf 9150639015030982262860) (lf 14430134471) (lf 14430134471)) (node (lf 3260685) (lf 7305676355290286866468) (lf 3260685) (lf 3260685))) (node (node (lf 7896026205551489900678) (lf 819738699897421848) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1414164371814629418) (lf 1117012562409111596) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17114603735) (lf 7453151213295266594824) (lf 17114603735) (lf 17114603735)) (lf 3277119)) (node (node (lf 12819095707) (lf 3490021404) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 1117012562409111604) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454227497) (lf 6272568601973985820684) (lf 62129454227497) (lf 62129454227497)) (lf 3408255)))) (node (node (node (node (lf 548869) (lf 1116976279532273688) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 125351036878876) (lf 2886000675) (lf 2886000675)) (node (lf 99135754491495030974873608) (lf 918834384642572342) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 131407411962059) (lf 7969732107153134878732) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 221195) (lf 1053942377691824182) (lf 221195) (lf 221195)) (node (lf 97318121824393) (lf 1144037459110920220) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353743) (lf 1026937269984591944) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986667575) (lf 720658410730946582) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 1026904284635299864) (lf 10403094675) (lf 10403094675)) (node (lf 132503030800529) (lf 9150548923247225389096) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526426865737) (lf 9371972926716181774420) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211553) (lf 7969786166841337839658) (lf 3211553) (lf 3211553))) (node (node (lf 88520954929289) (lf 1143997876692123672) (lf 88520954929289) (lf 88520954929289)) (node (lf 12752126112) (lf 116553870164020) (lf 12752126112) (lf 12752126112)) (node (lf 1585320401054597152) (lf 6493992579054663139336) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359063))) (node (node (node (lf 1204363) (lf 136347495137287) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 116553870163996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314768067) (lf 7896161326730020814902) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090831) (lf 6124994653782087483412) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 253969) (lf 128652189450312) (lf 253969) (lf 253969)) (node (lf 1053937981793255562) (lf 92362869473320) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 1053965465221333064) (lf 14295916691) (lf 14295916691)) (node (lf 16712122584) (lf 7674728322658879438870) (lf 16712122584) (lf 16712122584))) (node (node (lf 83418980840616371656237060) (lf 8633832914803465977880) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638307581975) (lf 123151745187884) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930329) (lf 9372062999808240975958) (lf 136904298930329) (lf 136904298930329)) (lf 3326251)) (node (node (lf 85231410240267290920763402) (lf 8855401009271242670104) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530236715075) (lf 139646433034292) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772442787) (lf 7969876220142187741192) (lf 15772442787) (lf 15772442787)) (lf 3359083))) (node (node (node (lf 11074084997) (lf 9328721964) (lf 11074084997) (lf 11074084997)) (node (lf 96218610196643) (lf 954875276826345500) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724033677) (lf 9150566945342316298294) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 8781343814799604269076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695883) (lf 981902375839809622) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 8043600163634562908200) (lf 3154468903) (lf 3154468903)) (node (lf 972894631594852500) (lf 8043744298613848326220) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3318163) (lf 7969741122048971030554) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279848181766) (lf 83566776451096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691323417) (lf 136347495497772) (lf 3691323417) (lf 3691323417)) (node (lf 794709) (lf 9150639028225121796196) (lf 794709) (lf 794709)) (lf 3178809)) (node (node (lf 1302559) (lf 92361929850908) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 1144030862041055284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847495) (lf 6272559594774731063308) (lf 16577847495) (lf 16577847495)) (lf 3252619))) (node (node (node (lf 1122313) (lf 123154631229492) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 1144030862041055260) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040730831) (lf 1117009263874179130) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 7305676346494193844244) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 1080992562758418538) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 1116985074618269736) (lf 1450033) (lf 1450033)) (node (lf 14430036119) (lf 8634040113371674230868) (lf 14430036119) (lf 14430036119)) (node (lf 3244303) (lf 7305703376888051138596) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 8043600154838469885976) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705591) (lf 1117015860944044076) (lf 69823216705591) (lf 69823216705591)) (node (lf 14698602703) (lf 5682272789415183171592) (lf 14698602703) (lf 14698602703)) (lf 3195205)) (node (node (lf 1564831) (lf 116553870049308) (lf 1564831) (lf 1564831)) (node (lf 48933703852103) (lf 1080987063388209204) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642313) (lf 7969669056758351577100) (lf 66528037642313) (lf 66528037642313)) (lf 83571943637016)))) (node (node (node (node (lf 548875) (lf 9328558108) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 139646432870428) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1008906378532159542) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857656139978) (lf 7453250294686092181516) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1269899) (lf 116557561364538) (lf 1269899) (lf 1269899)) (node (lf 792726454291169416) (lf 1144039658134208540) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353681) (lf 1144030862041055304) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130743) (lf 738672809240461334) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 1143997876691763224) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 8412724196293774934056) (lf 3691421747) (lf 3691421747)) (node (lf 53332287234073) (lf 9372062998708729348180) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326241) (lf 7969876242132420296752) (lf 3326241) (lf 3326241))) (node (node (lf 119307817394325) (lf 8412634115505134338072) (lf 119307817394325) (lf 119307817394325)) (node (lf 5033746499) (lf 131948912001076) (lf 5033746499) (lf 5033746499)) (node (lf 123709622460577) (lf 738665112659066888) (lf 123709622460577) (lf 123709622460577)) (lf 3318163))) (node (node (node (lf 1597587) (lf 92368305225768) (lf 1597587) (lf 1597587)) (node (lf 92370051022980) (lf 128649974464540) (lf 92370051022980) (lf 92370051022980)) (node (lf 8634058124478159274122) (lf 8634031089679745056822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 7453160227091591118868) (lf 16175194287) (lf 16175194287))) (node (node (lf 647179) (lf 981896878281670732) (lf 647179) (lf 647179)) (node (lf 26941055131661) (lf 963862685005807656) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 1080989262411497544) (lf 14698569923) (lf 14698569923)) (node (lf 210015244697710) (lf 909809595080851478) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 954846693886673028) (lf 83566373732376) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642742935) (lf 139646432870444) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454554264) (lf 9371954915616207143002) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3522861)) (node (node (lf 86871821664394) (lf 8412697165899917639704) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042086981) (lf 1026932871938015284) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 7969885227341442498568) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506539))) (node (node (node (lf 13221601413) (lf 131950724382764) (lf 13221601413) (lf 13221601413)) (node (lf 11745435815) (lf 1026932871938015260) (lf 11745435815) (lf 11745435815)) (node (lf 112713499443340) (lf 8855446061760190873654) (lf 112713499443340) (lf 112713499443340)) (node (lf 1657386792662138960) (lf 7305631310497920057364) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1695903) (lf 1053962168901124186) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 8855256902879259574312) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 8412697194487219961932) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 972862188887408666) (lf 3211529) (lf 3211529))) (node (node (lf 100615985504407) (lf 963853888912785432) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120606761) (lf 1080976068271767596) (lf 8120606761) (lf 8120606761)) (node (lf 696349) (lf 5460866824533992112136) (lf 696349) (lf 696349)) (lf 3309881)) (node (node (lf 2080595991) (lf 954855485616750620) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 1053959967663112244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135255903977670) (lf 7305577262904345001996) (lf 135255903977670) (lf 135255903977670)) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 136348502523956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670245) (lf 1053959967663112220) (lf 3288670245) (lf 3288670245)) (node (lf 1695943) (lf 1117015860944044090) (lf 1695943) (lf 1695943)) (node (lf 2023635) (lf 7969885233938512265236) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 1144050654123114616) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672337) (lf 8412634124301227360296) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348821) (lf 8265123246295321624660) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 7969876235535350530084) (lf 3195157) (lf 3195157))) (node (node (lf 1677910025) (lf 8855256894083166552088) (lf 1677910025) (lf 1677910025)) (node (lf 11732696719070564040734) (lf 100060390408244) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 17114554527) (lf 7453160220494521352200) (lf 17114554527) (lf 17114554527)) (lf 3260743)) (node (node (lf 10625756950164884619280) (lf 128649974349852) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166964745) (lf 1080989262411497524) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860028488) (lf 6272586616372495335436) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 83572212203544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328721948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 963870381587218460) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 7822338321638029361206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 7969786150348663422988) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 42334217805837) (lf 136348770959418) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 92362466754600) (lf 1400875) (lf 1400875)) (node (lf 1080987069898670224) (lf 1080981565829988424) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023639) (lf 7969759134248457289750) (lf 2023639) (lf 2023639))) (node (node (lf 7748434236364146507923) (lf 756688304174596120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8855464068462118993960) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509781) (lf 9150593984532266614870) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227943) (lf 7969885260326791331908) (lf 3227943) (lf 3227943))) (node (node (lf 7969714099905612644488) (lf 8043735262827291246616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15235326147) (lf 116553870278708) (lf 15235326147) (lf 15235326147)) (node (lf 1876195) (lf 6494019600652427411464) (lf 1876195) (lf 1876195)) (lf 3391845))) (node (node (node (lf 872488965) (lf 1008898684568207400) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 117653516124188) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 8043744286519220420662) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 6051225691885624573972) (lf 16040943823) (lf 16040943823))) (node (node (lf 81605370723245044590002182) (lf 981901276328181844) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458380) (lf 1053934678895394856) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5973385237) (lf 1144050653250650184) (lf 5973385237) (lf 5973385237)) (node (lf 140204310388927) (lf 6272613645666841002010) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 116558434312324) (lf 963853888912719896) (lf 116558434312324) (lf 116558434312324)) (node (lf 855784546461073558) (lf 1008906378532012076) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14698569883) (lf 9150666044325327929434) (lf 14698569883) (lf 14698569883)) (lf 3260721)) (node (node (lf 18143888236565) (lf 9150593950447406153752) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 1144026463994478644) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369781444) (lf 7969930263337716285448) (lf 15369781444) (lf 15369781444)) (lf 3309935))) (node (node (node (lf 73735) (lf 9328607284) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 1144026463994478620) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436465223) (lf 9150611981338590085174) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 6272631656766815633428) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731789) (lf 1026943869403299936) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 1116985074618155048) (lf 12819243183) (lf 12819243183)) (node (lf 14564384967) (lf 9150593979034708475980) (lf 14564384967) (lf 14564384967)) (node (lf 3326217) (lf 972865487422292000) (lf 3326217) (lf 3326217))) (node (node (lf 118209782210711) (lf 1053925882802372632) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511308763640348606488) (lf 1080980466318344236) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 15101288655) (lf 5534689829625983565832) (lf 15101288655) (lf 15101288655)) (lf 3473723)) (node (node (lf 10805829783) (lf 1053934678895296540) (lf 10805829783) (lf 10805829783)) (node (lf 12027664488512300269574) (lf 1008926169741606964) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135255903748262) (lf 666609717644263436) (lf 135255903748262) (lf 135255903748262)) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 100064886734902) (lf 92919001325701) (lf 92919001325701)) (node (lf 7046766629) (lf 1026940568519524380) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412361) (lf 981896874993221704) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 6125012669280108625942) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 819738698689249304) (lf 14027071633) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 8265096200508301541416) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348809) (lf 9371927890719907987540) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 972867686445547556) (lf 3227927) (lf 3227927))) (node (node (lf 2214797333) (lf 918817891968155672) (lf 2214797333) (lf 2214797333)) (node (lf 17114325175) (lf 981884780365135924) (lf 17114325175) (lf 17114325175)) (node (lf 1008926177661403294) (lf 5903651732698609958920) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3162443)) (node (node (lf 10805780625) (lf 100059182432284) (lf 10805780625) (lf 10805780625)) (node (lf 44535120437257) (lf 1117021358502264884) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605859799080) (lf 7674539165976971395084) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 819738704393715736))))) (node (node (node (node (node (lf 90117) (lf 981868290979348504) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 117653515960348) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 1008906378532044854) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098538) (lf 7305631306099873546252) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 756688309476966532) (lf 1008906381149601846) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7046766601) (lf 1053965465221333020) (lf 7046766601) (lf 7046766601)) (node (lf 101553901350691461298454544) (lf 963886874261880904) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147447) (lf 7969687076654419230742) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 963853888912588824) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 9371900844932887904296) (lf 16174686383) (lf 16174686383)) (node (lf 53332287332425) (lf 9371954912317672259668) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 7453340380972290916390) (lf 3277083) (lf 3277083))) (node (node (lf 5972959257) (lf 1026904284635660312) (lf 5972959257) (lf 5972959257)) (node (lf 1564833) (lf 1116992771199516724) (lf 1564833) (lf 1564833)) (node (lf 1843297) (lf 720650714149552136) (lf 1843297) (lf 1843297)) (lf 3244369))) (node (node (node (lf 1597573) (lf 123154631229468) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 1080963973643681820) (lf 55528894308389) (lf 55528894308389)) (node (lf 129206375243971) (lf 8855355989767643299894) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503584177088541343790) (lf 972854492306014220) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 918813498284261508) (lf 119856096297032) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90068884532267569981440010) (lf 1116985074618040360) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 1080983764853276744) (lf 14430150867) (lf 14430150867)) (node (lf 8121032793) (lf 792716004769005590) (lf 8121032793) (lf 8121032793))) (node (node (lf 46732801187861) (lf 8043537104443686584344) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309031) (lf 112155286732844) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930389) (lf 9371972927815693402198) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195179) (lf 936857581124190278) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 9371900836136794882072) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 128649974579252) (lf 15235375299) (lf 15235375299)) (node (lf 1859779) (lf 7453277314084833198088) (lf 1859779) (lf 1859779)) (lf 3228009))) (node (node (node (lf 4630814725) (lf 1116985075893731368) (lf 4630814725) (lf 4630814725)) (node (lf 10846928731713944436742) (lf 131948912115740) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912724082885) (lf 8412697182392592056374) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 7305604288900155785236) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695889) (lf 1117009264881107028) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 7527091329569755938856) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 8855392030659290234956) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 738675008263716890) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 1116976278525018136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421737) (lf 116553870278700) (lf 3691421737) (lf 3691421737)) (node (lf 745557) (lf 9150639026026098540640) (lf 745557) (lf 745557)) (lf 3424565)) (node (node (lf 18143888187405) (lf 9150638986443679940632) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276964839618) (lf 1053958868151468084) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040878279) (lf 5903624713299868942348) (lf 16040878279) (lf 16040878279)) (lf 3482023))) (node (node (node (lf 1237127) (lf 117657073008692) (lf 1237127) (lf 1237127)) (node (lf 57727112241189) (lf 1053958868151468060) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448523) (lf 954875276826345530) (lf 14027448523) (lf 14027448523)) (node (lf 16174940336) (lf 7969741118750436147220) (lf 16174940336) (lf 16174940336))) (node (node (lf 3288604689) (lf 1117015862219309152) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 1026913080728682536) (lf 12819226791) (lf 12819226791)) (node (lf 14430134423) (lf 8043744303011894837332) (lf 14430134423) (lf 14430134423)) (node (lf 3293453) (lf 7453250307880231714852) (lf 3293453) (lf 3293453))) (node (node (lf 7896026205551422750854) (lf 7527091320773662916632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814629402) (lf 1026943867054456876) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101255839) (lf 7674512142180183867400) (lf 15101255839) (lf 15101255839)) (lf 3309887)) (node (node (lf 1302683) (lf 100059182366748) (lf 1302683) (lf 1302683)) (node (lf 48933166964805) (lf 1144034160575987764) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738633) (lf 6493929530858903093260) (lf 66527500738633) (lf 66527500738633)) (lf 3441023)))) (node (node (node (node (lf 155655) (lf 1116976279800709144) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 128649974415388) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 954863182198407222) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 738667311682322444) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 352267) (lf 1116992772206690358) (lf 352267) (lf 352267)) (node (lf 97318121808009) (lf 1053967664244621340) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353741) (lf 1053958868151468104) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114800375) (lf 6125057705276382412822) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013707411) (lf 1053925882802176024) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 9371909852132142661672) (lf 16174686353) (lf 16174686353)) (node (lf 48933972287513) (lf 9150639019429028773972) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244321) (lf 792726999885283370) (lf 3244321) (lf 3244321))) (node (node (lf 119307817394327) (lf 7822338305145354944536) (lf 119307817394327) (lf 119307817394327)) (node (lf 1597507) (lf 119852807700532) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 7010501413119470108680) (lf 15101272273) (lf 15101272273)) (lf 3490135))) (node (node (node (lf 1335435) (lf 136348502523932) (lf 1335435) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 119852807700508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8043708269824413548682) (lf 8043735279319965663286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090799) (lf 6272568606372032331796) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385041) (lf 131950724382792) (lf 385041) (lf 385041)) (node (lf 128654538793098) (lf 92363808997416) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698602707) (lf 1080987063388209224) (lf 14698602707) (lf 14698602707)) (node (lf 16712122584) (lf 882787997316579350) (lf 16712122584) (lf 16712122584))) (node (node (lf 117108257235091) (lf 8855193843688383250456) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642841255) (lf 125351036878892) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454570708) (lf 8412724223781565628506) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391789)) (node (node (lf 85232590831888008332066826) (lf 9150548914451132366872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 954875276826345524) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 882780300735184904) (lf 1876069) (lf 1876069)) (lf 3391851))) (node (node (node (lf 13221568645) (lf 116557561364524) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707747) (lf 963882476215304220) (lf 100616656707747) (lf 100616656707747)) (node (lf 114362968260804) (lf 9371927874227233570870) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856913457) (lf 6051252713483388846100) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302663) (lf 1008923973335646294) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 8264961092519480180776) (lf 4228243499) (lf 4228243499)) (node (lf 117112082825364) (lf 8265105227498765598796) (lf 117112082825364) (lf 117112082825364)) (node (lf 3350935) (lf 8781397861293667696666) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 83567715975192) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120623145) (lf 954875276826345516) (lf 8120623145) (lf 8120623145)) (node (lf 794701) (lf 9150666049822886068324) (lf 794701) (lf 794701)) (lf 3211577)) (node (node (lf 2214846491) (lf 92362466721820) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 981902372551442484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847463) (lf 6493920523659648335884) (lf 16577847463) (lf 16577847463)) (lf 3375481))) (node (node (node (lf 40134926082057) (lf 125353654517812) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782921) (lf 981902372551442460) (lf 2751782921) (lf 2751782921)) (node (lf 13893198023) (lf 1008926169741606970) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 8781415872393642328084) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 1117021359777448042) (lf 10805715085) (lf 10805715085)) (node (lf 26941189365801) (lf 1144006672785145896) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577650839) (lf 8855401042256591503444) (lf 16577650839) (lf 16577650839)) (node (lf 3260687) (lf 7453277329477995986980) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 8264961083723387158552) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705567) (lf 1144037459110920236) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114554583) (lf 5903633718300100444168) (lf 17114554583) (lf 17114554583)) (lf 3162439)) (node (node (lf 1318945) (lf 119852807585820) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 1117015860944044084) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 675616916899020812) (lf 66528037642281) (lf 66528037642281)) (lf 83572212072472)))) (node (node (node (node (lf 286739) (lf 100064618266652) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 100060390408220) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 1026920777310076982) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139946) (lf 7969759128750899150860) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1400971) (lf 119856096297018) (lf 1400971) (lf 1400971)) (node (lf 92919873962120) (lf 1117021358502264860) (lf 92919873962120) (lf 92919873962120)) (node (lf 1080987069898670284) (lf 1008923970718318664) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2089207) (lf 7453232285785140805654) (lf 2089207) (lf 2089207))) (node (node (lf 14161207443) (lf 756688303235072024) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 8634085125178692206632) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769369) (lf 8265123247394833252438) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195173) (lf 972874283515314224) (lf 3195173) (lf 3195173))) (node (node (lf 119307280490633) (lf 9150503878454858579992) (lf 119307280490633) (lf 119307280490633)) (node (lf 13356277955) (lf 136347495383092) (lf 13356277955) (lf 13356277955)) (node (lf 123709555343520) (lf 8781388844198808289288) (lf 123709555343520) (lf 123709555343520)) (lf 3490145))) (node (node (node (lf 1597603) (lf 92368036855848) (lf 1597603) (lf 1597603)) (node (lf 125355601207458) (lf 136347495383068) (lf 125355601207458) (lf 125355601207458)) (node (lf 1679437) (lf 8855392018564662329398) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 7674521155976508391444) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 385055) (lf 1008918476045942860) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 981877083783725096) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 1117018059967332424) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640382) (lf 936831192845123606) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 116558434312338) (lf 83567715909656) (lf 116558434312338) (lf 116558434312338)) (node (lf 135802505322663) (lf 918834384642424876) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 8855464095949909688410) (lf 1794139) (lf 1794139)) (lf 3178801)) (node (node (lf 981871590588432522) (lf 9150566928849641881624) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681115941660810297348) (lf 1053954470104891444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603336999258325028) (lf 891787499989942280) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539307))) (node (node (node (lf 11074183301) (lf 136348770959404) (lf 11074183301) (lf 11074183301)) (node (lf 12282306727) (lf 1053954470104891420) (lf 12282306727) (lf 12282306727)) (node (lf 114362968211596) (lf 9150593966940080570422) (lf 114362968211596) (lf 114362968211596)) (node (lf 1657386792662138928) (lf 7674566191972782178324) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1695919) (lf 1080983766665396314) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 9150404808059149271080) (lf 7449600047) (lf 7449600047)) (node (lf 12618104419557713788950) (lf 9150566957436944203852) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227913) (lf 738678306798600224) (lf 3227913) (lf 3227913))) (node (node (lf 118209782161559) (lf 981868287690702872) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120606745) (lf 981901273039798316) (lf 8120606745) (lf 8120606745)) (node (lf 630813) (lf 5682227753418909384712) (lf 630813) (lf 630813)) (lf 3359035)) (node (node (lf 4228112411) (lf 981877083783626780) (lf 4228112411) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 1080981565829988404) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135255903977638) (lf 7453151215494289850380) (lf 135255903977638) (lf 135255903977638)) (lf 3473785))) (node (node (node (lf 79791760605869319544422404) (lf 136348770959412) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 1117010363385823260) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 1117018059967332410) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 7674755343157132083220) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 756688302966538264) (lf 11879456905) (lf 11879456905)) (node (lf 62125695639569) (lf 9150503887250951602216) (lf 62125695639569) (lf 62125695639569)) (node (lf 48934106603593) (lf 8412697198885266473044) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227925) (lf 882795693897973796) (lf 3227925) (lf 3227925))) (node (node (lf 48929945346057) (lf 9150404799263056248856) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251522628260181950494) (lf 918834384642424884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114521807) (lf 7674521149379438624776) (lf 17114521807) (lf 17114521807)) (lf 3293511)) (node (node (lf 10625756950164750401552) (lf 131948911886364) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 57729259986953) (lf 1117018059967332404) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860028456) (lf 6493947545257412608012) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 83571943833624)))) (node (node (node (node (lf 1106053) (lf 112159514787868) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 981884780365135900) (lf 15235113123) (lf 15235113123)) (node (lf 113813212455107) (lf 8043699250522946633782) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 792710507210866700) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 112155286896647) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 25841543503907) (lf 92363808931880) (lf 25841543503907) (lf 25841543503907)) (node (lf 1080987069898653840) (lf 1117010363385823304) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023607) (lf 765694407004733462) (lf 2023607) (lf 2023607))) (node (node (lf 1220629) (lf 756688305114120216) (lf 1220629) (lf 1220629)) (node (lf 100067571941522) (lf 9150611973642008690728) (lf 100067571941522) (lf 100067571941522)) (node (lf 119311441764505) (lf 9371954913417183887446) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260711) (lf 891820485338775620) (lf 3260711) (lf 3260711))) (node (node (lf 972865490711134356) (lf 8265096191712208519192) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 13624729795) (lf 117653516124212) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 7305676339897124077576) (lf 15772459235) (lf 15772459235)) (lf 3424613))) (node (node (node (lf 2483101701) (lf 1026913083346157608) (lf 2483101701) (lf 2483101701)) (node (lf 125355601207428) (lf 119852807815196) (lf 125355601207428) (lf 125355601207428)) (node (lf 5167996941) (lf 8265105215404137693238) (lf 5167996941) (lf 5167996941)) (node (lf 16040943791) (lf 6125012668180596998164) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187979) (lf 1008922874092453972) (lf 1187979) (lf 1187979)) (node (lf 1351104630041640972) (lf 1080956277062271016) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5704818709) (lf 8043735291414593568844) (lf 5704818709) (lf 5704818709)) (node (lf 17114783935) (lf 7010483408616565243930) (lf 17114783935) (lf 17114783935))) (node (node (lf 1237015) (lf 981868287690637336) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 1053942375476805676) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14698504347) (lf 9372063002007264231514) (lf 14698504347) (lf 14698504347)) (lf 3309873)) (node (node (lf 18143888236557) (lf 9371954879332323426328) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 963886874261880884) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369781412) (lf 936823496263729160) (lf 15369781412) (lf 15369781412)) (lf 3342703))) (node (node (node (lf 188423) (lf 9060286516) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 963886874261880860) (lf 1384489) (lf 1384489)) (node (lf 7449747535) (lf 9150639002936354357302) (lf 7449747535) (lf 7449747535)) (node (lf 16175186128) (lf 6493992585651732906004) (lf 16175186128) (lf 16175186128))) (node (node (lf 3288473613) (lf 1026943869671735392) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 918826688061177896) (lf 16040468655) (lf 16040468655)) (node (lf 14564384919) (lf 9371954907919625748556) (lf 14564384919) (lf 14564384919)) (node (lf 3178765) (lf 6494001601647080685604) (lf 3178765) (lf 3178765))) (node (node (lf 6715326495144419672198) (lf 1080947480969248792) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1405189058061467672) (lf 1117009263874179116) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 17114603739) (lf 5682263782215928414216) (lf 17114603739) (lf 17114603739)) (lf 3522875)) (node (node (lf 12819112095) (lf 1080956277062172700) (lf 12819112095) (lf 12819112095)) (node (lf 14430036163) (lf 1026940568519524404) (lf 14430036163) (lf 14430036163)) (node (lf 1108016365385072806) (lf 8781316788803793485836) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 100064618414134) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112224777) (lf 1080983764853276700) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418185) (lf 1008918473160097864) (lf 62127843418185) (lf 62127843418185)) (node (lf 135255098540210) (lf 6272586621870053474326) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14027202705) (lf 83566776254488) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 8412670153098246389800) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769431) (lf 8412724220483030745172) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 7010528451209908797478) (lf 3277079) (lf 3277079))) (node (node (lf 1677893641) (lf 954846689523990552) (lf 1677893641) (lf 1677893641)) (node (lf 17114325167) (lf 1008906378532012084) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465285902494) (lf 6051225685288554807304) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 3195211)) (node (node (lf 123705863905425) (lf 3892740124) (lf 123705863905425) (lf 123705863905425)) (node (lf 57730333745221) (lf 1144042956669141044) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205353373736) (lf 8781343810401557757964) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 83572212432920))))) (node (node (node (node (node (lf 155653) (lf 1008889888743620632) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 119852807651356) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 1053942375476838454) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545428901930) (lf 7674566187574735667212) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 756688309946753158) (lf 1008906381418037302) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318121824421) (lf 1080987063388209180) (lf 97318121824421) (lf 97318121824421)) (node (lf 123709085573325) (lf 981901273039798344) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800663) (lf 693636812966674454) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 981868287690506264) (lf 1812127763) (lf 1812127763)) (node (lf 11879653521) (lf 8265105207707556298792) (lf 11879653521) (lf 11879653521)) (node (lf 66526963769429) (lf 8855464092651374805076) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 8781505954281794551846) (lf 3293467) (lf 3293467))) (node (node (lf 5972893705) (lf 1080947480969412632) (lf 5972893705) (lf 5972893705)) (node (lf 12819243169) (lf 1144014369366392884) (lf 12819243169) (lf 12819243169)) (node (lf 6510223393) (lf 6125057697579801018376) (lf 6510223393) (lf 6510223393)) (lf 3293521))) (node (node (node (lf 1204359) (lf 125353654517788) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 1116992771199516700) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 9150503894947532996662) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 5682272796012252938260) (lf 16175194347) (lf 16175194347))) (node (node (lf 112159850864778) (lf 123154631229512) (lf 112159850864778) (lf 112159850864778)) (node (lf 129204361715875) (lf 1144006672784916520) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698586323) (lf 1117012562409111624) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264484952) (lf 7453340372176197894166) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 83418980732527781374738436) (lf 8264898033328603856920) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228309015) (lf 116553870114860) (lf 4228309015) (lf 4228309015)) (node (lf 123709622493337) (lf 9150639020528540401750) (lf 123709622493337) (lf 123709622493337)) (lf 3260715)) (node (node (lf 50031738724379) (lf 8043744270026546003992) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 131948912115764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 7305793433487435923464) (lf 1859747) (lf 1859747)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 9328558124) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012546469894) (lf 136347495497756) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 114912724082829) (lf 8634058111277509328950) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372026984762365821102) (lf 7674539170375017906196) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1302667) (lf 1117009265149542484) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 7822239234749645635624) (lf 4228259887) (lf 4228259887)) (node (lf 118761551708356) (lf 9150539935839179931724) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227907) (lf 7305658335394219212826) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 1143997876691894296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421721) (lf 117653516124204) (lf 3691421721) (lf 3691421721)) (node (lf 745549) (lf 9150666047623862812768) (lf 745549) (lf 745549)) (lf 3473717)) (node (node (lf 2214830093) (lf 9150666008041444212760) (lf 2214830093) (lf 2214830093)) (node (lf 954875284410613892) (lf 1080980466318344244) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040878247) (lf 6051198665889813790732) (lf 16040878247) (lf 16040878247)) (lf 3359091))) (node (node (node (lf 1368199) (lf 119856096297012) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 1080980466318344220) (lf 3288670247) (lf 3288670247)) (node (lf 14027448519) (lf 1008922871206674490) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 747678908983590932) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 1080989264223535204) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 1053934678895558696) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 8265105231896812109908) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 7969759141945038684196) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 7822239225953552613400) (lf 1253401) (lf 1253401)) (node (lf 1414162721943142426) (lf 1053965465221333036) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17114603727) (lf 7969660047360073564168) (lf 17114603727) (lf 17114603727)) (lf 3350935)) (node (node (lf 12819095703) (lf 4832198684) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 1026943867054456884) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738601) (lf 7010438364923710062604) (lf 66527500738601) (lf 66527500738601)) (lf 3473791)))) (node (node (node (node (lf 155659) (lf 1143997877564981272) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 131948911951900) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 963870381587365942) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411765419) (lf 7969741114352389636108) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 614411) (lf 1116992772475125814) (lf 614411) (lf 614411)) (node (lf 792726454291169416) (lf 1080989262411497500) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123709085556881) (lf 1080980466318344264) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040055) (lf 6272631657866327261206) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 1080947480969052184) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026295952) (lf 8265123222106065813544) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526426865689) (lf 9371999948313946046548) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277089) (lf 8781505956480817807402) (lf 3277089) (lf 3277089))) (node (node (lf 119307280507017) (lf 7896125281440327368728) (lf 119307280507017) (lf 119307280507017)) (node (lf 4765294659) (lf 123151745237044) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 7305649318299359805448) (lf 15101272225) (lf 15101272225)) (lf 3227993))) (node (node (node (lf 1597579) (lf 136347495137291) (lf 1597579) (lf 1597579)) (node (lf 125905424130211) (lf 123151745237020) (lf 125905424130211) (lf 125905424130211)) (node (lf 8634004080183119200394) (lf 8265096208204882935862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114734831) (lf 6493929535256949604372) (lf 17114734831) (lf 17114734831))) (node (node (lf 647185) (lf 136348770959432) (lf 647185) (lf 647185)) (node (lf 128654337392778) (lf 918826688061014056) (lf 128654337392778) (lf 128654337392778)) (node (lf 14430134467) (lf 1117015860944044104) (lf 14430134467) (lf 14430134467)) (node (lf 2040024) (lf 7674737329858134196246) (lf 2040024) (lf 2040024))) (node (node (lf 117108257235077) (lf 9150341748868272947224) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841239) (lf 131948911951916) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117012018962530456) (lf 8855446081551400173658) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3440941)) (node (node (lf 85232590957989897410068490) (lf 9371909843336049639448) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 981896874993221684) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 7453376393276635529224) (lf 57731139018789) (lf 57731139018789)) (lf 3441003))) (node (node (node (lf 10000375941) (lf 119856096297004) (lf 10000375941) (lf 10000375941)) (node (lf 11342766243) (lf 981896874993221660) (lf 11342766243) (lf 11342766243)) (node (lf 936861435992506508) (lf 8412724203990356328502) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856716849) (lf 6272613642368306118676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695879) (lf 1008926172627337306) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 8412535045109425029160) (lf 7449468971) (lf 7449468971)) (node (lf 118761551593620) (lf 8634040108973627719756) (lf 118761551593620) (lf 118761551593620)) (node (lf 3482023) (lf 8781415875692177211418) (lf 3482023) (lf 3482023))) (node (node (lf 100615582834835) (lf 918817891967991832) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120623129) (lf 981896874993221676) (lf 8120623129) (lf 8120623129)) (node (lf 794653) (lf 9372026978707803340900) (lf 794653) (lf 794653)) (lf 3227961)) (node (node (lf 2214846487) (lf 819747494782369820) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839556) (lf 1008923970718318644) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040648871) (lf 7010429357724455305228) (lf 16040648871) (lf 16040648871)) (lf 3408249))) (node (node (node (lf 79790579942186610048679940) (lf 128651921014836) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766631) (lf 1008923970718318620) (lf 7046766631) (lf 7046766631)) (node (lf 1695947) (lf 1117012562409111610) (lf 1695947) (lf 1695947)) (node (lf 1666396739890462770) (lf 882786897804951572) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 1144042957541720170) (lf 11879456909) (lf 11879456909)) (node (lf 26941055115281) (lf 7822338313941447966760) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076770979996205891734) (lf 9150548947436481200212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293455) (lf 7969786163542802956324) (lf 3293455) (lf 3293455))) (node (node (lf 2214797335) (lf 8412535036313332006936) (lf 2214797335) (lf 2214797335)) (node (lf 11732412989545260630046) (lf 1117018059967332396) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14698602655) (lf 6493929528659879837704) (lf 14698602655) (lf 14698602655)) (lf 3211591)) (node (node (lf 10625473221738958618640) (lf 123151745122332) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 44535120453641) (lf 1144037459110920244) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 8781325796003048243212) (lf 62129453998121) (lf 62129453998121)) (lf 756688309341978648)))) (node (node (node (node (lf 548883) (lf 100064886702108) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 918834384642424860) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 1080963973643829302) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857655943338) (lf 765688909446594572) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1663115) (lf 128652189450298) (lf 1663115) (lf 1663115)) (node (lf 96768366002312) (lf 1117024657037197340) (lf 96768366002312) (lf 96768366002312)) (node (lf 1008921229322190992) (lf 1026938369496236104) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114783959) (lf 7969741119849947774998) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 756688303771942936) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 8855446054063609479208) (lf 3959873587) (lf 3959873587)) (node (lf 66526426767385) (lf 8412697199984778100822) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162407) (lf 972881980096708670) (lf 3162407) (lf 3162407))) (node (node (lf 119307817394313) (lf 9371864807339775852568) (lf 119307817394313) (lf 119307817394313)) (node (lf 13624713411) (lf 139646432919604) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 6494001586253917896712) (lf 1859683) (lf 1859683)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 92368305291304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 112155286896668) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921925) (lf 9150539923744552026166) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735727) (lf 675621314945531924) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 647199) (lf 1080976070084001868) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 1008898681950601256) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 1117021358502264904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 210015244697662) (lf 972859989864153110) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 954846693886673028) (lf 918817891967926296) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505322647) (lf 954863182198259756) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107521051) (lf 9150612001129799385178) (lf 6107521051) (lf 6107521051)) (lf 3211569)) (node (node (lf 119857371897994) (lf 9371927857734559154200) (lf 119857371897994) (lf 119857371897994)) (node (lf 117111747289283) (lf 1080976068271767604) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727093284) (lf 8781541966586139164680) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3162479))) (node (node (node (lf 13221666949) (lf 139647305891884) (lf 13221666949) (lf 13221666949)) (node (lf 12282290339) (lf 1080976068271767580) (lf 12282290339) (lf 12282290339)) (node (lf 1695823) (lf 9371954895824997842998) (lf 1695823) (lf 1695823)) (node (lf 1657386792661942320) (lf 720657311219318804) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7600842271574581133446) (lf 1117012563684425818) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 9371765736944066543656) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748167) (lf 8412724216084984234060) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260681) (lf 8781415878990712094752) (lf 3260681) (lf 3260681))) (node (node (lf 100615985488019) (lf 1008889885857579032) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120508441) (lf 1008922871206674476) (lf 8120508441) (lf 8120508441)) (node (lf 12839366270349736509468) (lf 5903588682303826657288) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3391803)) (node (node (lf 4228112407) (lf 1008898681950502940) (lf 4228112407) (lf 4228112407)) (node (lf 12027664485213765386246) (lf 1117010363385823284) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 130857051930790) (lf 7674512144379207122956) (lf 130857051930790) (lf 130857051930790)) (lf 3506553))) (node (node (node (lf 79791760605869320014209030) (lf 139647037456436) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 1144031961552699420) (lf 57727649128485) (lf 57727649128485)) (node (lf 1958095) (lf 954875276826345544) (lf 1958095) (lf 1958095)) (node (lf 1859795) (lf 972858890352525332) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 83565836730392) (lf 14026940553) (lf 14026940553)) (node (lf 11215841098488869093392) (lf 7896161319033439420456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882133) (lf 8855419056655101018196) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162391) (lf 891802893152731172) (lf 3162391) (lf 3162391))) (node (node (lf 5972893719) (lf 9371765728147973521432) (lf 5972893719) (lf 5972893719)) (node (lf 12819292335) (lf 954863182198259764) (lf 12819292335) (lf 12819292335)) (node (lf 17114521759) (lf 7969669054559328321544) (lf 17114521759) (lf 17114521759)) (lf 3342663)) (node (node (lf 10805829785) (lf 136347495268380) (lf 10805829785) (lf 10805829785)) (node (lf 48933703852101) (lf 1144039658134208564) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282160193960214593576) (lf 7010456379322219577356) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 83572212269080)))) (node (node (node (node (lf 1138821) (lf 116557561364508) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1008906378532012060) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 8265060179407863906358) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574827) (lf 7231979437793722482700) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81000833945388945089052676) (lf 112159514787912) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 954855485616783400) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 1144031961552699464) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 7305703369191469744150) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 7527028270378879615000) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557072917) (lf 9371972902526925963304) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930391) (lf 8634103164865969160278) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309863) (lf 7969930296323065118788) (lf 3309863) (lf 3309863))) (node (node (lf 972861642219094152) (lf 8412670144302153367576) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161600707) (lf 119852807815220) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 7969759126551875895304) (lf 15369789635) (lf 15369789635)) (lf 3457381))) (node (node (node (lf 4630585349) (lf 1080956277062172679) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 123151745351708) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 8412679167994082541622) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485263) (lf 6272586620770541846548) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187975) (lf 1026937272601968724) (lf 1187975) (lf 1187975)) (node (lf 1351106279510409228) (lf 1116985074618105896) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 119311307530437) (lf 8265096220299510841420) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114718399) (lf 7305631313796454940698) (lf 17114718399) (lf 17114718399))) (node (node (lf 30238650343447) (lf 1008889885857513496) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220161174) (lf 1080963973643681836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 120410684874907) (lf 8634103170363527299168) (lf 120410684874907) (lf 120410684874907)) (lf 3326257)) (node (node (lf 2214830107) (lf 8855464059666025971736) (lf 2214830107) (lf 2214830107)) (node (lf 117111747289221) (lf 981901273039798324) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909249589412) (lf 972852293282758664) (lf 125909249589412) (lf 125909249589412)) (lf 3375473))) (node (node (node (lf 319495) (lf 9328721972) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 981901273039798300) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 9150666024534118629430) (lf 5302214727) (lf 5302214727)) (node (lf 16175186096) (lf 7010501419716539875348) (lf 16175186096) (lf 16175186096))) (node (node (lf 2214731785) (lf 1053965467167572064) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 954855485617012776) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415303) (lf 8855464088253328293964) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 7305658340891777351716) (lf 3195149) (lf 3195149))) (node (node (lf 7895918115861830975622) (lf 1116976278525083672) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405189057927249944) (lf 1144030862041055276) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 15101288607) (lf 5903624711100845686792) (lf 15101288607) (lf 15101288607)) (lf 3162431)) (node (node (lf 1319071) (lf 1116985074618007580) (lf 1319071) (lf 1319071)) (node (lf 14430101703) (lf 1053962166686400564) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642341) (lf 5682272791614206427148) (lf 66528037642341) (lf 66528037642341)) (lf 3359103))) (node (node (node (lf 6198790635083801870468) (lf 954863185621057590) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670217) (lf 1117012562409111580) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192777) (lf 1053954470104891464) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 6493947550754970746902) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 83567715778584) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914660876304) (lf 8634031081983163662376) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526426882121) (lf 8634085149367948017748) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293463) (lf 7305703377987562766374) (lf 3293463) (lf 3293463))) (node (node (lf 5972893717) (lf 963853888912949272) (lf 5972893717) (lf 5972893717)) (node (lf 17114325151) (lf 1026920777309929524) (lf 17114325151) (lf 17114325151)) (node (lf 1144037465285836958) (lf 6493947543058389352456) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3342667)) (node (node (lf 15100813465) (lf 4832264220) (lf 15100813465) (lf 15100813465)) (node (lf 48933166948361) (lf 1117024657037197364) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 6051252709085342334988) (lf 1925227) (lf 1925227)) (lf 954846693215076376))))) (node (node (node (node (node (lf 286725) (lf 1026904287253135384) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 123151745187868) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 1116992771199549494) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630361895557480490) (lf 7453223273088327909388) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 106507) (lf 1026920779927552054) (lf 106507) (lf 106507)) (node (lf 92919941079177) (lf 1117015860944044060) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178595533) (lf 1008922871206674504) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800631) (lf 7969714098252183502870) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 1008889885857382424) (lf 10134659219) (lf 10134659219)) (node (lf 16174686377) (lf 8855401018067335692328) (lf 16174686377) (lf 16174686377)) (node (lf 53332287332377) (lf 9150611997831264501844) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178785) (lf 7305703380186586021930) (lf 3178785) (lf 3178785))) (node (node (lf 84122774184073) (lf 1116976278525247512) (lf 84122774184073) (lf 84122774184073)) (node (lf 1450145) (lf 112155286782004) (lf 1450145) (lf 1450145)) (node (lf 53332287299617) (lf 6272631650169745866760) (lf 53332287299617) (lf 53332287299617)) (lf 3342673))) (node (node (node (lf 1335431) (lf 131950724382748) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 1144014369366392860) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314800843) (lf 9371864823832450269238) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735787) (lf 5903633724897170210836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112159649513604) (lf 125353654517832) (lf 112159649513604) (lf 112159649513604)) (node (lf 95668988559498) (lf 819747494782468136) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916739) (lf 1026943867054456904) (lf 14295916739) (lf 14295916739)) (node (lf 2040054) (lf 7305793441184017317910) (lf 2040054) (lf 2040054))) (node (node (lf 83418980840616371454885892) (lf 8412471985918548705304) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3691307031) (lf 119852807651372) (lf 3691307031) (lf 3691307031)) (node (lf 136903762026649) (lf 9372026971011221946454) (lf 136903762026649) (lf 136903762026649)) (lf 3309867)) (node (node (lf 50031738740763) (lf 8412679151501408124952) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 136347495497780) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 7674728314962298044424) (lf 15772442819) (lf 15772442819)) (lf 3342697))) (node (node (node (lf 10000343173) (lf 100064886702124) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 139646433034268) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713566560397) (lf 8855419040162426601526) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 693635713455046676) (lf 1974385) (lf 1974385))) (node (node (lf 1433739) (lf 1144030862913814612) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 7896026211044618059816) (lf 7449485359) (lf 7449485359)) (node (lf 118761551708308) (lf 9371900864724097204300) (lf 118761551708308) (lf 118761551708308)) (node (lf 3252619) (lf 7453232287984164061210) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546404981246148614) (lf 819738698689445912) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120623157) (lf 128649974579244) (lf 8120623157) (lf 8120623157)) (node (lf 745501) (lf 9372063005305799114848) (lf 745501) (lf 745501)) (lf 3522869)) (node (node (lf 1946329101) (lf 9372062965723380514840) (lf 1946329101) (lf 1946329101)) (node (lf 1026932878448541828) (lf 1117009263874179124) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15235342503) (lf 6124985642184786214924) (lf 15235342503) (lf 15235342503)) (lf 3391859))) (node (node (node (lf 1630343) (lf 123154362794036) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 1117009263874179100) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712335) (lf 1053958868151468090) (lf 1712335) (lf 1712335)) (node (lf 974899) (lf 8781397857995132813332) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 1117018061242564708) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 1080956277062434856) (lf 16040583343) (lf 16040583343)) (node (lf 16577650887) (lf 8412679184486756958292) (lf 16577650887) (lf 16577650887)) (node (lf 3211535) (lf 765702103586127908) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768341) (lf 7896026202248525037592) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 1080987063388209196) (lf 1564735) (lf 1564735)) (node (lf 17114603679) (lf 666607518621007880) (lf 17114603679) (lf 17114603679)) (lf 3547567)) (node (node (lf 1302679) (lf 112155286667292) (lf 1302679) (lf 1302679)) (node (lf 40136939708425) (lf 1053965465221333044) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731139051561) (lf 7674521151578461880332) (lf 57731139051561) (lf 57731139051561)) (lf 3539327)))) (node (node (node (node (lf 286731) (lf 9060122652) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 136347495333916) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 981884780365283382) (lf 50032947060803) (lf 50032947060803)) (node (lf 129207851638955) (lf 7010528436916257636364) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155211) (lf 9328721978) (lf 1155211) (lf 1155211)) (node (lf 96768366002340) (lf 1117018059967332380) (lf 96768366002340) (lf 96768366002340)) (node (lf 132505178579089) (lf 1117009263874179144) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130775) (lf 7010501420816051503126) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 1116976278524887064) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 9150566937645734903848) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 9150666041026793046100) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293473) (lf 972870984980430890) (lf 3293473) (lf 3293473))) (node (node (lf 88520954912905) (lf 8265060162915189489688) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033730115) (lf 125351036928052) (lf 5033730115) (lf 5033730115)) (node (lf 15101206689) (lf 7453223270889304653832) (lf 15101206689) (lf 15101206689)) (lf 3178845))) (node (node (node (lf 1335443) (lf 136348770959388) (lf 1335443) (lf 1335443)) (node (lf 125905424130181) (lf 125351036928028) (lf 125905424130181) (lf 125905424130181)) (node (lf 8634058124478226456714) (lf 8412670160794827784246) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194319) (lf 7305586274501646270484) (lf 16175194319) (lf 16175194319))) (node (node (lf 385035) (lf 954875280517398604) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 954855485616848936) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 1144037459110920264) (lf 14430134419) (lf 14430134419)) (node (lf 2089087) (lf 7969903249436533407766) (lf 2089087) (lf 2089087))) (node (node (lf 83572884127876) (lf 9371702677753190219800) (lf 83572884127876) (lf 83572884127876)) (node (lf 100617327796375) (lf 136347495333932) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570648) (lf 9150593986731289870426) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3457325)) (node (node (lf 120407194820755) (lf 8265123213309972791320) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 1008918473160097844) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339076) (lf 7674737322161552801800) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457387))) (node (node (node (lf 11074117765) (lf 128652189450284) (lf 11074117765) (lf 11074117765)) (node (lf 100617059377319) (lf 1008918473160097820) (lf 100617059377319) (lf 100617059377319)) (node (lf 114362968260748) (lf 8634085132875273601078) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129454063665) (lf 7010483405318030360596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433759) (lf 1026940571136852058) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 8633895973994342301736) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 8265123241897275113548) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 882790196339834906) (lf 3178761) (lf 3178761))) (node (node (lf 118207768879251) (lf 954846689523826712) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557105689) (lf 1008918473160097836) (lf 3557105689) (lf 3557105689)) (node (lf 696397) (lf 9372063007504822370404) (lf 696397) (lf 696397)) (lf 3277113)) (node (node (lf 4228128799) (lf 918826688060915740) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 1026938369496236084) (lf 1630279) (lf 1630279)) (node (lf 16577519783) (lf 7231790286609372577804) (lf 16577519783) (lf 16577519783)) (lf 3424633))) (node (node (node (lf 79791760533807327459983364) (lf 128652189450292) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 1026938369496236060) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714443) (lf 1026943867054456890) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 7453376399873705295892) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 1117024658312331376) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672361) (lf 8265060171711282511912) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777753) (lf 9371909876321398472788) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 792723701350400036) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233367) (lf 8633895965198249279512) (lf 48930482233367) (lf 48930482233367)) (node (lf 11732696719070832476190) (lf 100059450884148) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 17114554575) (lf 7231799291609604079624) (lf 17114554575) (lf 17114554575)) (lf 3227975)) (node (node (lf 10625756950164884652048) (lf 125351036813340) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745223) (lf 1053967664244621364) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 6051225687487578062860) (lf 66527500509225) (lf 66527500509225)) (lf 756688309610414104)))) (node (node (node (node (lf 548899) (lf 9328607260) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 954863182198259740) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 1116992771199664182) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129207784521898) (lf 8781415867995595816972) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1155085) (lf 131950724382778) (lf 1155085) (lf 1155085)) (node (lf 96768365985928) (lf 1144050653250650140) (lf 96768365985928) (lf 96768365985928)) (node (lf 1080978823360118928) (lf 1053959967663112264) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 17114783927) (lf 747680008495218710) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161240211) (lf 6715371531134182948888) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 9150593959243499175976) (lf 12282388643) (lf 12282388643)) (node (lf 103972048137830297584173080) (lf 8855446079352376918102) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3211559) (lf 7674737355146901635140) (lf 3211559) (lf 3211559))) (node (node (lf 720660063086346376) (lf 7896161310237346398232) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161584323) (lf 112155286896692) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 747672311913824264) (lf 7181475939) (lf 7181475939)) (lf 3375461))) (node (node (node (lf 1089541) (lf 819747500218302504) (lf 1089541) (lf 1089541)) (node (lf 1026913085091496068) (lf 116553870278684) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921869) (lf 9371900852629469298742) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718443) (lf 8781325800401094754324) (lf 17114718443) (lf 17114718443))) (node (node (lf 647215) (lf 1117004867103031372) (lf 647215) (lf 647215)) (node (lf 1351106279510458404) (lf 1026913080728518696) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1744981) (lf 1117024657037197384) (lf 1744981) (lf 1744981)) (node (lf 17114783983) (lf 6051252716781923729434) (lf 17114783983) (lf 17114783983))) (node (node (lf 116558232961156) (lf 954846689523761176) (lf 116558232961156) (lf 116558232961156)) (node (lf 135801968320663) (lf 981884780365135916) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569931) (lf 9150639022727563657306) (lf 14698569931) (lf 14698569931)) (lf 3244337)) (node (node (lf 981871590588432522) (lf 8412724187497681911832) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311491) (lf 1117004865827602484) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 7969903241739952013320) (lf 125909316706469) (lf 125909316706469)) (lf 3285391))) (node (node (node (lf 13221798021) (lf 100064618266676) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 1117004865827602460) (lf 12282355879) (lf 12282355879)) (node (lf 5436465227) (lf 8855464076158700388406) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792259289136) (lf 8781370836397368541204) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1187857) (lf 1144034161448697946) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 954855485616898088) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748119) (lf 8855446073854818779212) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 882793494874718240) (lf 3293449) (lf 3293449))) (node (node (lf 118209782145171) (lf 1026904284635496472) (lf 118209782145171) (lf 118209782145171)) (node (lf 1405152774043533336) (lf 1053958868151468076) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 15101288663) (lf 630578721601978376) (lf 15101288663) (lf 15101288663)) (lf 3440955)) (node (node (lf 10805829787) (lf 1026913080728420380) (lf 10805829787) (lf 10805829787)) (node (lf 12027664488512367419398) (lf 1144031961552699444) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 135255098441894) (lf 7969660049559096819724) (lf 135255098441894) (lf 135255098441894)) (lf 3187075))) (node (node (node (lf 92918464454789) (lf 139647305891892) (lf 92918464454789) (lf 92918464454789)) (node (lf 2751766537) (lf 1008926169741606940) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 963882476215304264) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 6051225692985136201750) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 83566373601304) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126824) (lf 8043735271623384268840) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 48934106603545) (lf 9150566961834990714964) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211543) (lf 936838889426518052) (lf 3211543) (lf 3211543))) (node (node (lf 18143619751945) (lf 1116976278525132824) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292319) (lf 963870381587218484) (lf 12819292319) (lf 12819292319)) (node (lf 1144037465285902542) (lf 675614717875765256) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3408201)) (node (node (lf 15100813471) (lf 139646432804892) (lf 15100813471) (lf 15100813471)) (node (lf 57729796874309) (lf 1080992560946430004) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757233557544) (lf 7305604284502109274124) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 819738704125280280)))) (node (node (node (node (lf 1204357) (lf 117657073008668) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 1026920777309929500) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206509478091) (lf 8412634131997808754742) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438324303) (lf 7969876222341210996748) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017446539126980612) (lf 116557561364552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 1008898681950535720) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 1008926169741606984) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 7453277321781414592534) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 7822176175558769311768) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 9150638995239772962856) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509721) (lf 8855464093750886432854) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326247) (lf 936856481612562500) (lf 3326247) (lf 3326247))) (node (node (lf 972865490711134344) (lf 8634031073187070640152) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15235342531) (lf 123151745351732) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 765686710423339016) (lf 15369789603) (lf 15369789603)) (lf 3539301))) (node (node (node (lf 1409392645) (lf 1080956277062172683) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 125351037042716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5167947789) (lf 9150548930943806783542) (lf 5167947789) (lf 5167947789)) (node (lf 140203773485231) (lf 6493947549655459119124) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302673) (lf 1053958870366240852) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 1144006672784982056) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 8412670172889455689804) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204243271870) (lf 7674566195271317061658) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 47830836387863) (lf 1053925882802307096) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107986125593821334) (lf 1116992771199516716) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410617757850) (lf 8855464099248444571744) (lf 120410617757850) (lf 120410617757850)) (lf 3375413)) (node (node (lf 15944730714125) (lf 9150611964845915668504) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 1008922871206674484) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909249589412) (lf 5534689831825006821388) (lf 125909249589412) (lf 125909249589412)) (lf 3408241))) (node (node (node (lf 581639) (lf 116557292929076) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 1008922871206674460) (lf 2751782949) (lf 2751782949)) (node (lf 7449731147) (lf 9372062982216054931510) (lf 7449731147) (lf 7449731147)) (node (lf 132507124760752) (lf 7969732111551181389844) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288473609) (lf 1080987064931844192) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 963862685005971496) (lf 12819226795) (lf 12819226795)) (node (lf 119311441649815) (lf 9150611993433217990732) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 747687705076613156) (lf 3244301) (lf 3244301))) (node (node (lf 7896026202252887867526) (lf 1143997876691959832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576050203) (lf 1008926169741606956) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101255887) (lf 7305577260705321746440) (lf 15101255887) (lf 15101255887)) (lf 3244351)) (node (node (lf 10671579287) (lf 1144006672784883740) (lf 10671579287) (lf 10671579287)) (node (lf 963883583311200390) (lf 1080983764853276724) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454227529) (lf 6124994649384040972300) (lf 62129454227529) (lf 62129454227529)) (lf 3383707))) (node (node (node (lf 684626317392527492) (lf 954863185889493046) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046832169) (lf 1144034160575987740) (lf 7046832169) (lf 7046832169)) (node (lf 101553310987325458780586000) (lf 1080976068271767624) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 7010456384819777716246) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 918817891967795224) (lf 1204243) (lf 1204243)) (node (lf 11879702697) (lf 8855392010868080934952) (lf 11879702697) (lf 11879702697)) (node (lf 48934106505241) (lf 8855446078252865290324) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326231) (lf 7969786164642314584102) (lf 3326231) (lf 3326231))) (node (node (lf 2214797321) (lf 981868287690866712) (lf 2214797321) (lf 2214797321)) (node (lf 1144019320927797406) (lf 1053942375476805684) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1144037465017401502) (lf 7969687068957837836296) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 3490125)) (node (node (lf 15100813457) (lf 112155286732828) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 1144046255204073524) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076604459) (lf 6272613637970259607564) (lf 61030076604459) (lf 61030076604459)) (lf 963853892201398296))))))
set_option maxRecDepth 524288 in
private def p32628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7640c4815aa0cb0b14831c0e305e91cd619187188e471cd4391500b83a60174194900aa03707742c682009f4b099c7d250178afa15fc807c4ab0a7d1d8e3c887629f4b037c80d4719859e01740e990170e323e9238ed00f0e3941861938fb08e331c643e4875e9d270c8c1928e928efb1d943be4f6d80923db2371c2c301b63e9415886e2a0bf021c06d82b50082026a82ec10102ce050a82dc09103c61be2040c06101013d060248f40a0b3076406a505788ea40da82ac20b04693cce0498f32a0a7012c79c46eb81e201fa05cc6eb0171414607d904d88ca035237cc0fb0dd3119c06a46e580b202e402c86e50dd21f5c3e486cf0df201b48268142a09f1934240504d84b60c8412c504b81163f8a815c76b0d9d1b2602c808d0d9240aa802d00503e141261c89024a08f01640bf826b00da001c11f4fbb9f7602e2822c2c91f49410e07d903ea0831db43bdc7d90ef540fe04982d501a910be04a842ea07b016405c86e50fae1b3c038800720393f0605c8fc102891dbe05c86e50dd21f5c3e486cf0ede01bc00483d0a0770cc41bf503981da40da218c095086140de03282d701a93f9603a8fe503e140c60e98089206140d62338580a0670ca47d85031820a40be1948fe2a047037c22e9022a057115c02c8391205540b602c902b87da0f4a814c0b90dd21b4c03846ef8dde02e2813c05902d60512812c5ff0831408e14083f30d8f016436350218dca02e280fc0b90dca1f5c7f0501d9f4e090280dc1711f611f1e3ed87c70cd91b8e04d86e30e39406602c8261007601b280bc35f06d940563698736a02705ac06e826705863ec27e4c059007a0ffc0374fb180b23f243c8871d047e004c0038fb09f93016436b86fd1f913eee7dd82448ec31edc3b047278f221c9a808c06303ce136c0ae47758eca1dd2807c7910e09403610682308dcf1b9c05c41ed9fca07b2805c10502850a7e1af829e8f8301943e0500981160a7a803c7e10eab1f6c3aa50059f861c2a801c061008e03cc04050018e4e1b8e3c886e29fb3023c0768fd89fff07f42c9499f933e04740908a62933f267c091890a9ffb0b5c12c47c185ae1f023e7c7d10f9d1bb637680b89ff7094c19d4ff98d0a1ad27fbc1e106fd3fd618a836906c53fce0758fb88fbb1f7c3ee8f889fe306240414fef88d203527f6c4750af93fae02380828d9703a43654f9f817e03147cf47218fae1c827f4c58b09d93f9e3e487189fcb1c2c369c7c90da53f8e02d80b91f82052a7f0c73305f51d4e3ef87529fbf03441bf4fdd8e461cd417c46dd8fb21b727edcfa305f13f6602780a09f9f022c02e82091f9e0a8438b8fbf8fb21c8a7ddcfbf0e311c5602e8fce8d97023c02280a08d931dd405c86cb0ddd1b0e38a871d0d861b2436787731f753f5e37480b88d8f02e437286e90d861b1c367876f1f773eec0384fd58f921dba7e9c71d0f221dca7e8c46d0b013f3e10482409f9b05c47d0418f808e063a7e5c05b01be09f40b880b90dca1ba436186c70d9e1be47e4c06d000a050a39ac7d90e693f1e04a846301a93f167e080b89f7b3ef405c4fc38f921be27e0c6f91f7f1f243744fbd8dd63d740a1473b8d921cea7ddc00907a53ee60478f9e8deb1f5c37a4fb780b600ec06e816b1f4301b405c8fa10d9d1c0e3db87029f5b3eb438a4fb583a2050a03fc06100fd3ece3eb871480fb018403e47018fb21c023b5c7d70ed506d604881b48df71bec3db871a9f63050c0368faf8dea3eb63eb86ce8de31c243ec86f08477024c11d4f59812a3d627d5c6c90e393ea6171833e8f571f6c3d54fa78e3a02e436486ec84770b7c15542338466008411d41b7812206da7d2c209047d06de08781b69f4702e43998fa18fae1b927cfc04d01413e7605f80c106fd3e6e03282e30f83082c12c408380c2020a366c6cd0f813e6633f86b31e573cac3524f97804600cc1184f9580963cf27c9c091036d3e4623885809f1f18b435f4215842a085c33d4f8d80f6067a7c5c153067d3e2633f86b48e831f6c3a04f878d221aa27c2c21100693e0e34386b49f03123c3304f7f822a19ea7bec68d0d4d1e263ef87888e871f443a14f7b86160c0c06a4f7985be0a9a7bbc2dd05513dd61dd844a9ee71094225449b8d6219443ee87df0f79124e24980c309353c4600f80310789387e70f82b51e213dc610682a69edf13a427081189edb0184079828b00f93cde1cd8f369ed70254235839b08613da65768cc50bca32fa7b3c2f91ecb1c543eb87329ec711c40f384e90af11d763eb875c9ec3030c06882009ebf019c34c83de831f0184078818f00fd3d763db86fa8423083c108867a9eb7019c23583de9eb311b42184f4b80c203e47a54f578cb6198c7aac2db1ea711d406a4f5183ba15e27a7c0f103b206241004f4d81e201847a5c19500fd3d2634586a89e8f163c7a2c46709313d0e34686a89e830184079828b01013cde04a846b085515ee04a83951e6d15de2bd80d10aed3cfe23284989e7b018407a80809e7707742c784670af93ce603080f500fd3cde221846308553cd623283de9e670b841554f3184260a9a797c7cd0f331f6c3cc4f2d8cf219c4129833e9e571f2c794c7df0fb93c9e29486a88367045c0d94d179e4e33fc27a8d169e4f13ec2828cea9e4b129c254803498773c94606850f18753c9627d84fd1821) (ReplayFast.packedGroup 6 0x86c33d515981160b04376504188ba0e441ec90410831455e2c6857e8d83017410286c0a2ab117c1c883d8a2a704147e0417382e605228a8c0f703b603528a7c0f7229b077406a514b85aa3dc28a4c0f1009201f23eec7dd0f95451e2cb85b2a28b10dc21a8dcea287194c8a0c6cd0fa5434686883d0a27f375c0b98dbea1b703e40758dd4a01311641f690db07ad399e16182c71ccd4006158809b2002402289ec09305be035289dc6131ed544e608081051b813f0602d8fc0a26f015c01a51358d3619ea899c2c105ea1c8c80451318582081c15782a0a25f11841e9512d80420202895c64d05f544a60ef810f02c53f160e68fc502913c3614e861d1e19449e8939129157a17845f951298bd6177455b512797fa2aec2f28bf0a24b14a435641398d221a9a099c139003e04ca891c61d0d65448633a85b8a23f1294262511d85c23dc288dc5af079b1e6c3d643c38786008c1e65119872a0f1288bc68f0d51445625284c6a227129426551098cfe166c21291090c214446252910f8776132a886c69d0679442e183865ca213186c35851078cea16ec2dc8057072e0f12882c4a3098d440e2459101860e198a87fc4250a7d43f61dd85bea1f704240d850f98916164a87bc61d0c0943d62cd8610a1e7167c01a50f18b3e167401a50ef83c206c231ac63501a943b61d3844a9e07166c2dd4ea586260d92749cea51d260c9c78150eb8b2e181a7fbc2df1fed43a602e87731faa3eac7eb800f0481439e046845f0f29439604780eb01a9438e00f823086e70d7c1b950e1885e10c41ca8452a1bf0e441f990dd87a6436e8158070a1b3077407c86e88db71bd436d50d7807a037c14083ff00e143562d08610a1a700f41f383d321a340ac03740a3808a028a752ce931d49433e08790668a73077c08781b0836714e40d950cd8b421912865c6490c41432634a86bea18f0c940a150c583aa0ca40a150c382b6058c26d81a0a0d7100435185f89fbb0abc1038fdc8b9316a483545c38b86172433d439f86520db21cec39f073a19ea860cfad0481402e194900b0df608fa85fc26b208942f625184c4a17703b47dc50b980c6079406a50b7803a020285ac59b0b7142ce3138614a0b3018c82c50b185b207a437c509583d24252857c645215b168430b50ab81e601fa314c62901a942a60838162a14f015c1e2506d83ca018c83650a582ba00c41ef50a38dba1c22850c0490101427e00f807ea13b00e40dd81eca137090400b83d2a11b11c4846509987260f7a84bc2c30c96188284ac2e71ea5424e2cd8616a12316842eb508f8df60912846c393210d422e23883dea1130c9c7da508789d20f7a842c393210713641ef508187260f1283fc033078d3d9e3ca86ef0d9e1dd47b3507da0f21b5a83dc40300e93d9e038800907a11c4e161864b1ece09021d9c2410e2e1c7c38987750f220ecc1ea84f50bed41e639d82faa0ef185c2cd85a9047141d61088238a0e70e341e95071820e056a7eec2c11fba0a82837cfe70f05417619390450df63ed2828c0e9010141263698074a08f03bc22480a2a06311643ca502d80921baa813c399072e19ea812c06d1f5e3ed2811c0f909294086024807ea03b05ac7da501381de02821a0c04f20d10ce619c867306813f96351835a8dcb01943724fcf80b23f92371c0870dc53eee02e901c9f6f01747dd47df808e01fa3edc0dd208d1f6604690228d93117436446c380be1b0a3ebc1cd1f6d0a7e045829e8fa30b1417d47c9811a40923e2c08d20911f0e16790308f77073482e47b980ce41423dbc1cd204d1ed60e690128f5f116481647a985923f3a038c05900e101b602c806c80e70164039406f80b201ba03ac05900e906a604481a8847f017411f409f810e027a150c08b054106ae04481aa835b02240d643d580be0f521e9c05f07a5026e043809a882b023420a43d180be0f421ecc05f07b10f5e02f83d684870174121424780ba091a120c05d0481091602e82448297016c0a5414580b605120a3c05b028d052602d81488287016c0a14413811a104a20bc08d082d0276043809c8547022c1514419811a10623cdc7d10f351cae3ed872a80331f2400c47a38f921e8a3c6c7c90f191d363e4874c8de71f2437947958fae4082360c7d70d811de63eb87b48ecf1f5c3bc475b8ece1d6a3a3c7670e8d1cc63b387308f271e543c9478b8f2a1e2a3bfc7950efd1e9e3e187ae8f3b1f0c3ce466d8fbe19b23d2c7df0f511d963b287ba8f231d943d347878eca1e1a3c7c7910f711da63c887a48ea31e443a8474f8f6e1d3a386c7b70e191c4e3ec87688d8b1f64389466d8f8a19b22aac78f0aa9006636280188d831b0400c41ed81ba01640f6436d86be074c165836ca08b01748224fb5820a016c7da4ffd80ca3ff27bbc0931eed3de60498f789ee3024c7b84f3580ce3cd279fc0f51e7d3d1e07c8f468857025421540a7811e029a12cc06504b110b604a842c854f024c15342a981260aa2155c09305553cc60498f30855b024c156415b80c6056a0b0c06302c1058e0318162810b018404240a3811e028a052c08f0149057e031815e82bb018c0ae41b3812206ca0d8c09103610f7e03383de9eb70e6c7ad4f4d80963d32836c2e71fdd07b60f6806c9fcb161c2018fe4a0d7169c01a472f8f861cba834c0eb0143023c050506780c6)) (q (ReplayFast.packedGroup 6 0x47ec4f0822313dd47ee10f8221141147e64e489d7044a272a8fbc051014147d6025807ea3e7008c1ef425d840a09728f8c53b1f2547be0e680e31f8147b6221857b222a0f1278dcf1b07f20ffc7914f1b9e2e101478d51eb84c23ba28f4c1c301b202728f3c03f037e04928f2c5b923c719d426551e184d20b0c07190e907b2004400b91a8a3bf14c429784a30995477603380650d32175a8e5c3eb2395476e012801b026e149409751d986521ed28ebc2b5013d47562cc85b8a3a708247dd51d1a30616d238ac2c90e29473e00a83d884bb09748d451cd85620ad46c34d99856636628e5c3e51b4d47262cc85baa38f19d433784ec9d7b1dec38b45d9859e40ca2eac5d90cde1752701c1cd1b7d37de6fb8ebd037e380a6fbc1c3037237da8dcc6f50285454e33f86b09af310943084d5d8d2646e26aac1d122a5354e6a98d5d1aa206ec6ad4d539aa635540df8d789aa7070c0dc8d52a38308942da50dd802e001c86e50d380c601848e04efd871a434a76ecedd04e63bf28e2c06700c6128c27650cd8bae43342ec4d6b82ea35aa8e0ce27238205e48e1c16d1ab147060318e2700c246fe6b581691ab9389e0bf817b02e2389a8dec2470df6052a8ddc68b019a032c353868f0afd46e603380650c5a1762345c68b0d4d46de2a4887ca36b019c03291b38b32175a76dc065236609f413b8edaa36701940308d9504e236123b6c06500c60de419c422b840a1db43b986c51f561da41158243068e17da8d8c02104b146be36a877107da0f44004806ea35b183430785d0a357099417d51a985863eea830c17120c11b0e3618240a34f137c0c6815ca34b0e341f183d0a34708148d0c2d10481467e0258082a33b16842e8503b85c640ea800c39508551c9e34b86be8dc3085412c41a986be0ac437081a9000a004c80046e18e0a1c0c39386e1053e001c04d519b84fe0bea800c2c1200146660e881050295465e1d1867aa2ff042c010812e8f530b24123472980aa0f1a179c11309ca058a178c1d502950a8602f808d0bfe08241508fbb04821ea438f82f10eca1882150d17f05421ca47df87650dce0bcc310517f85de0bb48bf8620a32b15446194cf599ea150c2a38a6499eb33d42a88a7aa31f43842275189881618028c3c06302ba00a406a516f8f3216ba8b6c4a322c71a7433d511d875e446e2cb85aea233076c89e51178cfe1a92860c59b2126447430850ad884a114270ec5bb0b72015c88c4e0f8c3a165c88d86009beb149488a4de180a2029a448c095012642b243cc5270d5120568608070826304c440a889922c621e240ac13111221a9c3478814917f1e242694891902e1ab42918551112104c67be8130909715444254131a22e04c445f80c9018e03140498853105e378475c88ef1bea23548b5855b230e0dfc4788645231e23aa6fac547105d378675d80c7018a02540478093012222dc04c8de1053a23ac8498e0f11aa06946ee83250b4237d430c863706fd383e47388b7018e0314047802d003a45ac2ad88c507960dfc47883b106d238726f0cebb018e03140478093012237c46f081a5064a2354707855b06fd445e45f8f7d11c6445c8b4d16b0a82235288bc8bf1efa42764718f8f8a922312786c6931f1d222611085b4910b03240628578910311ec328487f83964272423c5270d59205606480c50d1615fa3fcc2e9057904c609888850ff222048b5854910fd1fe62a08884826322fc44688471d76032406288890a66147409885230d521a2c2c0413190fe147440a81a5017600a400e80911e1a1a2c35485290ff204c403f811f1ab605c4712451d8a3a445a786c533019203142c04889902a03240628095005200740498091110245ac2ab855b0a7e19c433a86a90a52455c0988617111122fe45f88151e1a154443f4f0da2d6151c44048bf917e45ac8b4854722d922fe8c4916f22d2031c06288bf0aa222ec2a388b90ab60dfc46383691e1a154c75c88ae9e1b231c2fe80c9018e024c46086451e19464e0fe8130917f45a48c988bf230e154c45751938aa245a28c8cf290d65461e04a80932126023c016801d230d463e1b48f0ca2df15348b7518d8c361aca8c5c6250cb9462642383471089461e1e48450a30b154c2a388b0a3071e743a251818a3244128bfc78f0dd945f61128deea2f7392c0dd8dc4a2f345e410f8225107545e641a822110d53ae604a808f1c9b122c2274e018b2e16c2444cdff053a031c06288d10ab60dfc4448e009bff024c75c8dff037606fc7264dff9d72023c0498dc9037237fa8b5c095012245aa8bbd17722f21fd409187fca2f3047c08e8860a2ef1fac4088121103945d62cb829d0822181a8b5c4a50a7d45862a388d4a1bf128c28d84c69d770314014816302b645ac86f8ebb0a8e45828b9c7a70eb145c62ef88aca2c3148441750df8052031480781629d77148446a4eb9811e024c0488df11d72070c71e488991120da44764e4f88ba437a720c095012642ca700c08f012239048b08e4f037e3802720ce411d7545be8b48814a2d700a40628163201e45ac440916d868e21928b5d16b0a8e20528b5c54722d30d1c408500f812a02448075167838606e46fc51658c4e19828b1c34710b1390672081c31be945860dc81bb1b99148634785210d513f267e4915f9f5e050a8aecafb15da0eb456e515b8432) (ReplayFast.packedGroup 6 0x4b0e2cc85bc997b4b0c65e4cf18c3a194265eccbd0a96150465d4cbd997a151467851358b3244d299bc22f0b81141e2838c92a66b1414284850d13014ade2cf822d0b7d141e283850b195949b61a88ae09a07340c2878c90a4930bbc15b521d868e2b1268cc347159533962a485431a5d2efe5df8ba717d6140c5e34bbf977e492495b4bbf973e14245df417d82fa4872649c9b9130e140c4d044f988da15fa278cc9309e249b427c4c9399ca324c68c4ce599ca340427e8c86992713d42848c92a6670f7c2ea4d19995a13cc68c44f999da13e4647533180c2019414a532f89f62e6a996c5d70ba20944322532b86ce0e22994d32912aa14045e653298a2613ec4a8532785d20e22992cbf70bd22e8a991c61d1e554a269448450a4bf025c92f5321868e0d4c4b7531f87764c761ca842ca6370d1462953198c3a454a97fc34725fd25161a98944a62f0d4c4ba53158d36094c2cc85d2a6270d1c6234ffb8d363fea988c345135d4c3e2348498a61b1274262530b8bae174c984c47307bd4c1e1a38c4aa60b0d4c4b45303868e3152980c21104614bfe1a9896a97cf282c2a68be6a5fb153450852fb844a088c54f52f98cd60c7a97bc69b0b4a19ea97ac0ed0cc14bce9788d2f0a8e2a1a978c5410a9a29f2972c6750ce24b92977cbdb0a822f927efc0d31fbd2f669778a070a8e2f62977c5410a9a2812976c35312d94bae1a3835115994ba62f1850f0b624b9e79786a4a5cb09542ed479b8e861e6c18f92db0b654b8e1a988f8a5bb129496e482b8a9a20aa970c59f045a16ea96fc6990cf54b762629115072a1ca296dc3a70236132a96ccbeb0a9a283a96bd2d714ae152c54352d78aa6153466c4cd599aa152c2a68a5099ab33542a98a80a5ab1a6c9034cdba5aa336c2a98a88a5ab152c2a68a58a5a74b4c5d78553140d4b4e2a5854d13fd4b46252805700a6132a967c54717794b3696685410a8e297a966ccf10a9a2972965ccf70a823402963c551258d4b261a68956a58f150c2a48a76a58b2adc1a58b7c96830d1c5a052c38a86153c2a48ccea5831da43b94aa584462a9295fc0211ff94af62a48a1ca577153468050f38b8216ec1df90f2a57315345df52b78a1e2e6295ac54d1a054ace34d833ea563152450352af860e1982956c48b0cb54aae184830101a944762f1911c997f154c65f52a98aa62eaa953c54f14a14a962a789fea32f0e848cb52a38d361742950d29f254229242a58a5ea54315342a98cbca53f153c2a48551149d4a76533855319894a6e8c1831ea5333cbc88b4e579c92395c0dd8ddaa4cb118c9324c9789ea142464b5297873611ac21652958886118c26284a7094a10c293dc0c1018649ea949c0c308614a461a889cca51f0d1c1a88ad0959f0d44567528d8bba178c5d24a438bba178c521528b92be0d345c252898862118c229523f812a00d4097923e98af0d1c62b52878062008c09a528586aa257a941c3a308614a0634b833aa4ff1a4c2ed527d87460e542dc527b855200cc21852798a0a14246574ca98a0a142465452778bd21a9293ac0f9093149ce2ee8652a4e31efc328526f859e4182936c4fb0a1e320a935c4af0cf549a61a58b7aa4cf015c1e4526588de1982915d22b033d24a61a983511251498e3d68606a4c3445c352868117ad497e23b8452a4bb04ec269525b8c3a3e6292cc4f31969495e87b861d24ab1e9c3f286b29f8b016c7e25253948a177452152518696251a927c34706a60d4448b524d83d60e22278c5030a0a13c464d524b8f9e1a9243ec8c3068e21f2924c5030a0a2e9a150c2c1054106a616281a8a187079c8614fcf81c23f3a371c05d0dc546be07091aea3570b148d5506184d641828cdc2c5233544ae073912aa0130384804437385960dca865c4612195402e167900a8e2709a43894fa585863e92923c0f50fbd1b2607086c8a43311dc90c51e78206479a8ebc04123ad472e1f991caa48b11841eb515185b245428abc1dd22ad431e0ea90c6853f0b2c14f47d181c61f423e2c45d0f89480622b9200a48706548ff51fb83c647ea8f8c1e323e147a601f91e8a077079481d47bb80b61eea828c2df1ee1011602290508367078c0d94f3185ba3cc2920c04f047110be217842d094a48fe1ca84caa47b0f1c262508588e2421291dc22505751aa629186a8a4730de4393476f8ede000c00890d0a1bb437412152378cee175a91ac16b0bb148ce1228fad00d921ee193887aa4633ebc037522f8cf20cfa3e0c2850f8148b61c683d4a457058485481a0a45303bc0525065855e4192361d0dd0d85489e102825f047d489623a81e90d7a15f23d4c2090f51488e0298136a443150c2a8854f1499487e48088fd0a12243a90ece271aea05a46b247fd90161ff427a8800a43726642a3890082fb389c0ba817d1ab1485e2ef9216a4330fb478d45eba42e32cc2f58ae2a42f17b42f48b1aa42b0ec41d78ada9f2313847c85213816e02d411f92118df60522907c3ef04861c6c38f8f5d0eea48360a480b507ad482e10282cf047d028e07480a2a413078c87d52078cf6409c902c5a500693cae33f8f2b0d61480e1c98f3492eb25d44af8347138d48061c7843508253dde1098f76a3d70b3c1918fb69dbb3b7413391eaa3ff03c404251fd82fe037403651fb88da14ec2be51f98b4e108c30849efa3f2))) (q (q (ReplayFast.packedGroup 6 0x354a00c1f527ff0ddc1c453fd868e281a9fdc5e914794fe619c83891e9f3d3c14a53f780ae384a827c0e7209d40a602c9028a7eb0a1c966c20b04b142fe19390be8dd303d403081e90dd1477604982dd01a946ee22e839107a1086e15582a7043618423ddc10f23e11b6e8f486db0f7520ae07a858b1925204e2cd8612901f189c32e40cd907246ec41580cd101e20e41a38812a38f189c30948138eda204a8ddc68b019946de2938f48a36b152441c429184720a4278fc0df00e13c061a2888a91c3067c09748df80ca018c19c48dd868e0d4c3fb48d986260d8a066c0cd019615fa465c3251e01230e1f38f1e8d1f1a3c06680cb0d2615fa441c75506c11a3e032806300c21a3c34e8883118621c44458343068a2104404851b033e0e1c14a48c38d3a203c41c834710271534409480f9072153440748838d1e20e444185491185220e44188390a92217a441c8390d3a0d1c8db4867826e067241cd2cd10720194030886711be0c1c14a4867a376238443388cb0d324b3441c806700ca018c03091dd236a0a4c2d091c727e6236410e88dd09de220c2ee868326ad4fce032806327e319dc337833e90cf46ec47093f1068e219a9f8c06500c6220c19c8883099e033406583790afd4b3696693f1027223829f8c35110cd4b36441834310cd4b1e0f4837ea2570b1c895437383a60dca7d2c3271f49475e96392cc81b7036c8eb53ef8d223c9a907c4d1241d08ae13c822a9f7b016c7de53ed8646482a9f5c2c50dda1cec8cd53e987f200f403753e78e361b5403691af800e0902868c16b235e0fb47ae87b7002a00148684d55811235529f2c0491f094f8e34986430d7d4f8608d8196a7bf03e47f753dd8a4a131a31ac6330c694f6e16d914e86fb0df41bd80d4a7b314942b081fd0b26119c2b38163033e3e5403d80d506f632a617f83889917325c2ab8ca91916143c67e47dd8fba445a48fc91f06a60d54557491f929e0d4448f53d78182030c32253d5819e034432253d38c263cc42ed53d1811e025422853cf8122025429f53cd82ae471a9e5c69b2793094c0ab833ea02f024404a80c5202d4f1e0a6833ea78b19c43398118a7870eec2dc5337877e4cda9e0c69b04a64c2a9dfc59d077216e2458c5430a9e22c20d4c0db03514ef633b866f06792286280851511414eee2e5867aa10347242cc8253277208bc84053b98d36175a942c4a509523e4a935c29d056d3c265de854517553bb6555850f15693bae02982308de31bc40924ee58772129c2654ee38c4a184a70cc69924d5340679893b299b33364680854b198933662a4854f19b1381e7038eeb05623b8a709c095250938267048f091c320acc7764e099c120abc15a8e129c1338241588ee4a76f49e48b153b588ce15fa99cc67126714ece2ea8ced1eb54ec616a82aaa2c712ac8b1533399da4cca9d7c2d505b6184a9d6c59b239218948a58612a7570b5415353a9853a0d829a1c0bf26854e9e0ef815ca74b015c2dc53a38cee083c9a453a186920d3c5c1539f833e054c0f2837ea73b077c087815aa1c700bc8715285872a00d2497c92f25094e6e1a88adca73305140068794925f0d441a9892ea72f4e1c5975395874210aa9c9c33f067607940ae53918cea14fa9b5c0bf26d513e627c853e92330d7c48c538fa67614fa9a2c663268a19729c6c69b24f219ea9c5c33f2713044c33d538797260a745fc53858d3a49aa93cc31724f1411e0289046a707079c0cf414f829e065a9a2c469092949e618c80349927119c24a45058a0a25ec2898c868a0b143428289808a0f141c64993451a01340e34e84af063219ea65cccb924f2340a9c0c15306714dfe33c833a997332e468885031a8d4db603f828c9d530c6c33d476f80be1dba753c10b021a19ea674c67f26d92f4e18c833a968b2e141a58abe9357187424d499797a613f45d244f786ce448a279c9ab09e6142c27b8c9a8837113c870841b1eb124e62848515132d24ce4998b450a2a24e2499c4fd0a0224ca64bcc97191613f46744ced8d32174a4d5cced134213fc64744f3930e13cc4d54d6f9d5235bc1f68ea6a6fb0d0c9bdc3451259349e33f86811a4d4de65dc854517c54dde2058606a6eb08941118aa2a6e74d9c5fe46018b2e18029b8c29520420a3a9b7c5e30bca177457353698c3a450c88b527187624da2778c79924e1387e70f8ef0a69f4d3c15e536d8d0a1a1c61f53558b2e08941889354a6d7030c2c05369875e3202976c48d090a0352964d2c925da2df2964c34725914a6e621834717b5451e112929b228d4d9e2ef8ba69a8b35142ef8caca6cb1a6433d92058b464812986c3a726192f365e684fd173d4d8e1da84caa50b4a1455f535984424d629b0c34d12b54d7e09d8338917f22fc3e54b4196822cc256acabf068e2b527c5c69d1f154d76316865d2162196a9adc0e70c9a0b1c7ed53598bca4d5e3528f2f1c012a961128aa4a3230ec49ab47bda3221ef29abc3af18f54c469888c40893f165c24f866d0f2e1cfc8a384bb063d4d5633687971c012a965528b30a4ab49549a9c5970c054d4611282bb1c024d3e398879ea69b088448a44b5806612d29a5c4ed08e215f29a4c5b900ae08c29a3c0c30afd4d162888c8ea687034424a53418226057a99fc2ef0ca543b620590eca67b1da42fb533b88da10b299cc4ab2615) (ReplayFast.packedGroup 6 0x12c03086bd26d60dfc29f83951c2649e497b41878096027c07a80e901e607ac2c98519097a130c21d8389017e030405d8061030e0e5410c86bd16a1086604f80f501d203cc0f585930a3212f4261804b0a4a10ec0c38389018602fc06080bb00c237947bc821922b61aec97b837e9bd338cc7178e2d1c4a38a422c8e6703963eea6f2c3950e7243842ad8b5186fe49e408c92d491970ac49ad47398c2619dc2d48119247d061e0f583890182160c227853f26d61af41bc86610436061c18e81c30a6b286c2a28a14887707ac1c480bf018206d40d8855b0a7600c408a837f089e44d41e340db839a036a18ece331c6238b47158e37086e19341588b50830f07340b680dba00a050a04fc1eb23ea027c29c9209282d027e0f591f502ca232c29285930b0612dc18e84cf220a061c06d809f039607c4385878d087637a428b86a31bd510ee0f591f502ca160c04f81cb03e21c3c39d87090dba1c04385878d0a4a164c18e85570af644140c38563099e232c7ca84b7037610ec219809d000a06ac39c85170a6a3aba39cc5351d5e1a8c758443b82ca096c2338061092e191c1838389227a1ce428b843b13fe206c1a386e906ea285239ccea10dbe3a6221dc5170d463a6c36f843b1d3d1b7e16082fa813f07ac8fa85250b260c7406d9105030e158c0b288cb1f2a096c23380610b06377404f84970c8e0c1c1c48e7d227a39ec16082fb0e721c340e281f2813f07ac8fa8525063a44140c381651196164c06d8ddd1d06158c25184cf08ce160c25b84330776027c73b8f2f0d32084204fc061013e1b7c3c685170d463a126efc2050481036e22480a2813f036c0208e7d013e40fc1598e7a863b07ac8fa8165119614942c98f9508ce01842c18e6305120c1c17f828b063a125c823832108660ed47068131030e3b2c06a81c903e21c2436e8de51bbe39fc74a83231cf139fe1918e8a9bbf0c8c6ef4de59cfe37947478e9583763996020809c9cc73e5403083891cc607a47638ecb06ea12a40b1819a863b07ac8fa8165119614942c98f9508ce01842c18307063a125c0f883b5039e072c70681871d9639fa731cf9508ce01841c481e91d8e3b2c37484a503363aec1bc8580863b1c2c7f381eb23ea14942c98f9504b6119c0258061060e0a2c24b904708660ed418e8e0d030e04ac7658339026200d410182429c1b149426386710cea4c2a18ec7090dba1c2c3a6816506ae38347f28e971dbe061c18e8e649c1b3a54706818723d2398a465c1eb23ea04ec29285931f2a505c0e6825b08ce01842c181f10e161c243838fc31fce232c7da81490286133c0098ecb07120a2418382ff092e416c1da8f3504863b142688ec89d9713040f490fb1d8f07a42338ec708863b2a763c1e908ce3b1c765c53f0b020df435e923902613b1e2338497012a425488548cba3ea04ec29285931f2a505c09584c108ce018419088cb071207a4098920927b21ba484a82bf05c63b1c221910b092d3b1e02d853f0b02133c0a281051d26439c1938eca9d270c9c76348cb86421dec09d8f9508ce0184144830705fe125c21983b5088604c49ec86e901aa3a4c2b18f3511960e4422e84150bfa4ec49ea8327064a3bec2ff8f0491970c9c46554178a4a066aa0ac0f50109504e833801f1fe1504610982dd04b14e9e08793a6a81f0c740bc81c311ed50360b0815f017e427aa05c0fb05120202a04d1a30e3e1e442fa422b84560f4aa03d0e907a6501600880171f75500e1ca933aa7fb19449008600a7f7041c0af53f985d2195a9f0c153033d4a7e31685d0a4cb20e493c8f8aa323115c2404f2f80ae08e2778c2550461387e31785d294bf094406a48398b460f6c2eb43a38cea14fc1d1933a8fc711b421547cf8c3a3bc4700443f887e281a264c5dd075e14242da8f2f24ed12e61298338887f10fc4ea8a2d09722a142648f7d150d132610e834706a62874483883910460c4c33f83072802442c331861b08d213241b383750d664f7c06a87e101ea1d0414a831f06624f82264c38927be093c9fc44b9945a0c4c10e89d51efa2a1c1a38a1d0f9e1324540822d045e12e41b38253150e0d4c4838347143a208c41c8339029a00d42ce93bf0b72297c1db929e897319fc35987e10e824fec18f8f990972046c277940914be441453644c9843a1f3c51e85dd0cfe132435847cf8c36187454182530d3613de2d085d289931f843f187e50f321f3c36685b50d4a0fd4328443f93aa3df454391c91502132427b8a850bba4644174830505fe387c50e8a0706a6241c4f68a85087e1efc329861b0c3a2a0c129869b0c2643549e982a704323e2c7ad443f844a1e6439591c11c020af41d38a83012e10fc52784530932107c228519193aa3df4147940513a9387e7be93fd150d13de5038f7d150e208c41c834706a62874a0189068993472454089d51efa2a1c41188390cea19dc3378a07068e0d4c50e890709ee501c19f833b1f1605441ba8a6d28162a14183828d00f606340c38a3d01aa132427e926513da1b2c52f8e1f08a24642a05c6771f1629b4337833b06ce17742d08a8324b6502627e8a3ca80f27547be9405950e281c1a38253143913de5408a87104620e41d384f728062a1227bc66f0cee165433f85dd0b5e1e5c79485a104a62a0c27b833aa8070c1c331865d051e0a5c23482e501ea)) (q (ReplayFast.packedGroup 6 0x3640e2858303e61c2436e8039013a10cc1e385991d4e0a84097410983d6006426181c501b204940058109033e1faa084c1eb0032130c2c992030aae158c267839308ce3d7c2068583038a03640f9870b0f1a3f0c09284c1001612dc08486f10a2e1bcc07f812b02161c3c0e681448e1f19ec2cc8d770bc62422379c1eb0726019c02a803508ce3d7c903819f22fd1bc66ba8d7f039a10de0828144821304247c9440d81b204940f580190986002c0cf81c511f90c760e281eb0032130c2c984c100aa0254221857b072a1ce42ae855b05421fa41e3831d0ce604bc01781b707123de440982e7226a0dfa0dbc59b036d0c762cd8ea7025d0a860f5801909860364092800b033d07be0208de300da406476e83f11dfd04a631d82a50c2504960f580190986164c2608055038a0364005858300c6041c0f3812503e61c2c3848fd50da61b740948095088615ec1ca8e130e72155c2d490a924f219ec19a8389036f4ebc37c412983ce13040948177a1f614fa094c4c30b26079c083806308ee130402a811b02520e24174812f02ee06dc30d82db0df220844088817104e0c4c32a87bf0e820c7c2a28e64836f0e240bb80fb03ce4234031846703de133c27581531d76040c37c803505fe084424b8433077602744f78039036d07be91587270b0105de0f3806308ce3dec32c81310e4e054c2c041298986164c0f38107211a018c23384c100aa025c1c0812f1bf237ec094817706ea0b9c17190a90206133c01a821103de00e40368edd1bc6026c1f88e0883df07b40dbc1b71b1d07b6020905f1b32026a0dbcd9322aa36320bbc1e700c6164c23380d502ee15849cf4177a4560de49b54129817604c40a982a0824b060c0f58593020e079c0b2815d0aae15ec267908d01b206dc0bf85831b6236dc1c8845d1afe072c0f7870b1faa0f62080d15b054d006600c817901b2002c0e28019007e12dc2c18101025207ac5a881f30e161c2437986dd024a479c04e80ff02ee162c8088d731ad210dc8f88d7082ef164c6f98e251ad104a625b858301b20064080803f03d6002c5a89181038a05dc0f9870b0da61bcc6f1806d23ce04a41a8890f0a46164c7c38df324061b6c6f4401983d603640058b512302071400c85930a460c7420681eb0b26421401c86f102fe07b2378c1cb039a1bc49d3870f1c6507b60f6890f081f0d4447b440d81b2002c0e2918103d62d4400c8593063a42146af8d6307d6359a18ec1eb0b26160c47e817f1ac60c748428d5f08b203649d390111ab603fc0e581ef0e121c443808787035611fc2998433086e358414dc46d2001006606c800b038a07ac5a88019053605fc47e429b8b1638946b28d5902de23f200cc0190b1637ca00cd181240607ac06c800b16a2071404385831c1a072c0f7870b0e121c1c36e8e2b1abe00e404e809b086601640e5858b08ce389426391151ce238bc9ca8181020a39bc482840f081a00643ca820305360afc1538e689c570364005858b1c5235941f78d669c530fc41f98e749c4b46042c581e7098e12a40ae4e0da406356c72183f31c8d37ee8ad8f789bf307a419a84eb24550bd680a82f49be706cc2634ded84e601b26f4cd691d060fc47404de78e1a07c2150c1e706f20dd415090b89bcb0d9c9264de3807201ba6eec0bf01a2125a5a8c5250341232e08981628e73118c98e470f87da38ba093c01f024d1bc67218e4507da356a371c1e303611b6e0f38160887705e418ec1eb1c4e470a150c0c922d6160210cc057006a0ee4797409f86620e22005c1eb0096027c05f80f501e6164c28c85250106002ca06815d063200bc1c4833506624e2c14785b71e5d061e1638fa32255059e10382af226504060808166824f00c41e34103806600c4371400b83d6027c07a85930a4a012c041825b01d2130c25e85230a3203cc05f80c10b060e2421d800b02061af410c837f06320462081c661020607340b6913903e2036c387873b024e061c6e58dd52256376a0c3c1b90db5049e6fc8df3225637ea081cde71bba36fc6f18ded037205e4326890c801712dc025809f01ea03a407981eb0b26421428c84bd09861494041825b08760e2429180c3017e0304030858302060c841bf855b0d761af4330800b030e0a9c39c900105420c740e1803f024e05e40f941278e161bcc093834502490a8602d81cd02ce1bc404381eb0376395c71f8e451c7a116c465418783d6160c25b8203042a08448ad8187039a059c39c90010de206ec72b8e3b1c7e391471e8e431d26116c1504739889e1ce420d46f182da1b6e487834711ed059e0e68167038600fc37881f0830f021c6f481c3007e2d440e581ef0e161bcc0bc81248017021c0f5838901fe004c6f282150422002a081c0870096027c07a80e901e607ac2c990850a3212f426185250106096c21d838900c2061c07f80130432379436d8f31041a002e0058de902062d46a078e768017002c0438b509bcb02ec91f80350a7e4dac35d83790dc70c6c81346db801603fc043804b0106096c07980f50176018401986db0d764f9410a86e316a3073408081051c7e39147248e3908b60ad49ad46db8026096c06180bf01824dac1bf853f04961ce421784330dc61b6c0828e3b1c7e392471e8e4705621c4a371c013000a021c6f481c3020639ec73e86e31cf1086605f80c10176) (q (ReplayFast.packedGroup 6 0x15342a391851d722332478c3bb27a1227e2a1889e91d70a4446985dd119d059e0738166916322c445c8545115d0a461488f7d11c645a447548ef819200b41ef48eb9efa0a4484e48b785660ac472d42918522032401688b70a3a0f7a45bc8eb1d7222dc477916b0a9e2312477c54511a923ae429889911de0a4446888eb11e220bc47780c9018e023c014801d012602442fe829d0c3a19147668e17034a06fc0dd88d51cd63b548b5919291a3032401688d091d723ac7188dac91a315841ef43b18ce619dc2e8429191a20ec403480c9018e04c434d8253052239242ea830706f20a826dac25305290a4600e802b0d36094c8d982909b5b45c44734d8787e63c6a468cd8711a1366e8bd8e389b1737f475b81bf1c95361e09c813091a30ec414188429127224c14e88d087630ec409885992772094c6bdd1c9003a00ac11841c59bee07121d8c3b1026122b63399236879737142d68dce87630ec46bd88ad1b0e1a6c12983ca9b0f0ec4456801d00560c1c11c840c9af71a2c47388ad04a6395c2ea48ad817642da2bec13911cd0f2e06480c721990ec61d88dad1af6031c0628095012214fc33886750bae0dfc12986a71b6a239a1d8cd8b1b5a366c06480c5005a00742be85811b0e1a6472883b10b160f248e588ac8763239c1e583b09ca3128c28c84ec9b1735ec6d680c9018a00b400e8d8b09c6136c807857d1b0e239c1e5923d07610f2e75c8e50876323144738d9b005a00741e588b7076222b41f78da89b1703240628095005202440b1858106624e449dc4d7b9efa35ea6c3c0c9018a15f428e85809af721cc473801d012600ac04881310d36392444c8843046e088c6c58d7b06be361a724c2530bae19dc19d4db59086179c4564dad8d16239c6d6888d1cae48e26d6c321026123a642888e9053a225a6b6c6930b4235b26cdcf7d11ce024c6cd80951b5a224447585ff1b6a392472bc62d1ca345c44774e498126366c04a8dad0bfe36d447380c9018e390c8578eb9116e392445683ad1b493926016801d116e0f2c208916b11a9390e064901698cb00cc018831a945b0eec8f190fc945331945168549145131962a6855118c938fe01884b11c7b1b8c29f4e3ba5ce446a485c5e3121538de5338549150d31ae2a6854914c128ae71b8c6b0a9a28aa71bc5470a8228b2698ca7f0a9a34c2719c453089e0e9c2058e0e9c63024c04a90929c5f176c7ad86109c5b0c9c06d4e2b883e1842712c47320b126b61a989ac9c1b0d444904e0786a249a26fcc53b1ea137ce55a8be504422ca25b1d2fb16c6087c5884ded86a2249a6f4c43f1511378e64485dd191936de2ef89869b47299c0908a0e86030c0412782949b43357c32d4adf8a122b7a6cfc63127bd3676318865c830f039c0c34d998626365614e83649b2716843094d8f8b4218dc3094d8d844238026bfc4d91eb50e861d08537086135f675380349aeb0cec19f81e5271645b40ae49af935e151c4834d73894a131c6b8d2090a7d35b631b85d09ad3008483f40a7809a029a6b2c6372471358e97f89549ac30eec2624d5f88ea4f6a6adc47508da43526acc6930c6e174a654c4ab27290bd6043827305e91c9ea0083790e4e0e240fc8634921b128c34e815309d9242e88e850925cd23ee8c0851911c30154262481786d20c541b0404188ea01023f4c5a11dc51e36245844a8e7f189486a471186461c22387c09305c24f7a384c2cf04891bce1228fd324591bc6338937e8db7118436146c189de1a8c3568af2881f0b84154440d84a60a3a18ec1e70db616041ba8726838b07146e842a1a12219120f9c0f51e6a00b401180d501020dd465441c59ca206ec7214125838606fc760410b843e08845f941098bce352a06cc8e710a60894439409b81b2070c8f490a303e5021e01d8dec80330a0403a400b807601ba000c0d900160064261812500720002020c2e70c8900e60b6817f030635d2000c1eb01b2002c0e28019024a160c0f9870b0e121b7418e840d0212130c2c984670e0e1b4c90480410216015408d80870002096c0cf88fb11ea23dc18986f1063e41dc39f890b0ea60a74752887f0541000604381eb01b2002c0e28019024a160c0f9870b0e121b7418e840d0212130c2c984670e0e1b4c90480410216103c15f86c10de2026c01c8001039635ea378c0971c121bc46c483f11dd11bc615891cd07e23b82360c4c300aa07ac87188e0881f021c0f580d90016071400c81250b0607cc38587090dba0c7420681090986164c23387070da64824020810b098214fc04b840f0711145e13393e6881f01540f4819f120a04bc3f587e911ea00c487192ed1c0e23fc1e384112126242a150cd9d1b360fbc6cf408783d6036400581c5003204942c181f30e161c2436e831d081a0424261859308ce1c1c36992090082042c02a82a08003021c00080390f2a363422e8d8e8543067c1c4812f03df00bc7bc41ed805e04ba085c4c30b2603ec233811b074e042c24b83bb033e23ec48688f712120c4c18f85df23a1042e183819f0d5a243c20788f28083010404d809d0866042c07d8497060e067c479821f11ed042e020809b20be021c08581ef03da35f46d18da11e6204141c886c11b2907be159821d012e07bc7988e0907e23c1a085cea11ada0fc474e410982120e4c0f580190986164c2338f5f00aa) (ReplayFast.packedGroup 6 0x120a757ce171bb611d470b8ddb052203c40308eaf0ee63eac758c1dd01aa0afc17082e51b92371c104826904813abe1c68ea108b20f4a750c3ed07d20f846a88e9f9bae3d346e74e9d8c1a3dda74cc27d0dbd3a5e8d880809d2b373c1e583e5225e3a4e96085f49d1f0a2495f80809d173d6c6e84e8782da3ed2741c38f11ca373a740c08b23a508f630d823d079e175273fc2691bb139f607382d104ce0fb436d4e7b9b9e1ce622187389cf3018407a8e77a12a39ce1488dd89ce3117422c8dd31baa02543744e6f8886373a731c61b05d239bc12e80e31b8619747314e6f88e207a43258269058614e46e081cb03a2370c6df84e90312429229cc5391b921c5438f87650c4217f42ff8dd30a763daa29cc47103d2018489e80f11b86073429c8dbe874702a413487150e3e1d9468b85fd0bfe374c1d18f6a9c23080c1048dc905be0aa268bc64b04d20a44161909708b6375468b80070412372416f86e91aa241f40384d178c9609a41618e1104810976325826905860974045800f1b92090416f871f05561d942fe862084bb0b0c7dd825d041237148288dc8874709a40e480b5074611dc25590db1b86072c73744ab873611ac033864b04d20a44161913d1b92082438a87130e361c7c7d982af1eba1d943678dc50c4217f494b84431b9e435c6a88f35204236e47af84cf095605946df93e5064e03fc0a343a38c9602d40e482c31baa385c6e8806708d60e6c68b8e711b9a0e8c89e8dc90e2a1c7c3c38765209e188421985fd085939c60e98e6f8a76370268bc39b08d6192c79b8431086617f424090970f1e1e121d1cdd51c2e37441cd80670c360ba432f864b016a072414882c3047a14ec6e081cb03a2370c6df84e90a6e345c0ae8161003e0c849c682450b421c7c1d187870866413a68bc0f1031607ec14a8f431bae445468b8b209cd337541618815052201a4174903d08b2116c6e88ddb00ce39946e180fd212a37348ec8dbf09d23d6a40ac003001e2052732c1dd08e2019c2e68dc71bb20b0c13482911cca436406a8dd501e235442028e6b1cd2374a735c08d08ae40f2734c47103ba019c6ec82911cca03540788d510b9a371c7ad84e91ccf3e946df4e659bb217346e3826905ce0b843188dcd1b921c547f387371e8e3754327919a9cc7039c7a38dd49cb736fc89f90328f770e0c6e681d303aa37043dd8dbe9caf37341c18dc29c97376470bc27f07d6193407384591c960f4c7ea8e169c97193407383eb08b2392c70bc7831c2d392e1c68dcf002e002432682c701ce392c17c83eb08b21b4c7f387a300e209042fa8d511b8e16ac0258e571b8a0abc6e48f770bfa432c3bc87811c2d395e14390549c970fac16384590e6e1ccc39e8fd50ef21e1c89790cb209e0e2c1c885fd08664cec6e94e279b960b1c326825b01ce0fb483c8e1d8ee61b5c897800900e1385e827854b090538467f3873705f537fe0f28dff02c2056c26d801f1bae0fa41f88dd51e7235426ffcdfd1aa206346eb83ef1bb137f61f98dd89bef3d046f8c25f1b8936e62748f349b5b0a44324864b1baa372c16c87b89b530e3423083d89b2f3ddc6b6903a9b0343ec26343098612198c07a829699a333446d483ed1e3933461f083e71b71141e28385058a0a4cd428a850f133513762a38cd089ab137426a867a9ad713842738214887b10f46c081711d0d10f60c28d6a887349e48864435886a39cc21c8dd4886b10f421a8dd29b0b07342688148968711642c383e9090523ae02a813691d310d48c848e58096020227bc62509ed23464688edf05063612468c27704f2365a466d3a3046523065bd8b39044a313245dc5490a9a274245cce4301a922be08a81b091572d0c2a889e4914f229c63d85531479229e2a6854b146910ee713843b237d227e1f683e11b55224e70e83c2910f189432d484b8a461ab2411c38721a520762cc862d0d2623442e842918522208c42588f11039212e411884b103714cc6d685451035218e0fe838885230a4443185e3104637dc425486390c621ac4118291003a00ac1838239081a221a431c86b05220d4441d4823914e218c41188c10a86212a431c82310960a442f4889e9047208c42588f110c314cc430482391e238c442582910bd2208c4134861a30a2062426c86310c1212e4258029003a04dc8b588931041212e425884d22d620748b588ab1172233445d854b115d23362a4854f116522ae45c88a71c62032406380950122156c2ab86450a7e0e8c33880c9005a0f7c2e848a7914e0a442f185e911c9229e14888ab0bba229a443c347110d22e645c8095011e3d1c22748b98122025429f84ab011e00b475c8e43089e3cd433a8671253d213642688211d72233444985491171224e14888f1119e178c4514821a30a2082426c8e90521212e42588211bfe37c44758e31112621326f8c84b1b5a2082425d16b103a212a431c4f510c5212e8b58291109637c46fe85dd0aa220926fec551104d212e8b5884b104e1544460484b852217a444782910bd220646ff82910bd238c4425829d1151212e8b5884a91d3234c2f488a2904721444748823116937c614888c10bba22f244ac29d104702540478093012202647088df10822069444a481d903a15442a9854d115e3ae445d481d903a153c2a4881b1d72208a6fbc5450a82227475c88a49b5b))))) (q (q (q (ReplayFast.packedGroup 6 0x110c216500181f63754800900988b2116c6e890058b9a376a800c0f71b8603ec6ea80d7018602fc01d808b200237441f690091d26133c36a870d200a02cc16582cd1b9a376c2e285cb202a36fc0b586bd0afe160c0f850158662058c807c1112711401602c87d70f2a36fc0e581cf1b8237341989128a00303dc6e180fb1baa030c01d808b0b9a376c6ec82cd080a1f5c7498dbf09d2087436786d71f661da47e98dc70b9a376c6ec827b080a19242fa909907953f4e10382c904c209027e2c16502d6056c6df4fad8ed617346e88dfd07ad3dfe6eb86ab030a1a8c496438f80ce0e3a273d0611b8d0e3e0d9847103d244f41c78dd31eb614ec93d84e71f26183c7bf438f88e207a489e80d705be016c04684570dde1df47d68dd7210a13646e7914507be0e3c20a80330bfa0aa27d6c0d700b6115c04680b90e1a05bc2c381f09f4b133c7bc8fa38e363d7419381489ef30b4419382449ebf004c1204df184b603d48508df09e731e0c3c08fc327313c7603080f301a93a1e19083311d0e36fa78dc3ed07e237542c58dd69e0f022476e4f0581ae02f403a800b00de09ac6e280371b8e082c7094efb80d203dc0cb870f02a6059406b80c31dfe426477d8dd09dff03ec6ea80d7018602fc6e7914527d20fe436786d90ece1e1c900847f0a66160c2bc4efb87221d7c6ec4ee1839e0b143ca475f87e60a0c1e9902b00e905361988dcd05ca0cbc19b870f029a05440318321012a11bc06a80d70ebe375c0c58dc31dbe3a7674e8dc89dbf073c04582cb01721d841b68edd836237023edc60d05511d7e06b809500d2059427781a101ee372c13e8ec90daa1d3c7f28dd88e1f05440318165064211541968d510ebe375c770870f1ba211742308edf1ba6376c6e3809505ca0352387c063065a1d7c0d08ed51baa375c6a880ad02a20594190870f1bb6117c6e980950fb6436412b8dc68e1f1c3c2e68dc91b8e37643d4826b080e3b7276ac0ad016a116422b845b1ba2374c6ed80951abe39946e5475f865a354405680b708aa054c0b283210ebe375422c845b1ba2376c84c8dcf0b9a4fa46e386cf04d63b367d982448ebf0cb46a880ad016e11540a9815102ca3a2c6e8845d08c2374c6ed858b0ebe15fc2bc8dc70d2e14dc19785c50cf53a2e190909907be373c34d839d007a0cbc6e3826b24650cb60c6832c8fb7054c745875f80d202d405b845508ee054c0a6815102ca0c8476a8dcd1d9a370c0d0858b0afe1abc1b8875f0da63f9c3ed4ecd80c63b3486d8edf1bad3ba616182c91b96410c6e44ed582a60544031845508ba11846e98ddb012a1af484a857f0b163b82196c15303123ba46ea8ed51b9a0cb419a8efb1ba2118473882e71bb53bee1ce8f349dd3054c7744ee182a63b840d080f51baa3ba622c84571ba23b8e7ad8dd29dc302b405a90db01ee116422d8dcb1ba239946ed4ed59daa03d40d04ed59daa068276fc0ad016e11541f8845d08c2374c6ed809501aa0b8416d8dc91b960824133823f1dbb3eb403a4ed582a605340a88063064211540f98dd108ba11846e98ddb012a035417282e105b6371c6e48dcb04ca1c648f88dc09d9b062c8084ecba04e44da764c065010e01b46e28037041600f401a90271b9d3b1e0ca80f120353b060e481cd039636fc6e0818d09b6043c0ae4eb19bae06348084d858662371a6b5c1e702b92a860c68dd68ea309ec1e8c03b1c9d0d6e1ad912c871737246e28dcb055e0e2a1adc0c306b50e2e13a8aa086b700cc6b583de845709c41158dc702ea0f441ad80ab016602dc16082c7029237246ed8f5d0daa021c6a8838b1baa0fa48dd8e9d1ba50f4603287710eea3d7436c91991b0a051c0a48dc11b86001405481d5012201b46e68d5105c603c437490951bb23abc6ea435b8456371c0ba835b1aa2037c1f880870d9e1bd4906435b82ea0d6c22c83e901ce0f440088fc51b8617c46ec435b80ca05d46ea838b016a118422e81491bb6374c37e82e5012a39c43b1873b0ea243646e68dc306e21f441ad8fe50cfe126a1c5c4ef234a373c0258dd907de46ec1e88dd3071647b2115c17505860c9c1158205244e376c909871b0e3e3ecc7ae87750d9e46646c28147029237046e18015000a02a40ea809107a201b46e68ea11aa20b9c3748dd484570b1c2308e7f064e091438d871f1eba1dd48e7814680870e347508459008616b46e5864f04553a4e070807084573a4c1e940438be2375c7a68dcf071a065475084591eda37141e5804304f208ac6e3828925860f4c55b89270ee60d4c99e4eaf8be2375c7a68dcf071a06546ed8e170c92372c7b68ec71b8917c60308eb11b9e0e3475785f11b9601246e28ec11bb61924763c2791d293b061488d5e9d630a4402585f10022005c1c88dd31d823ac423780f11d42018422c83d7099e13446df81d903123fc49d391871abe425412d8dc105ca372c6e681d31b8e039c8d44ec180963a8422c83cf1bb6385c6e58ec107ae13446df8ff11d8b0a242ea4ec19c2e372c32485f1002a03c43b887731eba1da4835825b04da09e403e8ff11b8e37140b28dbf0f82134419081468be33a847608ddb225e19243b9876920d61a8c12d826d04f217c46e38dc50b564152760cea108b20f4c758c29101e201843b98fab08ea3b047588dca9d8301846af4ebb870a373275bc0e70c9e) (ReplayFast.packedGroup 6 0x1aac9618b1a85ef13441158dcb05ae436214fc32102e637446ec82072486375c2f88dd51f2a373c0738e9f1b9a01241058ff1046e36fc2d581d51cc61bf43b48fd282e705cc103c25b1bb203c413c8195a14237120b9c0e71bb20a44078817303b206243758dcf032a372c14482d7206e490c3dc846b1bae113421a86c0832b03c46ec829101ce05cc1d98ddb0c9611c40ca80e7050e371474f8dcd058a07646ec829101e2018406a91dd049e372486782af040e370417b8723053d0ece1728e24832b05cc0c491fe82e7039c74f8dcd1bb236fc76384711bae06541928172832b039c03080f103ba376414880d505ca376c81b8dcb057e3b1c6eb8e9f1b9a1d3439b87490dea1d740ee81d5064a05d41b8912b02921abc6ea84cf0b1e15fa0b9c1751fc9039e80081951bb20a4403080e71baa05cc6e482e121b105ce6e38dd90be637440ca80e71baa05cc6e783fb0766096c148806121b2033c17382db1b9a372c37985f90e2a36fc38f8775245a133c0b093a706421c646e045f98652411438f877509a248b2073c1951bb20a4407880610be237442398ddf1b9245340ca83b304b6371c6ec82e705b637346e580e70c9e0c8c8d58f65208917ce0ca84730766376414880f10be636fc0c4905920420b6c14745f39bb205cc6e783fb01e217cc81083cb258605d44c145f39b8e06546ef8dc908e60ecc12d8dd9052205943798dcb20ba0b6c6e081d71e3905ce27781951b8e376437581891b7e0c9c35181731baa17c42008dd11bbe0e4c6e493090de63d0c6e58c17070a4e020b9cdd90dd61a8c6e381891b7e0c9c27786ad02e637441f784d1182e326c4568f8a82e7065437581891b7e0ecc0b2804b09de096c6e38dd90522377c9018dc9099e1bcc38a8fa31b9607240b987b8832b0ecc12d8dc71bb20a440308ddb032a3d340258dd70dd605940c48dbf064e17cc7bc840107de1c6c6ea8dd11eba480c23283930d324ccc26786750cee051c07f92068be737640ca8f4d1bae1bac3518dc7031236fc19383b302ca012c6ed825b0be6371410291a30e3e1e4490785f90bee374432386490b560e4c6ea83c91e6a460479f46eb80961baa2f9c1951e9a375c6ec8dc71bb60b441d9825b0516372c32585f2832b37646e38ddb05a20ecc12d8dcf202e06546eb83fb1d5e0a2c6e585f38d4617e43d08fb30ef21c441208c8b1b9a38442fe8d16832b376c80b8dcf1bb2371c1d9825b032a40646e283cb1d5e468c1fb871f1baa1e442c885f30d3e477a80cc1952059405e6e78dd91b8e0ecc12d864b1b960a2c6e283cb23461c7c3c88fd320033b1c6eb4fd387f61a8c2fb43b39b8e03c41d98ddb010a40046e58dd905a206540c48dd71b7e09b43518327048a1c7c3c890171f2a3f4c6ea50179b9e0fec2fb8f41079540066ec82d104d2192c9218dd723fe06246df86a3064e091438f879120d617e46ea83fb1f2a373a757cdc5079650221d9cdc701e23abc6e592431bae0ecc6e88ddf1b920214379c209058637641348165031236fc193823f0e361d3c7f243b39bb209a49218dd7058617c41f78dd51f2a373c1d981891b7e134419386f28767376413492431bae17c46ea8f951b9e0e341f782c301e201f48a480371b8a0f2c10283b29d5f03c4757819501093abe6e39001070a3aba800cdd71bb21ab41c28dcd064609b43518ad29d5f018419c8ff1003a357a74fc0f1202e020417181db01e2018412d82871b8a3764148900101aa374475784691baa010e02185f11d3d3abe14880611d5e43646ea501785c6076c030801d0092012c6e28dcf202e096c1448dcb1bb240046e8838d008637549ef8ddb0c963a5280bcdd90096373c0248dc520020f2c13c92c31ba20f94571500180c203c40ed829105c611c406a4fe3a11e05227e9c64920d5398e26881750291377e23980f100c2024c170914c997336fc8338189213d322e0718dc304ca039c6ea80ab01ae018438a82451b92024c19183271b9a36fc88c906d08ca376c54dc23d1ba1141e6ed864d08b6039c15f80d3099e2a6c6df805b03aa004c6e382dd0b8e37248ac878f0c4217fc6e9913b09b2141a009c1d500b60ca46458fd71fc63f9c00982469917003400791bc95370f6c84345078532140c26784e90aae36fc29d8dc11536372c0e89139222a14cc6eb808b057e3d0c283816523de05146e186f70e0206b41af83831b992a6e15f82d705b2371c6e682090652091c37d91988a07376c230845f1ba2374c26c8dd71b2613647b591050aae15ac7a18cb90c3e322c65a8d430a06342a0b9c4cf1b8e08246eb8dbf02e63734173869904c219d427085da84c336fc05a84cf0412375c0b98dcd05b2372c1738ddb0d3213b46ec8e630746101c6a84173857e03040ea8329048e1c6c7ae814902e6059403f8d508017375c15f804b00ae35446e2913f01c2100c00586cf1f662a6c6e482dd1b8e09846ef4a9b9b8a3f4c6e382d704a2372c157827315353f6e24c8dd48e4307340e78dbf06623732368c08b0b9a374402f8dd901ae030c05f80c101761b446a880f501e23c746ea8dc31b96116432782c1055e09d47ed82f90e7a1e1c7608b431bad1b46103821d0b9a37446ec80d7018600ec1f9827b00e2393c36786d10dae374c39090010d8a1cec6e582c1055e44c411482f90bfa0f2c32783951baa)) (q (ReplayFast.packedGroup 6 0x85e1f981eb8b9a37420b9c0cb02e607ac10b8d51051205b46df81e50711085e0bf80cb82e6085c6e582890195085e10b80df81c6037c14fcdc30086354210bc29f0e6e1b4c10b8d5100860ba40f483889233191c24c477983ce078c6df9139218d1d760f38dbe853f032c3ae8173053e033c02182871b8637646e285bd1bb61de46e482130b9a374402f81e91b9a0aa43068dd3011a1174770475d82e6072436787070e66085c6a880430512370c6e580e303e2160c3ae477985820abc831475d853e05cc6ec82891b96010c6e1875d0fa21d423aec0d1017e191c3278fda8e47373c1e58fd28b7b0b1c64542179bb205cc14f85bd1b960a146e2803b23fa01cc6e183f303b237446df85cd042e376a2dec17301a2037c86b80191b9e101c1f98dd71ba2173484c8ddb09be085c6df41d783b2075c6df8fb51b810bd606f82c505ea0abc2de417383ce1c8c6ec8e970642010c6e1875d1bb636fc14f81c90d56372c07182c70c9605b40b9814905f61cec37e47239b7e1de43918e248ebb36fc14f875d1cc624640b88d50923336fc021875f82da370a3aec0bf004202043bc8d511b7e07ac0b5872303322462391cd51053e05ac3ae8ddb1cc61c8c3af475d9aa205ac06e81c91b2e1d747638003000a00ec7de8dc5058e0b346e5914b1b913b1e0b5829f0eba03740e48ec700da00348af4ec79c22016414f81c901ba1d748128fa11b820b4c0f08dcc9c4b354471280cb819637620b9c16d03d604ec05f8173033602120b9ce970276133c14f8eaf1ba207a46e693bd02e637141058e6325453abe06880bf23e6020274bc0bf019e3a5a14fc0cf1d2a3abc9fa829e9d5f096c74a8eaf1b7e02fc0a8807d00920a7e14f8dc49d5f3a5409d8dd90d563a7e13f8dca9d2b37641418d509cc737642e68dd1017e398c74a8d5107e6246a065c1e703d207746df80cb1b853a566ec807d233e012496183cb124d398e6ec80cf04b205446df81e903ba370c06586ab280124663a88d51041617cc1098dc91cc6370c0eb89191b81398e1b38dd903ce032c6df4e259bae44fc0c081d91b8538460bf8dc303b2377e0b88dbe9b2f118422f8dd1197335fc6e9421783d2096c6e682d31972010c1448dc31bb2372c0b6864b01c60c9417d87371f863ed410b4d178d9e1bd48634cb99aa205c43af877983ba370a3afc0cb1bb11d760f483a1864a3732065cd510506373419280cb1bb6354406e85cd1ba20fcc03a86cf03c61bd480e8dc084f735441408dcd058a03743bc8dc500760bd41578dc9042617341548dd10c1a393c6e940cb9aa20374065821783c63702065cdcd0eba032c6e884610ebd032e044875d01a2186c6a880cb042e082c1098dc504f6173c3eb821508be0e846e940cb820a37343ae8d510ebe117c6e980cb1b8a00ec13d83252049322e32582fa81970e6c0e480d101960a446a8877906423f246e780571c2649e42e387a1a70a0f7a3bcc1eb0f820e223afc105011207241928fbc8ebb0b4c3a8c1e91b9912ae84c8dce8747019c14880d5227a0afc17182d91b92371c6e5808b0412090406f91a90e3e0e8c3b283ff080a425c6e78dd50bfe374c255857a8743184c1d0474981023542391c2131b92082c6e2802b004e1b4484a470b842637241058dc50056009c1668ddb212a1bae16686d11bb51b0605586c11b961f043a88dc48d830fcc1c880b707a61dd436c83cf01560b0400c8dc902e2365c6df45f985221b046e686eb1b9202dc05582bf01f640dc3dc84631ba2374c1c885f91aa21bcca0887c104b60f446e246f3866236fc0b8875e8bf30a24a0885f90d551b0616282d30d811bae16082cd0d83372c6ed80fb08d240da355c0f3051202046ec804900964b0c0258dcf00920f2c6e280231b7e010c6e1828902da09e4493819b15c60fdc1f28dd51ba2136479a45f985123e546ec940b009237141e592c304f22adc09c8b1b0d460d4c6eb818d124d17ce13b8dc48be3116401d84051d261b643c380e108ea376c32484830a9612022decf311b9116b63248dd88b0b373c1c68e9487670a247258dca85ef0fac75b429f84f237620b9c1731baa08ae02f80431b8607340b6845901ca08ac6e3832505ee0ecc7e1870b053d0ece0218dc3039a017c0a1800d227202e404881e3058a0b4c6e58ddb01e6415a17bc0431b8603940b681cd0e1a0a7e2c281f084570c94102825f059e08fc38d8fe71eba3f5c006814282e70c940218dc302da07340b98dc7040a097c167823f20161c6c6e08f5d0ec205241b884cf0d5e078c2c593b482e7010c1b381731b9e081c7ca417381ea0d9c09d8173277a0e9c0218367043a37642de827907ca16b4571820785120e220b9c0431d1e0e22021cdd901ce3a7c6e681731ba2081c14f82871b8a010c6ea83b30456373c1e583e505ee375c7a5801f0b82419c60983ef864a36fa17bc0e7053e0a1c6e281731ba20ecc1038dd90086375474f8dcd052203c40308cb9064a0bda115c0e7053e0a246e582871b8a05cc6e88e9f1b9a3d343758dd7031236fc19284d104550ece0b98dd1040e3764073829f050e37140218dd50522018412790d8853f37640b98dd1040e490c6eb83ef01ce3a7c6e6829f282636fc1928ac0853f376410392431bae1a8c0b98dd10be237547ca80e705220184190829f1b8a0f2c17b8dbf066e) (ReplayFast.packedGroup 6 0x374c23580d503de00bc1638dcb0eba0c1412c475d8da2374c23582cb059a3724307803106321e823a8c025005203d482646d188160b2c0f785cd21a90b2e0f782cb1bb60b347bb8dc8859711d40f780b701560afc018801f004a00a401780af01aa0aa46e482c10596372c6e68f1d01ee35446e185c50b9a1b446ec8dd11b8a1f04190938d06621bcc0bf8283022e36fc00490251b810b262e293ba83df371c1678dcd059207bc6e4472385a2376c05784691dd10bce30d85a505e61a6c12a85d285e7169430d802f015e058c1798699042a174a384c31725ca4bda2d6c05b00ba36146df448388b6118422f8dd51ba2374c04a87b8842f370c06b8dcb02d6073419080af04fa120c0a18f5d0daa01d410b8dd8890703fc0d8913888f3096c0578dd90522120c1829036802b075402d80e10d9e1dac09d800d002a1e5416782c51b8e372c35584791aa1120e23985f11ba111e62e687af1ba1113607083fb81ca01ba1c7c1d500b603840018009000a050c37f8fc30eea1ebc6e885cd1bb60e2e22d82d31fad09d61338f1e84c711cc05782db1ce63c7211ec0e11b8e374410291a10e3e1e1c0218dc30b5a2d0a114c2db1fdd07ce06e818100dd079638f8fb30eea1b3c1e9800900e5075e07a84670196010c6e18061015e376414880d503ae372c07181e51cf20b941708dcd1b8e37240e781490e2a1c6c7f3870d0e6e07c436f8583123107966e58dd901ea37446ed864b03ca3e548508dc504ea16120f2cdd900c203d4057829101aa09446e88ddb03c308f46e341d780c2119c07a80af1bb20a4406a903705b617520e4c2e30711032e6ec80cb0736374c04683931b9e008c01684710086370c03080af03923754226843501c2115c1fb897903ae3b040f080f3206e3c7481f80811b8e0afc6e4825b1d01078644d8dd501c201846e5864f04fe4fac63f8adb1b9a197c03d909483af37541fb80431b86375c2c3859318f50726065803108e2010c03080af039236fc27481f302c5072606583930736072407a802300fe010c09d819a8393114441540cb88e2010c6e18061015e0f7c26784d909d2375c6df80cb1b8e17346ed8dd90522077c0e48dd501ea297c0eb41c988b607220efc0af057e0b1c0ef41d79bb20a4403080af01ea3e5485091dd206e4b0c1e5838a8393073402d80e10b0e19242008f390905032e6ec81c90196375423880431b8602bc148814903ae0afc16181df9e3a372a0ebc47107be133c2748dbf039a05cc6e680e11d0235546e4838f1b8107260218dc308e20f7c2748dbf039a133c05b8dd902920c9c7f1417386524844384414984c609a46e28f411b95032e0218dc308e20f7c2748dbf039a133c03080af01ea032c6ed8e791bb23734148832901aa052417080db8dfa37247d587a88197010c6e18dbf039a37c47d240af8392032c6e381d71baa038405781731aa2010c6e181e703d2078c6df8dcd1b8244e416783290112077c7de847901b5077e0f38dbf02e635440218dc30452374406880bf02ca05bc03f8dd70046420a072c4051bb102be0eb8dd5015e115c6e982291ba203940edcd7f1bad03960658dc703ae37540f48dcd03ce36fc19481dd1b86078c89c80e10b0e05bc06d40af8ea203946a8875d0196371c0eb8dd501c202bc0e482cf0452374419480131f6e133c12d8eae815f075c6ea80e1045237440658dc701a2023404480af1ba637041cd81df03c236fc6e6801301cf133c1ef40e581ca370c0eb8dd501c2032c6e380e70112000c0068dc103be07846df8dcd02d648c486240e783ae375407080cb1b8e07246ec826f207a0b3c6e681e503c238946df8dc100ea1b3c37a908881cb075c6ea80e10196371c0e480e703b2076c6a88dbf24de3732070c0e101ca0a7a121c26b0d8508a63ae81d71baa11640658dc700ba07240ee8dc301ca07a40f18dcd1b8244e4167832901123f5c7de8fe702ca05ac6a880cb1b8e02fc81080851b8a096c90541d78196371c6ec826d0452075c6e581731aa2032c6e38f411b8a4fb41028dcd03ca36fc1938242845305cc6a880431b861c6c7ae82291b7e05b41fd422983ca373439182291bad1c8e0658dc703ca37340ef8dc102e6354405f80cf031a01fc39a80210d8b0a9c6e442298e361d3c38f8dd902e635440658dc70452414c0b283231fc908a60b98d5103ae372c7a087910e4637620ebc1731aa237640658dc704d2034405f81d70932160c11486c50ef21c446e6477982ca160c0218dc301c6032c6e381e503c236fc89c8e2c8d8b05940218dc301c607246f3871a8453034405f81d71bba032c6e382c31bb209a40b98d51019e414c03f90210796008401180371b8a081412087170d8a08a41578dc905521144306860f2665075e32380cb1b8e05cc6a88dd904d21de40eb82e9051d1de60218dc301c6032c6e382c3017e40840b282fb0e6e3f0c1fdc1e90ef237320ebc0cb1b8e0b0c6ec826902e635440e480bf1f2a021404090a11b9e0f2c0b280231b8a08142e08ae307ca0fec6e88dd71e6a06342678dbf1f4609020b9cdd90196371c137817301ba370c0ec81db1b7e37341948e1103ae1bf47d587089c4b076c0f28dc302d636fa0b9c0cb1b8e09bc0658dc70392079c0f481dd1b7e05cc6e64c8b8fb6374a0b9d2351b85032e06581731b86010c0ec8ddf1aa1))) (q (q (ReplayFast.packedGroup 6 0x17f42ff85330862374a12ec113022209746e383d101fe043c6e080e304ba371c1718dcd05ba37241af824301be02240f783351aa2016423080b90e0606b4299876104fa0ba41b781870d5e375479d8388866b038c12e8dc705c6010c993425d81c6030400f825d04b6099c3a4431d880e375a12ec03104ba116c2308dd51b72374212ec0df048609746e68243021e370404491ea84bb037c12e8dd88487038c06980c1021e370408981ef004a00a405480b50396074c6e18dcd212a010c8a882e31bb635446e58dc704ce090c6e886db1cfa0fc41f38f1b1baa375c6e78c9309b6062c221853f0639090e05783a31bb1038e018824301c6421c6e840e3866a376c3bc8029004a02bc12180d501ae13ac6e680e31b8e043c6e081ef08c22a846e181cb14bd2a8606b804321b61e3e75086db1aa10cd60578111022613ac6e6878f066a374c2e18aa11ba10cd630483350cf51e3e3c7877900520094057824301aa035c2758dcd01c6371c089811103de00c432285c30c8e37446ec8aa11ba610b4219848f258e3754190845907d61204837824495431de40148025015e090c06a80d709d637340718dc7021e37040f7845d14be072c6e1804321b63a843618d5094bf02247db9407064237fa3edc32106fd1e3e27586bd1b991de6014824301c6371c392c60b1bb10cd635c833506fd090e0718dc7082a090c2e3c4711ba1090e2338dd501c6371c37f82431b92171c386c4751bb5171e104801f23421c7c3ba85c7072211b46e946c5870a370a20ace7f1b9609ac6fb8d50848711540718dc7021e37040f784150396370c2388467008637446ea8d511d42090a20ac45501c6371c02e810f1b8202240f786ed0f1e11d46ed841508d6118c6e88dd50d8a17f48658dd88d8b00bc15445c788aa030c1e987af07d23544550807e882b043c6e080e31b8e11d401782a91ba6376c22a808903de0174377877d1fae3f54376878f0bfa11c42338dd11baa0e4431083d308f61052275c5c708ea1b1438185c70b9e043c6e080e31b8e044c0888029005e02bc2e18dd11bb2182c36384eb1b911b1e0e981ef01fe00c4104835f1d021c540d6845d0e2e14cc6e98fbf086217f4151460b815e09a41378dcb1e3a3542275c2a90c16183433d853f0d6e13ac2c046c58b8e173c0878dc103a6038c6e3805d0112044c08881ef01721b1422c85c31ba11b1608881130b8e043c6e081d3011207bc0718dc700ba173c05c8029004a02bc22a80d50e3600bc6ea86f901ea372c6a882670b86374422e8dd30e2a1f6c6e445cf804a00a405780d701c203542348dd48b8f009401480af081e376c0718dc700ba043c01880af0b9e1a64349869b02c2171c362845b08c2375479a8dd08d8b37040e9808903de02e43868d5b02ca074c0128029015e03542bf858303f607c46e145c7821e37040718dc703de00bc1548dc90646171a2e7cddb021e37040e980e31b8e01740448113022207bc07f8031005e19ec2d082a91b9208241af85cf054617fc6e986c501721c0c0d685331eb11b16088810f0062116c2308dd51ba23dbc79a45cf811207bc07f87251f7e1c0c37381ad08c2117c2998dd11ed6374a2e3c1d300ba02241af87a9180a1c6c7f387611fae187c1b9436d8dda1d8c1b640e3804a00a405780e3081f035c07086d101a9038e2e38dd100be043c6e080e3066237340e9811102260cdc33d8321011207bc2e78ddb0d8a375422c86ed0ec600bc1b68dc90c16103a362c10f1b82038c19083311b9a171c6e885cf1bb6009401480af27be11a406a80fb013d173e02f81d3011207bc01784610dda1d8c1b686c48767118412d83b31aa20fb436345c781c6044408983370b8e19ea071c1130222038c1e8cdd10597171c2e7867a81c7044c088802f0592376c12c810f1b8207bc1e782cb01c6354437f846d08ce374c6ea83d11c4d1bfe07086d188ce3752071cddb08c2017c1e7825b0112010c7628dc31b9637640e580e30dda17e639d85bc8597044c088802f0592376c12c8025005202bc06a82cb1aa20ecc07a8dd4859700a401280af01aa035c0898111005e0b246ed846104b2096c0878dc1011207bc1658dfd0d8d0b2e0148025015e03540e58dc321b6453c71341ef83de17e46ed82cb1b7e044408982c8859700a415f8025015e0b2c2fc8ddb005e07bc3bc863901aa3764312863704b21b446e880b301fe1bfc44d8d5102e224660578145099e13442bf8dd70b1a162c18280fc9137010c14480f500f6370c6e58dd502da193c1f58984905702bc0a1814b099e13442bf8dd70b1a1d7a37fc029057e009405782cb0bf2376c01781ef0ef218e406a8dd904b2096c31b86d11ba202dc0558031003e1bfc7ae87750daa1e841f583d307ae00241c8838d099e01c46e98dcf0b02354429b853b21fe0f1c9fa91c88f43375486d80fb01ea370c6e58d5102d60fcc00c47798bf2376c16581ef015e0c642e286370c720b249c284b30b011d766fe80748bf30b2c30d85f921a90f466e882590f82096c7628dc51aa20f446ec45f9858e372c1668dc905a6373430d86d11ba20b2c0f782bf005200bc057875d04b21f0412d8ec51b8a35446ec8d6d235a17e47fb93c51baa0c142f890b88ebb0b2c1668dc90c1e0b4c6e6861b0da207bc19985d08da307bc2e68ddb00520afc01280af0da2) (ReplayFast.packedGroup 6 0xfb41eb87710eea3d7436c83b304b20c840b881468767039c6e883ed01c636fc12d813f82e201d2037c29f017237040738dd101c636fc0f784cf09a2375c037813f0766376c18e8d5102d6370c2c683350d92374a1d9c0b91b82045c08a82c880df0a7c05c8dc1022e04540378d51063a0dce1648dda863b039c6e880e31bb21aac70b8dca80df039c6e880e31b7e133c14f824303de03fc017806f063a07340ea8e5686db11d435e9156866b11b46fc406f81ce37441f680b91b8200c4057808d0006374c037846d0a7610ac36c857908661e1c2c1847e863b016c37786e50eea00243d7429f848602e46e080e71ba2038c6df805b03de009401480af1baa43642338dc301aa073407a8d5102d60a7c26784d11bae162c2bc853b1ba602343ca86cf0f42376214fc0b91b82039c6e880e31b7e07bc07f8fc10ede02341f38dd31b9e14ec2bd425d805e022c0468c8b1b9106b60b68fc0821f43a4a0283d8817306b46e68029066a372c0878025015e0c7406a825d1bb602e46e380e301ce37446df86bd053e116473890db1aa2370c3ed87b4853f09746ed81ad1b9a1af419a8dcb021e02bc3ed83351b96037c14f41ad866a372c05c8dc701c636fc19481ac866b09746ed80b91b8e038c6df81d103de00a405782db0b9e0c7478e90611aa10c7612e870c835b043c06f825d1bb602e46e380e31b7e074404480e71ba2016c0f78025005200bc05781ad0dce1bb43e1831d0ef61d8c2678dc908ea0aa406a85fd0c1a374c1c884190a664dac3578370835b039c6e880e31b7e009401480af08aa116406a8dd501ea436c6a891d91b85043e06f825d1bb602e46e380e303464f146df81d101ce374407f8031015e034c17382e11b9a3724194835f021e0c740d6845d08b214cc6e98dd5086218fc2c08fed095e3fa212ec0b91b8e039c54d4243804a00a4057840e82330b5c37c40b98346039c6e880e3004a00a401780af04860b8c19a80b91b96097412c83210632046425984af053e115423080d51bb61af49b5429f81c636fc0e8808903de03fc7de8fcb02da0a7a12ec1a301c6039c12e836d1baa068c12182e3066a038c6df81d101ce374407f8025005202bc23493df1bb203546e187a101ea1b3c6a886f502d61af448c436d84b602e46e581a304860b8c19a80e31b7e074404480e71ba2016c0f784590dda1cec6ec864f05f502e60d1824305c60cd40718dbf03a202240738dd103de00bc1b68dd501723ff43e083b3051237146ed84791aa102e604480e31b7e07440f781a304860b8c19a805b01ce37441b68dd508b202e47ae8e870d890db60d180e701c6009401480af01f608a412e433581ce038c2e7825c8487090c6ec431d81c636fc04481d103de016c1b642439b9a068c0738dd101c636fc0128029015e097417285cf0486115422c80d51baa436c3d080fb01ea370c3678dcb1aa21bd480e816b064209ea121c0e301ce068c12e82e50b9e36fc0e880891ba2016c0f780ff004a00a405786ed0dde1e5405c87630eea1b3c7ae824308ea03543d083eb07a60e446e9831d0d5e20aa18ec3731d3909769e283b10ba219d408c40e784ba039c1218dcc81cf038c6df805b01ce0c746e383ef1b8207440f780891bb217346ed833504a209741908025005202bc6d6837f0d5e188c238876501aa035c37743ef822a045c165433584ba038c6df83ef06690fee06f82671d010fbe1f78d5101ce097419080e31b7e016c01785cd1ffa504412c8ddb1bb2372c6e482e30c96037c1408dcd03aa456439d86de87df038c6df80431b8605b4065431d81c636fc193825c81cf0c7407380cb1aa10c760738d510086370c071816d1b7d039e0718dbf063a05c4073431d88aa09741908029005e02bc18e80c11bb20a041378dcb206e371a18ec25b04b2371c0a2c26f1bb1039e07380ad016a11540718dbf03de03fc018807507be133c0a28f5d27ce371c2e68ddb1bb2365c18e40e78062115407f80b501c636fc36786f501ce05121d1cdcd227a37221cfc0e31b7e009401480af216203ec6e690370652371a19ac3271b8d097623880e31b7e07bc018801f015e0f7c267839f1baa09746a880430ea203d46e1808100fe073412d825102ca3f8c6e3425d80620f7c26c825d1b96037c01883df01c6375c89f83351eba1b546ec8407003109761cf8dd500620f7c0128029015e097407d8229207e140a1cfc03107be038c6df81ef01c213646eb83d11aa20e8c19a913f0806372c37e8f5d073e3eac36a8dc700de001c12343d18086032c0b78dc2874700c41ef84d91bae038c19a8f5d227e100c36a80df003237621cfc0af04ba0b5c241900486df099c13a8007047d0cd60718dbf01fe133c26c913f028d0bc613788151f6d09760718dbf01fe00c412e82d705b20b546e38dcd1b920f7c26782f10df61ea212ec0e31b7e07bc07f8025005202bc06a87b91e3a035c07b8dd51aa2370c0b581cd02863ef47ae80030daa0fea121c0e307dd043e3828763073d038e07182431bb60b946e382e11b92082416d8dcb01be0b9c6e680d3021e3704089811103de170c6e88dd904d21b1c38e82408487038c12e8dcb05b20b5416b8dcd1b92371c121871706461ea2121c10f1b82038c12e8dcb05b2373416a8dc906be0b5c6e382090486034c0f780ff00623efc38082a3035a)) (q (ReplayFast.packedGroup 6 0x164424a40739aa2037c6e582d71b8e09bc16d8ddb05aa372438a8fb30d9e1c7c3c8871b0e9e0b646e680dd1b8602a408c81650316375c19181150d46101c1ac85f700e616ac11380371b8a0bcc11b411980b602bc08bc4e902b902a66df80df1b960b5c6e3826f05aa372438a8fb30d9e1c6c7ae82d91b9a03846ea80a902e205cc86384cf000a01cc1ff92031b9d04566a881151b8e037c6e5825b00c61c4438f877505fe02bc06b80e11baa0a4406f8dcb0452376c3dc80d51ba2118c06d83911ba5045614880df1b9603846ea80af00ca046207fc2d704b20cc46df817101fe3744057838d022a376c2418efd01ba1b1208ac065015e376408a82910172375208ac0e108b21bca07fc2d704b20cc46df832b0d360c84032805b015e17341ce82cb1bb637643558483052236b46a887b9006a05c41418dd5006e0384202844d204a1b5c36c8dc10ed21e1c83585f50902375c2d5843301fe373c21a846b0a7a10aa07fc4bd0785039e8778dc081c73e4c6e040db87e644ba03ec0af00ca1b5c39d829101aa40dc1728dcb1bb6037c14085bc80df354405680b5016e01f473980af00de02e616d86f880fb0194273406f9b8635446e5806f08aa02bc06a807d1b8e02e410b8d5100de05ac13d8dd88173370c6a8807d1b8e01bc35e80b901b647ec6e9845d03d5036e05784550d7a15fc267806f02d602b402d91390f6e0dfc7ae832b06661b5413e8ec88173370c6a8816b02761154057858b25da375c0cc85cd0b963744714845d09a225f46e98ca909d901f605680b5016e4182037c2e505ce371c8ec8dcc80b702bc01480250062038c6df80e71ba202e46e08115022e016c22a846108ba11646ed8dd31baa14ec218842b0c1219ec35b8f3b23f6370c2c592ed1bae0b9416d82e702de371c6e58dcd03ae47646a8405b817237040718dbf03de03fc0128029015e07c406d807d1bb6097423a80d500b6375486d905b01ea370c6e58d5102d647ba02dc0db00fa376c12e824303e2038c6df81ef01fe016c6e181cd0359016e0a380db00fa376c12e824303e201bc6e380e71ba2038c6df805b03de009401480431abe3a846a88dcb1ece052c3b987751f561b641b7813d00e9052e0738dd11d4201f46ed8147008635440718dbf03de016c0f880db048609747b391bb0f76374a0a3c07d1bb601bc6e380250052096c0a38dc30086357c6a882671b95051e06d807d1bb6097412181f101ce37440718dbf03de03fc00f81cd21a2051c7e0407d81b6090c0f880b91b82039c6e880e31b7e07bc07f801f004a00a4057814b1b96416c6ea824704b60a7c6e181cd21a2354478e80f308da01f46e98165011a3f0214fc0db0296372c0f880e31b7e01bc6e3824303de004c75d424781b6009405c8dc10296372c82d8dd501ce37440378dc7048607c40718dbf03de043c0e68dc300861e3a0a5c0e71ba201bc6e380db048607c40718dbf03de00940148e7f021e07346e1804321b2354473e8dd481b707c40378dc701ce37440718dbf03de091c06d829f1bb6004c6e682d905be372c6e48e7f1c961c546ea871f0eea45546d48dd30af6373a06dc0d303e201bc6e380e31b7e03fc05480e101be37546e5839f05aa036c0a5429f83e201bc6e380e31b7e07bc07f82e705c237346e481d50652412a123c1f100de371c05c8dc101c636fc0f780ff0a76374c0468247053e376c1738dcd03aa40ba14fc2470172370429d8dd30a6607c40378dc701ce37440718dbf03de004c8208dcd0bfe0b7c6e4424781a607c40718dbf01fe02a407080df1baa372c1cf82db05aa052c6ed8dc90dee1dec14f41f180de371c0738dd101c636fc05784cf09a2375c0f880e101be090c6ea8dcb01a6162c1cf82db05aa15e46ed8dc90f523af414f41f181ce37440718dbf09a2375c267806f1b8e07bc012802903e207340ea8dc31b9a010c1b68d511bb6091c86c8dd51d4209ac36d424781a60dec8ab41f181c636fc0378dc7064e0c746e680e71ba2038c6df84d11bae133c0f780ff03e2091c6ed825d06da1d7c7de431d81c636fc267806f1b8e0ca40f882471bb6097423a81ef00de371c01487251f6d091e0f8806f1b8e02e46e080e71ba2038c6df805b03de03fc012831d1fae3ef47db8fd51fce059473f82471b96005c102905b07a637146ea83ed1eda354218ec0e700de186c05c8dc10062009401480af011602346e48dd308da14ec21880d5063a4daa0f8c06f017237040738031015e034c0f8808b011a37246e982e10a7610c42c0831d8c1e49fa0f8c1f11b9601bc6e380e31b7e016c0f78fd71fce07bc73f824483e301bc6e380e31b7e016c0f782d51b92022c7d387a8828f05940418d5080df01bc16e8dc905ca376c04581ef05ae372c06f80e31b7e016c1718dcd03aa1bbc3be829f0f2a1c1c376876301a603fc05781471b8606b40ea84cf0af216042c186af03e205041b8429f817237040738dd10a6614ec3e28dd2828f01bc16e8dc9011607bc16b8dcb01be038c6df805b05c637340ea86ef0efa0b946ed80d3017237040738dd1028e133c2688dd70b1a0cd47a88dd30a661f120a3c0431aa201bc16b8dcb01be038c6df82e31b9a075416e8dc9011603040f780ff1f82059480d913e80df02e46e08117022a0dcc037829f0486039c6e880e31b7e03fc017831d1aa2) (q (ReplayFast.packedGroup 6 0x1b0a02ec0111aa202ac054404385220632008c011008606546e54043830637440588dd9008605246ea4043802201746ed8dd905220184057864f02de0b947a940119bb203cc6e5827f00ba376c0e48dc70b9617146ec80f31b9603d46ea864f030637441f584590086370c05780111b7e079475b87830f0a3f5439d83d70fa2133c02fd0151b9900460e48dc71bb203cc6e580f51baa193c0c18dd107d6116406b805f0086370c030805b039a072c75b87830f0a1e047ea873b07a605cc3e880110722373c6e687951ba6012c3858e12839701746ed81c91b8e171407a8dd501e6372c06b80c3030637440588dd90086370c057858303960b041628dc91b9a504435e92250656458c2bf41cb839a0fac22c805f03961dac3ca801107a5072e3278fe08393060c6e88dd901ea37541f5845901e6372c06b80c301820a440218dc30c160b0c0f581e51c06501a0b7cdc7030601746ed8dd90522018405781c901aa11a40b78dd483933764134805d1bb6010c6e182e105ce37246e687151eca1f420cac05d1bb637641488061031b02bc7aa418789d236fa0c1cdd900ba376c1318dcb030603d46ea864f01be0a44030805b0b9a371c1618269030e1cdc39e8fe70f0e090410182051b8a012401a83930736373c6e983f711d1061e02e8ddb04c6372c6ec85cd1b8e09a4161818301ea375432781ee830701746ed82631b9611cc0588dd90522010c6e18061015e035415f82e505c20b9c6e38dc91b9a09a410482411fce1cdc832819481970abc17c405d819637546ec805d1ba202c40a4cf951b9e0f940588f9501ea37648508dc5079609e49618ae2819701746e88dd91c2e372c079864901623d044728dc504f2161202ec4711bb2017474f805d1bb20a4405780f3206e05246e3405d9bb20a44057805d1b8e032c6e580f3206d032e058805d1b8e0d6c0218dc3019637340e781871baa116c0c14187816203d40eb80848307376432582e90c3602c46ea865f107e20f40c340cb9bb2192c174861b01620a440218dc305c61ba412c8dd50cbe1c842d6845b107e061a02ecdd90522077c0218dc3015e017405a81cf039637346e08dad0a7101766ec829103be032c6e580df0c9607bc02e8dd90522018402d87370e663f9c87382412346374c1018dc50736012401a40cb9bb20a4403080af01e640fc78e8dc905b2373419187150e2e1dec07980b100b602bc38c8dc11f2614cc29d8dd308be3a0c3e440b18162372c0578dd90522032c17f8f1c81971bfc0588dcb0512371c6ec8291015e032c78e818305a21c320c1cdd9052202bc0588dcb01963c743868dd9052202bc0588dcb01963c7422a82891b8e01741458dc504b6010c6e191a31fce060c7eb84671d8211c46ea823d1bad060e30d808d1ba611ac2ea40cb8162372c1448dc704b6010c6e182bf05b60b6416a8ddb1b9a37240e78e8108b6365c0c18dd4816302c46ea80f5031a07248108165019507266ec81e11bb60a4403080b11baa03d4057818d08ca0354174825b008637140f881c91b8d07c66ec864b057e037c0218dc3040a09043898fe7055e1cdc6e487d105be37320f0cdd9052201840588dd501ea02bc0c6846501aa0b9c6e682e51b8e0b846e4825b00b61cd476e418d8162375407a80df04b6376414880431b86018402d80af1ba206346ed846901aa0b9417082e71b8e37246e6808b0412073c8d4845d1ba647c439a8dc0831b37440588dd504b63764325818d0b0a414c0ebc16503ad063614381e08163010c6e1818d1b7e05b40658dd10162371c0c68dbf050e37146ec829100c2385c1158ddb1b9a4254184889a831b010c6e180b11b8e3764327825b00b602bc0f2818d02b60cc46e687d102321cf46e8878708b20bda0c6c0431b8602c46e382871b8a376432780df04b605940c68dd708021a8c0658dd116861e0c3c2874d0f461cec1ae85fb044a0bf2058cdd90c9e096c02d80af058602c46df81e503d637440f7873d0f0e469c6eb84011d6e13a40b1832d02b907be06f82fa83d70b0c22c83eb1d6e1e0c7ea8fe7213502c616180df04b637640218dc3039a02c46e8845907d6501a058c1eb0086370c0e682c300ba376432780df04b602c41e88dd7203e115c65c40b185863764058800f03de375c2008eb70f063f9c12041ef811a32e20f5c0431b8607346ec80af0b06161c6eb81eb011a02240588dd31b8211b429d8579099e13648f08dd083d7010c6e181cd058601746ec864f01be096c0b680cb05f6374481887328307075c0c18dd683cb010c6e1805b0b0e3ac20b9c45907c241ca0b7cdd11c961c3206ec0dd0642016402d80af02de372c16b8edf090605cc0d6cddb1baa11640f5417381f602bc22a8e73206d05be1748de482971b3c37a8fb501cd01c601d80d703e601c46e1827301ee372a0a3c05b015e133c2688dbf0662058a09ec47704ce0b0c06f8e6b1ba639a46ec41159b7e075472d40db8b3616fa056ce671aa102ae031806901be372c0708dd5015e0a4403986f881530a4406f8dcb01c23754057806900e61ee46e883f3015a02ac6df8ddf0df201941418dc7064e079412240739aa203746e180df1b9603846ea80ad01ae016c05780d305b60b5c16a8ddb1b8e372413787150e3e1dd40398dd107e6036c92281e507220e3426781651ba6373c0ae8443227e) (ReplayFast.packedGroup 6 0x133c003801100b6430c86d8ea1001711641eb4009800e035c05e80bb0022354402d80af02c605740b2870f001237440058dcb001e371c1988337065e37340218dc504163b2c77e8dce8087059400882f51aa1003e0058dcb058600446a882670012374402d80af02c60574387800701ae02a2005c0091ba2016c057816302ba1c3c0b28321000e035c0088d5101f637541f6800b1b9a0cc46e3826b00ea1b3c7d990dc801700246e8805b015e058c0ae870f0642002c6e3800701ae00446a882cf01ee370c0e780fb1baa0fb41788dd88017001c07b8dc3039e00246e880111aa203ec6ea83ed00b602bc0b1815d0e1e059406b80591dfa3bec6e78dd31e0a05343698ddb1e0e0e2a004c05b015e058c0ae870f02ca001c06180111aa200240559099001603f477f8ee28017016c057815d02ca058c00380d7018602f40088d5101f63a2c6e58f351dd20b142d1869b00be371a004c05b015e057400380110012436c0d0400980b602bc0ae80070022002c0048dca8017004423b805b015e057400382e903f203f2004c0f70341001e0048dd108e200246e880111aa201f46e3800f001636fc0ea8dcd015e019c89e8dc9000e1b3c7d990be8017002c021807d1b8e0b0c0088d5104ce016c05781630642001c76686ce800f002c0038dd5001237440088d51008601f46e38267002612aa005c0071baa00246e8806700223544021807d1b8e099c06f80af00e6373489e8dc90e2a3ecc367800b09be375c0c2907a801700446a8804300fa371c13380071baa02bc0048dd100ce01cc6e6913d1b921c547d986cf0026373c0078dbf03a2370404884e109b203540058260815b13a46e84073801e00246e881d5030d003e0038dd5015a00246e88067008601f46e382c30022354413380df015e01cc6e480b11b9e00f41fc801320521b3c046800f1f66374c11f846b227a0c8c6e640b1801237441c980731b92024c0038dd5001237440338043015e02c489e80d507be37341708506816300242e34073815a010c03e8dc7058600441fd8d50802700f41fc8e92800f02b40048dd100ce010c03e8dc7058600446a8826701be02bc23280071bb20a4406a82e11b923a0400380091ba2019c23280af1bb20a4406a82e700e5001e0098dd31bb600246e88465015e019c0038073227a37242ff807d1b8e08240568043058600446a8826700b61c5438b871f1f7e1dec3b282a30c42191c24b8433082e14cc0d380e2800f004c6e9808d0012374423280ad00ce010c03e8dc7058600446a8826701be02bc74083a3015a010c03e8dc7058600446a8826701be016402d80af1f763edc003832106523e840588dbe80e7373423280af03aa073c6df8dc309d23d1c2c78f0d0afd004e03e80091ba2010c0398dcd015a371c16180df1eb6133c0098186819700440c28d5080e700246e8846500ce00446a8804300fa371c13380af227a372403987151b9e3ecc01e86cf04ea0ff40ed40ad815e00246e88067021e376c22f8dd308aa010c03e8dc70586037c0088d5104ce02b406581151b9a44f42818f5a821f010c03e8dc70586037c0088d5104ce02b406581151b9a00246e880671ced032e6cb8ddb015a36fc05a80091ba2010c06f8011210a373c0658dd51cca01ba065c0111aa202d4021807d1b8e0fe409e40ad8012374402d80af022e00246e8805b015e1c3c27481628013016c05780cb016a02b400484cf02ba1c3c0b140cb80fa371c0088d510086099c16180df015302a46ec40ab83160572004c0ad00c602ac22e80091ba502ae021807d1b8e0b0c0088d5104ce037c08740098156375423380111aa202bc7e3800907ce3c6c73784948013010c03e8dc7058600446a8826701be1b6c6ed82e11b921c5438f8fb30eea1b3c1ea800904e902b6021807d1b8e004405640ab80fa371c0088d510086099c161845901be0fb4361407d81960b946ed804300fa375432682e9002235446ec865f050210141288ae680fb032c16e8dc905ca376c02180df002235446ec82810c9601f46e28fdd015617f42ff87371ba61b4c39c90d71b9d01f602180cb05ca376c6ec864b0022354414082dd1b92019402d820b00fa09449fb8dcf07fe04643f48ae6823300446a880df0e72373c86b86d70e763a6203ec20b008600446a8828101960b746e482e51bb6034c063806500b6374c2ff807d21ae373c02b803507260e646e8861907e60944572407380e61fa439c40cb808600446a880cb1ba209f408c40cb8196375403280af08ca39cc06a4119802235446fe80cb1baa01946ec804301be00446a880af052203542348ddb0bf23872065c065008602bc6ec829101aa11c46e88e170e1902ae16080ca8087372c0218dd880e7110c24b405d9f8a370a021c04300ce019403188ad2566010c0338065002235446e883f31b8e018c43d8dbe808700446a882830086376c14880111aa202bc0558dc70baa0b4402e903f01aa372403982d90e2a37347d986cf029201d40b281191b7e44fc0ea83291b2e0bc20a4c0111aa20ffc2038dcf01c342146eb40ab80860a44057903708e237441d880ab0da102c60b2815a815700446a883f30522016c07080ab1b8a1f04105869b1d96373c0b9803d0eea1b6474940ab8022354401d8e4f1ba6118c2f88dd480bb0b440088d5108aa01742e380a987e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1c16080051bb637246e88dd90d82172c6e98efd235a39ea006c0091b7e00446a8800b1b8605ac001800701ae016c0068dcb058a00146e68dd11bb20fcc0a58018801b004c6e38003000e02f405d80111aa2016c00a8dcd001a372437582cd1b8a376c3e0820b050a172c195803c801b00546e680131b8e00340048dbf002235440058dc302d6001c06b805b042643bc6e09025006e00ec6e282850461005600380fb1baa004c6e3800d001236fc0088d510016370c0b58003016e02cc06b82d3071e376c03686cf002a46e2009c00300b60b3c6e680e7001236fc0018007017a1c8c6ea800d002235440058dc302d6035c8448f5d0daa039403a400d80223a52005c003000e00446a880f71b960b0c1628dc71b9a003400b827300163712006c003000e03dc6e582c51b9a0b1c6ed82c31b8e02dc0088d51000a374400686cf1f5a133c0a3836d1bad003600390db0022354407b8dcb000a37441f680091b7e035c09f400580060b1c6ed82c30b9a371a001c0091b7e001c06b80111aa2000c05a800d000a01bc86d400d80e2372c0088d5104ce00346e3400580060044038800701fa004c6e98dc300b237440048dbf1aa2017c6e380050d9e1bd47d98f5b099e3d7c3db4013801236fc008845f008500166e1805f1b8e00246df80111aa205ac038800701fa372c02e800300b2374406b806d002600146e79203099e145c7ae87b680bf00246df80111aa205ac0388dcb000601646e8800701ae17346ec8ddb1b2e017c6eb8737080e4122006c00d000501c600180b5001236fc00380d70022354407d8dd500df4024273405d800602d40048dbf000e035c06180c1017600446a8832100ba371c03780f71b8605ac3928fb080df000c190805d1b8e01bc23b8007017a004476a80fc80df00246df8007002235446ea90db01f6370c3da8dca80bb094c02e405f800e035c2de405d800e01646e88dd9001a00240088d510b9a376c22d8d9721b6375c89f8199080e246a02cc0091b7e001c008845908c2375486d804380de376a006c0111aa200346e582811bb1003600380c1015e03ec24181ac8017001c105825b0d3602f405d80111aa2016c1958ecb04fa373c07f8dca8007001c05e80bb0022354402d800b0006371c006825b002e0cac199827d04ee372c6e2820b007b003c07f8dce802f096c0088d511f3617ca006c0091b7e00446a88171001a00246df81d11b82002c02d90ee801b002c0018dc7002e00346e5800701ae00446a880591f4200dc01e803b00be373a00bc05b0112039a001c0111aa200246df81710016000c02e86ce8007105400380d70022354403680430006005a02ec6f5001236fc02d908901cd010e00380091b7e07346e190db01ae00446a893e900ea373c750840301c2374200bc415000e035c0088d5100b23f5c7d08fe7235d00360048dbf000e03dc6e181cd01f6375406b80c30022354402c87951f421b3c002803d00ea3f046e783ed099e42646e8400b801236fc00380d7002235446e681d5002e372c07b8dc302d6002c6e381450bb1002e0048dbf0022354400380171b9603dc6e1816b0016373406b87c11b8a00ec02187d700da003468b4043802235443e085f2802f002c0088d51002e09cc13380431b8a082c6e34017800e035c0048dbf1b9a075400b805d1b8e0ca47db405d801600246df8dcd03aa00446a88059000e035c00b87950d9e004c6e7805d006e00ec02fcdc50416001c05e80bb0022354402d80351c260e4c6e98dd10fb2376202ec0091b7e37340ea80111aa2016400380d7002e3f32009c0111aa200f40094017801637340048dbf000e02f40088d5100b6022c0468003001a37246e980171b8a08349fb8dcf0086004c36786f502e2431a021c007018200446a8825b04ce09646e34013800e035c0088d5100b602bc009806d21b6017200bcdcd002235440048dbf02e200446a8800d001236fc0ea800701ae0c9400b400b8016373200bc1431f5e021a005c00b0112370402d80af0361002e0048dbf03aa00446a8832100163f2c6e5400f84163b2a005c00701ae00446a88059001236fc0ea8fd71f860c8402d80af01ee370c80e8edc8013001c0088d51001e03dc6e1817f0086371c0088d5104d6010c6e380171f66002c19090451b92002434e8007001e03dc6e180fb1baa03040088d512756040410184d7047e375c0598fce808700446a88007001e03dc6e1800b0662373406e8dc904aa4eaa005c0af00b6056c003800f01ee00240088043002e1dac003800f01f6375400484cf002235441f6800a8087068426f8dd0802f002402f8009000e00446a8800f002e371c34c86cf01ee370c07d8dd501ae02f405d805b0806060403893e91b8a373c3e0820b065e3b2a00bc6cf002235441358007001e03dc6e180fb1baa002406b80111aa2005c6eb84df1ba20fb40bf8074802f100c0c08074801f00240568dcb001e371c16180111aa2099c00484cf00861b3c3b58fb300e6090400b83d480e700240088d5107e2017e26d8dd6808700446a88dcb001e371c1338009000e035c26d8dd707e2032c03a400f802235446e5800f04fa3764057805b02b6002434e80111aa2094c8088f7e801f0024056800902a605946e5800701ae03040088d51001e1b3c0438dc50416096412d875c801f1dac00481530012) (ReplayFast.packedGroup 6 0x42619a8cb702122c8219ad2170bd6178457443338132000a198c53708da4e5212cc2e504b103ae34080ea865f12cc258803483bb07742c9432da44623ac2df432b8d2221e2194c54b0aa637a2193c51509fa26a2192c4910cc10c8e1a98bf084d309a452a854d19ad0c7603080471af90c6e110822316610c262a9854f146d0bf62a9898a85f74a742a8854f14ad0be645b800285ef251459842f5967e2cbc1a2894285e7357c35f42f181f61262171c48b0cc6113c07682d6836706cc90484c685bb19cc33b85d285af113c8fb844a85ab017c21742d38a8629f2168ca570a8a29f2167c42521a9037e06f85da859b358433a90fc8597186c10942c78a8e2f7a162c4a303960b02161c547193d0b0625190df0a3607c410b839309890afe0f181b4856715ec30842af8a8e3122154cb790547151c4fc429f9f2a4f82143c54715650a164a7855111ed0a0e2a38a0e850326842a8890e84ff23dc13ec54712a509ee0188023026d09e600d802500c2219a13bc63b21a909d6063927904e906a60df81a884eb1a747d4843884e7151c5f1411f84e6368c08f811d178d09ce4d0890f02462572137d2fd17d909b6638854d146509a62a585531509099e946937284c74ad453442618aa24ac212ec48b0cc5091e0208a310246319a122c2cb067d049e0938e3c84871a3c8e2424198ae2fc211fca43151908f65bd850f16e108ae1b48f8284532e7c1a38c10844f33a43448c5e842f04ac096803484271a14358420d87d6227a104c4211c7d07860fe8b5083bf19d40f041d383be3c320d4c1d30351081e0798e8e840b064c3ef4203811e40e20f9c5a11ab104a62d2812883e3146c48641ef8d3220e20f5c4a311f5079618c938a83c312c499c41df9aba4d720edc14509e507561a3937c83970c5c97b41c99eb6480c22741ad80a63e120c6c12f0266015488f418783a210da0c1c1f5071101460288395088e0f1a0bbc671245d00f601e8cd107e20fa41f18da6807b00f40bb83fd07ea36ba0bbcf170806369201ec03d1e3105ae31692388277068c29f4113893a4974021405983ba0162020cbe7022601045fc8a0b0d52061a089c0410d1a2fe2072c8cb2152131a020c17712b203940c6804081cb05dc07281e70306155c0ae81ad020e44545e140e582ee07545fd867f02d62fdc277804109b603948088bd1035a041c089813b1786132c33484a1074e2f745d193250ab214fc93b931f0f9a45bc5f7413b89de010409d81d517f619fc0b58bf709a61e2c3ea81ca808305dc4ac835515720d345bf81d502d62fdc0e485dd09722fbc0209314839305dc4ac835515720d345bf81d503b62fea0bbc1c903fa05da0edc7dd06ce12e20bbc52503b6067c0f38a0b0b2605dc2a38bdc83b7076c505812d0a4a05ac0ef81e100f6164c24b86cb24124a5422884c10a8e14fc5ee41e19e7a164a0efc52508ce164a0edc52503aa21b443791152302133426381a103360e5c254804b03ce232c01a85811f2211d497241d7917e1a920eac55b0305073e2cc90fc839b017c1e341cba4ee2e8a0e4cbc3035b154450541a780a241a20ccd08123a906561c38660831b14545d141878aa22f0a0c0c4a700be4d8a0bbd11f222a129439c817682d705ac2458bb30aa6282a0b5c18102d615740c141818ab2060a0b5c16b0cc221b44378f7a82d73df45fc861b030e13bc3168bfb1e56198c0b5818083131a6c72441878b2621bc436814283072f742a38a0a83030c1c55c4173877647520b7c5670aca3dec35e863503fe0e2201ec03d1e4105ae2f78ba282b70f24028844e829b16c48c18118829718dc86a414982220c6a0a3c7bd0ca105160a284fd127105160a285010a1a320a0a2c97b09ea25f20a1cda10cc5038626180e0827f438c911413d8b324b7a08cc313063d045e2a689e8822b0c543e3410f844a1e643a092f90b6103fe2ca8665231a184a07ec0130cea43fa07bc3a70236451a075c4fb26ad039e00385d281531b741b586e6811b02a404640e589b64e9a071c4a5084a35c426540db884a35c2008c59b0026036c856820d009e004206ec5750c69035e06b80dd15e1038602a92870791037e1ce83de81bb457406b83ab15c5035e90a915c819703ac05240bd8c3a4d4a05bc189067102d6231842a8167081c19c40b183f23e32057c24f06ea4e02056c1530d3a094c796833f270213b433b837707b64d2c9c681fd00f2067a055c60322e60d82054c26d11a10236468826b04be364200ac0150bc64b9a045c033054e0ab417091f8811316a400940878326491a03ed34f0b6101d631386be80e718ac3144071877a132a037c05300920672036c5511475017e0188023025d017604a846d229900160028e1b1c160abc70a405b86a2256a02ccf610afd010e3388679067900f666883f91b61003e032800e807300e421e403b894a19fc88a84cb09de0e9c71d4037862608946cc829d247606fc18f40198946358200bc29d102d00562f185b48027109430b4011814203040778f730551003671b85512575002e67292ca8013112c8098450800f19dc337833a800b001478582b31ddd001615a82b11dcd000e0048dbf001a0e8400683210026371c0018007000a1f046e286eb1b920c14a084005801a0c840098dc7001236fc0088d510016370c0b58003016e001c06b8dcb01fa)) (q (ReplayFast.packedGroup 6 0x43e2114c585045116f614e92548b5b0da47948f828b0b12940fe85250366164c29f92dd084a4a5228bc29d01790f2ea0893b287630ec460543918c3a18021c5c55114250b5631c863b01a90ab616a933a82df1a2c0b7425fa2b60ab20b7c16f04be0e44656427986163e0212fc16f148a151c1e54229930e0d145d3416f82de05ac12f416f82de0e342a682288277102c09d416f84be0e2c13c858502dd09e613c855b181d0e2e12f838b02de3ae4430438b8a2e151c1c545178a8e284a0b7c16f247111fe2a68a3e886f15bc2b883d987fa10da1c8c54d14890e3e4fe854d173d0cc6297911485cb0e9c1c8407580ea0cc41c7425f87b2097c8db85170a9a151c17289810ab625fa172c5170a9a11fc1728345173d161e14c80128a2f11fc1ec825f236e27f41a288fc88ff0f6412f847f0272139a23fc5230ab63e1c26b42e587b211fc12fc25f05ca145c2a68cad068e2e7a28bc25f05ca151c1e5854704f3156c13c42e58716291212fc51707b21abc2c38379247211d42d685bd0a9a151c6568b9f114a327c1a8857115c20d4c12f82e507120bce18282ff01a90b9691c847506f21a5c0fc82f305ca03522dec5ad114e291492989fd147a27942a08225147615ac51c868109f603ac3528a410f9a038c3cc83a7238116b62c385670ab616b42a38ca5173a228c1a9897f0a4a07f429e85928b5b161c2ad856706f2291440c89fd1476151451a835311fa4f8c29281fd082a164a2c3c4e70ab6135a2c2c55b114514f61bc923901720e221e5c55b1949052e31b85a102961a4c1e542e586f20e2491c82e51e9e0ce229dc353130914e65b8835312c114de3cb87a526a5145e51f854d0a8e329c2ad8ca08a0f128c22d45038a8e2e72279c6791ae913b62a28a3489d7153465644e79426153460844df853a43aa26cc0710069135e50984d38a8e303a268c071081d07660ec8160896b15cc06a44b386a6246a258c37902620df2257cdbd02e23ad2255c21d0009118e231898289332e9c4a585011735120e65989830a023252240c50118ed11fe2918f4888f30a4c855828e88d747d4146404b85260a3c02590aa81bf19d433c80de81bb15cc06e44658aca0ff2231c35317410db607680a48037006c1b6432f80360cba160c01b05810b1600d82c4835b006c0d642f380360bca10bc01b042d09d600d827482df006c0b741438036050a230c01b255502b600d80ac80bb006c02e445d8036481222dc01b26c9116600d926480e7006c03940dd8036037222bc01b1f8d02e600d80b888ab006c7aa444d80364e3221ec01b21e110e600d88b8886f006c39341b7803606da10cc01b043110d600d8d9e86fb006c1be442b80364f7a210c01b0c69106600d8e12882f006c9db441580364bb2207c01b24f1101e00d90f2880b006c89e440380364392200c01b21290ffe00d86f887fb006c7bd43fb80363d5a06ac01b01a900d600d803487eb006c79243f3a4524bd405243ef8976043a1ecc3d907cb0fbc1f243f1a7362e621f7c5510a9228f21f5d26d173d0fa6174927287cb321c2a68a3687c716546bc43e1884a052a1ecc55b00d90c261ec830918e90f662a8854f14690f5e2a88a3e87ab0d9c46c43d386a60d1c4b043d185ae0f3605080231eb10f2e7ad93d2866b0cd4700406d80da32142a38a3680db150c03643b3a1da180219ac3350f3d0cc616f821b066237ea1c7d0b3071e471a1d8c34717310e8e00d86270cb6203c7208611216219bc03a43a1805e12d21cfc099034a45f21cec5530a8e31e21cdcc8f24e232ca1ccc01b0b910e5e28d9114871f169c3f14279868e2e72135c6bf0cde35e20adc15b1ee50996335860284bf26042ad898884870ed42624067a4ee17a48a0888080cb2c6c1a98ab680c703ec81b4061820e0572013d00f02b9006e013868d0035009e353801a804b35dc0bf8e888037009c00d802500c204bc411806300c2090c9f9806500ce4ee2121c8dd0fe5018e00d802500c204bc43880611012009c032806321a60e1419c8f0082db05b443f40cd82e205b46c14061819a097c1358027072e46d443e885e804f009c121933110820334419806300c209940cb8347106e0e0c46f42658322099212fd1db04bd090e0328061052a009c121426580c60184012801b032e476c13581368487099442040cd80c609e41c7824301990e4697385b484cb20cc1a987ec84bf018c03081fd032d009e132825b10e2009c1a1825f072e222a132c355073609940fe806300c20e3c8ed819684cb09941a5839106a2215a1c8c35111be1db41b3887510b62efc2f787dc84cb09941cd826b819a146c121426587220e6403380630ffe0994135439987320e441cdc3510fe50e6626780cc872f0e0446f426b869609aa013c01b004e08c2135c88b06aa1fda12fc25f04d63b6a1c8c525071f018c03081fd033d099634e8e5084bf018476d825f04ca36221c6ca1307170d1c4fe43738f2e1e7c3a987310e8e00da106c20d1b76230c79143718c22185c1708100841b48641068db286df0eec8f2436d9d4e13040d6436b8b3e082c2dd40dd81ba0df4864435d879a18021adcc6b19f61544540435993c21534594433796c637ca0e1c1c31b3506e60dc81bf0376394a0dcc003037238120e1cd8b038606e46f743358e6249aa084c10926de17ac65885ef1631) (ReplayFast.packedGroup 6 0x472439c92e100ae166400781030c92179412b91d7035f0cbc0d7853e85c717bc00782dd23aa472435585991f2e1b042f282e3255a122c16484470c5e157487046c3876e10c417146c1868e152455a46ab8aa22732120c5e90bc6003c12046a989fa1424673468f801e2b342f78c128cef0304128937085bb19dc34782dd0d4f1544504468f8cee003c1a3868d985e154450f4677801e1a7c2f18228886b0a4418386630cba0e240c184348ce70d445d0466b868e2ada25ec5b70979095e14882568cd316e432fc59923660e4c985426184c24ae4500462b877218aa325c2910b82192c262464f8166065a325c4a70c1712a432140458b32094c30591b2801f003c022869b04a646cc2cc864b0c17182c9e0464d8c16190a325c045001e166412981ef1a06192614891c90c874b8411780348c830fd4314463995da154c4e846358a9e273a05fc0cf017e0c320bbcb150a922bfa007c00f008a166434d86351f2e05dc985400f8c6a01142cc869b001e46cc0bbc2552691003e31a8f9721c601142cc869b052218e402b93a3089a003c27281768c7347540224635a3920112315c599078217f2314c21727b90c0618080d48c47124424490b88c3305442c045cb86ee172a305c3930b7117962dc90a70b7512f625e867a898319dc260459f8522167a2e8c3bb224235822d2c36b0461167e01a843d0a570edc2dc44078b820edc20344c1a74616ea24ad3bf07760dbc2dc859f042d116628d801888570dac7c5427ba55a09ec17142c18922198a13dc61b2311095e23080d5091e198a10dc3070522198c885846908b1077e236860e80ab2f941a88b108093086c30a404583be0a4434d804904ae011402a8491091207f416c80d506ee0544a0093bd01ce19642b185d10a4a3abc79a827b032d039e0cd819f008e3cf202ac05500920f942f785e311762c4202ac1df008a039c1bb805508d2182c24785a480ab039c1bb81df0522015430440e7808a095c02481df0522015407386590c620e24a00842a81cf1a6c14880e704aa0b041e6848f0c1607d40a893bd0086174431190991eb63e7c22843cd892a408c07d838880ab077c02284870b4901160ef804506ee1862022c1df110e0124148866306160154022865b08ea0fec2ae84c1079a463a260c69f0bc9011634d825703be0154331830b0606012414884c101aa07d40a8833d063201147cf88eb08a61692022c1510d3e066c0cb852b008a23942b684531979015612b80550c4314947ff44c18982077a02ac1df04ae012431080bf06ee07d40a880430c4601542d24623832e2394265462183be1866148866307fa1306317865a85930a44956825d0c5e0ff202ac65b0c5e198c185860b06ee0a4402a8f9f08a5015634d805509820ed420782c90675183e2528d708c1b18bc1ee85d08c170a441fe8d9d01a90f361e682e28c130ff432e45e5a4420cfc7b444b3817e4d1a12bc04900ca178c2f284b31555055634d833b067a095c0aa918680cb1a7c304835500ca249a304cded12ad17fe02384ca8bfb0fd422640e78d36039a2f5cb1d06a22fd22e5c1510671169666a85e3114d168e27e8515124114ee29d84c7098a0ed410b453b894e0fd410b83bd099913b62d286750b46085c2634459892203521e3cc9509ea322219fc5530a8a2972147c1eb078d08fe47084c682870a440a140498d36077c1488253047e07bc183828f1b6a0124207833f08b241d20a1c48b028643e21e3c3c72179116633a84e5277108fe11f81de84cf099c4a785011775099e27a850d12a108fe129869b060e10346da804904ce0c1c6da840d0092094c34d82910bea08fca00807b08ba0dd470f80d486472e7c2f18be485bb2e642f18bc0854312942f54267847200bc18b9392847f094c34d82910676392419c82dd08e6054431880d508c201ec6da41df8d3e04240ef83230bba178c34f816f04ce14ec129869d052202bc7c58459270219dc16e88ad00f20ddc2e583dd27ae03520efc69f0212077c946832283bf0c8c2ee85e30a7608fc27682530d360c8c2ee85e30bea17f40b782a103be151c65144ed94860c8a231c475247108fe19185dd0bc632ac2a6823e8647118c2ff84ed0d3e04241918253052202b628f81531f16155c19c82dd0d7a02b22ffc463064613b434f829103fa0b642ff856506f20e242b38109060a03522ffc46309da07f416c869b151a1a7c08482530bea0a842ff81df83be38f2150cf5b0baa11bc15045ff8a8e34ca2fec37505fe218a2fcc30507110b661ba825705b20e22231c5e90bf2118a2fdc353133917e62f48a3f0bf213b451f85850aa2378a2fcc547194117de2a8854314f10b6634d82d905b6039a2fac319278d17ce12a93b88be3190c32080d48bd74b4483a4323864626f22ecc11b023113b627685d90bd211fa2ecc4ed0a9a2a322e7c1e52725172e148869b04a636d42e982ff060a18e42e5837701a9172e148829506720c140a880d48b8f0ddc0a884b889db329c2f48d3e89d7284c2a98c08895b12b422d439d873a13b451d422989a6305c52284eb148a140c2a382291949140e5228551191d134e2698347071e140c26945398aa62e5a281c347069a14e44fe894b0b0a140a29cc3471732139e2a889fc89a7139c50985c70a72161426945c99426171e2a88c0a8b87146485e45bf83fa))) (q (q (ReplayFast.packedGroup 6 0x446a2fbc5f719e6151c530475fa2d620942a388ce872b129439383950a7d1d762a38545149d1556577855313a9104e2aa876708251d664ea854716191d460b78ba88e9f30dc2a88a268e9b3fcc050848d0b251d2650e8547188110f64788a2d21fa04ac096843c8e1f1c3c2a4855115051cd608d873487a3147c87c848b0aae07ec1e8841a8e7b34ac2a38a808e771cec28484fd17751cee5cd84f517311aa667584fd19190f1e35483c6858f0b1c506473788c2198239ac3a7222519b62cb85af261a19b2399c36924b51c9e252938e8e4b154c47c472394da151c68947218a9a15444cd471f931a13f44bc471d920613f447e45758c3a4ff225ac57509691b4e2a886d28a6b0ab429a46c98d922932113c681044d167640e81d28a571674295471b894e4d8a38cd2851b0106de71881b68e2f151c5d640df8ce2037a216c50909fa30a20efc60f03be10b238ad3cf11611c4e1d783ad18c51c4629685928e1b1c3464e84f519211c3e67e854d14c51c3627e850919dd1c2e3f5854710051c1e69885410a8e2a22382ca5b0a8e338a381c54110051bfe2a0854d14f11bf637e85510a86286a37ecc2b0a8e285a37dc81f0a8e232237ccb650a9a27c236dc6db1a791bd650f854718851bce4f1854d16711bbe627854d14411bb64d1855112211bae510855118611b9e59a855113c51b561a586d48ae743242b9837c8dcb0d4c4b146df86a62dea36ec9b70a9a242236dc54d15151b66517854d18dd1b5e4ce855112111b569478b8089bb151c62344a982be4fec25484c6890f121c2a984dc8da7153c47f46d1868e0e32367c54719751b262a08a4e8d8f1b1c9528a008d8f154495446358c6a298c2a78a528c6b15442a98cc085c70b8c31a46c5983e154c50f41a183fa0682361ca850a8e34b2360ca23068e2832355c6ab14ca153467f46ab8a92154454246a38d021a0c61e464b8342041c0cf46399212154c4c846359986154c532446988d232fc53043cd879a0e322f2cf950b810e361c6854d0bc918c63188a690a9e2962318c5510aa6331a317c9650aa223e2223c447185a153450b45ef8a9a152c4e744698aa24a9a1c6ca150a96287216ec2dd071a11a41a38a0088d3154c1a38baa871b15442a7834713fd0b7616e8c190aa6285a16ec5510a9e2852120c6390aa218d20d7c2dd11762be2081c1af0206003c34f822902e60e3412043f78aa631f21c6c3470a720e32120c103035e003c34f822902e613aa10cd18100be0a3a0d7c6a3035e17a4120846907ee17bc081800f086a003c310852508ce48a424b80c101f603d415581e1025608641a3860d976a154c506421985222cf45688e090c9608b410c4469820605cc120445b8a96308a21ac435068e4d8221acb8106a625c21fbc1af0482040c2cc93c30bd209a21e0c041165a2e4400b8bfe848306bc12043239b0e472c6d283f71b5d078e28d84a30486085c86f41af87820c8c8e4810323aa16649e1800f086a06bc3178631263e116c0f1860d08d11a3e1a393788c1b0d1c306864993fe1514502460d868e0d342a9894c88d316649e1800f08d214d22d2c545143511a6007859927860ab62a985471835086e3478347069a24520f1c4a5055a38f40f1821b21c5116e148862103fa124432c8401071110d68ea93bf23920a442cc8699003646021e6c34725a50f061e683232392040c8ea829103a6003c324810323aa0f048e4829103a6003c25185a5060e4e8c871845a879b10d419181030522074c2f7800f0b324f0c34783070cc64d149a1910b08d203041e645a58b324f0c331934323aa0f0434c85a50c1a18c41e6c37f07991a3e5538353122d16968e485992216169467645e58aa6307221ac323086a472408191d50522074c00785e50c9306bc317931f0c9219ee1a38bd8886b0c8c2f784348cd7309c2a98a26886b040c2cc93c32392475414881d3001e17940d786310cd60c1c21a866326860dfa335cacb0a9a2732324c4a50a7e078c2bf45e5a39247542cc86990946146c2f291150cf64e8c8859225086917969df82910035167e44187e0890f29e42a28a508763287c2a68c4c855b129429f855905590c8e2f185ef0206003c14884870cd60c1c19183b125910c8e2f18487068e28242a6832289cf14942df44878bc6040c00782910d1e287c5be83070a9a31341a9896d076310d4310865d07171244200432f868e2b02081c32f0206003c1d84103865e040c2f4800f18660d1c5e2432f865e003c273834707150cbe08185e9001e0cbc2a88a0c865f0d1c2a88a2285c715442a78a5485bb15442a489d4859315442a48a88835f19743e082b68207040c0d7830707ca097418442b78cb6480c2ea41af85ba16648e48f970bca475402b8231041606bc317810307ca0b242ae86c2835f196c243933282070b748ea800f0522074c8e485ef02060adc18386630e7206bc8eb825d05c60d1c78442e39856151460c41afa3924b848ea805705220cbc0d742b7843a2c0c5628afd153a2b5c33f8369002e0a743ac875b0e5e1f9c15b86b305d2095e30d865c82070b748ea82e3060e198c39c810304ba3c448838e3d2441040e16e91d505c60c1c3318739221618c431781030ce2475c0d7d10b0c6218bc8e491d500ae06bc7888e3c835f4b84148859f035e095a223c5512579040e14882dd23aa) (ReplayFast.packedGroup 6 0x1a7c2eb822891870d9c3ee45d78a12145434f82fd0bad1d7618386278cc2163c1c441cd898e08fc0e684c4894f0c943308489096110a6252842888af15043ae4227899e089a121c4a70485055618c815487470de4940430b894a0c1c330858b0f52131a03ac3a3101e189c181830b0cb6115c2b8807490fb0a745c64127894a049c43e40cb9bc248a406580a7014a444c43f47ff8e7e1e043ff85571eb522fe1c388369177153450448b993c2154c59148ad8cc604c41fe48a998ca465a315d16b094a447c0e5862a914b45ac252844c9147447c88982170a5d228608d8df48a274ca41a88512913f24a4020489d8512067a438c8711ae5226e1dc84c4912b0c143c6c78d1ffd223e0fb93fe8e33129438c471f8e3e13ec2878c9c8e3f1c7c657409f83fa164c233849701ea02c404f828c865b3a9c196488b8c4203ec3c648838c6a0b8c9b48630910307f40a9819b0a3e400c0cf487f8b2614649b5487d903a444a120c24106a21b1a43dc553132921e62c98875891220e2438d403223d21be96983510aa921b629286211ae640d2433c4a30a361a740a9934a90c30d4c55540b7816e0a3242fcbd31ad60ce242dc8f50aa224da42bc1fd051a027c0cb419b83fa147c0a9819a816f02dc1c4471f89fa346a38cc71909f11c7638e85150a0228e2240c71f0a2a120202dc05b125521261c4833903fa07dc2ab815c85730ae415d483f95ba13f457a46d58daa20fa41ece071a322ad211ec23d06a20d1c41e423d9dda0d2c11e484186962dca41ecacb0a1e2b02143c28713950206079808511ca0204292883c88cb159c232483f95a20d1c55d483d825a133241cc38903d21602210c1f7084120de330859303ba20ce0ff807290572ab42a989ca904731442878c1490432fa42878ba4903f0d1c611481d80be077a40dc535068e192240cd30317d9205634f9317251520268ad8dfb27560e22402cbcd0a1e4cba193c327193214044c2418f870e2014146818f098d20161c38f4d05191b2636485450a9629da078c8e501e2066a401cf0302050ae613882b890033d6c3c047ff8f023cdc39f47fb86461c3a25ec4bd2225075e34081d68cd3166433447f7882a1aa420185928c7f18dc40945378a6e380231ec63f0c7a03523f9c3151b291fb61bd93e28f4750446c942d185a2154c3d147eb9392153454f47e3962615344ec47df962215344eb45ef984a151462445558bde1552367d1110d9d144e3ef851309f624823efcb050a0224923edc54113a51d863b085470aa22bda3ecc55318491f5e58b854d13b91f26580855113b91cf621290c08dff1bfc39e4717952615346a141f38f9207ca361c6c30a9a150453d46a9882a113a2d3c9f50a9a2da2225c82f0aa223121e4ca8f0a9a35021d5c55314890e6e1d5839a816b169c6a44075874601d405a866f238d08ee799823b0d7d0136944804d2026028422580c325050cfe910833e805b007401683c927a1120e34f87170905184e35484f50a12326216fc2e705be184a3e8c9b10a8e242216ac2d50c250b262ca82a684c70b2413147bb8b4238ba3b6c76d0aa21eea3e2c7c50aa2151c5a944dd89ba288a3e4cf311b1d02d6313880f0cb64eac01980b48f8f24ec2a388f480eb189c03a47c593d2150c4f547c3927a153447a47c18532068c07e47bda5ba35ca2e9c5a10c263cc42e947bb8a8629fa3dcc4750b01049ea0181268e6f07ec2af80730e6d0b068108f4105811de62a1855114d5185e9c1922a8c23168413b8f710c2d169e639829d16d91626685877918d1022e2d3808b0b110eae3dc83ab1a0d0b4e1698cf70a8e299a153c617054e18421d5c3ab075e337a3dcc3ad075e33123dbc90f0a9a26e23dac54912011ebe2a689ba8b47168c2f485e313791c0e38188048f534b7430747a38a8e334a3d0c7e90b421cfc3128d00885300c421447758eea341a3cac2091c8600d2214c4291c7905d676881751d091e4690d85510a8624122c4c4230c2d0e4e23e8588851f14642e18393051d1e3e14e8a3285e3034c17840d7811a035a3c6c467092d034e06980c306191e2e587854713b906a67898ed11e1e3c5473a81a91c4517562ea8d768baf487c285851514cd135626a85d68f0f100433047859602142c49644ad9c3212b401a45118a2224b428789248a2314542888b1682db36f475a8ed91c4605b476843cb8c4a1cfc1e587e88f0318948ce477d926a154c47a45d59d660fe475544af85ce17520c2c4af030a05d46bb45a3938a177c4df42e18b461df206bc0d70f010a9e17082a68733184c30a809507311e0e4e48551153910860ff84208f033b5c7678e2110fe36aa066c8a9113a223c4248819112a228a012c0cd00490f9e64b8d2524b2342a1aeca930aa2342a100c0c1019e0802191c35d1c010836191820c82e305c46b783f907ce3ab23bec92d09fe2c223bcc29d16b50b4e2a882d28eeb154454747739142200427e87fa8ee333242a38a4a8d9f1b3c516476f90362082367c3bb1dca4a2402780a1018603bc2188f74867f0cfc3678a488edb29a42a38cf88ed727a42a98b4a8ed3122c3c681dd1fa11c5e28a84fd134d192632485530e2d1d9e3b385530a8a27aa3b3c9e70a8e2d32139c27314211d963b28a050a8628023b2c551259d1d8e508855117911d864e9854313a10ece3cc87ab0766)) (q (ReplayFast.packedGroup 6 0xdce3a4854d06e516963ac854d0fb50fce1f985410a8e27b21f9cb5f0a9a27aa1c6cb670a9a27ca1b9c54114350a262d68b9080eb16ac03a40d783ee20ca03ac0d7068e0e3414485dd01ae01d440f87a102050a2606b8075008e08741b983f301ae01d4023834718460a2461384878fda3dc46c74289868e0a245998a150cfe121c3df87e105ba132631084770cae188c35a4487868e043c16e88a105590fce06b8075008e08743d08373868e28546108b3318020a7e1b98e0081af4b4c03a80d70206177414f40d780ea2dcc3418047043a0c241a6894d01ae01049ab82dd09de1b4206bcb730d06035c5da8047043a17345d584c9172d035e59183070f42035c43180410cba2ee45c38367053a186c92a40758aa601d2185cd691e5d01d603a862d068e289c1c6855b0b4901d63168a110616177403a8a0c861727e4341862d1422011c10e830b0082165c70087970f4a0fcc50392e902dd0fce2ad83f313f50c2e3168a1113f20d3447b84870696272c969856103fa188429285650ace185c173880f061518b6023821d0cfe18b408186e5068e0b74510935709de21c429a46e5820619fc023821d00824d5c27784870da321c4324462d8c5a0d1c16e835311f20d44357832903fa188429284670f420c2c29a85570c2d1b2632592228c5b27e41a688f706961abc36383290b9b1e840fe86210a4a356c18586170aae1922286c24b1f150a3e14781f0890f153c500447184a61eea22bc07b01a90fce502917513c10eb62d0844c873f026491d436d86a2252a1b1cbaf06a22bba184c3f306a20d1c56140a395aa0d445a240478146011c43742d586a6264203ac07502050a261a386e4814f0de425c40a3814e01cc02380a30fda1b44129837908c6172c05b9381060a15e406a916b2541035e1838288814f028c02380d7014e154c1a9890681af152c06b42898c5a1972039c04723923354023828900e6143c453407381460a242778073068e011c16a80a7183a0c2466584fd18f50c2645980af03e2054c23880b10b8e0352171cbed0a1e2ea216ac04704b60ca214fc7a117690a2614485e3001e47242694289808e336c051807304b6011c88b87cd0652078622b879903c21534364812713cd07863cc8b4f199e049e08787352381035e053854d06a623fa053c353131d028e02392d280e74a84023d1c900e6003c093816503fa011c05180a706f2156c15f923910c60b6c186836d01f603cc310816f078608342e680d6814f028c023812703fa01cc8e480a70c42119c0f08241107202fc2c042418a4a1ea46fa41e18a4a0a7c2e140a7808e0902051c07302d6011c0938073239209040fe86210a4a1224073815302a221b496e8580813f07f40a9851f01ce3ffa023c12700e6003c8e482890146011c1bc85670ab60afc91c846310c6086430d82e905fe035445886210616078408d8649090e027c3298767021e1efa04fc851116a225c413839f11a5011e09391c9051201cc02380a708d2472403981270512011c05386c7001e0b541b382e309de225404f42e38bae18c41718309044a19fc88b84c9002a1f341d687130eaa043c524831303820d8a051c36d01450b56039812704a6172c34d91c90512011c05381fd001e218c10c86f1000e0ba440482d509de1e3216ac71505aa220a053c1fd0c421494233830b033e07840a887a90b01028e05380a310ad049e093850c8d1f19241a883530c7323cc2a389228a1b143430483551055049e0398127094f1584347421983fe17e2093c12706a6086443d89108433049c1a991c90c72049c1a986d301960864039877d094e1a6c129800f222e1f343cc82252382043c2d883a70236165427984ca894f003c38e8481094e24ca093c219024e1b4a3b5c5a11149049e039864923921a6c12981270852168498546d38d8e0d4c17ec6d305fa2402392c3550a022ac2286c35106a624742a988f284cf247c13384f50a1a3832144c63300e508668e482190aae1b1c1a98790808f07f434e851f03364f8404f80470512222c2fa81368d1f0de434b866b84a612e45e98d6a8c670c1c20642198a320862313c30b0c2d189697592c487e72104556407380e60b741f981fd0a4a1884233830b0c2e155c40d462386ce0ba443143f38c460fcc1a3872512c5188e1f98609929a154c47b45d78ed6153c2a889e6894f089404c8e0a884314942ab911f1f2a185a202c34d06a614045bb43f3869a0d4c4fc838b8aa62dca185c0f5092d0b9e18282ff02620352039c073039b040c2d0862522160f2a039c30b00e618cc173821b026207342b383fc839b07f40e642e7860e04c421081cd8d7a0e22039c07304360c2c0e6852505b907360e6865903ba11d445641cd83fa0e242c9813105ce188c0734073860e0c2c16e807310c61884098838a80e70b7406583070616472440a83f309de08640e687731266129443c81f703fe01cc799800487e7186c795430b8616086c0fe82dd0a4a188424480e70262079c304421ba49e086c1aa925086170c1c18584a70c4d0c2e18391c90bae07f4431836707e60c9420284ef05ba0c2c43c910502362314347866a918b3e243f084870ece043c3244405860e218c1b38fdf05ba14940f487dd080a38245a0475d868e1d3a2ebc307239220543ae88c309de175c10c81cd094a0e0c43c45d7a392) (q (ReplayFast.packedGroup 6 0x1a949ab87cd0b4a1e6416487e28873122c44392ad0c5a01020ebc00f1ff20d9c9af81d6883b1a943e687991c76470402042939796151c501419d90021cfa0c8c41524ce114a0c5c3890322062c02184d10679012e02582930bfe11e2078c0f10339104e34d8525048613b498582550a75016e02d835506a62aea1f4c1af06a2098211bc02b003a08da1eec80d06a621da0f8c0af02a6146c0f880b107ba10e21e0c6a524c21a044d643a98d3616842fe8d750cf208fa173c4a50412072c10b84d885c721a42a0886485bf09841a987210f6a241a144c79106a61d920a5d3cf0ab2035208ac02f062e092c9c940eb849a4902044d1170fa61b343ee8d7906ce186c1f4838880eb07a416f837e80a301442f185ab09a5014604480eb068e0144144811500ea20142b58bd880eb01d409884ef069a0d1c2d585610296254427e84d28297158431081fd0ace159424682e6822b0b8c2d584d309fa2f5c2ab8272811303ac1a3868300ea0a2404486a50f9a1e643d58bd9094a0b240208e3b074e444c6b8840b21d6104c2a6845e81130a2403a808901d60d341a385ab0296134c02085610b0612dc34184330d4a38ec3e687cb07521e642ad81150a8e2e2c4a983150839052e04485610295022614480eb068e014403a881502622844139854d0412129440c86290c4210b404482a50aba1052144c0eb068e098414480eb068e156c3b2428981d60d1c028876284e318f471541dd884a35ca075c1dd06e60774138828909361bbc37983c10a9a0894075856b1431126e2d58c4f16f6300c50e88c1053e2ce21e0c9f90a9a2dea144c3e100e909c60ee805118aa153451341dd83ba01d4144827103fa14943108467091a0f042b0856702620b9a1e0c1dd07810b9e173844581ca039a1e0c051144e151c62542e78ace0df4173886285131bf40eec05100ea077414483c1085b149431092951ae50f062ad88148513014414443b393f20ace2a88b748513156c3ae8b8483bb01d4212855b102a2e143ae85251ae506f624590f903ba1cda094c5250b2501460de834700a204a45ec41bd825201441b94129825206f427780750782014433f8289068e010415981fd0c4243e423b89ab058d0ace1448347069a014413f4289837a01d414484ef03fa43e409483c10c4211dc028867f05520acc26e85470936187451042b3988a2cdc62382250f9d0a260288270825306f403a83c100a216ac0988289068e0d3413f862109a613f415985470252280a159cbcb0ac6170c20a857b04ed0a2603a83c1037a13bc09885cd00a219fc2d582710c42134c27e828908ee13742a3849b1432186c2e185a105650a2661c81298ac6078c094841484e309c42a392e3055109c69828b78837b09c40de83470782014433f86af00ea010471d83a70b860a241d986d5043614943b443b3837a0d1c1388041051201441d982c685131ccc05e4271837a0d341a3834b222e1f2c79487d30d9a01d41e0805102620a1c33f8271058e132413f41bd837a0f0403a842d0512086c0fe852521f24c8c36a442d80a20f040de83b3222e1f2c79487d30d9a19fc21641bd878216ac222821b046607f429281b31da23b6477c81bd13dd111603a83c10262445c3e58f290fa61b34028867f04e210b626e82a909920d4c47c84218a8e25a21f7c76506a21d821d9c075222e1f34183848b255e186c7cc83b306ce01044319320878301441c8c6fd068e1d92138c3070916198441b861b01ae13bc9958f9882cf0e4402040bda22e1f4c36687cd0f5619fc9ab861d26d202f4328827102cd0e461a38289959e0102093ca0d0aa22f12043c1fd08421882028c08700ea16ac1c88127068e0fbc02083c1094a00ec6b8840b051213bc88f92951042014471943ef80ea109435a43c1868e0982093c0870b560f04223812709de35cc88f84d31046102c1d3850f1c1e313a093c087222e1f3409386f2878319b403a4391810e0fbc1a3842d00820f042ab84a5007635c4205828909de265c88f83a71c1d0a2688b87cd0f961eac1c8828887830f042ab873a8783010435791170f9a10143aa8733078110b61f7834700ea10943018557080a0da439d87dc880b27ec2a88b8887df021c03a85ab088a101488b87cd0f963ca41f7812716764c6459e41278f561e640938b810082145c5b743efa22e1f3433f86eb0dce4d5c1f7822516e910162778557080a10b46b984d3252a13f43108966888b01d421286030aae16ac21684450dcd10b621684d2888b445c3ee87cd06ce1cac1f78b75142e0d4c112810f0c5e071c3fc886287df1e642a889f907de4702043c075010e086c191883d0e2a20f42a6929113f10c8e24582791ffe186c2778f2a810f01d418386e50e6a11141a3804104c2129401d8d710816442c331861b252a021c191821d052d1116372873500ea0c1c3798447094a1bbc01d8d710816442c331861b1e66111425583228e6b0c1c12e80748e2b0d2c1a387138a9a272a372c0750da3109439f46b5868e180c130466d884a111c301cd73059213bc94c445f90fa2ca2209c9fb053a278208ac7ab0b2e27ec4f08a03053a0454250860321d6117c209462d8c360eca2eec52d21f10b26252842501c638f41d3802f059216ba2e6c48b117e43e20adc42502b51076292866c84f3122c2ae8eb904f2198416b841d07f9) (ReplayFast.packedGroup 6 0x1f343cc867f04de1df43e382c9127e4c649ab8941043a18ca137c00f222e1f34255826f04fe095433886750cf2094c2e7426fa22e1f343d58799094a09544a488f70aa62534123c2c90082165c01d829d26ee183a122c0150112129c0448015001e0bdc4af84ab12220f042a387cd136a129412a40898112005416f408981122f6400a8353135e15040f1c54d120907864aa8355156906f6559835512a5022600a869f01121a5c1bc85710ad60cc4030833d063214bc0c64089894a005404484ef222a08fc0de85130d3a017c0c6840f082e041c12293cc838f071c49883551531071e1a88353122506f6252808909de08fc88a801500be0634207809b820e094c9594089894a005400785ab011208cc497867f222e1f343cc80470592227c0f1935904aa1c4c55a4089802a003c044809b222e1f343cc82c9037a1f0c1a98358837b003c88b87cd0f5619fc2528255008200ec9ab8d71043a02c620590eb0c0218cc14e861d1721026e00a826f06a61ebc4884089802a003c2d58047043a0a84968867d047200bc09782e52225005604480150b5602c41f7807d83fa1884037852508ce039c0a8853d0b01005605885ab011208cc023855701fe005439d835108f1005605881fd0b560224119804701fe08242ad85570866160c0b2800f002a445c12383230f9a0ba404d835100fa1e0a04dd1170fa61b34093865726d211dc0ad804080fb01f4112810f01363b4a07fc5250167077421640898162022407f84ef015f07040fe8fff08ce07840a980af27c21ba405940ff811202c40e085ab0652003c0de91170f9a1f4c3e287650f321b348e083a7067e03fc67a824705d2071a123c00f1186218a0e3c65724be01f20e0c37908c6159c1798862837b02242d580b106521db207fc1bd060e122c9b5886308024aba044c5ab01620ca40fe808909de3ffc2ac855d05e6218c1ba84150dd2011c36481a0811302c42ad85330b560ca412d8165001e0c8415e867f222e1f343e987ab0d9a02241ab86c70e960c8c104877b024e03fc02085751c7503fe88b87d30d9a1f740ad836708ee4fe44314089801e445c3e6879903fa19fc2d5832901fe175c19188ab011215441d7890b13e627c426c85ae8113445c3e58f2916b24c640448b5681ff003c88b87cb1e521f343aa87990cfe16ac1948225021e47049ab85b1074e12ec2ca80ff054e091c53181c1038e2364311807c854f10947b990ad054e008480940ff808e18d412985cb0ab20bcc431836720a203fa15ec0b10b560ca43b182bd13ee15445ae42bd844a155c3188209057a155c00785c7066d0af62a88a75057a291a19bc5ab19de1a049ab8d0d04ef056c212827708290ca60fe862100de1494233858503c2159c29e41e183fa20e42c085cb02a22272058c0b107d202c416185ab016208cc02381e109de14ec01782e6842b0c5c34b82150745078605882c3001e078488b87cd01621294194835104aa1faa0f0c0b103c20b0e2d2835117b1078605881e103c71fac1a8835883c312942d5806f001e078421b80b10b5608cc02382092472186c0b783790d2e1294037800f03c60b0c1c6854d066e2ad45c682ef066a07cc020438d8466281c4f7847d1df23bdc178818a8587095411287bf1df2194c174818a83c716ac119804703c6084e5f4854d1419078e1a88225160e1a0422f41e189921f3412a826e816f02bc16140b1816e07848eb84ef0d3e13c40a980af016215a42b680d4816f078405b91d7001e445c3e687990cfe096c10981e304c20e341128117087e15445aa41178a92045a1c6d2a126ae16c43878595084a0a9a109c00f04b6445c3e687550e821cac3cc8261254228a4109843f0aa22d54112810f006e16c40e0870f0b2a161c7524213a542445c3e58f290f9a1e6433f85490a9a296c4f48213044a186c9ab85b107c61c3a161c379096a092e0fc85f8816f07848eb81e1001e098c34b923906f2118c30d857105e60e240fc863d04a62f4c37880b71c7a087420587fa83c316ac03781e1071a092c357825b07aa1c8c6f484fd05850f562a6854109f629aa125c6af09de445409584a5047e447c38c8d730b96092c20c438d8b5601bc1c684f50e3d0e3603784ed0e3d07862d5806f09ba07845ec800f222e1f343aa86af04b60fcc5158255021e127433c838d1bd207041ea8ffa871b003c88b87cb1e5215342a084d114d5078626e85ab00de0784194c00f222e1f343cc92d30592010401d812b05cd078600791170f9a129412a87990d5e096c19481e105920e34a0084f921f600ec37c438da22e1f4c36682e9060e0e349b4865716ca11f45a344dd8b5601bc26e870709eb118c2e3857889bb16ac03784ed09ba09ba276c69706f2118c1508571008e0bcc104818b016e092c29d44dd89ba27dc2a68b6a89bb129400782550f9a1326352868114ea153468d431b81f60354244830c802b16ac2648bc917ae2afc3a883af0d020c6c00a44c986a22a945758b0316160af61d784c880fb089415e807d0e5a199492540898b42022226cc5950111134612981d689931a0400a44ab8d3a07ac8c0812f06324f221e8c69b0b42045415342558f32043c96d91c0837b147c0de83d083c70c5c286406f80de078c18b82551f1501be251851b02a61a74023806f20e9126e7e882d688f320fc27a8ade88bf))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac252869b04a60a84025402d817a00ec002802d02724bcc96c856b00720cc2016c139000a00b497940398e2e029c2d3402d817a00ec00287b7005a1a7400292d90e2e12942d5825f0542169c1368225014e0a7488a8e5909b605a4746402d894a00b4297823f0966016403f8038817b00ec00281bd017a04e408742358186107c24282d6821f0bec1698557021d07262918f86838f0e249ff8375082a21fc24d41bd800a00ec34d82530b4235d418b81bd038e14648c0805f0751071e2d085ab038e022c9e041c784a61a6c2d08d750cf23df416885590852217c15083ad06ea0ddc1c0828d00ee03520dec2530d3616846ba86791efa06f40e3818b83160eb41de80e325e5062e2d083db0846062a0e3cf7d25ad06f6129869b0b4235d433c81e50a5e025409784c683170ed41d2402da74e079c016409b8632026a04ac01f047e19e49c9403b807602540478029003a00ac04880050b56062c9f781fd105e036411c81c3026e183c8b0418b827200ec002813591c6150446a916b1f1d00ee09a803b000a16ac0568079031502b612980ac8323094c2e5869b0bea06c40e082090ab20f7c17981bd10c641441ba80fd032219143849240837b172c1798863051a0dd422b418b84a6172c0e093ef05f6062c0c7c5510b5628cc4fa8a0f152e0b4c5398313044a0824342849f04ee0d720c5c5ab27de094c2e582fb1a1e323c5e38b5b18d2177c53382d30412055413b8d0a82ab089414f4135800a00ec05ec139001901e6183869b04a601e431940b784a6172c91c8379049617c2057cf5b03921142044c5a101164c2a01dc5ab0076010e2928585015d00ee0448005007604ac02140798bea0a5403c823908ba00cc9e04089800a022409a80bd0d2e0de423180b704a60cec378842f0b9622bc29f8578817b1a6c12980bd0bea172c1cb8145836200b209ac7a1007604d486f837908c605142bc8f5102a2193a0a2c46306f21a5c38d91150ae20bcc0c541358076437c2bb8113884a12cc7a282d6817b094c2e588670aed029e2cb8225094a35c4136840b06260a743cd926281131a6c12985f500870b9c42392f280770cac00292d6805b129427c401580e241d2002c5ab002a00ac049801d0052023c05d80c7000a00ec11a8043011245e409a802d008e45dc75c80031cb20c3445b404390620d543f8403b800a00b42538089005a0054002803b0aae0a2201dc3dd0d3e024406280950052003c0ae803b0a7e010c1b387dd109a0d4c3fe4089802a00148b5803b8e160d4c408854710c900b600282df002a00148b582e306a61c0a002c015018e02ec047801d012600ac00785ab005a08d4044803b008e3ae41868004811300b41f4802d002a45ac161403b90620d44422402d807616ac00a801d005608e402380890d4200b42d5801d005608e4023808909de3ffc23b8eb9001e029c0a98561094646042e1811b074e094c25c88911f160d9c18780bd10a2213c4d58854817b02f47c487e10f32095488d8040817b21dc8a388ec814f45ac06280950b5621b40b784fd0df502262d5801d005608e4023802d0b5600740158239008e3ae406480c7012a024c04481530ac2094c85793f119d902263108477018a0254436923906f2186c2d5801d005608e40238eb922d61bec8b5800f0d021a943e687d30f961b343c4865102260b1c12a8850807700ec00a85ab003a00ac11c802d008d00ee00a80c522d600ec0a980a710cd00ee8b58884802b00ec00a8289007602f400a80890aae051205ec03b002a0a240078015017a02242ad892f222e1f343cc867f007616ac1198047123e15444f793570b6a16c444f83a70b2a0a9a05ec03b002a0a240448557011200ec00a80bd06a6063c007855b24c21f343d586c70ec6101408781550081063e4f0855116490556363829d0a2e4d4c093861b04f102f62ad82fd0dda216c142800f017a043e21283d0817b445c3e6867f044a043c9ab899e8077022400a85ab007613bc05e8233008e090c0aa818f094607ac8c085630e9a04bc1d681071eb209d4354418f84fe0d4c3924155811216ac1198047002a155c2ac911f222a35cc221818d0b2607fc1c18154817b022401d84ef002a16ac25580b1017a0d4c2808292817b0054044803b09de16ac05884ab0e3a151c4d284fd12fd02c6252911f222a35cc11f818d005e08e402384430b2607fc02e824f031d00ee2d5803b046600540448047048a0d4c1aa89cb038e003c2a381bd0ab6155c497926115521f343cc87ab048d00ee00a8089094e09141a9800f095649843e687cb0f323ca4137803b13c222e42a38b270592010498c8439165900ee00a8089094e09141a984ab04de003c93087cd0f5600ec32480b1008202f41638307091618b433040bd8a2e02f2058c00f094e12ac93087cb1e5202c20e5c69b0cd502c68a9861b0d3611c201dc00f094e16ac25592610f9a1eac3cc84a500764b440e582388077003c02382c9008200ec058860e84df003c122835324c21f343d58799002a2f5c13982f714221a042a98bb905922e54020841d0b2e0a741d386072226102c3074245802a003c2d58245038e09bc15e892f0cfe445c9ab87cd113e1e642d885b50b2a0e9c1198047054e09fa15ec0150112156c13fc63906a209fa137c2252699091612280150112003c88b87cb1e52) (ReplayFast.packedGroup 6 0x1409c803f006e0004507855b0103151c5f04001806e00fc0008139000e00142d5816f0ace118c91c837903fa1584119937510c614f423282db1e3a115431081091b2203b477b808107da02bc77a4037800a04e401b8a0f000e00fc00085ab0126022404bc551178d024e09c8037000a00fc00081fd1726001c55e8b2f044216ac1198ba70bce02145fe82ef0aa6020c19a82d9176e22040208415061a104c045815b26d50226273828f00b1020e0848eee806f000401f8139000e0014041809f006e4dd42d580590d3606741ae82d305f609e430d855d011214da041c139000e16ac084803f0002001c04f800700020214002813926ea00fc2d5823303fa0164040869b05b2020c1558ee70113063c2c44085817e5002041c5ab26ea02042d080891e62004c169405983fa149431080e708ce0544436858101fe4b7201bd3750b560214041835d0b2e016413d839b0b661e5c3cf87530e621d1c01b40598f5a1ecc3a1873100b1020e0fe85250c42139c24480e704821862040c39b07863bca02cc75b006f01642f3803680b301644ee40378eb61d1c3988a45169232d401b8c60807f001409c803f000e020458b85e7195902060028007027215344ee85e7148901665518ad9006e2c7a01fc139000a4b6402c80010272001c002803f16d22a1c63881551a86151c69786d125ad00fe01f800c80c72a4c0918d0a807f05ac9ba85ab0466059401f84cf02a6146c74881b31d86061c08281d10dee1c042a68541035500fe01f854d152d00fe9ba92f325ae169c3eb854d04da152c25286d104aa20b44148a730e2e1f842cb8335053a4d4429b8ff9029a0bac176803f013a187c0544059800a04e402c800c80c32d6c09189f480b3001409c92d900b2001409c800726ea1f5c2d3826d0e2e055419a82ef1529016600281391aca4bcc96b84a50316044a000c139000e001402c8abd00c601640008139000a00e601c8bc6800304e40028059141e01845978007157a00040408041270e165c6c687970f3e1e9439886070572102c04b80991c9a2eda040c06100021a6c39f87810ffe3d6c28c85cc80c7179c5d3406180b2001409c92d880b300040038139000a018c02c8081125a018458f8ad915460a742cb822513ba047408c87450e5e1e9c1cf827b15e5018634d87e91e6213da02cc063027200040028061069e01641408063000201841a78139000a020c08d9181010b1a6c0ce405980b2250a041c943044625dc08c87450f3a020c4444061800a001c09c87c90272001c00289dd154624b408e80611546089456c81190e8a1e748e080838d361cfc3c083a70b863d6a040c34f0bce261a031c0070272001404d87d680b301644bb4061963e055456c4001800e04e400285ab00c20004893895d157a018c5e38133023e02f42858e7480c7000403080050272001c507895d0b56449c2a38be1222a06340838feb03090006031834f02720014487800100d715444d040018272018c1a78005000e01ac06c85e1044616ac06c8001017901ae05380638272001c002892d00c216ac1198aa3044a018c58081210266397c3c28ae880c7001c0028139125a01842d5806300d646040f58083025e04240ab818480d72a8c2d582330212089457482e11df1018e09c8007000a2a8c11285ab0466018409c8007000a16ac0848ae90a223be2030c0070272001403080d90bc2018c040895d178e02f41d7806b0266047c736919f1acd02060318061000a04e41a7828080c70184002813901b2001c04980bd00c6257403585e10b5608cc597822105de36440408eee80c7001409c8061012602f406c85e1000e16ac1a78223000308cc4a182ef1dde020405f80d31b220234101903700c6382c0ff8ef71da60fe40008ef280c3001c09c800500c22c0455e8aa3044a16ac119892d024204245748e61075e038477940618272001c04985ab021204e4003800515d214644968abd0b5608cc551822513ba047473080851fd6038402f85672472364498480610b1605c2042c0070272001449685ab04662af455182250a3202145878ad90b5608cc55e8aa3044a24b44ee811d02aa05347308b1f0aa6165407082a715e50216299858d26d63b4c042817f1b2103665fe834f138902f65d3834f130d024e002813901264b64053c139000a026e1a787b6812b2fac1a789b8812704e4003800516422c5c574847d125a2af429785ab021208cc55182251dee50546c8817f1da6150493a8569161d01c608b8b550aa227b201dc54d13b500ae1bb81590671001e00285ab0076001c00e80290272202c4398899105e04bc08e808f003a024c015809101b2214c11c81c31cb238e417c835f070a397202cc9c302aa243a01cc551141d00b625c818909d219aa00ac69b022a094c2978243012a0fd401a809b098d001e0038139000a0b4c00280150aae00ec002801505f616ac2ae8559005a0dd420a80d503fe1c42016c2190ab20354179824f07122124017801f014208e42c7846b08a500567be800c800f02f401681c90076001401c84ab05a2440c34d82530b560b44253800706ea0ddc20a838100b2005433a84f2802b1a6c08a8253002a026c030805f035a4fc418e828c802b01c400a936c80b307fc43f400784a61a6c10c84b90de2001c5e9815d01a24f542ed80af21323ee426540398076)) (q (ReplayFast.packedGroup 6 0x29202cc05900f202140e3405b805a007402d807300020194049c09b0da501ce00e802d0d1e016e00280730aae01cc000802d003a0194002800f012624bc133869f0aba156402d852d013a4c8c44f409d800e109431d87f680e70014000802d003a0194039809580320fba039c005000200b400e806501260fba00ec005005a0074183888f013a01cc33182c10922025204ec00522060076015809d000a155c000802d003a02bc36b8551014d0076000802d0d3e007404e8005001e02c427788c303950276015809d005902be2fd8bc0813b00043e8835300df28242a38bda804f1a5c42f85c5004e16ec466833c805b0014037802d013e0272048c0f311c900b6016809d000a02bc09c8090815f16648c081eb0946017c226409d802a00b2049c69b039e0eec0c08093013a02fc0698fd907be114c94480b92339027634d888f038e0d0422980af2512105431d919c8107223c43183750105021624583bb08a63f647dc8a2c81070354244878680f3124443f405983fe122c1dd8453013a3ee4367402d80de001400080590a3a027c0164059800a01bc119800100f22fcc016808302d6000402c8774810700040fe8b1b16da087c6a5808505b20bbc041831b0c421dd203cc00500024fbc0e48079016a1b5c1a786a6816b15444eb40a5a6d6126a04ec48b01ae065203ccafb17820d3c4ce40198a32006203bc55319bd01be03b806f00f1025624483008123155c1694079800a01dc28e8001151e022402184aa80ef005403b802b000a000403c93ef00861dd203cc0050002129c03c8f7d0ee902262a88d0680f300040e48bf31a963484547801d0d0a151c2a98d3519be082463980790626352405a861d03960d9c2cf86b280ab01544a1407981c60ef43b54055932604cc08f80a50666243a016c08916350016016800500aa0254048807907d6152416283f081230d54430407986da246a02ac005005a000404a80150ce62b8a016c055000a00040168ca680ab0154037801500ab0014000847e8017152c2a08549190232940478c8e800b0254002800b00f2015416283e880ab0254002800b0002005402a407983c20d441a989248017002c016c06f0029002e0028095013a01dc002800b000200ac69f4005800a05ac005802d012a01e402d8269092a036203cc02d000a0254005800102d602a2016c02d000b0254002807901220fa404a817310dd024600080910a9202de57d835117810016002807900df472411780b6800b001403c809500de00042a686dd014f0d4c5044079802a025403c80010fbe0d4445d4079802a029c03bc2530d360c1c31980791b6a4dc408a80770471007600e8bf4814f025400580a7017a03662a4817706a22f1205ec0010016025405380a901361b0a054cb1906a22fc2053c09500161a6c129866904a61a6c007850f1a4e1a943e58f290002353468f8bf11ff215240eb854b06a60d9c68284a119ba26f45e982e71a65025605380a9027200046a091d52392015c05b8b17119a08c42158094816f094c0f7840f2796190a054c0a7027200046a080158d36475400a869b23aa472432f80571de1029e2a6813900022a3c96b8173001900fe97093370f290056129865e8027166c9e1400b8272000400a825b00160d4400981e117ca2ca416180a701522fb434b83e9007e21ba054c2ef06a217b412d911726d21f4c02086cd0cae4cfc23d861b000e0d8a053c4ef0c562efa009c01500160d441aa825b0002153416180130d2e0fa443788f7141200fe049843c80270d442a6803f1421002e00a81390002002c04a8d41001a04e497992d704b610f434d8092801700542f68139000211f42a480a9014e33640058b5b178e0bbc10f86570f7e1cac92482990b12166c00940a7827200542f6847d014e129400080a90b4e0bbc32b87bf0e824b6410f92d704da0eec2ec84ca8153096c323823316da042c1778ef705e2020a053c13925e1024e252809281132fcc1a789be802b000400a8089162206bc2d2809b894a1a6c04d409d80022f941a989b700de0d6a044c6470056022400a800117ca0d4c4db835b00023354129869b0bea000417386fe8113005409c80011a82191c015c02d0055005609c80150fae02240d7869d0b4a128c048809ba392024e96893008123000403780648113000409c80150fae153404882c307d21554104808913ad024600a81390fae153401f89de811f0eec95b82091145011634d8044802b00b400a4089894a0eec10a88a2805b0de434b80b70059005600a8647005500fe287800f08fa445c3e986cd0cae0ba428791170faa1e4c3ee8de5072500ae34d8599262a094c9dc8473007e0bfc17986450056197c85a403f84a6166434d81e527721934206403784860b343058d60802b04e400080150a9a0d6c37f8a09151e13b41a986dc802b11f409c8001002a2fcc5fa800f0a1e445c3e986cd0ca2186c30e80410b42152c9778d791761005600080150a9a094c015803703e20d6a01bc139000200dc1a98908806f000454740158002005434d82530bea0d6c12985cb028a1bfa00ac1390002152c01b801506b500de16a8cde803b27041a98d4e800f166c6bc400586b6000609c8007000a16ac0008091003a00a4047884310e608dc1a78223101600dc0fe882f038604dc8b59160806f001409c81350003) (q (ReplayFast.packedGroup 6 0x2f540a080010006009425493671d6900967be8059068a03cc1a48abd060e2ff41828bf317aa050406f8001174e177c03280251c6a05ec0bc81bf1aee3a24742828b040e07dc942804a804b038410285d50b220092032d39d03b24fec0928e4703763952001c05901e63df41a28bd5028200045d385df1bd650349fd8d5702f6000a02fcf7d00b20d1407980df0aa62eda02cc0f31efa037c0008b83023a0d3c56980f700b231640b987d880b300045c1888d00be301c0e982f518ba07cc62d805902a9017e00082f500ca3174183918b04ba309406580990006017c0ef85ee80cb000462f80010aa6309402d806481ef00040798f7d01be154461a40f39efa037c0008353069a0acc1a68353000201447be80df16fa05cc1c540df81be0d141a68a0e81bf0004512835313f10366000821b12ba07544b940d39d220ad475140bd8c6e1fb434980bc8023004409340c980021b52008c60d002201e45f840118776032400882c68193034c10983bb223e149406440d384260324066c6cf07761494096824300134a24050929300110326000843480e30a7403840c59efa0314000895d00a2255c063c17300190316000848b1efa2574880821a817b18fc8ce8d5b1e62040427080de806700cc01182388177094425740b989c6232a05bc6930dc100b65f5802d162d02d6099812f021a1312058c36b04b102be2128369015e186c30a82991f06401c40b40ad8e7a3c0a054c29d015102ae00080510c4902a630e836101561d6c33287e7224501c62cb92550cce02aa006c00d0d5601c430d82610152442c0d7400d80e2186c00682632542475c30e82cf0e1d01c600080ad06b60034131844701621c3c0388a290d0e0da42de40b18002003413191d7088e4a8451480af8d0e0da435987e10eaa205c3e08ff4815b0004223800d04c61a1c8eb92a100e228a41b480ad0d661f843aa88171fea005c14c81a301fa1c3a056d2a123ae098400682630002111c30d80070e1e1874355910b068606ba054c0010686111a006c2610002111c1a3868b0019029e2958643080d02968c080f70b85027e00092c8813b0d445bb409b86860d2c5ea409396120d1c558408f804207b2030c061165d00fe20081e9092215fa005c0010136002c01f834709d500fe7be800b07563202005cf7d000208a40058001013600fc1a385c8807f002c7be850280173df404d8093013a23c422c800f011e027c005803e813f00041a384d6813b00041e98001182e0d144c3409b93fa14e47be8ba70002134c5b8834b15560d344a5838f10ba003c2a88b98812b2e6c0008c0d068e0d1464d897d0d5a211c29483e4812702540008092812b0d44000832e8127305c5748343174d0216569937b1579020e107814880f30004028406580ca301a02dca250a9a314c0278c49084a1cfc62e86110b4215440278c351892305c87e855b1af2316462f861b00b6177c3f08799059101a62d083ca80cb316c30e829d182e019462c806900fa01e461a406580ca177c29b4079853a18740278c4900f2102c30287a70fca016a03ec551144901a60348c2518a605cc2a48c3480d3152c629861d053a01f487b87b30e62020c10e806881070a7415d8099144901f614e840b0822312403c854f186901e6252853f00b6068c3f087550f5609941b240698c3a43dc3d887ab0efe1efc60b847b0caa0ad496183a7088101961128b8280b7155c67486b080b3177c60b404f8a8e2892022d18102ca112426584cd2682164421d403f91c62fac24a89b900024c6a016c34318a500a61d08210804f354c01383ed03890016017801f04710006002802d005235ec0148005000221ac41d835111ce1a44793832b009e236a014c00505220324063869b04a600a40fe803f1c624c548d983cf008a158428f855703363e2c9c0864527c243e408d830f06ce472418391d50cc601a4066821d074e11dc20487770e821d5418f804110b24ea44224045808a00fe0028001104a15443af88bc8053094c7be869b000a0a44062802900b24c5430d805b02a64e04796836706f207c40cc803f269613bc2258f9911ae150c463405b808a0166002800111b615042a488cf22d622f2027c549117900b60028139009e1a6c002802d1c62032406380bb04a64c548d9805926e20c1c322856106f215ac7b184b880b3094c34d88ef2365013e027805906aa0d443fa405990160d3c439404f906a1fbc1a98842805b0004002886b000a000440383530af900ae0279288804f06e475f81b922ce391200ec5250c820fd444d400f8a4a00da002c01d000a009c04f8015004e001400e802d0056003c2b3846307b1003e11980470002139c00785eb06460fba015c001004e00b4054801d000a08cc0078047005602dc1e3869b00b217ac79593230aa2186c2e98a8a80b3156c1f7402b81fe01f2013c01d000a02b4002801d004e0c1c33184910105009e0158026808711dc4d54027800a00740e0802d001e000402183c7004e0c1c431836701060c9430d8f991a12154454840278002001400e804308d20004002801d008606442fb401d800a00742b3802d0002129c2b0923906f2009c032401d80b60004016801d00ca0164049405b805a0074347805980b6001402c855d0ab201ce1fe825c80b30004016801d00ca016c002869f012a122c02c85dd03ee) (ReplayFast.packedGroup 6 0x3ce000931281db0d1c62140eb93320d1461540e7908e449400640d381ce34ec069884719f2154453f40e797c6000498340d380be26d2032c699236501160228065009502fe0428b0e804f1a2c05f80270f16000404282830686013a05fc027016f000405b834b06a20aa205bc001050e0d1c5648547139902760698aae810b00040428c48813702fc0c14093813a026c049409d800202745634027804e0232048c7ed0ade0352013c091004e45ac0fc81f50d2617c435f4027804e02463458024804f156c013800c811b156c0064027800212941c4856b004e13140488616804f1fb48db856f22d615c41fe800b0ab60bc42528001016e035478e80ed01ce444c0cb90852252058c01390e3011a27344ee83471395039e25284c31ae23d6c10640e180be012e487854d0095035e09891650cc2035c1c48f9d0801017e7be805e81b7036c39440d199d2089c69440cd868623e205ac54d13f10256310903510da4a54438406d83f61234094400984861b3c1dd812d223e0022021c07900860254277806d019a03445358a6f0a8a02d43b840d1819a154c2a38cc9016a3452066c7790e0901b6021809509de13f4036839d01a202d606680b4808713bc34f804307ce447c03c80e109fa347453883bb0aa63332070c0d114820eec1fb404380f202542ad84ef01c2447c02180e7077621c2073c0d109fa348a021c4ef012a156c070911f094a4454081804301ce04ac7ff87390aba06c429f40e7864e005424140438cfe13bc88f80430e3a154c24083bb00b1038604a84ef02061a7c38681db078e19fc00a86130087010c7ff4095812a033c1a38001187502562878094813b000404e8c3e816b0eec36782cd00a602d206cc015001902d605a84cc8077036401d8b14801f23c400740a38002028a01bc8f1006d037e4788494802300445fe40b983ce02e206cc0d9125607f406f801f8a4214a49f785930c2e3cf4073801f03ce058a06fc0c91641036606c800115a103661a28aba81a7000490e409589f60252068c00118262e841a2834707ae260c65988471911033e0678beb0d5a01cc02540a986d202a2067c0cf00f22f92067d1d525a60eec00640cb800220f2062c56106fd025e35680738a4e0032032c3470061015e34f8024807f3df401240319efa0a144ae803112ae05cc30440318b56016200ac0150ab60054039809700ca00fc0188e3c807f005403980970ab215749e7855700d6015c23086630cba00fc1c4405780d600542ab800100ae162c24880990c2e000a04cd0a10bc9015e039806b2392475402b80c50789019693e8064812f1294883406580e6019499d408586862f82040d3a50b7501562a88c36802b005432e866309220214200806b071100561838015012e1674042806b0132196c0f3858b01ce000a00ac0970b3a4dac8e490a1012e00542ce87b926d6020406581e7239201cc0358f7d027e065c21d8054819701ac062c129000502062ce809708ea01ac32c8838802b025c04280810b3a026406780d103d203148e48f9700d6166400a92cd266619641c440c5a3920194081806b0b2616648ea84ef210a015c79582310be6028a04cd36b206a0fea04bc0850d3247542cc91c900e6025c8c093bf0035025e02b8f9707890216039876e810335ec12b861b060647247a0806b0cb60ffc2c581e7033e000a039d1c909163ae40328081089e106c236855d00e502062458fd90cc501ae0fe8002804b009406c4065a75a462a012c1650049017e0b28045069a0d1400192d8809701140018f7d00960d141a68bea809700046b189b8808b000c00080450096017c7be8c5280bf000436f405980020144964404b808a3df42a680de808b000c000896b0a9a23e2001c001000601140258973009b212c317404b8096000c0228f7d121d012e7be8003008a012c4df85531326036488189c512ba250c02681f312ee270c6db8154809b250c4df89c70a8e26cc4bb8987015e168c0aa89c28097000400180450aa6264c06c910312ba0c4402589750a56016402f836f27860eec2ad804c80bf000c022806a80b3166c2ad93c31366150c4d0404b92ee27144a1868706d2151c4d980ad13864ea48039122808b00040018045068e23e4025855312c5012e022800300020d1c47c8051013e1a7c06c9103009625d421089710d3e02b44b78103264613bc2ab85d103b5012e0008003008a0d1c025855b12d1012e0018001008a0d1c2a388f8808b0004028809f000623dc022804b0ab609f2025c001128e252418a8931018a256c34f897506d2151c4a980ad01520102022c6090007000c28e80df008a0d4c1a68001056601141a980030a3a00041a68b6f00a2027c06f91810aae14642e1856300320afc5bc91c920e20a6c0d290c1020605d2022c0030a3a037c022855701010116001851d068a037c0008557055d0096000821b2742000410d8084800703cc7be8059068a2cbc02c80f31efa0d1406f809700b203cc7be834517aa05041a48abd01be017c0b98bf3004a09745fe804500062e9c00085df0cee019475180d305623dc474d40458d960a540758296804b3df402c834501e62f54025817317e605041a48abd00020c141838bfd004a42ec36580a1008a007c1de8ba702be177c2ea404b89fe1262012cf7d00b20d140798349157a0c1c5fe817317e6)))) (q (q (ReplayFast.packedGroup 6 0x5c1a380510d89005e00b805116fa1a0c0058bf1005649dc3e5800517ea16b45c7402b8a1e13f40678bcf0aae01ba014c547001d005e028800b002e13bc28a850f09fa142401880cf179e2f042df80390b85005e0288b2b01560c1c5be8029002e28242a98bb10916035a00bc00517ea040c02091170f9a1d5400b8b8e805322ec067402181621e8a00cc61b1b25003e000800b005600840148019001e34d45b082d117c2312401780d30bbe4bcc01e8d37046a022c2d08c4901a631b41b4868711aa017c05f804b0c42149423b853b028e093430d9332807b0c440548c6c805f0064010800f1a6a00a42ef802b14fa23545f08b6100be012c16892f3003634dc0aa8c6c8057006401e400f8042006405f80190042038400c80210056334c0178d2f001e0b4a017c01900424bc2015c0190042154c53e401987220124005802b00322de429a835306a225a40078ac8803300a42f4802b068e192400280d300322f2c5c584fd06d21f72015c051253500a6010802b005234e40288d32805300bc014803d80420b4a014c02b007a00a2017c029005e00ac01ec05101d900be0158029004234d401080bf005e0084183803d00be012c43186bd0cb900f6017802116c2312418887a11a6e029407083070c4207f443a402f80424bca015c021005634e400a92f2805700a40798029002a0d1c1b9402980422f7c5f0805117b600545ec40218d5a00842948523005203ac01086ad0a52017c2a88904805328142a88bbc8043025c0109311019d008602f81e28037149429d85a9005e00842b3806d04e218f400d80d4804f147c01e4023845e472200dc2a5073100160008005008e015c02e80290ac2006c1c886cf08b247240478eea8037009c0238057000a008c02e802b0186006c7ba800c8057009c02b80290262001402e80230ae60b5c237801a804f015c0148131009a009c9878572804f096c098802900460174002804700ae0afc081869f01de03e407a805300560cb4035822f045a12b40538111029e009a035d1c9008d014e2cc8046809b440424780dc8053011c0008599008e16ec02b804700ba00a4011802b001a0cb409880430476001415f81030d3e08bc026852d0aca159c00d87f705e603041bd80a10351013609881fd014e01340cb807b1e82218c2b284b0809b020c9c4402ba3921b3c01b822d1d4e12fc7544029808e472402e804700ae008c87180290d9e014c097804d097e0022014cf9700ba011c02b8023000a00a411883bf0055017605e804680af0014000881a804f1414298816c8047017401380730d2e19c4002813100ae00840118629067d015e34b813100ba015c0238027239201cc34a8671000a159c19f86210a4a007426280e5045a3e540cf405d804e1a5c002805f0c120d1c15688f880af01ac0394027808e01cc34b86950cde0014098802703ee07fc0fe8387036a05842dc83bb076e0efc0d3813300fe4f1401a805d00ae08b4124828c80bb07fc0fb805d0d51009e039869702621aec0138389060a0bfc2b2856701a901ce34b8005009319ec1b940478002014400280338dea0d1c037401b915210c2002c01b0156012402384870036012402380050dc600cc393808c8093156c024916b0019012603c856b010a0124021801b000201cc35180870d4901262b7857105e6109402481f906fa18f4135404987120dec35e8048810f1f343aa80010036156c2b7857105e6021c0fc838906ce0ec436d86d9062a0d1c9d48b2a810f15c4048408580b2006e2ad801b001901f602f804480374724968808522d612942ad807d222a447c6b083b90b6e006c0478d71103a08c42b884270d6e1aec1798813071208047b8407d80fa02162ad804f01be124c252808710e2021488981931ae24a5c106800a810f472485a8429010e47248b5822d010a085c88a4087a5a21294980900d10261ae40134085a39215c405e84c30776156c1ca88af097a1a5c1e6407d8ab61a7c2b5852e80e70f84081404f800204c40e9404d80a64c0201cc30b008d00b621d8197009500960fe85250c42119c313401f804a0d2c016804d25b2007c0128349005a00c412d8001010e01ca00fc025069200b4018825b069600340fe801f007101360128349005a039c018402d86a20132012cf7d00fa096c0008025005a013c04383b280fb096c000807d01fa02d4016c351005901f634f804d00be025c018404d805a01342c1809700020d3c026854d019901361a1834f0002039c4b5800106860d3c026402d80020d0c1a7897300fa30d4016807280fb00041a1807c805b0d0c0008a2504b60004043854d005901ce03986ad009e0d0c1a58085141d02662a58308810b151c042403d83fa005400585630abe02640d0819f0c9613a401e80c5092e116447592230b8103160fe8001018203ec0628388807b04a4475803c81333ffc07a8098809f01cc00086ad010a03dc027409b83fa0004310809b088903de0008351054501ce03980f701fe0d0c12d810501f903fe07b83510686021400080fe813707a404d40f7810a0004083852502020d2c07b4101810a0404083c0cf020b150404241018a4a150c5e340ff8a4a150c61a40fd8002032c62940f78a862dd2042c0f706920d0c01880f70696039c04240f7800203dc624835116f103de00086ad00be25a4039c52900e5) (ReplayFast.packedGroup 5 0xc003402d800600b2031c00301a1016e001805a80c3000c9cb405d80061f5a02cc00325b1015e00182d080ab000c13640538006169a028c00305a501360018d448097000c17d404980064bca023c00325ad010e00189dc8083000c54a403f800627d201ec003186900ee0018b5a8073000c62940378006351a01ac0031a2100ce0018c068063000c634402f800628ca015c003152d00a60018a0e804f000c539402380062892010c003160100760018d0e802f000c00b8005003a2a4c2a3800f0aa60d742168ce0803b000c38b401780060d7403e80031526154c38b8ce10a4a0022001c0010005004e0308589272e048c3c7806280232a3c0448005151e00a454783c90c42149488f8d73088601da003ca250d1229ca002c05901c1000e34f8017000601f400a800501be0f32002c01701b2000e002800d002e05cc0014005802e000c0b980070026009c002802100be1a7c00e803100221d8c92d862326d100761a3801d0d824c8c513402180820d1c375401d80aa15449918c328027005c0018007004213bc0218037001a00ac2ab86fc80070b740108017239208b4117813100060f32003c017004238c40098007239200742cd90b51126430200ec22d0046000e00e8002800f005c0b98005000e1d3c1a38762800f005c00280130b36009c02f800b000e13bc27e8509005625946148fff0ac606dc03a88628057002c28483470e7628042ab8028800f00ac0038f2a805719fc35287cb1e520d1c88486fc800f186c00387648027005c00680130799009e01080170d3e002c14885e90206200c03e822f045a073400883470056009c628402b8d3e00441a3801d232a1b02013c45b0a8202b400740218262009c00280a30cfe00fc00f800b0042040c35287d30f961b347948167005600ec678912326d211f41b382e910c6032a015c0270d3e0014051867f02061a943e58f29002e00fc2cc91c923aa3e5c8718081098200d4105802b01260b2c15b402b9f2e438c01a820b0b32141c09e869909aa019409f84e501e10086013800b004217a401c40278d3e005c00584fd047a009c0494021807e005c015802f006600841dd80e3001e150406580690a4a026a010c021007301a406440218612005c2cd8005014619fc00580670c3643d401093b2806700ac017803f002e009c0658459013100be00f809c805712dc0068005014619fc35280170b3600fc00f801503fa00ec2a78309016e0b3c03a861b07120ba48a14027804e00fa00bc051013e0014015802f0066129400b85570a4a37d42ae8243223e036c04a401780a2005c1a383b08067005c1a380510d1900be02880328057)) (q (ReplayFast.packedGroup 4 0x12c00191030039000e01a804b00a2000c00b80310aa200cc01740318006005c01a804b00a200c4019c0af0085000e01d800300220034028855b006a18740198551006201c4000803c8067000c008803b006a00bc0388369005b00040114003801a0144025801f0042005400e91c90b321cf42ad85570a564f04031821d006a00b42058003007a154401783690045000e00b912324ae1f8400180610e8200cc18f402d80a2012c00f8021001a00542cc80370ab6472439e8559265a19c49e7855d0b72155c29593c1007235c401680c104a202ec16b93330b1e162c16d8863008a47d40be402d82961aa420180e90059010e000805a807700fc2a8803a806b0034028855b006a1544015401d803a154402040398aae44a405c853e806f14ac2ab908a8043010c2a880208027037c03e400d801a031c023400d80aa004402c8013008e00340248001007202bc00b859700ca014a009c013006e1534015403980ce00e2009c00d009212948b58047009e0164000801f00be0174022805300aa08240348011009a0f8400b859700ca004a034d10f087a04ac321404d801601342ef854d0081019e2a68022807b00d401e8369006101961128313094a1e6c3ab87ad0fe604ec26f403386260c44019401382aa008a001c003002500460018010800f) (q (ReplayFast.packedGroup 3 0x1f4001800d0a4a001c059800e800f0034001852500260024008800b003a151c01384a10002001c2ef81430081001e00b8011003a001c011802926aa00fa009c0030016003444887a100fa149400d81dd001e151c020802f0056004c00885df005a00742a380270d0a000c006822b06d21f843aa8817053200640a384770c41007600680030aae003c2a3802f003e008400b801d0022170c1d39181023600a41899147007d008634c84a30b420dc200fc003001a007c2ab851904861a642e181eb23023d642bd85a11d4e1884097401f803a000c00685190f7a015a00ec003001a170c1dd855700ad000e00f8021001a) (ReplayFast.packedGroup 1 0x7be8005000e0074001800d0002017c0128044800b001c0018057094a003400a80050a4a37d488f855902561e8498e8e3c800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32628 : (runProg 6 (evenMask 217) (s32628,get4 s32628 0) p32628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h46 h64 h94 h96 h100 h111 h115 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s32628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4016,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z806 u78 78),(R (R Z4942 u78 78) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1835,(R Z5420 u93 93),Z1835,Z1835⟩,⟨(R (R Z2740 u54 54) u61 61),Z6937,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z190 u100 100),Z4340,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z989,(R Z5036 u78 78),Z989,Z989⟩,⟨Z2053,(R Z5661 u100 100),Z2053,Z2053⟩,⟨(R u57 Z3021 57),Z7181,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4741 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1215,Z5155,Z1215,Z1215⟩,⟨Z2252,Z5772,Z2252,Z2252⟩,⟨Z3443,Z7598,Z3443,Z3443⟩⟩,⟨⟨Z564,(R Z4842 u100 100),Z564,Z564⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5324 u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u111 Z2453 111),Z6789,(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4092 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,(R Z4962 u78 78),Z877,Z877⟩,⟨Z1902,Z5460,Z1902,Z1902⟩,⟨(R Z2848 u51 51),(R Z7014 u116 116),(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4480 u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1046,(R Z5067 u86 86),Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R Z5681 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u28 Z3081 28),Z7244,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z456,Z4759,Z456,Z456⟩,⟨Z1341,Z5190,Z1341,Z1341⟩,⟨Z2278,Z5805,Z2278,Z2278⟩,⟨Z3517,Z7823,Z3517,Z3517⟩⟩,⟨⟨(R Z598 u92 92),Z4866,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1703 65),(R (R Z5357 u90 90) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6832,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4182,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u51 51),(R (R Z4998 u78 78) u100 100),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R Z1947 u54 54),Z5481,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u115 Z2868 115),Z7059,(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨(R u71 Z321 71),Z4580,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),(R Z5090 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z5713,Z2171,Z2171⟩,⟨Z3317,(R Z7305 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z503,(R Z4781 u86 86),Z503,Z503⟩,⟨(R Z1392 u92 92),(R Z5221 u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5841,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3564⟩,⟨⟨(R u46 Z659 46),Z4893,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1758,(R Z5376 u90 90),Z1758,Z1758⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6885,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R Z5015 u78 78),Z973,Z973⟩,⟨(R u7 Z1996 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7093 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4666,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z5131 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u111 Z2226 111),Z5748,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3376,Z7505,Z3376,Z3376⟩⟩,⟨⟨Z544,(R Z4801 u100 100),Z544,Z544⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5290 u86 86),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 Z2433 111),Z6742,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3610⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,(R Z5395 u90 90),Z1819,Z1819⟩,⟨Z2679,Z6905,Z2679,Z2679⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4042,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4946 u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1841,(R Z5443 u100 100),Z1841,Z1841⟩,⟨Z2757,Z6955,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4356,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1002,(R Z5041 u78 78),Z1002,Z1002⟩,⟨Z2064,(R Z5666 u100 100),Z2064,Z2064⟩,⟨(R u57 Z3034 57),(R Z7200 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4745 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1227,Z5163,Z1227,Z1227⟩,⟨Z2256,Z5778,Z2256,Z2256⟩,⟨Z3470,Z7639,Z3470,Z3470⟩⟩,⟨⟨Z577,(R Z4848 u100 100),Z577,Z577⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5330 u90 90) u93 93),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6795,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4113 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R (R Z4969 u78 78) u93 93),Z887,Z887⟩,⟨Z1914,Z5464,Z1914,Z1914⟩,⟨Z2854,Z7040,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z304 7),(R Z4500 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1072 u86 86),(R (R Z5074 u90 90) u93 93),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2119 121),(R Z5689 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7267,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z466,Z4764,Z466,Z466⟩,⟨Z1358,(R (R Z5201 u86 86) u90 90),Z1358,Z1358⟩,⟨Z2287,Z5816,Z2287,Z2287⟩,Z3525⟩,⟨⟨Z620,Z4873,Z620,Z620⟩,⟨Z1715,(R (R Z5362 u90 90) u100 100),Z1715,Z1715⟩,⟨(R u121 Z2551 121),Z6859,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4208 u86 86) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z944,(R Z5002 u78 78),Z944,Z944⟩,⟨Z1963,Z5486,Z1963,Z1963⟩,⟨Z2884,Z7067,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z326 71),Z4592,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z5094,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u122 122),Z5717,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3326,Z7328,Z3326,Z3326⟩⟩,⟨⟨Z518,(R (R Z4785 u90 90) u93 93),Z518,Z518⟩,⟨(R u28 Z1402 28),(R (R Z5256 u86 86) u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5858,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3581⟩,⟨⟨Z705,(R (R Z4904 u78 78) u86 86),Z705,Z705⟩,⟨(R Z1762 u100 100),(R Z5381 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u115 Z2656 115),Z6889,(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3854⟩⟩,⟨⟨⟨Z141,(R Z4288 u90 90),Z141,Z141⟩,⟨Z977,(R Z5020 u78 78),Z977,Z977⟩,⟨(R u71 Z2013 71),(R Z5549 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z7111,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4712,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z5136 u100 100),Z1182,Z1182⟩,⟨(R u111 Z2233 111),Z5757,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3385,Z7515,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z549 28),Z4805,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1566,(R Z5296 u86 86),Z1566,Z1566⟩,⟨(R u111 Z2438 111),Z6748,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3633⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4927 u78 78) u86 86),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1823,(R Z5400 u90 90),Z1823,Z1823⟩,⟨Z2683,Z6913,Z2683,Z2683⟩,(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4060 u78 78) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R Z4951 u78 78) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z5447 u100 100),Z1879,Z1879⟩,⟨(R (R Z2766 u118 118) u125 125),Z6976,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4384 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1019 u116 116),(R Z5046 u78 78),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2076,(R Z5671 u100 100),Z2076,Z2076⟩,⟨(R u121 Z3048 121),(R Z7213 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4750 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5172,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2260,Z5788,Z2260,Z2260⟩,⟨Z3475,Z7708,Z3475,Z3475⟩⟩,⟨⟨Z585,Z4853,Z585,Z585⟩,⟨(R u1 Z1672 1),(R (R Z5337 u90 90) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2498,(R Z6804 u116 116),Z2498,Z2498⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4124 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z4975 u78 78) u93 93),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1923,Z5469,Z1923,Z1923⟩,⟨(R u115 Z2858 115),Z7047,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u7 Z310 7),Z4524,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1079,(R Z5079 u90 90),Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z5695 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7281 u116 116),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4768 u86 86) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1384,(R (R Z5207 u86 86) u90 90),Z1384,Z1384⟩,⟨(R Z2294 u100 100),Z5822,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3534⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4877,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1729,(R Z5367 u90 90),Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),Z6865,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4244 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u115 Z950 115),(R Z5006 u78 78),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5491,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7075,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4636,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5099,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z5726,Z2198,Z2198⟩,⟨Z3352,(R Z7393 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z525,(R Z4790 u90 90),Z525,Z525⟩,⟨(R u28 Z1409 28),(R Z5265 u86 86),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6713,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3586⟩,⟨⟨(R u7 Z716 7),(R Z4911 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,(R Z5386 u90 90),Z1787,Z1787⟩,⟨(R (R u115 Z2660 115) u116 116),Z6894,(R (R u115 Z2660 115) u116 116),(R (R u115 Z2660 115) u116 116)⟩,Z3861⟩⟩,⟨⟨⟨Z164,(R Z4306 u90 90),Z164,Z164⟩,⟨(R u28 Z981 28),(R Z5025 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5570 u93 93),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2956 121),Z7154,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4732,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1198,Z5142,Z1198,Z1198⟩,⟨Z2243,Z5761,Z2243,Z2243⟩,⟨Z3413,Z7542,Z3413,Z3413⟩⟩,⟨⟨(R u28 Z554 28),Z4810,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1578 u32 32),(R (R Z5315 u90 90) u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u111 Z2443 111),Z6758,(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3647⟩,⟨⟨(R Z783 u32 32),(R (R Z4933 u78 78) u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1827,(R Z5405 u90 90),Z1827,Z1827⟩,⟨(R Z2687 u51 51),Z6920,(R Z2687 u51 51),(R Z2687 u51 51)⟩,(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4076 u78 78) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z4957 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,Z5454,Z1897,Z1897⟩,⟨(R Z2771 u125 125),Z6988,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z267,(R Z4416 u93 93),Z267,Z267⟩,⟨Z1023,(R (R Z5057 u86 86) u90 90),Z1023,Z1023⟩,⟨(R Z2081 u100 100),(R Z5677 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 (R u115 Z3058 115) 121),Z7234,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨Z436,(R Z4754 u93 93),Z436,Z436⟩,⟨(R u121 Z1277 121),Z5180,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2269,Z5800,Z2269,Z2269⟩,⟨Z3501,Z7799,Z3501,Z3501⟩⟩,⟨⟨Z594,Z4860,Z594,Z594⟩,⟨(R u65 Z1695 65),(R (R Z5353 u90 90) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z6818,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4162,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4993 u78 78) u100 100),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1931,Z5473,Z1931,Z1931⟩,⟨(R u115 Z2863 115),Z7054,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u7 Z317 7),Z4560,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5084 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z2149 46),(R Z5707 u100 100),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3255,Z7295,Z3255,Z3255⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4775 u86 86),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1388 u92 92),(R Z5215 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u111 Z2334 111),Z5835,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3548⟩,⟨⟨Z653,Z4887,Z653,Z653⟩,⟨Z1746,(R Z5372 u90 90),Z1746,Z1746⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6874,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4260 u90 90) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,(R Z5011 u78 78),Z964,Z964⟩,⟨(R u7 Z1984 7),Z5497,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,Z7083,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z336 7),Z4650,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z5113 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u111 Z2220 111),Z5736,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3359,(R Z7484 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z538,(R Z4795 u90 90),Z538,Z538⟩,⟨(R u28 Z1418 28),(R Z5274 u86 86),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u111 Z2429 111),Z6731,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3594⟩,⟨⟨(R u71 Z736 71),(R Z4917 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1791 u51 51),(R Z5390 u90 90),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R (R u115 Z2664 115) u116 116),(R Z6899 u116 116),(R (R u115 Z2664 115) u116 116),(R (R u115 Z2664 115) u116 116)⟩,Z3868⟩⟩,⟨⟨⟨Z181,(R Z4316 u93 93),Z181,Z181⟩,⟨(R u28 Z985 28),(R Z5030 u78 78),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2035,(R Z5655 u100 100),Z2035,Z2035⟩,⟨(R u121 Z2963 121),Z7175,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4736 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1205,Z5150,Z1205,Z1205⟩,⟨Z2247,Z5767,Z2247,Z2247⟩,⟨Z3425,(R Z7562 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u28 Z558 28),(R Z4838 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 Z1586 96),(R Z5319 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u111 Z2449 111),Z6764,(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3661⟩,⟨⟨(R u96 Z801 96),(R (R Z4937 u78 78) u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1831,(R Z5413 u90 90),Z1831,Z1831⟩,⟨(R Z2691 u51 51),Z6927,(R Z2691 u51 51),(R Z2691 u51 51)⟩,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4020,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z4943 u78 78) u90 90),Z811,Z811⟩,⟨Z1836,(R Z5424 u93 93),Z1836,Z1836⟩,⟨(R (R Z2741 u54 54) u61 61),Z6939,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z191 u100 100),Z4342,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u28 Z990 28),(R Z5038 u78 78),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2055,(R Z5663 u100 100),Z2055,Z2055⟩,⟨(R u57 Z3022 57),Z7184,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4742 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1217 96),Z5156,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2253,Z5773,Z2253,Z2253⟩,⟨Z3446,Z7599,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z565 28),(R Z4843 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5325 u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2454,(R Z6791 u116 116),Z2454,Z2454⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4096 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R Z4963 u78 78),Z879,Z879⟩,⟨Z1903,Z5461,Z1903,Z1903⟩,⟨(R Z2850 u51 51),(R Z7032 u116 116),(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4484 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1049,(R Z5071 u86 86),Z1049,Z1049⟩,⟨(R u121 Z2112 121),(R Z5684 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u28 Z3091 28),(R Z7246 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z459,Z4760,Z459,Z459⟩,⟨(R u28 Z1346 28),(R (R Z5197 u86 86) u90 90),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2280,Z5806,Z2280,Z2280⟩,⟨Z3519,(R Z7825 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z599,Z4867,Z599,Z599⟩,⟨(R u65 Z1704 65),(R (R Z5359 u90 90) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6833,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4184,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u51 51),(R (R Z4999 u78 78) u100 100),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨Z1951,Z5482,Z1951,Z1951⟩,⟨(R u115 Z2869 115),Z7061,(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨(R u71 Z322 71),Z4582,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5091,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z5714,Z2177,Z2177⟩,⟨Z3318,(R Z7318 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z514,(R Z4782 u86 86),Z514,Z514⟩,⟨(R u28 Z1396 28),(R (R Z5248 u86 86) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5848,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3566⟩,⟨⟨Z663,Z4899,Z663,Z663⟩,⟨(R Z1759 u100 100),(R Z5378 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u115 Z2651 115),Z6886,(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4280 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,(R Z5017 u78 78),Z974,Z974⟩,⟨(R u71 Z2007 71),(R Z5532 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7103,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4668,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z5132 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 Z2228 111),Z5753,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3378,Z7506,Z3378,Z3378⟩⟩,⟨⟨Z545,Z4802,Z545,Z545⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5292 u86 86),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 Z2434 111),Z6743,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3611⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4922 u78 78) u86 86),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1820,(R Z5396 u90 90),Z1820,Z1820⟩,⟨Z2680,Z6906,Z2680,Z2680⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4044,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R (R Z4948 u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5444 u100 100),Z1871,Z1871⟩,⟨Z2758,(R Z6957 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4362,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1008,(R Z5043 u78 78),Z1008,Z1008⟩,⟨Z2070,(R Z5668 u100 100),Z2070,Z2070⟩,⟨(R u121 Z3045 121),Z7202,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4747 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1228 96),Z5164,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2257,Z5784,Z2257,Z2257⟩,⟨Z3471,(R Z7641 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z579,Z4849,Z579,Z579⟩,⟨Z1659,(R (R Z5332 u90 90) u93 93),Z1659,Z1659⟩,⟨(R u111 Z2485 111),Z6797,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4114 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z888,(R (R Z4971 u78 78) u93 93),Z888,Z888⟩,⟨Z1919,Z5465,Z1919,Z1919⟩,⟨Z2855,Z7041,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z305 7),(R Z4504 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5076 u90 90) u100 100),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2121 121),(R Z5690 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z7270 u116 116),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z470,Z4765,Z470,Z470⟩,⟨Z1378,(R (R Z5202 u86 86) u90 90),Z1378,Z1378⟩,⟨(R Z2289 u100 100),Z5817,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3528⟩,⟨⟨Z621,Z4874,Z621,Z621⟩,⟨Z1723,(R Z5363 u90 90),Z1723,Z1723⟩,⟨Z2560,(R Z6861 u116 116),Z2560,Z2560⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4216 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z945,(R Z5003 u78 78),Z945,Z945⟩,⟨(R (R Z1971 u110 110) u118 118),Z5487,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2885,Z7068,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z327 71),Z4594,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z5095,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5718,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3328,Z7331,Z3328,Z3328⟩⟩,⟨⟨Z519,(R (R Z4787 u90 90) u100 100),Z519,Z519⟩,⟨(R u28 Z1403 28),(R Z5258 u86 86),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5860,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3582⟩,⟨⟨(R u7 Z707 7),(R (R Z4905 u78 78) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,(R Z5382 u90 90),Z1763,Z1763⟩,⟨(R u115 Z2657 115),Z6890,(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z3858⟩⟩,⟨⟨⟨Z161,(R Z4292 u90 90),Z161,Z161⟩,⟨(R u28 Z978 28),(R Z5021 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2016 71),(R Z5559 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z7117,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4716,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1183,(R Z5137 u100 100),Z1183,Z1183⟩,⟨(R u111 Z2234 111),Z5758,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3386,Z7516,Z3386,Z3386⟩⟩,⟨⟨Z551,Z4806,Z551,Z551⟩,⟨Z1569,(R Z5297 u86 86),Z1569,Z1569⟩,⟨(R u111 Z2439 111),Z6749,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3642⟩,⟨⟨Z758,(R (R Z4929 u78 78) u86 86),Z758,Z758⟩,⟨Z1824,(R Z5401 u90 90),Z1824,Z1824⟩,⟨Z2684,(R Z6915 u116 116),Z2684,Z2684⟩,(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4062 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4954 u78 78) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R Z5448 u100 100),Z1893,Z1893⟩,⟨(R (R Z2767 u118 118) u125 125),Z6978,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5052 u78 78),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z2077 u100 100),(R Z5673 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 (R u115 Z3055 115) 121),Z7221,(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4751 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z5174,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2261,Z5789,Z2261,Z2261⟩,⟨Z3489,(R Z7728 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z587,Z4857,Z587,Z587⟩,⟨(R u65 Z1689 65),(R (R Z5338 u90 90) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6805,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4126 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z4977 u78 78) u93 93),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1924,Z5470,Z1924,Z1924⟩,⟨Z2859,Z7048,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z314 7),Z4528,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R Z5080 u90 90),Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R Z5696 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7285 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4772 u86 86) u100 100),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1385,(R Z5211 u86 86),Z1385,Z1385⟩,⟨Z2295,Z5825,Z2295,Z2295⟩,Z3545⟩,⟨⟨(R Z647 u78 78),Z4881,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1736,(R Z5369 u90 90),Z1736,Z1736⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6867 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4248 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u115 Z952 115),(R Z5008 u78 78),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5492,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7077,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4640,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5100,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2212 u47 47),Z5730,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3353,(R Z7409 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z529,(R Z4791 u90 90),Z529,Z529⟩,⟨(R u28 Z1410 28),(R Z5269 u86 86),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6715,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3589⟩,⟨⟨(R u7 Z719 7),(R Z4913 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1788 u51 51),(R Z5387 u90 90),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R u115 Z2661 115) u116 116),Z6895,(R (R u115 Z2661 115) u116 116),(R (R u115 Z2661 115) u116 116)⟩,Z3862⟩⟩,⟨⟨⟨Z165,(R Z4308 u90 90),Z165,Z165⟩,⟨Z982,(R Z5027 u78 78),Z982,Z982⟩,⟨(R u71 Z2022 71),(R Z5575 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z7158,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4733 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1201,Z5146,Z1201,Z1201⟩,⟨Z2244,Z5762,Z2244,Z2244⟩,⟨Z3415,(R Z7544 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z555,Z4811,Z555,Z555⟩,⟨Z1579,(R Z5316 u90 90),Z1579,Z1579⟩,⟨(R u111 Z2444 111),Z6759,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3649⟩,⟨⟨(R Z784 u32 32),(R (R Z4934 u78 78) u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1828,(R Z5406 u90 90),Z1828,Z1828⟩,⟨(R Z2688 u51 51),Z6921,(R Z2688 u51 51),(R Z2688 u51 51)⟩,(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4080 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z4958 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1898,Z5456,Z1898,Z1898⟩,⟨Z2825,(R Z6990 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z268,(R Z4469 u100 100),Z268,Z268⟩,⟨Z1024,(R (R Z5061 u86 86) u100 100),Z1024,Z1024⟩,⟨(R Z2082 u100 100),(R Z5678 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 (R u115 Z3059 115) 121),(R Z7236 u116 116),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨Z440,(R Z4756 u100 100),Z440,Z440⟩,⟨(R (R Z1282 u90 90) u93 93),Z5181,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2272,Z5801,Z2272,Z2272⟩,⟨Z3503,(R Z7801 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z595 u92 92),Z4861,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1698 65),(R (R Z5354 u90 90) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z6822,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4168,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R (R Z4994 u78 78) u100 100),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u46 Z1933 46),Z5474,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u115 Z2864 115),Z7055,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u71 Z318 71),Z4564,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5085 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z2154 46),Z5709,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u111 Z3256 111),Z7298,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z493,(R Z4776 u86 86),Z493,Z493⟩,⟨(R Z1389 u92 92),(R Z5218 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u111 Z2336 111),Z5837,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3550⟩,⟨⟨Z654,Z4888,Z654,Z654⟩,⟨Z1755,(R Z5373 u90 90),Z1755,Z1755⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6876 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4266 u90 90) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,(R Z5012 u78 78),Z970,Z970⟩,⟨(R u7 Z1987 7),Z5504,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7084,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4652,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z5127 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u111 Z2222 111),Z5737,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3372,Z7490,Z3372,Z3372⟩⟩,⟨⟨Z540,(R Z4796 u90 90),Z540,Z540⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5275 u86 86),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u111 Z2430 111),Z6732,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3596⟩,⟨⟨(R u71 Z739 71),(R Z4918 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u115 Z1805 115),(R Z5391 u90 90),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u115 Z2665 115),Z6900,(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z3875⟩⟩,⟨⟨⟨Z184,(R Z4322 u100 100),Z184,Z184⟩,⟨Z986,(R Z5033 u78 78),Z986,Z986⟩,⟨Z2042,(R Z5656 u100 100),Z2042,Z2042⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7176,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4737 u78 78) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u32 32),Z5151,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2248,Z5768,Z2248,Z2248⟩,⟨Z3427,Z7569,Z3427,Z3427⟩⟩,⟨⟨(R u28 Z560 28),(R Z4839 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 Z1588 96),(R Z5320 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 Z2450 111),Z6765,(R u111 Z2450 111),(R u111 Z2450 111)⟩,Z3663⟩,⟨⟨Z802,(R (R (R Z4938 u78 78) u90 90) u93 93),Z802,Z802⟩,⟨Z1832,(R Z5414 u90 90),Z1832,Z1832⟩,⟨Z2692,Z6931,Z2692,Z2692⟩,(R Z4004 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4024,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z4944 u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,(R Z5427 u93 93),Z1837,Z1837⟩,⟨(R (R Z2743 u54 54) u61 61),Z6941,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z192 u100 100),Z4344,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z997,(R Z5039 u78 78),Z997,Z997⟩,⟨Z2058,(R Z5664 u100 100),Z2058,Z2058⟩,⟨(R u57 Z3030 57),(R Z7186 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4743 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1225 96),Z5158,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2254,Z5776,Z2254,Z2254⟩,⟨Z3447,Z7604,Z3447,Z3447⟩⟩,⟨⟨(R u28 Z566 28),(R Z4846 u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 Z1640 96),(R Z5326 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u46 Z2469 46),Z6793,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4100 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z4964 u78 78),Z882,Z882⟩,⟨Z1905,Z5462,Z1905,Z1905⟩,⟨(R u115 Z2852 115),Z7037,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4488 u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1062,(R Z5072 u86 86),Z1062,Z1062⟩,⟨(R u121 Z2115 121),(R Z5685 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7259,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z462,Z4761,Z462,Z462⟩,⟨(R u28 Z1347 28),(R (R Z5198 u86 86) u90 90),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2281,Z5812,Z2281,Z2281⟩,Z3522⟩,⟨⟨Z609,Z4868,Z609,Z609⟩,⟨Z1706,(R (R Z5360 u90 90) u100 100),Z1706,Z1706⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6856,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4192 u86 86) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u51 51),(R (R Z5000 u78 78) u100 100),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1954,Z5484,Z1954,Z1954⟩,⟨Z2875,Z7063,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z324 71),Z4584,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z5092,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5715,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3321,Z7325,Z3321,Z3321⟩⟩,⟨⟨Z515,(R Z4783 u86 86),Z515,Z515⟩,⟨(R u28 Z1397 28),(R (R Z5249 u86 86) u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5850,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3568⟩,⟨⟨(R u46 Z667 46),Z4901,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1760 u100 100),(R Z5379 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u115 Z2652 115),Z6887,(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),(R Z5018 u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2010 71),(R Z5544 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),(R Z7105 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4684,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z5134 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2230,Z5754,Z2230,Z2230⟩,⟨Z3382,Z7508,Z3382,Z3382⟩⟩,⟨⟨Z546,Z4803,Z546,Z546⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5294 u86 86),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2435 111),Z6744,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3613⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,(R Z5397 u90 90),Z1821,Z1821⟩,⟨Z2681,Z6908,Z2681,Z2681⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4048,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R Z4949 u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,(R Z5445 u100 100),Z1873,Z1873⟩,⟨Z2761,Z6967,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4364,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5044 u78 78),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2071,(R Z5669 u100 100),Z2071,Z2071⟩,⟨(R u121 (R u115 Z3046 115) 121),Z7203,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4748 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1231 u86 86),Z5165,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2258,Z5785,Z2258,Z2258⟩,⟨Z3472,Z7659,Z3472,Z3472⟩⟩,⟨⟨Z581,Z4850,Z581,Z581⟩,⟨(R u1 Z1663 1),(R (R Z5333 u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2487 111),Z6799,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4115 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z894,(R (R Z4972 u78 78) u93 93),Z894,Z894⟩,⟨Z1920,Z5466,Z1920,Z1920⟩,⟨(R u115 Z2856 115),Z7042,(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4508 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5077 u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2123 121),(R Z5691 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7273,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z481,Z4766,Z481,Z481⟩,⟨Z1379,(R (R Z5205 u86 86) u90 90),Z1379,Z1379⟩,⟨(R Z2292 u100 100),Z5820,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3530⟩,⟨⟨Z625,Z4875,Z625,Z625⟩,⟨Z1724,(R Z5365 u90 90),Z1724,Z1724⟩,⟨Z2576,Z6863,Z2576,Z2576⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4224 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u115 Z947 115),(R Z5004 u78 78),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R Z1973 u118 118),Z5488,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2888,Z7070,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z329 71),Z4624,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5096,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5721,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3335,Z7342,Z3335,Z3335⟩⟩,⟨⟨Z522,(R Z4788 u90 90),Z522,Z522⟩,⟨(R u28 Z1404 28),(R Z5260 u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5861,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3583⟩,⟨⟨(R u7 Z710 7),(R Z4906 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u100 100),(R Z5383 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u115 Z2658 115),Z6892,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3859⟩⟩,⟨⟨⟨Z162,(R Z4298 u90 90),Z162,Z162⟩,⟨(R u28 Z979 28),(R Z5022 u78 78),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5564 u93 93),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7150 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4720,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1194,Z5138,Z1194,Z1194⟩,⟨Z2239,Z5759,Z2239,Z2239⟩,⟨Z3388,Z7518,Z3388,Z3388⟩⟩,⟨⟨(R u28 Z552 28),Z4807,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1574 u32 32),(R Z5301 u86 86),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u111 Z2440 111),Z6753,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3644⟩,⟨⟨(R Z779 u32 32),(R (R Z4930 u78 78) u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1825,(R Z5402 u90 90),Z1825,Z1825⟩,⟨Z2685,Z6916,Z2685,Z2685⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4064 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z4955 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R Z5451 u100 100),Z1894,Z1894⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6980 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4408 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5054 u78 78),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z2078 u100 100),(R Z5674 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3056 121),Z7223,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4752 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z5175,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2262,Z5790,Z2262,Z2262⟩,⟨Z3498,(R Z7792 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z590,Z4858,Z590,Z590⟩,⟨(R u65 Z1692 65),(R (R Z5339 u90 90) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6807,Z2507,Z2507⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4128 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z913 u86 86),(R (R Z4991 u78 78) u100 100),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1925,Z5471,Z1925,Z1925⟩,⟨Z2860,(R Z7051 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z315 7),Z4544,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,(R Z5081 u90 90),Z1088,Z1088⟩,⟨Z2131,(R Z5703 u100 100),Z2131,Z2131⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7288 u116 116),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4773 u86 86),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1386,(R Z5212 u86 86),Z1386,Z1386⟩,⟨(R u46 Z2304 46),Z5826,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3546⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4882,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1743,(R Z5370 u90 90),Z1743,Z1743⟩,⟨(R (R Z2586 u54 54) u58 58),Z6868,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4252 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u115 Z958 115),(R Z5009 u78 78),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1977,Z5493,Z1977,Z1977⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7080 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4644,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z5101,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2217,Z5732,Z2217,Z2217⟩,⟨Z3355,Z7433,Z3355,Z3355⟩⟩,⟨⟨Z531,(R Z4792 u90 90),Z531,Z531⟩,⟨(R u28 Z1414 28),(R Z5270 u86 86),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u46 Z2370 46),Z6716,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3591⟩,⟨⟨(R u7 Z722 7),(R Z4914 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1789 u51 51),(R Z5388 u90 90),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R (R u115 Z2662 115) u116 116),Z6896,(R (R u115 Z2662 115) u116 116),(R (R u115 Z2662 115) u116 116)⟩,Z3863⟩⟩,⟨⟨⟨Z166,(R Z4310 u90 90),Z166,Z166⟩,⟨Z983,(R Z5028 u78 78),Z983,Z983⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5653 u100 100),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2961 121),(R Z7168 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4734 u78 78) u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u32 32),Z5148,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2245,Z5765,Z2245,Z2245⟩,⟨Z3422,(R Z7550 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u28 Z556 28),Z4812,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 Z1584 96),(R Z5317 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u111 Z2446 111),Z6760,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3651⟩,⟨⟨(R u96 Z790 96),(R (R Z4935 u78 78) u86 86),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1829,(R Z5407 u90 90),Z1829,Z1829⟩,⟨(R Z2689 u51 51),Z6923,(R Z2689 u51 51),(R Z2689 u51 51)⟩,(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z4959 u78 78),Z864,Z864⟩,⟨Z1899,Z5457,Z1899,Z1899⟩,⟨Z2827,Z7001,Z2827,Z2827⟩⟩,⟨⟨Z269,(R Z4472 u100 100),Z269,Z269⟩,⟨Z1032,(R Z5063 u86 86),Z1032,Z1032⟩,⟨Z2083,(R Z5679 u100 100),Z2083,Z2083⟩,⟨(R u121 Z3060 121),Z7241,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z452,Z4757,Z452,Z452⟩,⟨(R u28 Z1302 28),Z5182,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2274,Z5803,Z2274,Z2274⟩,⟨Z3505,Z7808,Z3505,Z3505⟩⟩,⟨⟨(R Z596 u92 92),Z4862,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1700 65),(R (R Z5355 u90 90) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6825,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4177,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z4995 u78 78) u100 100),Z917,Z917⟩,⟨Z1937,Z5475,Z1937,Z1937⟩,⟨Z2865,Z7056,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z319 71),Z4568,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5086 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2164,Z5710,Z2164,Z2164⟩,⟨(R u111 Z3257 111),Z7300,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z499,(R Z4777 u86 86),Z499,Z499⟩,⟨(R Z1390 u92 92),(R Z5219 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2339,Z5839,Z2339,Z2339⟩,Z3551⟩,⟨⟨(R u46 Z656 46),Z4891,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1756,(R Z5374 u90 90),Z1756,Z1756⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6879 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4268 u90 90) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z5013 u78 78),Z971,Z971⟩,⟨(R u7 Z1990 7),Z5506,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7086,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4658,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5128 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2223,Z5740,Z2223,Z2223⟩,⟨Z3373,Z7494,Z3373,Z3373⟩⟩,⟨⟨Z541,(R Z4797 u90 90),Z541,Z541⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z5276 u86 86),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u111 Z2431 111),Z6733,(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3606⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4919 u78 78),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u115 Z1808 115),(R Z5393 u90 90),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2677,Z6901,Z2677,Z2677⟩,Z3880⟩⟩,⟨⟨⟨Z188,Z4330,Z188,Z188⟩,⟨(R u28 Z987 28),(R Z5034 u78 78),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2047,(R Z5659 u100 100),Z2047,Z2047⟩,⟨Z3018,Z7177,Z3018,Z3018⟩⟩,⟨⟨Z386,(R (R Z4739 u78 78) u100 100),Z386,Z386⟩,⟨(R Z1208 u32 32),Z5153,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2250,Z5770,Z2250,Z2250⟩,⟨Z3428,Z7581,Z3428,Z3428⟩⟩,⟨⟨(R u28 Z562 28),(R Z4840 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 Z1589 96),(R Z5321 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u111 Z2451 111),Z6768,(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3670⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4940 u78 78) u90 90) u100 100),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1833,(R Z5415 u90 90),Z1833,Z1833⟩,⟨Z2719,Z6932,Z2719,Z2719⟩,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4028,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z4945 u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,(R Z5429 u93 93),Z1838,Z1838⟩,⟨(R (R Z2744 u54 54) u61 61),Z6953,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4348,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z999,(R Z5040 u78 78),Z999,Z999⟩,⟨Z2059,(R Z5665 u100 100),Z2059,Z2059⟩,⟨(R u57 Z3031 57),Z7198,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4744 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1226 96),Z5162,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2255,Z5777,Z2255,Z2255⟩,⟨Z3469,Z7636,Z3469,Z3469⟩⟩,⟨⟨Z574,(R Z4847 u100 100),Z574,Z574⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5329 u90 90) u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2472,Z6794,Z2472,Z2472⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4112 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,(R Z4965 u78 78),Z884,Z884⟩,⟨Z1911,Z5463,Z1911,Z1911⟩,⟨Z2853,Z7038,Z2853,Z2853⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4492 u100 100),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5073 u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),(R Z5687 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z7265,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z465,Z4762,Z465,Z465⟩,⟨(R u28 Z1349 28),(R (R Z5200 u86 86) u90 90),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2284,Z5815,Z2284,Z2284⟩,Z3524⟩,⟨⟨Z615,Z4870,Z615,Z615⟩,⟨Z1712,(R (R Z5361 u90 90) u100 100),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6858,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4196 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z943 u51 51),(R (R Z5001 u78 78) u100 100),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1957,Z5485,Z1957,Z1957⟩,⟨Z2878,(R Z7066 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z325 71),Z4588,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z5093,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5716,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3322,Z7326,Z3322,Z3322⟩⟩,⟨⟨Z517,(R Z4784 u90 90),Z517,Z517⟩,⟨(R u28 Z1398 28),(R (R Z5254 u86 86) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5852,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3570⟩,⟨⟨(R u46 Z670 46),Z4903,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1761 u100 100),(R Z5380 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u115 Z2655 115),Z6888,(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R Z5019 u78 78),Z976,Z976⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5547 u93 93),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z2941 57),Z7106,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4688,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z5135 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u111 Z2232 111),Z5755,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3384,(R Z7510 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z547,Z4804,Z547,Z547⟩,⟨Z1553,(R Z5295 u86 86),Z1553,Z1553⟩,⟨(R u111 Z2437 111),(R Z6746 u116 116),(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3620⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4926 u78 78) u86 86),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1822,(R Z5399 u90 90),Z1822,Z1822⟩,⟨Z2682,Z6912,Z2682,Z2682⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4058 u78 78) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z4950 u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R Z5446 u100 100),Z1876,Z1876⟩,⟨Z2764,Z6973,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4376 u93 93) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5045 u78 78),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2072,(R Z5670 u100 100),Z2072,Z2072⟩,⟨(R u121 Z3047 121),Z7206,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4749 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5170,Z1235,Z1235⟩,⟨Z2259,Z5786,Z2259,Z2259⟩,⟨Z3473,(R Z7683 u116 116),Z3473,Z3473⟩⟩,⟨⟨Z583,Z4852,Z583,Z583⟩,⟨(R u1 Z1666 1),(R (R Z5334 u90 90) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2489 111),Z6800,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4116 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,(R (R Z4973 u78 78) u93 93),Z906,Z906⟩,⟨Z1921,Z5467,Z1921,Z1921⟩,⟨(R u115 Z2857 115),Z7046,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u7 Z309 7),Z4516,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,(R Z5078 u90 90),Z1077,Z1077⟩,⟨(R u121 Z2125 121),(R Z5692 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3211,Z7279,Z3211,Z3211⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4767,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1381,(R (R Z5206 u86 86) u90 90),Z1381,Z1381⟩,⟨(R Z2293 u100 100),Z5821,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3531⟩,⟨⟨Z638,Z4876,Z638,Z638⟩,⟨Z1726,(R Z5366 u90 90),Z1726,Z1726⟩,⟨(R (R Z2581 u54 54) u58 58),Z6864,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4240 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z948,(R Z5005 u78 78),Z948,Z948⟩,⟨(R (R Z1974 u110 110) u118 118),Z5490,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2897,Z7073,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z330 71),Z4628,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5098,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z5725,Z2189,Z2189⟩,⟨Z3351,(R Z7375 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z523,(R Z4789 u90 90),Z523,Z523⟩,⟨(R u28 Z1408 28),(R Z5261 u86 86),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5862,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3585⟩,⟨⟨(R u7 Z713 7),(R Z4910 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R Z5384 u90 90),Z1765,Z1765⟩,⟨(R u115 Z2659 115),Z6893,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3860⟩⟩,⟨⟨⟨Z163,(R Z4300 u90 90),Z163,Z163⟩,⟨Z980,(R Z5023 u78 78),Z980,Z980⟩,⟨(R u71 Z2019 71),(R Z5566 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z7152,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4724,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1195,Z5141,Z1195,Z1195⟩,⟨Z2242,Z5760,Z2242,Z2242⟩,⟨Z3390,(R Z7520 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z553,Z4809,Z553,Z553⟩,⟨(R Z1577 u32 32),(R (R Z5313 u90 90) u93 93),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u111 Z2441 111),Z6756,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3645⟩,⟨⟨(R Z782 u32 32),(R (R Z4931 u78 78) u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1826,(R Z5404 u90 90),Z1826,Z1826⟩,⟨Z2686,Z6918,Z2686,Z2686⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4068 u78 78) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z4956 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,(R Z5452 u100 100),Z1895,Z1895⟩,⟨(R (R Z2770 u118 118) u125 125),Z6981,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z247,(R Z4412 u93 93),Z247,Z247⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5056 u78 78),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z2079 u100 100),(R Z5676 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z3057 121),(R Z7225 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4753,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5176,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2265,Z5799,Z2265,Z2265⟩,⟨Z3500,Z7798,Z3500,Z3500⟩⟩,⟨⟨(R Z593 u92 92),Z4859,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1694 65),(R (R Z5352 u90 90) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),(R Z6816 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3775⟩⟩,⟨⟨⟨Z35,Z4130,Z35,Z35⟩,⟨(R Z914 u90 90),(R (R Z4992 u78 78) u100 100),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1928,Z5472,Z1928,Z1928⟩,⟨(R u115 Z2862 115),Z7052,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨(R u7 Z316 7),Z4548,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5082 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2136,(R Z5705 u100 100),Z2136,Z2136⟩,⟨(R u111 Z3254 111),Z7293,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4774 u86 86),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1387,(R Z5214 u86 86),Z1387,Z1387⟩,⟨(R u111 Z2332 111),Z5833,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3547⟩,⟨⟨(R Z651 u93 93),Z4883,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1744,(R Z5371 u90 90),Z1744,Z1744⟩,⟨Z2596,Z6870,Z2596,Z2596⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4254 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u115 Z961 115),(R Z5010 u78 78),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u7 Z1981 7),Z5496,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7081,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4648,Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5105 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2219,Z5735,Z2219,Z2219⟩,⟨Z3357,(R Z7466 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z535,(R Z4793 u90 90),Z535,Z535⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5273 u86 86),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u111 Z2428 111),(R Z6729 u116 116),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3593⟩,⟨⟨(R u71 Z733 71),(R Z4915 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1790 u51 51),(R Z5389 u90 90),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R (R u115 Z2663 115) u116 116),Z6897,(R (R u115 Z2663 115) u116 116),(R (R u115 Z2663 115) u116 116)⟩,Z3866⟩⟩,⟨⟨⟨Z179,(R Z4312 u90 90),Z179,Z179⟩,⟨(R u28 Z984 28),(R Z5029 u78 78),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2030,(R Z5654 u100 100),Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z7174,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4735 u78 78) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1204 u32 32),Z5149,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2246,Z5766,Z2246,Z2246⟩,⟨Z3424,(R Z7559 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z557,(R Z4824 u93 93),Z557,Z557⟩,⟨(R u96 Z1585 96),(R Z5318 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u111 Z2448 111),(R Z6762 u116 116),(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3653⟩,⟨⟨(R u96 Z794 96),(R (R Z4936 u78 78) u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1830,(R Z5412 u90 90),Z1830,Z1830⟩,⟨(R Z2690 u51 51),Z6925,(R Z2690 u51 51),(R Z2690 u51 51)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4088 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R Z4960 u78 78),Z875,Z875⟩,⟨Z1900,Z5458,Z1900,Z1900⟩,⟨Z2839,Z7012,Z2839,Z2839⟩⟩,⟨⟨Z270,(R Z4476 u100 100),Z270,Z270⟩,⟨Z1044,(R Z5066 u86 86),Z1044,Z1044⟩,⟨(R u57 Z2086 57),(R Z5680 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z7242,Z3071,Z3071⟩⟩,⟨⟨Z453,Z4758,Z453,Z453⟩,⟨(R (R Z1313 u30 30) u58 58),Z5188,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2275,Z5804,Z2275,Z2275⟩,⟨Z3506,(R Z7810 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z597 u92 92),Z4864,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1701 65),(R (R Z5356 u90 90) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R Z6827 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4179,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R (R Z4996 u78 78) u100 100),Z938,Z938⟩,⟨(R u46 Z1942 46),Z5479,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2866,Z7057,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z320 71),Z4576,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,(R Z5087 u90 90),Z1129,Z1129⟩,⟨Z2166,Z5711,Z2166,Z2166⟩,⟨(R (R Z3259 u125 125) u128 128),Z7302,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z500,(R Z4780 u86 86),Z500,Z500⟩,⟨(R Z1391 u92 92),(R Z5220 u86 86),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5840,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3563⟩,⟨⟨Z657,Z4892,Z657,Z657⟩,⟨Z1757,(R Z5375 u90 90),Z1757,Z1757⟩,⟨(R (R Z2611 u118 118) u122 122),Z6884,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4274 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z972 28),(R Z5014 u78 78),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1993 7),Z5508,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2927 u116 116) u118 118),Z7091,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z340 7),Z4662,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z5129 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2224,Z5741,Z2224,Z2224⟩,⟨Z3375,(R Z7499 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z543,(R Z4798 u90 90),Z543,Z543⟩,⟨Z1461,(R Z5285 u86 86),Z1461,Z1461⟩,⟨(R u111 Z2432 111),Z6741,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3609⟩,⟨⟨(R u71 Z742 71),(R Z4920 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1813 u100 100),(R Z5394 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2678,Z6904,Z2678,Z2678⟩,Z3881⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4332,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u28 Z988 28),(R Z5035 u78 78),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2052,(R Z5660 u100 100),Z2052,Z2052⟩,⟨(R u57 Z3019 57),Z7179,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R Z4740 u78 78),Z387,Z387⟩,⟨(R u96 Z1213 96),Z5154,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2251,Z5771,Z2251,Z2251⟩,⟨Z3430,Z7584,Z3430,Z3430⟩⟩,⟨⟨(R u28 Z563 28),(R Z4841 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1605 u93 93),(R Z5323 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u111 Z2452 111),Z6775,(R u111 Z2452 111),(R u111 Z2452 111)⟩,Z3677⟩,⟨⟨(R u96 Z804 96),(R (R Z4941 u78 78) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1834,(R Z5416 u90 90),Z1834,Z1834⟩,⟨Z2735,Z6934,Z2735,Z2735⟩,Z4014⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32628 ok32628)
