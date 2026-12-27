import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s36472 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 7674755343157132083220) (lf 90117)) (node (lf 57728186064937) (lf 1117010364392734806) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874249) (lf 8634103146174271488052) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243941) (lf 1103489671180615706) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1138699) (lf 100064618266635) (lf 7969930273233320935450) (lf 1138699)) (node (lf 11745452199) (lf 128649974513692) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1080966172667084858) (lf 13893198023) (lf 13893198023)) (node (lf 15772475599) (lf 7674476113383164837896) (lf 15772475599) (lf 15772475599))) (node (node (lf 14295408773) (lf 963864887317676076) (lf 8191327237512327004198) (lf 14295408773)) (node (lf 105015777091751) (lf 112155286831144) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 1117004865827602504) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521933496) (lf 8191147077034557440008) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11476967587) (lf 116557561364544) (lf 8191246189211708604484) (lf 11476967587)) (node (lf 5033746499) (lf 954857684640268332) (lf 5033746499) (lf 5033746499)) (node (lf 1827033) (lf 8855464095949909688410) (lf 1827033) (lf 1827033)) (node (lf 3211559) (lf 7969741114352389636108) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138823) (lf 3440987) (lf 6789149499130388987926) (lf 1138823)) (node (lf 129204361732267) (lf 1080990361923141643) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 1035927976698970166) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642313) (lf 1103478677137915946) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017453136196747268) (lf 116553869918219) (lf 7969786163542802956324) (lf 81000834017453136196747268)) (node (lf 11879694508) (lf 1053959967663112220) (lf 11879694508) (lf 11879694508)) (node (lf 16174948557) (lf 117653516124224) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856721) (lf 6789077433839769534472) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659209) (lf 98960878764043) (lf 7969822198936891752496) (lf 10134659209)) (node (lf 35737953558569) (lf 136347495497768) (lf 35737953558569) (lf 35737953558569)) (node (lf 136903762043093) (lf 1080983764853276744) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162371) (lf 7453367386077380771848) (lf 3162371) (lf 3162371))) (node (node (lf 88253503491431971867082756) (lf 136348502523968) (lf 8560262138778398425162) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 9150611975841031946284) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772475619) (lf 1103463281693196296) (lf 15772475619) (lf 15772475619)) (node (lf 3506477) (lf 7453313345080875483148) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 8191210135125922136086) (lf 1409392645)) (node (lf 1351106279510458380) (lf 94562295316508) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724082885) (lf 9150539923744552026166) (lf 114912724082885) (lf 114912724082885)) (node (lf 58830516477995) (lf 1103492971728814136) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695919) (lf 98959536488459) (lf 7674755351953225105444) (lf 1695919)) (node (lf 12282388627) (lf 963864884028997672) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1026937269984591936) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635))) (node (node (lf 1777801) (lf 100059853537291) (lf 7969930285327948841008) (lf 1777801)) (node (lf 1414164371814629418) (lf 1117012562409111592) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350171) (lf 8043744298613848326220) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 5682263784414951669772) (lf 3244301) (lf 3244301))) (node (node (lf 56627600613411) (lf 128652189450312) (lf 56627600613411) (lf 56627600613411)) (node (lf 1026937276964839556) (lf 918833285130879028) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 125909316706469) (lf 1103472078054785036) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359035) (lf 7305586274501646270484) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3424627) (lf 6494019610548032061466) (lf 1105927)) (node (lf 8707709976289488486564) (lf 100060390408220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 918836583665762362) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 1103496271471706186) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403111059) (lf 125351036780555) (lf 8191183122324250886182) (lf 10403111059)) (node (lf 101716973625493) (lf 1116991671687872552) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 1035953265466703936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 7305658325498614562824) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 954865384644313146) (lf 7674755362948341383224) (lf 15944730714125)) (node (lf 12685107373) (lf 819749695013699628) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 9150621005030519259220) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 7969669056758351577100) (lf 3293463) (lf 3293463))) (node (node (lf 31338833174565) (lf 963886874261880843) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 1116991671688036404) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643271) (lf 1103483073708097556) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227975) (lf 8191147083631627206676) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 8560226080294565445652) (lf 155659)) (node (lf 89464347826474012186542088) (lf 1053962166686400523) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 50033081294923) (lf 8855491096656953032756) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642343) (lf 1103483074781839396) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 614411) (lf 136348770959367) (lf 7305658340891777351716) (lf 614411)) (node (lf 1433767) (lf 116553870278684) (lf 1433767) (lf 1433767)) (node (lf 1695943) (lf 9150539925943575281722) (lf 1695943) (lf 1695943)) (node (lf 1892559) (lf 6124985639985762959368) (lf 1892559) (lf 1892559))) (node (node (lf 1237015) (lf 1035922481624170540) (lf 7969786166841337839658) (lf 1237015)) (node (lf 105015642742935) (lf 125351036977192) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1035944469373550664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007229) (lf 7305739390291907379208) (lf 2007229) (lf 2007229))) (node (node (lf 12013854883) (lf 119856096297024) (lf 8560226106682844512324) (lf 12013854883)) (node (lf 15235326147) (lf 8043735273822407524396) (lf 15235326147) (lf 15235326147)) (node (lf 1810641) (lf 9150621008329054142554) (lf 1810641) (lf 1810641)) (node (lf 3326247) (lf 7453250294686092181516) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3211615) (lf 7969759134248457289750) (lf 1204363)) (node (lf 129205167022243) (lf 1117021359777448042) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478226456714) (lf 918834384642572342) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 108807751456828358694338600) (lf 1103496269324222506) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918828891447050372) (lf 125351036682251) (lf 7674674287159932289060) (lf 918828891447050372)) (node (lf 16107577516) (lf 1035953265466703900) (lf 16107577516) (lf 16107577516)) (node (lf 6107603027) (lf 128649974579264) (lf 6107603027) (lf 6107603027)) (node (lf 1085497268139327664) (lf 7674521149379438624776) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1515671) (lf 963869285364187188) (lf 7674701315354766327856) (lf 1515671)) (node (lf 66524816023605) (lf 1117004865827602472) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885015) (lf 1080989262411497544) (lf 16711885015) (lf 16711885015)) (node (lf 3285391) (lf 7453376393276635529224) (lf 3285391) (lf 3285391))) (node (node (lf 125906229436579) (lf 116557292929096) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289283) (lf 819754092523339828) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442787) (lf 1103475376321282056) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 7453340366678639755276) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3539303) (lf 8560172038198548529174) (lf 4630683653)) (node (lf 97318390292621) (lf 963864884028997660) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 9150548930943806783542) (lf 121509793849541) (lf 121509793849541)) (node (lf 1630361895557480490) (lf 1103509464403476536) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957261) (lf 102263909990440) (lf 7010528451209908797478) (lf 5435957261)) (node (lf 1482805) (lf 1116987273641295912) (lf 1482805) (lf 1482805)) (node (lf 1531272257522515988) (lf 1117009263874179136) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1728691) (lf 7231862342004387381256) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 954863185621057590) (lf 8191210153817619808312) (lf 1269787)) (node (lf 105016045559979) (lf 1080990361923141672) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 8486529206778466173004) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 6493920523659648335884) (lf 3211535) (lf 3211535))) (node (node (lf 88859811084653856798556166) (lf 136348502523976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 1026919677798383668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497435301) (lf 1103483073171226636) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506491) (lf 8559982885914686996500) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3252619) (lf 8560081968405024210970) (lf 581639)) (node (lf 8707709976289488437388) (lf 1053942375476805660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 1026922976333267002) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 1103509466550960216) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 131948911853579) (lf 7305793449980110340134) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 954863182198259752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775721031) (lf 1053968763756265536) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130743) (lf 8191102041038283653128) (lf 16712130743) (lf 16712130743))) (node (node (lf 156132597465100) (lf 1026922978950807610) (lf 8560226100085774745656) (lf 156132597465100)) (node (lf 35738356244535) (lf 9150404810258172526636) (lf 35738356244535) (lf 35738356244535)) (node (lf 1576312102153994270) (lf 8486484176279750525014) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3244315) (lf 6493947545257412608012) (lf 3244315) (lf 3244315))) (node (node (lf 26940786663433) (lf 1035944471588290644) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453641) (lf 7896161325630509187124) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1103492969312894996) (lf 15638257831) (lf 15638257831)) (node (lf 3408201) (lf 7674674278363839266836) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 7969687076654419230742) (lf 548883)) (node (lf 58827831894059) (lf 1117012562409111563) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 8043618185729653817398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500754985) (lf 1103500666968145956) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1663115) (lf 98959536390155) (lf 7305676355290286866468) (lf 1663115)) (node (lf 62125695672361) (lf 131948912115740) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843385361) (lf 9150566947541339553850) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584161873) (lf 7305577260705321746440) (lf 7584161873) (lf 7584161873))) (node (node (lf 10256777044239291965446) (lf 1116987273641295883) (lf 7453376411968333201450) (lf 10256777044239291965446)) (node (lf 9076653869361651925142) (lf 136347495432232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 981902372551442504) (lf 66526426882133) (lf 66526426882133)) (node (lf 134156258083004) (lf 8191183105831576469512) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 8338730055520019054755) (lf 126450682822667) (lf 7969903275824812474438) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 8412679162496524402732) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 8855473108646722584676) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 7305703363693911605260) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3342687) (lf 7969786155846221561878) (lf 1597587)) (node (lf 8633913991695749628042) (lf 100059182333980) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921925) (lf 1053942375476953142) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803301) (lf 1103489672657010736) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 385055) (lf 131948911755275) (lf 7674728330355460833316) (lf 385055)) (node (lf 3557187619) (lf 1117019159478976540) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 963882476215304256) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 6051225685288554807304) (lf 811059) (lf 811059))) (node (node (lf 14564139159) (lf 1053941277911760948) (lf 7969876242132420296752) (lf 14564139159)) (node (lf 12416639157) (lf 981902372551442472) (lf 12416639157) (lf 12416639157)) (node (lf 2040025) (lf 1117019159478976584) (lf 2040025) (lf 2040025)) (node (lf 3178761) (lf 8560181037701221892104) (lf 3178761) (lf 3178761))) (node (node (lf 125906229436549) (lf 117657073008712) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 8043600170231632674868) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 1103490769484300296) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 7969885229540465754124) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3441003) (lf 7969930271034297679894) (lf 11074084997)) (node (lf 103915460059277) (lf 819754091852234780) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301381) (lf 8486529194683838267446) (lf 121510062301381) (lf 121510062301381)) (node (lf 15772442795) (lf 1103496271069052996) (lf 15772442795) (lf 15772442795))) (node (node (lf 1204243) (lf 9060286504) (lf 7969786164642314584102) (lf 1204243)) (node (lf 11363446580124630417428) (lf 918833285130780712) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311307530389) (lf 1053959967663112256) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007253) (lf 7969732104954111623176) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 1053942377423388726) (lf 7674728341350577111096) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 1117024657037197352) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 9150639015030982262860) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 7305577262904345001996) (lf 3326223) (lf 3326223))) (node (node (lf 127005875298467) (lf 981896874993221643) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 1116991671687970868) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 1103496267310956556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 7305658332095684329492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3473785) (lf 7969849208440028119066) (lf 1630343)) (node (lf 4228259887) (lf 1116994970222805020) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 1116994970222854202) (lf 6376005711) (lf 6376005711)) (node (lf 16175161551) (lf 6124949611188743929864) (lf 16175161551) (lf 16175161551))) (node (node (lf 46732801187861) (lf 810742494416699403) (lf 7453376409769309945894) (lf 46732801187861)) (node (lf 31339772796967) (lf 1053942375476805672) (lf 31339772796967) (lf 31339772796967)) (node (lf 65427317907527) (lf 1117021358502264896) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781975) (lf 7305676339897124077576) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112407) (lf 1116994971498381370) (lf 7305793463174249873470) (lf 4228112407)) (node (lf 12819325111) (lf 954857684640202796) (lf 12819325111) (lf 12819325111)) (node (lf 1827035) (lf 9150611998930776129622) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 6493992581253686394892) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241161) (lf 1117009264881107028) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852101) (lf 9150539922645040398388) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007335) (lf 1103472078725873686) (lf 15504007335) (lf 15504007335)) (node (lf 3375437) (lf 7453367392674450538516) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 6789140491931134230550) (lf 1138821)) (node (lf 90068884532267570048622602) (lf 1053967664244621323) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410282221763) (lf 954863182198341686) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454227497) (lf 1103489671985922086) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 80999653353768227677749252) (lf 4295196683) (lf 7231916400593078714404) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 1026937269984591900) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396716465226540187664) (lf 9150639005135377612858) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175177905) (lf 8559955857719852957704) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429905047) (lf 98965106720820) (lf 7231952435987167510576) (lf 14429905047)) (node (lf 1515577) (lf 125351037042728) (lf 1515577) (lf 1515577)) (node (lf 1549304248486510676) (lf 1117010363385823304) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16510599358) (lf 7453340364479616499720) (lf 16510599358) (lf 16510599358))) (node (node (lf 29140078370853) (lf 128652189450304) (lf 8191327255104513048646) (lf 29140078370853)) (node (lf 46734412161093) (lf 8634058105779951190060) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 9150639029324633423974) (lf 15504023779) (lf 15504023779)) (node (lf 3375405) (lf 8191147079233580695564) (lf 3375405) (lf 3375405)))) (node (node (node (lf 872488965) (lf 3424613) (lf 7305739397988488773654) (lf 872488965)) (node (lf 24741897609229) (lf 131948911853596) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104516) (lf 8633995060882726027318) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136355080093924) (lf 1103509463866605616) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433739) (lf 136348770959388) (lf 7674737337554715590692) (lf 1433739)) (node (lf 12148170915) (lf 819749693805658152) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 1080976068271767616) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 7305604282303086018568) (lf 2007267) (lf 2007267))) (node (node (lf 12416360585) (lf 1116991672695062580) (lf 8191246178216592326704) (lf 12416360585)) (node (lf 136351858475188) (lf 1026940568519524392) (lf 136351858475188) (lf 136351858475188)) (node (lf 1558297154224275482) (lf 8043735291414593568844) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 8560226073697495678984) (lf 3293449) (lf 3293449))) (node (node (lf 1026919682161262724) (lf 125353654517832) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 954875284410613892) (lf 9150404814656219037748) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603336999258325028) (lf 1103509461182251016) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359031) (lf 7969930265536739541004) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 7305649328194964455450) (lf 13221601413)) (node (lf 103915728511117) (lf 1035926877187244060) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 8855491097756464660534) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726117) (lf 1103496271203270726) (lf 15906726117) (lf 15906726117))) (node (node (lf 10134659219) (lf 116553870016523) (lf 7305739406784581795878) (lf 10134659219)) (node (lf 101716973740181) (lf 1026919677798285352) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1035947767908483136) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147479) (lf 6494001586253917896712) (lf 8121147479) (lf 8121147479))) (node (node (lf 102264984453258) (lf 1116992772475125814) (lf 7674737348549831868472) (lf 102264984453258)) (node (lf 855787295844155546) (lf 8043591158634331406380) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853197) (lf 9150566961834990714964) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 8191020978444014092300) (lf 3162391) (lf 3162391))) (node (node (lf 1035927981061849222) (lf 1117004866834595916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575865442438) (lf 1026919677798449204) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13208400238713586335814) (lf 1103466581033435156) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3227973) (lf 7231916391796985692180) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 7674737332057157451802) (lf 79791760605864921497911300)) (node (lf 11879702699) (lf 117653516058652) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 981886979388538938) (lf 14027448523) (lf 14027448523)) (node (lf 16175128751) (lf 7010393326728413020168) (lf 16175128751) (lf 16175128751))) (node (node (lf 12147925139) (lf 94562832187403) (lf 8560181054193896308774) (lf 12147925139)) (node (lf 30239992635415) (lf 1053944574500093992) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 1026932871938015304) (lf 122610110881991) (lf 122610110881991)) (node (lf 66527500640313) (lf 7231916385199915925512) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2617548835) (lf 112155286831115) (lf 7969930293024530235454) (lf 2617548835)) (node (lf 35738356228145) (lf 1035922479140831276) (lf 35738356228145) (lf 35738356228145)) (node (lf 14967087321) (lf 9150639020528540401750) (lf 14967087321) (lf 14967087321)) (node (lf 3522845) (lf 6494001588452941152268) (lf 3522845) (lf 3522845))) (node (node (lf 31338833158153) (lf 1026938372113596502) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166948361) (lf 8412697181293080428596) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 1103500666028621846) (lf 15503777959) (lf 15503777959)) (node (lf 3490125) (lf 7674737328758622568468) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 8560199058696801173524) (lf 155653)) (node (lf 57727649128457) (lf 1117010363385823243) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745161) (lf 9150611980239078457396) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 1103496268250480666) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 106507) (lf 112159246352395) (lf 8191327230915257237530) (lf 106507)) (node (lf 12819226795) (lf 131948912050204) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 1116994970222919738) (lf 14966972619) (lf 14966972619)) (node (lf 15772475567) (lf 7969624018563054534664) (lf 15772475567) (lf 15772475567))) (node (node (lf 14295670933) (lf 963864887586111532) (lf 8560289140584953397286) (lf 14295670933)) (node (lf 105015777091735) (lf 116553870213160) (lf 105015777091735) (lf 105015777091735)) (node (lf 8191327264458147414166) (lf 963886874261880904) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531563521802424) (lf 8560081958509419560968) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013838499) (lf 117656804573248) (lf 8560181070686570725444) (lf 12013838499)) (node (lf 13356277955) (lf 1080958476085690412) (lf 13356277955) (lf 13356277955)) (node (lf 1827025) (lf 9150612001129799385178) (lf 1827025) (lf 1827025)) (node (lf 3227943) (lf 8560036924712169029644) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3473755) (lf 7305658333195195957270) (lf 1204359)) (node (lf 102815948431523) (lf 1117019160754192486) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314768067) (lf 1053942375476887606) (lf 129207314768067) (lf 129207314768067)) (node (lf 66528037642281) (lf 1103483075184492586) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552835717) (lf 117656804573212) (lf 8560081973902582349860) (lf 112711552835717)) (node (lf 131953275027628) (lf 1117010363385823260) (lf 131953275027628) (lf 131953275027628)) (node (lf 131955422773452) (lf 119852807815232) (lf 131955422773452) (lf 131955422773452)) (node (lf 132507057856689) (lf 7010438362724686807048) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416376981) (lf 98965375221812) (lf 8560118009296671146032) (lf 12416376981)) (node (lf 66524816023607) (lf 954875276826345512) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564384981) (lf 1117012562409111624) (lf 14564384981) (lf 14564384981)) (node (lf 3187075) (lf 7674728314962298044424) (lf 3187075) (lf 3187075))) (node (node (lf 88255274378863047984037892) (lf 136348770959424) (lf 8191327260602071187536) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 9150620983040286703660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 1103464381204840456) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 7674674273965792755724) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 8560145016600784257046) (lf 2483134469)) (node (lf 1351104630041640972) (lf 94562832187420) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121510062301387) (lf 8043744286519220420662) (lf 121510062301387) (lf 121510062301387)) (node (lf 199018786078794) (lf 1103496270263746616) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 113261375733894) (lf 98965375057960) (lf 7969930278730879074340) (lf 113261375733894)) (node (lf 12550824099) (lf 981879282806915112) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 1035944469373550656) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023603) (lf 6272631650169745866760) (lf 2023603) (lf 2023603))) (node (node (lf 1777849) (lf 100064886784054) (lf 8560226095687728234544) (lf 1777849)) (node (lf 1414164371814629402) (lf 1035953265466703912) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 121510733373595) (lf 9150548943038434689100) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 6051198665889813790732) (lf 3293453) (lf 3293453))) (node (node (lf 56628003282983) (lf 131950455947336) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 954862082686713908) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 1103473177566429196) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391803) (lf 7969669061156398088212) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 3473779) (lf 7305703371390492999706) (lf 73735)) (node (lf 8707655931444491223180) (lf 918834384642424860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 954865381221597242) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177901) (lf 1103509465611436106) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 125353654517800) (lf 8560118003799113007142) (lf 12013723795)) (node (lf 103915996881045) (lf 837769590141796392) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834291348) (lf 1053967664244621376) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2040055) (lf 7453232278088559411208) (lf 2040055) (lf 2040055))) (node (node (lf 156132597514260) (lf 954865381221548043) (lf 8560199078488010473528) (lf 156132597514260)) (node (lf 12685058221) (lf 7896026213243641315372) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 9150639019429028773972) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 8559964867118130970636) (lf 3326231) (lf 3326231))) (node (node (lf 22542605918217) (lf 981901276059746388) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 8043699249423435006004) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643239) (lf 1103486372243030036) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260743) (lf 8560081965106489327636) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3473749) (lf 8191327227616722354196) (lf 286731)) (node (lf 89464347826477860678565896) (lf 1080983764853276683) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 58829979623499) (lf 9150639001836842729524) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243913) (lf 1103489671851704356) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1155211) (lf 9060024348) (lf 7969741127546529169444) (lf 1155211)) (node (lf 1564847) (lf 125351037042716) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 8412679170193105797178) (lf 1827023) (lf 1827023)) (node (lf 1892527) (lf 6493920521460625080328) (lf 1892527) (lf 1892527))) (node (node (lf 10256632915856606773254) (lf 1053936877918584843) (lf 8560081977201117233194) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 126450682822696) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1053958868151468104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1941725) (lf 7453313342881852227592) (lf 1941725) (lf 1941725))) (node (node (lf 15235080355) (lf 125353386082368) (lf 8191327254005001420868) (lf 15235080355)) (node (lf 13624729795) (lf 8634031084182186917932) (lf 13624729795) (lf 13624729795)) (node (lf 1777873) (lf 8855491117547673960538) (lf 1777873) (lf 1777873)) (node (lf 3408169) (lf 7969759128750899150860) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335435) (lf 3244383) (lf 8560054944608236683286) (lf 1335435)) (node (lf 6862972516324592599178) (lf 1117024658312331376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058123378647646346) (lf 954863182198407222) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506789404901) (lf 1103500667370799146) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 112161729912970) (lf 128651921014812) (lf 8560118002699601379364) (lf 112161729912970)) (node (lf 1466419) (lf 1053967664244621340) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 131948912115776) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 7969669054559328321544) (lf 974931) (lf 974931))) (node (node (lf 1777815) (lf 981883680853491723) (lf 8191210149419573297200) (lf 1777815)) (node (lf 66524279119913) (lf 1026937269984591912) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885013) (lf 1117018059967332424) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 7674737322161552801800) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499013) (lf 116553870278667) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311491) (lf 819754093060210740) (lf 125907840311491) (lf 125907840311491)) (node (lf 8634112179769926238370) (lf 1103478674856214536) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326257) (lf 8560172032700990390284) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 7674737329858134196246) (lf 4630814725)) (node (lf 103915460059301) (lf 1035922479140667420) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871749) (lf 8412697182392592056374) (lf 130305886871749) (lf 130305886871749)) (node (lf 1630361895557480490) (lf 1103500668712976446) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473609) (lf 9060220968) (lf 6789194543922755797030) (lf 3288473609)) (node (lf 31339638464533) (lf 819754091852234792) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531270608053633044) (lf 981902372551442496) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1108019663920054450) (lf 7305649318299359805448) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 32437673631771) (lf 963870384875814966) (lf 8560145035292481929272) (lf 32437673631771)) (node (lf 105016045559963) (lf 1117019159478976552) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 9150611993433217990732) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 6789068428839538032652) (lf 3244303) (lf 3244303))) (node (node (lf 88859811120685952419553286) (lf 136347495497739) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821732469624815622) (lf 1035926877187342388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229124) (lf 1103489670241091596) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522875) (lf 6494001592850987663380) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122439) (lf 3375481) (lf 7305739400187512029210) (lf 1122439)) (node (lf 1433647) (lf 1116992771199516700) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1035930175722225722) (lf 1695823) (lf 1695823)) (node (lf 8855504637150434525356) (lf 1103509466953613406) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7748434236364146507923) (lf 131950724382760) (lf 7453367402570055188518) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 963870381587218472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775720983) (lf 1080990361923141696) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023655) (lf 8560036922513145774088) (lf 2023655) (lf 2023655))) (node (node (lf 2080595991) (lf 1053944576715079738) (lf 8191327247407931654200) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 9150422824656682041388) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913148743045081579550) (lf 8855419057754612645974) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277083) (lf 7453178237092054122508) (lf 3277083) (lf 3277083))) (node (node (lf 57727649128487) (lf 1053958868151468043) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745223) (lf 8412670159695316156468) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805324288199) (lf 1103496267847827476) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162443) (lf 7969822183543728963604) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548899) (lf 3178841) (lf 8191048005539336503318) (lf 548899)) (node (lf 58827831861283) (lf 1117012563684425818) (lf 58827831861283) (lf 58827831861283)) (node (lf 113813212455107) (lf 9150422830154240180278) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273269289) (lf 1103509463061299236) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1155085) (lf 100059182235659) (lf 7969759141945038684196) (lf 1155085)) (node (lf 62126769446957) (lf 136347495497756) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396576851988690042896) (lf 8486529196882861523002) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7584161841) (lf 7674512142180183867400) (lf 7584161841) (lf 7584161841))) (node (node (lf 84023517546408279781031942) (lf 1116987274916986924) (lf 7969885246033140170794) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 112155286896680) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882121) (lf 1026938369496236104) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023647) (lf 8560117987306438590472) (lf 2023647) (lf 2023647))) (node (node (lf 1351717) (lf 126453166161984) (lf 8560199086184591867974) (lf 1351717)) (node (lf 15235375299) (lf 8855401020266358947884) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 9150621013826612281444) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 7453277316283856453644) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3514795) (lf 8191147084731138834454) (lf 1597603)) (node (lf 1417261) (lf 4295295004) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1080963973643829302) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664621465828) (lf 1103490772168654896) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 647199) (lf 131950724382748) (lf 7969876235535350530084) (lf 647199)) (node (lf 3959873587) (lf 1117021358502264860) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 1026932871938015296) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 6125012661583527231496) (lf 679987) (lf 679987))) (node (node (lf 1220745) (lf 1053941275965161483) (lf 7453376415266868084784) (lf 1220745)) (node (lf 136901614297269) (lf 1035945568885194792) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 1080992560946430024) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 7674755336560062316552) (lf 3211529) (lf 3211529))) (node (node (lf 810742502000967812) (lf 119856096297032) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840311429) (lf 8412535051706494795828) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339076) (lf 1103496267042521096) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473717) (lf 8191246158425383026700) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 8191327228716233981974) (lf 13221568645)) (node (lf 103915728511141) (lf 98960341893148) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 8634103147273783115830) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 1103500669115629636) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 9328721960) (lf 8560081975002093977638) (lf 1543675923)) (node (lf 1387137825643986964) (lf 954862082686615592) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112149942421) (lf 1080981565829988416) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007221) (lf 8191093033839028895752) (lf 2007221) (lf 2007221))) (node (node (lf 85232590831888008332066826) (lf 1053942377691824182) (lf 7969876246530466807864) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 6715425585324827770924) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 9150666036628746534988) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178773) (lf 7453151215494289850380) (lf 3178773) (lf 3178773))) (node (node (lf 127005875364007) (lf 1026932871938015243) (lf 127005875364007) (lf 127005875364007)) (node (lf 963883583311200390) (lf 918833285130944564) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9003074085041038983332) (lf 1103500665357533196) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 7969741118750436147220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3506553) (lf 8191210137324945391642) (lf 1122313)) (node (lf 3154468903) (lf 4832362524) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 918836583665827898) (lf 5302214727) (lf 5302214727)) (node (lf 16175161519) (lf 6272523563778688778248) (lf 16175161519) (lf 16175161519))) (node (node (lf 10182836931262867980292) (lf 819749693805658123) (lf 7674737338654227218470) (lf 10182836931262867980292)) (node (lf 34638441930791) (lf 1080963973643681832) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641372183) (lf 1117024657037197376) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 8560054936911655288840) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596055) (lf 9060286528) (lf 7674728344649111994430) (lf 6375596055)) (node (lf 12819325103) (lf 963864884029161516) (lf 12819325103) (lf 12819325103)) (node (lf 1827031) (lf 8634112172065223917654) (lf 1827031) (lf 1827031)) (node (lf 3440925) (lf 7453223273088327909388) (lf 3440925) (lf 3440925))) (node (node (lf 31339370061861) (lf 1117009263874179083) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874309) (lf 8043744285419708792884) (lf 57729796874309) (lf 57729796874309)) (node (lf 127008828350631) (lf 1103483073842315286) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 7674728321559367811092) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 7305649325995941199894) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 1080989262411497483) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206375243971) (lf 963870381587300406) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738633) (lf 1103496269055787046) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000833945388945089052676) (lf 9328656412) (lf 7305703376888051138596) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 1035944469373550620) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448525) (lf 9150666026733141884986) (lf 14027448525) (lf 14027448525)) (node (lf 16175145169) (lf 6051207670890045292552) (lf 16175145169) (lf 16175145169))) (node (node (lf 118209782145171) (lf 98960341893131) (lf 7305739412282139934768) (lf 118209782145171)) (node (lf 35737953558581) (lf 126450682888232) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900403601495457864) (lf 1026940568519524424) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 991345) (lf 7674701293364533772296) (lf 991345) (lf 991345))) (node (node (lf 55528357437477) (lf 131950455947328) (lf 8560262136579375169606) (lf 55528357437477)) (node (lf 55530505183301) (lf 8855419034664868462636) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772459235) (lf 9150666050922397696102) (lf 15772459235) (lf 15772459235)) (node (lf 3391789) (lf 8560081960708442816524) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 7674674279463350894614) (lf 1409359877)) (node (lf 26941055082509) (lf 136347495235612) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920104460) (lf 9150503894947532996662) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136355549880550) (lf 1103486374658949176) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1695883) (lf 94560953106443) (lf 7969885242734605287460) (lf 1695883)) (node (lf 12148170899) (lf 94562295316520) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1117004865827602496) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 7674539163777948139528) (lf 2007251) (lf 2007251))) (node (node (lf 14563844233) (lf 1116991672963498036) (lf 8560181059691454447664) (lf 14563844233)) (node (lf 1531963) (lf 1035947767908483112) (lf 1531963) (lf 1531963)) (node (lf 1558297154224209946) (lf 8634031101774372962380) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326217) (lf 8191327221019652587528) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113556504708) (lf 126452897726536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 837768491032854580) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1603338648727093284) (lf 1103463281961631756) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408183) (lf 8191327223218675843084) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 6789149501329412243482) (lf 11074183301)) (node (lf 103915460010125) (lf 1053941275965161500) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 9150639002936354357302) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 1103500669249847366) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403094675) (lf 117656804573224) (lf 7453313359374526644262) (lf 10403094675)) (node (lf 103915996995749) (lf 1035926877187244072) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406084) (lf 1053962166686400576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 6789149491433807593480) (lf 8121147447) (lf 8121147447))) (node (node (lf 119857170497674) (lf 102258876825611) (lf 7969885253729721565240) (lf 119857170497674)) (node (lf 846779546229620890) (lf 8633886968994110799916) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810645) (lf 8634103163766457532500) (lf 1810645) (lf 1810645)) (node (lf 3211543) (lf 8559955859918876213260) (lf 3211543) (lf 3211543))) (node (node (lf 1035927981531652230) (lf 1117004865827602443) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466157489704943750) (lf 1035926877187407924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400238713586335782) (lf 1103472078591655956) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3342661) (lf 7305703368091958116372) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 7969885237237047148570) (lf 9740205152082650513412)) (node (lf 11879702695) (lf 119852807749660) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 1026922976333332538) (lf 14027448519) (lf 14027448519)) (node (lf 1974479) (lf 7231754255613330292744) (lf 1974479) (lf 1974479))) (node (node (lf 14295408787) (lf 94567328710700) (lf 7674755353052736733222) (lf 14295408787)) (node (lf 34638307581975) (lf 1080966172666970152) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1035940071326974024) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543862660726840) (lf 7305703361494888349704) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2885984291) (lf 112159514787904) (lf 7453376426261984362564) (lf 2885984291)) (node (lf 1597507) (lf 1053936877918748716) (lf 1597507) (lf 1597507)) (node (lf 14967087313) (lf 9150666042126304673878) (lf 14967087313) (lf 14967087313)) (node (lf 3178789) (lf 6789149493632830849036) (lf 3178789) (lf 3178789))) (node (node (lf 57728185999397) (lf 1035945571099918422) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 8486484157588052852788) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805189808295) (lf 1103509462121775126) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539277) (lf 7969885233938512265236) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 7969930269934786052116) (lf 286725)) (node (lf 57728185999369) (lf 1117010364661170262) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 8634112153373526245428) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731273498697) (lf 1103473179177041956) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 221195) (lf 117656804573195) (lf 6494001601647080685604) (lf 221195)) (node (lf 1433771) (lf 136347495432220) (lf 1433771) (lf 1433771)) (node (lf 1695947) (lf 9150503897146556252218) (lf 1695947) (lf 1695947)) (node (lf 1925327) (lf 8190984947447971807240) (lf 1925327) (lf 1925327))) (node (node (lf 117110136283269) (lf 1026915282100977708) (lf 6789194546121779052586) (lf 117110136283269)) (node (lf 101717107859607) (lf 117653516058664) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 981901273039798344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007277) (lf 7010591485112017682440) (lf 2007277) (lf 2007277))) (node (node (lf 15235063971) (lf 117657073008704) (lf 8560199085085080240196) (lf 15235063971)) (node (lf 13624713411) (lf 1116987273641525292) (lf 13624713411) (lf 13624713411)) (node (lf 14832836817) (lf 8634112174264247173210) (lf 14832836817) (lf 14832836817)) (node (lf 3260711) (lf 6494019602851450667020) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3490139) (lf 7969741119849947774998) (lf 1335431)) (node (lf 129204227498147) (lf 1080992560946429963) (lf 129204227498147) (lf 129204227498147)) (node (lf 8043708269824413548682) (lf 1080963973643763766) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129453998121) (lf 1103489672254357546) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 94567463469188) (lf 117657073008668) (lf 7231952429390097743908) (lf 94567463469188)) (node (lf 131953275027628) (lf 1080983764853276700) (lf 131953275027628) (lf 131953275027628)) (node (lf 1728595) (lf 125351037042752) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 7231799291609604079624) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563860629) (lf 918833285130780683) (lf 7231979457584931782704) (lf 14563860629)) (node (lf 66524279136297) (lf 1026932871938015272) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885015) (lf 1035953265466703944) (lf 16711885015) (lf 16711885015)) (node (lf 3195139) (lf 7969876220142187741192) (lf 3195139) (lf 3195139))) (node (node (lf 99517413499043) (lf 112155286896651) (lf 8560262142076933308496) (lf 99517413499043)) (node (lf 97926681115943859833552900) (lf 9150638997438796218412) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504007331) (lf 1103472077786349576) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 7969822179145682452492) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 7305793441184017317910) (lf 4630618117)) (node (lf 1351106279510409228) (lf 918828887084204060) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323595) (lf 8412679167994082541622) (lf 130306155323595) (lf 130306155323595)) (node (lf 199018786078762) (lf 1103500668310323256) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 1140957193) (lf 100059182333963) (lf 8191327236412815376420) (lf 1140957193)) (node (lf 12550824083) (lf 1035922479140667432) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 1053958868151468096) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 6493992579054663139336) (lf 1859795) (lf 1859795))) (node (node (lf 14564139145) (lf 100064618414134) (lf 8191327243009885143088) (lf 14564139145)) (node (lf 1414162721943142426) (lf 1080989262411497512) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066955) (lf 8486484170782192386124) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 6124985642184786214924) (lf 3326221) (lf 3326221))) (node (node (lf 56628540153895) (lf 131948912115723) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687899719) (lf 963869282075672628) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132901) (lf 1103475376589717516) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440955) (lf 8559964871516177481748) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3506547) (lf 7969786158045244817434) (lf 188423)) (node (lf 8707709976289488486540) (lf 954863182198259740) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 963872580610555962) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 1103500669920936016) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 126452897726504) (lf 7305766428382346068006) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 100059853537320) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1080989262411497536) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 7674593206973476683784) (lf 16712130791) (lf 16712130791))) (node (node (lf 156132597514252) (lf 963872583899070522) (lf 7969930289725995352120) (lf 156132597514252)) (node (lf 103916332548268) (lf 8043600165833586163756) (lf 103916332548268) (lf 103916332548268)) (node (lf 12913148743045081579550) (lf 9150666041026793046100) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162395) (lf 6125012663782550487052) (lf 3162395) (lf 3162395))) (node (node (lf 57727112241189) (lf 981901273039798283) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852103) (lf 8633995059783214399540) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 1103489670777962516) (lf 16577798375) (lf 16577798375)) (node (lf 3293511) (lf 7305739396888977145876) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 8560262109091584475156) (lf 548875)) (node (lf 1400875) (lf 1080983766665396314) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 9150666023434607001652) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243881) (lf 1103490771363348516) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1269899) (lf 2684583947) (lf 8560036937906308562980) (lf 1269899)) (node (lf 1450033) (lf 126450682888220) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 9150548933142830039098) (lf 1712209) (lf 1712209)) (node (lf 1080992568866095278) (lf 6789068426640514777096) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 10256777031044682629126) (lf 1080958476085461003) (lf 7969822195638356869162) (lf 10256777031044682629126)) (node (lf 7010591510958326464662) (lf 128649974513704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1080980466318344264) (lf 1777753) (lf 1777753)) (node (lf 1941693) (lf 7674674271766769500168) (lf 1941693) (lf 1941693))) (node (node (lf 12013887651) (lf 125351036977163) (lf 8560262135479863541828) (lf 12013887651)) (node (lf 14161600707) (lf 9150539918246993887276) (lf 14161600707) (lf 14161600707)) (node (lf 122060556402896) (lf 9150639022727563657306) (lf 122060556402896) (lf 122060556402896)) (node (lf 3457321) (lf 8560054939110678544396) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597579) (lf 3277151) (lf 6789194535126662774806) (lf 1597579)) (node (lf 8633859947400709554314) (lf 94560953106460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 981884780365283382) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835916005) (lf 1103509463463952426) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 253969) (lf 128649974218763) (lf 7305766427282834440228) (lf 253969)) (node (lf 3691421747) (lf 1117018059967332380) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 136347495497792) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 8191029983444245594120) (lf 974899) (lf 974899))) (node (node (lf 12416376969) (lf 981883684142137396) (lf 7305793455477668479024) (lf 12416376969)) (node (lf 66524816023593) (lf 1080980466318344232) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777877) (lf 1053968763756265544) (lf 1777877) (lf 1777877)) (node (lf 3547567) (lf 7969885227341442498568) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 116557561364552) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 7822239241346715402292) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 1103483072902791176) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 7453376395475658784780) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3359083) (lf 7969885235038023893014) (lf 9463472261)) (node (lf 95119232770189) (lf 1053936877918584860) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 8855419040162426601526) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 1103490773510832196) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435957257) (lf 4295294987) (lf 7010555472807673069606) (lf 5435957257)) (node (lf 1387139475112869924) (lf 98960341893160) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522401300) (lf 1026938369496236096) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2040053) (lf 7453223270889304653832) (lf 2040053) (lf 2040053))) (node (node (lf 32437539397651) (lf 981884780365135883) (lf 7305793459875714990136) (lf 32437539397651)) (node (lf 105015911276715) (lf 1080992560946429992) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867210) (lf 8634112166567665778764) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 7010429357724455305228) (lf 3260687) (lf 3260687))) (node (node (lf 88859811120685952352403462) (lf 136348770959432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 1053941275965259828) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041039229092) (lf 1103490769752735756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211583) (lf 6789149498030877360148) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1237127) (lf 3408249) (lf 7969822186842263846938) (lf 1237127)) (node (lf 3288719403) (lf 102258876825628) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1053944574500143162) (lf 5436465227) (lf 5436465227)) (node (lf 16175161575) (lf 5460866824533992112136) (lf 16175161575) (lf 16175161575))) (node (node (lf 1220629) (lf 136348502523944) (lf 7674728331454972461094) (lf 1220629)) (node (lf 9002857885867424645268) (lf 981884780365135912) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1117019159478976576) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023639) (lf 6494019600652427411464) (lf 2023639) (lf 2023639))) (node (node (lf 4228112411) (lf 1080966172666970123) (lf 8560262128882793775160) (lf 4228112411)) (node (lf 11732417495893667069982) (lf 94562832351276) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070935) (lf 9150566962934502342742) (lf 14967070935) (lf 14967070935)) (node (lf 3293467) (lf 8559982881516640485388) (lf 3293467) (lf 3293467))) (node (node (lf 31338833174537) (lf 1080980467862077524) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964745) (lf 8486457135990288580660) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608413863) (lf 1103500665894404116) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195211) (lf 8560117993903508357140) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 6125057705276382412822) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 1035953267949748324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 100060390490166) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642341) (lf 1103478676869480486) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42333143932933) (lf 102258473926667) (lf 8560054952304818077732) (lf 42333143932933)) (node (lf 62126769446953) (lf 1053954470104891420) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553901283135817486237712) (lf 9150611983537613340730) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 7969660047360073564168) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159251) (lf 819754091852234763) (lf 8191327239711350259754) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 116553870278696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 1035945568885194824) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023615) (lf 7231979435594699227144) (lf 2023615) (lf 2023615))) (node (node (lf 55528088969251) (lf 128651921014848) (lf 7969930297422576746566) (lf 55528088969251)) (node (lf 1613893) (lf 9150548925446248644652) (lf 1613893) (lf 1613893)) (node (lf 6778806339) (lf 9150639028225121796196) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 7674638245168773726220) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 8560081966206000955414) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 4832165916) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1116992771199664182) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465828) (lf 1103496269726875696) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 647215) (lf 136348502523932) (lf 8560172045895129923620) (lf 647215)) (node (lf 12282405043) (lf 1117024657037197340) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 1035940071326974016) (lf 14698602707) (lf 14698602707)) (node (lf 1666396739890462770) (lf 6789095448238279049224) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1515669) (lf 1053941278180196404) (lf 7674737344151785357360) (lf 1515669)) (node (lf 16711622839) (lf 1080981565829988392) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 1117021358502264904) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 7969903241739952013320) (lf 3227913) (lf 3227913))) (node (node (lf 1026919682631049378) (lf 125353386082376) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377182341) (lf 8486322028001467220020) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339044) (lf 1103500665089097736) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3506485) (lf 7969903243938975268876) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3506539) (lf 8560262110191096102934) (lf 10000375941)) (node (lf 97318390243469) (lf 954862082686615580) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 9150611981338590085174) (lf 114912724033677) (lf 114912724033677)) (node (lf 1062978719843958954) (lf 1103503967650562116) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1812111379) (lf 112155286634507) (lf 7010591501604692099110) (lf 1812111379)) (node (lf 1387139475112755220) (lf 963869282075574312) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510599237829) (lf 1117010363385823296) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023543) (lf 8560027915313891016712) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 1080963973643681803) (lf 8560172056890246201400) (lf 85232590957989897410068490)) (node (lf 855787295844221098) (lf 810742495222071340) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810651) (lf 9150548947436481200212) (lf 1810651) (lf 1810651)) (node (lf 3195157) (lf 7674512144379207122956) (lf 3195157) (lf 3195157))) (node (node (lf 819750800901554310) (lf 1053954470104891403) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035941177349128326) (lf 954862082686779444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 1103509461450686476) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 8560036929110215540756) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 7305793443383040573466) (lf 9740061023700435124228)) (node (lf 4228243499) (lf 112155286831132) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 954865381221662778) (lf 6375989323) (lf 6375989323)) (node (lf 1974503) (lf 6493884492663606050824) (lf 1974503) (lf 1974503))) (node (node (lf 10182981046450943836164) (lf 94562295316491) (lf 7969885243834116915238) (lf 10182981046450943836164)) (node (lf 34638441930775) (lf 1116992771199516712) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151174) (lf 954875276826345544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 6789194527430081380360) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375858207) (lf 4832362507) (lf 7674737351848366751806) (lf 6375858207)) (node (lf 12819292335) (lf 981879282807078956) (lf 12819292335) (lf 12819292335)) (node (lf 1827023) (lf 8855473100950141190230) (lf 1827023) (lf 1827023)) (node (lf 3473693) (lf 7969732107153134878732) (lf 3473693) (lf 3473693))) (node (node (lf 26940786647049) (lf 1117009265149542484) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 8486466143189543338036) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1103489670912180246) (lf 16577781959) (lf 16577781959)) (node (lf 3440973) (lf 7969876226739257507860) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 7969732112650693017622) (lf 1335429)) (node (lf 96218878664867) (lf 1117018059967332363) (lf 96218878664867) (lf 96218878664867)) (node (lf 129207314784459) (lf 981884780365217846) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500738601) (lf 1103500667102363686) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81000834017446539126980612) (lf 9328721948) (lf 7453277329477995986980) (lf 81000834017446539126980612)) (node (lf 91882494649641645491159056) (lf 1053958868151468060) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132505178595533) (lf 112155286896704) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175145137) (lf 6124994647185017716744) (lf 16175145137) (lf 16175145137))) (node (node (lf 963870385950048390) (lf 98965375156276) (lf 7453313364872084783152) (lf 963870385950048390)) (node (lf 31339772813353) (lf 128649974579240) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549304248486510664) (lf 1035947767908483144) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 991297) (lf 7969849198544423469064) (lf 991297) (lf 991297))) (node (node (lf 55528894308389) (lf 131948912050187) (lf 8560289158177139441734) (lf 55528894308389)) (node (lf 55531042054213) (lf 9150566939844758159404) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 9150666053121420951658) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 7231952416195958210572) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 7969822184643240591382) (lf 2483101701)) (node (lf 11068262641749675245580) (lf 810742494416699420) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495237412451287052) (lf 8043735279319965663286) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136355549880548) (lf 1103489673193881656) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1433735) (lf 94567328481320) (lf 8191246171619522560036) (lf 1433735)) (node (lf 12550856883) (lf 918828887084204072) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 963886874261880896) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 7969687068957837836296) (lf 2007219) (lf 2007219))) (node (node (lf 14564139157) (lf 837769595577647158) (lf 7674755358550294872112) (lf 14564139157)) (node (lf 34638576115755) (lf 1053962166686400552) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558295504352788506) (lf 8855392030659290234956) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 8560262102494514708488) (lf 3178765) (lf 3178765))) (node (node (lf 1026919682631049348) (lf 126453166161992) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026937276495052932) (lf 8855274923874838855732) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108474425541) (lf 1103464381473275916) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522871) (lf 8560262104693537964044) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 7305658335394219212826) (lf 13221666949)) (node (lf 130303739076749) (lf 1116991671687872540) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 9150666024534118629430) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 1103503967784779846) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 117657073008680) (lf 7674674288259443916838) (lf 12013707411)) (node (lf 99517816152213) (lf 1053941275965161512) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 1080983764853276736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 7010510420318724866056) (lf 7986798679) (lf 7986798679))) (node (node (lf 119859250946186) (lf 102263910039610) (lf 8191246182614638837816) (lf 119859250946186)) (node (lf 855786745484361882) (lf 9150395803058917769260) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810637) (lf 9150611997831264501844) (lf 1810637) (lf 1810637)) (node (lf 3227927) (lf 7305586270103599759372) (lf 3227927) (lf 3227927))) (node (node (lf 8486322024707295297670) (lf 1117004867103031372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 1053941275965325364) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214755541699262988326) (lf 1103473178103300116) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162439) (lf 7674638249566820237332) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205152083120300038) (lf 3383707) (lf 8560181047596826542106) (lf 9740205152083120300038)) (node (lf 12819243183) (lf 125351036977180) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 1035930175722291258) (lf 14966989007) (lf 14966989007)) (node (lf 1974447) (lf 7305541231908302716936) (lf 1974447) (lf 1974447))) (node (node (lf 117110136283283) (lf 918828887084204043) (lf 8560199068592405823526) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 1116994970222805032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 1053954470104891464) (lf 122609976533143) (lf 122609976533143)) (node (lf 136904835801273) (lf 7674638242969750470664) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2886000675) (lf 116557292929088) (lf 7674737355146901635140) (lf 2886000675)) (node (lf 4765294659) (lf 1080958476085624876) (lf 4765294659) (lf 4765294659)) (node (lf 1827037) (lf 8486529214475047567450) (lf 1827037) (lf 1827037)) (node (lf 3195173) (lf 7305658327697637818380) (lf 3195173) (lf 3195173))) (node (node (lf 57727112224777) (lf 1053959967663112203) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333810761) (lf 8855419039062914973748) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076843046387410583718) (lf 1103472078994309146) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178833) (lf 8191246162823429537812) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 8191291198819703324692) (lf 548869)) (node (lf 89464347826477860678582308) (lf 1026940571136852058) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1663051) (lf 9150620987438333214772) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 1103478676735262756) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 352267) (lf 126452897726475) (lf 6789149506826970382372) (lf 352267)) (node (lf 12819226791) (lf 112155286896668) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 8855392020763685584954) (lf 14966972615) (lf 14966972615)) (node (lf 1925295) (lf 5534689829625983565832) (lf 1925295) (lf 1925295))) (node (node (lf 954862087049461892) (lf 1026915279751708683) (lf 7305703380186586021930) (lf 954862087049461892)) (node (lf 100617327796375) (lf 119852807749672) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 1026937269984591944) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007261) (lf 7231952413996934955016) (lf 2007261) (lf 2007261))) (node (node (lf 11476983971) (lf 119852807749643) (lf 7969930296323065118788) (lf 11476983971)) (node (lf 14161584323) (lf 9150503889449974857772) (lf 14161584323) (lf 14161584323)) (node (lf 1810649) (lf 8855473103149164445786) (lf 1810649) (lf 1810649)) (node (lf 3309863) (lf 7305676342096147333132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3539291) (lf 8560036930209727168534) (lf 1597575)) (node (lf 129205167038635) (lf 1117021358502264843) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 1116992771199598646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 1103490771766001706) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112159649513604) (lf 119852807454731) (lf 7305739405685070168100) (lf 112159649513604)) (node (lf 16107577518) (lf 1117012562409111580) (lf 16107577518) (lf 16107577518)) (node (lf 5839167571) (lf 126450682888256) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 7305586267904576503816) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237129) (lf 954862082686615563) (lf 7305766433879904206896) (lf 1237129)) (node (lf 35737953542185) (lf 1080976068271767592) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777879) (lf 1053967664244621384) (lf 1777879) (lf 1777879)) (node (lf 3227907) (lf 8560172030501967134728) (lf 3227907) (lf 3227907))) (node (node (lf 125905692565667) (lf 112159514787912) (lf 8560289168072744091736) (lf 125905692565667)) (node (lf 97926681115943860034904068) (lf 9150666019036560490540) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772442819) (lf 1103473177297993736) (lf 15772442819) (lf 15772442819)) (node (lf 3244337) (lf 8560117989505461846028) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 7969876227838769135638) (lf 2483200005)) (node (lf 97318390292645) (lf 954857684640038940) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 8486466144289054965814) (lf 114912724082829) (lf 114912724082829)) (node (lf 199018785882154) (lf 1103503966845255736) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 3288473613) (lf 102258474024971) (lf 6789167522324991524902) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 1053936877918584872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531272257522516036) (lf 1080980466318344256) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859763) (lf 6789140484234552836104) (lf 1859763) (lf 1859763))) (node (node (lf 972878684649324680) (lf 100064886849590) (lf 7305766438277950718008) (lf 972878684649324680)) (node (lf 105016045559987) (lf 1117018059967332392) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245066907) (lf 9150566957436944203852) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 6272559594774731063308) (lf 3162383) (lf 3162383))) (node (node (lf 88858040197222780681601030) (lf 131950724382792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 981883680853590068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 1103478675124649996) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473723) (lf 7969687075554907602964) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3539315) (lf 8191147086930162090010) (lf 319495)) (node (lf 8707709974640019669132) (lf 1026920777309929500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 981886979388473402) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1103509466014089296) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 126453166161960) (lf 8560145025396877279270) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 100060390408232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587159) (lf 1117018059967332416) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130775) (lf 7969741112153366380552) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279038238836817932) (lf 981886979388424203) (lf 8191291218610912624696) (lf 1279038238836817932)) (node (lf 1564735) (lf 8412535047308448284716) (lf 1564735) (lf 1564735)) (node (lf 1576312102422429726) (lf 8412697199984778100822) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3195163) (lf 6272586616372495335436) (lf 3195163) (lf 3195163))) (node (node (lf 31339370061863) (lf 981901276328181844) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729796874311) (lf 9150503893848021368884) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1103490770289606676) (lf 15638257863) (lf 15638257863)) (node (lf 3342663) (lf 7453313349478921994260) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3539285) (lf 7010456384819777716246) (lf 286739)) (node (lf 58827831877675) (lf 1117012563415990362) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 837769591081353270) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755017) (lf 1103496268921569316) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1400971) (lf 94560953008139) (lf 6494019616045590200356) (lf 1400971)) (node (lf 35737416605737) (lf 128649974579228) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843418185) (lf 8855419042361449857082) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 7231790284410349322248) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044238822162438) (lf 1080958477897957420) (lf 8560172049193664806954) (lf 10256777044238822162438)) (node (lf 9076653869361651925158) (lf 131948912050216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 1117009263874179144) (lf 48934106603593) (lf 48934106603593)) (node (lf 1810621) (lf 7969822176946659196936) (lf 1810621) (lf 1810621))) (node (node (lf 15235113123) (lf 125353654517824) (lf 8560289157077627813956) (lf 15235113123)) (node (lf 15235342531) (lf 8043744281021662281772) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 9150666044325327929434) (lf 1859683) (lf 1859683)) (node (lf 3522857) (lf 6789194529629104635916) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7305703369191469744150) (lf 1335443)) (node (lf 8633913990596238000266) (lf 98959536488476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 1026920777310076982) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 1103483075587145776) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 647185) (lf 128652189450268) (lf 7305793448880598712356) (lf 647185)) (node (lf 3959857203) (lf 1053968763756265500) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 954875276826345536) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 8559964864919107715080) (lf 811091) (lf 811091))) (node (node (lf 14563860617) (lf 1026919677798285323) (lf 7674728336952530599984) (lf 14563860617)) (node (lf 11511308769138242404392) (lf 1117009263874179112) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16711885013) (lf 1080990361923141704) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 8191246156226359771144) (lf 3383707) (lf 3383707))) (node (node (lf 125905692565637) (lf 117656804573256) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 7896026217641687826484) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139264581) (lf 1103489669972656136) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391797) (lf 7674737324360576057356) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3391851) (lf 8560181045397803286550) (lf 10000343173)) (node (lf 130303739125925) (lf 1116987273641295900) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849485) (lf 9150566945342316298294) (lf 121509793849485) (lf 121509793849485)) (node (lf 15772442827) (lf 1103492972534120516) (lf 15772442827) (lf 15772442827))) (node (node (lf 5436219409) (lf 9328656424) (lf 7305703377987562766374) (lf 5436219409)) (node (lf 1387139475112869908) (lf 98960878764072) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311307530437) (lf 1035945568885194816) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007269) (lf 7674584199774221926408) (lf 2007269) (lf 2007269))) (node (node (lf 50031738724379) (lf 1026920779927552054) (lf 7453367412465659838520) (lf 50031738724379)) (node (lf 105015911276699) (lf 1117021358502264872) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867162) (lf 9150621000632472748108) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 7231790286609372577804) (lf 3293455) (lf 3293455))) (node (node (lf 100617059360931) (lf 954875276826345483) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821735768159698950) (lf 1080962874132135988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003056068993060733092) (lf 1103492968776024076) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309887) (lf 7231871355800711905300) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 3449251) (lf 8560117997202043240474) (lf 1368199)) (node (lf 3288719399) (lf 1080966172666970140) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 1080966172667019322) (lf 5436465223) (lf 5436465223)) (node (lf 1974507) (lf 6051162634893771505672) (lf 1974507) (lf 1974507))) (node (node (lf 29139004465157) (lf 136348770959400) (lf 7969876236634862157862) (lf 29139004465157)) (node (lf 1499191) (lf 1026920777309929512) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 1080992560946430016) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023607) (lf 7010528434717234380808) (lf 2023607) (lf 2023607))) (node (node (lf 6375596059) (lf 1116994971229945914) (lf 8560289150480558047288) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 918828887084367916) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070927) (lf 8486529212276024311894) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 6272631652368769122316) (lf 3326235) (lf 3326235))) (node (node (lf 57728185999399) (lf 1080980468130512980) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 8634031088580233429044) (lf 57729259986953) (lf 57729259986953)) (node (lf 15504007367) (lf 1103509461987557396) (lf 15504007367) (lf 15504007367)) (node (lf 3342667) (lf 7305793440084505690132) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3227993) (lf 6493992586751244533782) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1053967666190827620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206509478091) (lf 918834384642506806) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454227529) (lf 1103483074916057126) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217805837) (lf 9060220956) (lf 6789194542823244169252) (lf 42334217805837)) (node (lf 62126769446929) (lf 1117004865827602460) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396716465226540220432) (lf 9150620990736868098106) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7583965233) (lf 8191020976244990836744) (lf 7583965233) (lf 7583965233))) (node (node (lf 14429642899) (lf 837768496066019380) (lf 7010591507102250238000) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 119852807815208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549287205854937160) (lf 1080981565829988424) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1827007) (lf 7305766411889671651336) (lf 1827007) (lf 1827007))) (node (node (lf 55528894275619) (lf 128649974513675) (lf 8560226107782356140102) (lf 55528894275619)) (node (lf 55530236715075) (lf 8486484153190006341676) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181492323) (lf 9150666049822886068324) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 7969786150348663422988) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3391845) (lf 7231952421693516349462) (lf 1089541)) (node (lf 26941055131661) (lf 128649974317084) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 8412634131997808754742) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957033582820) (lf 1103500667773452336) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 81605370723245044590002182) (lf 136347495137291) (lf 7453376408669798318116) (lf 81605370723245044590002182)) (node (lf 12550840499) (lf 810742494416699432) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1053954470104891456) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 7010456377123196321800) (lf 2023669) (lf 2023669))) (node (node (lf 1777813) (lf 1080962874132037643) (lf 7969885249331675054128) (lf 1777813)) (node (lf 16711622837) (lf 1117010363385823272) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275530) (lf 1117024657037197384) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 7969930263337716285448) (lf 3260681) (lf 3260681))) (node (node (lf 1026915284114751620) (lf 125351037042699) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276964839618) (lf 8855256909476329340980) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13134550210374361710628) (lf 1103503963624030216) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3522869) (lf 8560199054298754662412) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3539307) (lf 8560289131788860375062) (lf 11074117765)) (node (lf 130304007577765) (lf 1026919677798285340) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 9150620988537844842550) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177963) (lf 1103509465208782916) (lf 16175177963) (lf 16175177963))) (node (node (lf 1812127763) (lf 116557292929064) (lf 7231952430489609371686) (lf 1812127763)) (node (lf 101716973740197) (lf 981883680853491752) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 1026940568519524416) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147495) (lf 6272640657369000624136) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 1116992772206690358) (lf 7453376419664914595896) (lf 120409073868947)) (node (lf 855787295844221082) (lf 7822230229749414133804) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853205) (lf 8855419056655101018196) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 7969660049559096819724) (lf 3227925) (lf 3227925))) (node (node (lf 1035923583015338118) (lf 1080976068271767563) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 981883680853655604) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731273252903) (lf 1103464382010146836) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 6494019607249497178132) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 8560172040397571784730) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 116553870213148) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 963872580610621498) (lf 6375989319) (lf 6375989319)) (node (lf 16175128783) (lf 6789032397843495747592) (lf 16175128783) (lf 16175128783))) (node (node (lf 10182981059645083369476) (lf 94567328645164) (lf 8191246172719034187814) (lf 10182981059645083369476)) (node (lf 31339772698647) (lf 102258876825640) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511405016791359471638) (lf 981896874993221704) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2039929) (lf 7010555456314998652936) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 9328721984) (lf 7969885257028256448574) (lf 1335331)) (node (lf 105015844192430) (lf 1026915279751872556) (lf 105015844192430) (lf 105015844192430)) (node (lf 14967070935) (lf 9150621006130030886998) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 8560027917512914272268) (lf 3490077) (lf 3490077))) (node (node (lf 57727649128485) (lf 981902375571374166) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745221) (lf 9150548929844295155764) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 1103496267982045206) (lf 16577781927) (lf 16577781927)) (node (lf 3457357) (lf 8560172037099036901396) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 6494001593950499291158) (lf 1597573)) (node (lf 102816082665643) (lf 1117018061242564708) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416439491) (lf 1026920777310011446) (lf 120410416439491) (lf 120410416439491)) (node (lf 57731139051561) (lf 1103509463195516966) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 81000834017453136398098442) (lf 116557292929052) (lf 7674638258362913259556) (lf 81000834017453136398098442)) (node (lf 132503030849709) (lf 1117009263874179100) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948559) (lf 116553870278720) (lf 16174948559) (lf 16174948559)) (node (lf 16174948529) (lf 6493929528659879837704) (lf 16174948529) (lf 16174948529))) (node (node (lf 1237141) (lf 98965106786356) (lf 7674674293757002055728) (lf 1237141)) (node (lf 66524279136309) (lf 131948912115752) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384981) (lf 1053962166686400584) (lf 14564384981) (lf 14564384981)) (node (lf 925761) (lf 7305793433487435923464) (lf 925761) (lf 925761))) (node (node (lf 55528894341157) (lf 131950724382784) (lf 8191327257303536304202) (lf 55528894341157)) (node (lf 55531042086981) (lf 8486529189186280128556) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 1103458883646619656) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 7305739392490930634764) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 8560117995003019984918) (lf 4630585349)) (node (lf 1351106279510458404) (lf 819749693805658140) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920055308) (lf 8634031089679745056822) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1925227) (lf 1103490772705525816) (lf 1925227) (lf 1925227))) (node (node (lf 1695879) (lf 98965106622504) (lf 8560181053094384680996) (lf 1695879)) (node (lf 12282388643) (lf 954857684640038952) (lf 12282388643) (lf 12282388643)) (node (lf 8043744303020015894674) (lf 981901273039798336) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 8559982879317617229832) (lf 2023651) (lf 2023651))) (node (node (lf 1515657) (lf 100064618348598) (lf 7969903263730184568880) (lf 1515657)) (node (lf 34638576050203) (lf 1080983764853276712) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350219) (lf 9150539935839179931724) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 5534689831825006821388) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 128649974579211) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 98960878862388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474425509) (lf 1103466580496564236) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277113) (lf 7231799298206673846292) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 8560036932408750424090) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 100059853537308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 102259413745722) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177957) (lf 1103509465343000646) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 119856096297000) (lf 7969822193439333613606) (lf 14161191059)) (node (lf 103916265447589) (lf 1080962874132037672) (lf 103916265447589) (lf 103916265447589)) (node (lf 9002984002601856041108) (lf 1117012562409111616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798647) (lf 7231871349203642138632) (lf 7986798647) (lf 7986798647))) (node (node (lf 981886983751221386) (lf 102263910105146) (lf 8560181064089500958776) (lf 981886983751221386)) (node (lf 12685107381) (lf 819749694476828716) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 8634112170965712289876) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 7453160222693544607756) (lf 3277079) (lf 3277079))) (node (node (lf 26940786663461) (lf 963886877550231636) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964805) (lf 1080962874132201524) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257891) (lf 1103475377126588436) (lf 15638257891) (lf 15638257891)) (node (lf 3211591) (lf 7969786154746709934100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9195012228) (lf 9060024331) (lf 7969903251635556663322) (lf 9195012228)) (node (lf 1450159) (lf 126450682822684) (lf 1450159) (lf 1450159)) (node (lf 1712335) (lf 1053944574500208698) (lf 1712335) (lf 1712335)) (node (lf 1925351) (lf 7453115184498247565320) (lf 1925351) (lf 1925351))) (node (node (lf 12147925125) (lf 954857688062918700) (lf 7969930279830390702118) (lf 12147925125)) (node (lf 93696104703966975552176150) (lf 4832362536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 1080976068271767624) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521933528) (lf 7969786148149640167432) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11208532131) (lf 116553870213131) (lf 7969885260326791331908) (lf 11208532131)) (node (lf 5033730115) (lf 1116987273641459756) (lf 5033730115) (lf 5033730115)) (node (lf 14967054545) (lf 8634103167064992415834) (lf 14967054545) (lf 14967054545)) (node (lf 3162407) (lf 7453232280287582666764) (lf 3162407) (lf 3162407))) (node (node (lf 31339370061833) (lf 1080981567373705302) (lf 31339370061833) (lf 31339370061833)) (node (lf 48933703852041) (lf 9150566944242804670516) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 1103483074110750746) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 8560181044298291658772) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p36472 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76e03781da8463023c118422b811e08aa116c08f0459470604791c0845f023c11746ff8d9a1bfa26ec6d109b90f5603883d4823b01b408e40a78116029a052c08b014902ae04580aa8b971b3c2e545d38d9e174a2e7c6cf0b9d174636785d089c71b4427144df8da2137a26dc6d109b5138636884e085cf1b4c17342ed8da60bb2172c6d305c91c0636687008e071b3438151b5811a46d20adc08d02b50566046815887af01c41eb43d980e20f621e9c07107a5485e3729216a3e31b4c8f851eb871647aa8d7c06f235d4b7e12d8710a5bb0a2c94152db8b4e00d296cc65b0e214b5e12192d58f661e7e42d879ea4af032c92b52d388b2474a3aec6650e21042e3ca88690eba042a968c66908bd4a6e02691ca821705b403382fb02150f6e03883da801f07a4007524386c20d623e7c82f0f9d003e065800e8f0f4a6c3c347ef8fa21fba3b2c8770ec91d0e13780c7248608dc3a152cf80620efa966c0db00691d360bf81b6816f1d3405b52cb825a0c5a964c025003a01fa963c47b01854b1623e80c28eff1dfc04e527d810e49f2961c7dd0e614b0603785ed07b14afe2ec92bd90be210a03ec06300f9497692e80b6a57709cc92152b98fbe1fb643c87eca56f023c13c80c28853024421452b580c64ad292fc0b724be043295ac077000e0f1a216c09108594ace037827b01854ac61fa8492a55f0bec00752ada54a10b2955c03901394aa639a8794a54f11b4031838107d20f223a5c74b016d4a9601380c28e971d2c39a80788ea31d4405b52a38e6a20023a3c747016d06f60de81c890bf21ec42f86b48e8702643a18786a4d71a9c153524d80c6078c01e80748ed71dac03e400f80c649ac4178787038e003c002924ca4d7018c39c876124d5497692e81caa54349843b45251802a02dc92887248f2f20bc3cb47d990d21f6294fc18104c91f9e3e887e6a53b1a74153529b905e1db294cd22d25091dfe3bf80b6a52f015c1269295830206ca3a4c749016d4a4e03180c5013201dc948c7350e81042e06b810a842b0cfc10a523b80de48ea947c08704291f0e43d87c2a51b200c3e887448e8720bc3a152778116095493b528b8f661e3642d878ca47709ec91d481f90f6207a3a7c74f016d201e43d8806a5130abc1675287855e0d0a942c2af05991d563aa88790e654a0e23f80c2a503053c93d527f85c206ca93dc2af24f51e4643b87908f0721a43c1473590d21cd292bc06703d2495a93ec065016e497c089527b859a48941a147c190fa1f0239fc8790e7d1e963d2829aa4f316d48f4c6b523d220d293bc057014949c63c0879390f21e4a92ed25d0f05496e03392708eff1d1c43b873c8e57022c02680a48e471dfc3c387230e561cc43f2925aa4eb1d2c05b525ba4b601e23f0c8690fc149ce3c3882f0fc949c60be81c8a4df0e0427983cea4db0194394526b80ea000c085526980a2472a933c06502154996048926388f2030a394c729016d4986434875ca4bf1d7492ec8690e951ca6394874c8f531cac3d4525b800e0f2291fc08b247d1d6643b8758a48301d43b5c0b724821cc23afc8590ed51ca6394875f02154926924877ea4b305ac0855257807601d292ac8770efd1d9e43c87668fbb21dc3ee5253816e1d9c928c8790e910576046815ca49f1d7c42c8784a49b042c03a924b8eb2492643b8730a48f21e43aa51e990fa21723bdc09123d10b2e3bd81a182f60b2c02381a0a48b1cac3c3484f90f6213a0dec787016e1cac3a741b5836a00740de415f811a057a921c17d038d057e070815e8f4b02dc3d2924190ee1d1a91fc055014948f60378287247705fc0ea523980de0a1c0bf81d6a46f007c01981b2a46b014c8e547bd811a057a396c72d0f79489691287c0831306240c586caa46704641895231829e058a917c2cf245b21b43d7c87b0f5d48ae36982b505cd48a68f68034a44f015c0db47b990fa1ee2912c87d0f59488e36882b702060b9a910c4a90991218643086b4a43f1dcc404c86f1011207640e887d0ee11cbe397881d0a6d487641288330f91486e402921990fa207290bc6cd0c5e1bfa90ac5390d6a20844378860902321f440852138ee61ec643787b0a42312ac29c520f831e0a14116520d850608aa905c281045948262879207894e131a902c01b00620ee2901c35706b6023c0c082830459092e0c0824b045547561c591d4a4030244240838b085947fe8ff8f3707ce3cb28ffd1fb1e720fac79551fd86c20d6a8fdc3fd07ca3cc28fcc07107aa1bc41e951f78fc647d642c875ea3e701c424085eb87aa17862f085eb0d9547c61af82b705c947be05d80bf006947b60c181850d95140e378850300e212041ea51eb80e212041e951e9890610b28f3cba706c2326a8f2c48b0185478e06f84bea3c3157423251df8d7e1b1428251dd8aba11a28edcb7f06c231c28ecc6cd0dc61c0a8ebc6e30dd618ca8eac09109021092284c5090d82140a8e9c5890e2147462bd8710a38f02441c291c6a39f11ec8e6c07107060f528e5c06b00fd4726035847b07a9471e22084790849471623d83d2a38706c40d48034a383061c11551bf8816191a41bc87b106d46f635d91bb8cd246e62ae8710a36f102c29e51b581d2056a8d9c4b1096600d28d8c2b306d20d028d7c187050207728d6c4ab0a6d46ae191832d15e546a60e28321040d) (ReplayFast.packedGroup 6 0xee29fac6ff0d7e17329f9c7b705994fc636385d0a7df18c42e586bf0dfd4fb63fb843ca7d7155c25784dca7d30adc1ad53e7900e20dc2d986af098d4f9625784e0a7c706b417553e18dea142a9efc6f506214f7625684dea7b71b142e685cb00be0e1c1dc53d9895a13729ebc2b505d14f564208798a7a70ebc2e853d1a44a4a229e7c6f502320c429e6c22723f94f2e40487c4a793156420e854ca78f21043f853c58dea04642918504a787167c01a53c18b3e167401a53bf895e15324c8c6c10a99221e4438990a77b0a7c06153bb84fa030a9dcc3610e214ede33e80c2a76b19f49d9c67b0185221e33d867d110e020406153b18a5a16329d7c08501060592510c28b0d192646510871f1321059e0788166a75b1e8c121434f869e4eae0738158a753089c1aa53a78fee208a9d2c2af06894e8e14293a1830208b29cfc089010e164c32447c98f921ddc0b2539d890a1a329cdc4a90a794e663fb87748fcb019c3f287e1248a49d400581c8a72f022c06153958ab2154a9c9c38307a54af695e85daa0e701640535041867e0dba809c429085a0e148ee500fa01e05ac820500fa026403c0b99072a02705c40b68175202541060b7816d20814e4639f87dea71f033406280cb1f294e361c083ef27170f249618078a7130194279886523ee044a9c3c7590e794e1636986cf03714e0e01f80cb04060fec03c5381807e0f8c1e492c300ed44b69bf913707f244b29bfc3e307da44c29bec04d014d4dee13f869f08fe1a329bcc08d0aea15c406193778046056a9bac0e102b1151e2a391b4a6e705c417d9266a6e312d42aa856d0a994dbe06d8158a6db0e0c27e9312a6d70324022843701394c6632c9318a6d305640ae80e90a994d9e3988078a5b716a496d536584fe4d829b1c03101ba037c1ed85f58bde17d436553618d3e0a9a2d5c5ab0d954d7e0f192baa6bb0964388535b8ae616321c6c38f071a1b2a9acc55d08bd4d5e1f785d700f64d5692481c8a6a7115c053535187120ee29a7c47b07a94d36275810ca69720e44108536a69309f4150534782f2493492481c6a68b0ad4172532d890e0f6a8abc46f265a455a9a1c6ed0ae61c629a0c03907ea10dc03b933fa522026a99ec73b1006126299dc65b0ca94ce600c91caa66f166c2e55335809e472a999c27f0d3a0a8a998c06d01854cbe1c1932d8bce0f52995c2570e211a9625186a523a521e612c8878a653168432a532786fa0f1a338c67101854c963308710a647036408e532180be0ee298fc06d25b94c761c483bca6370a2c8f25317890e4c5a98cc59b0ca94c5e27e83d8a62b0e0c27c9313890e0f4a988c68f0c6d4c3e21b809aa61b157c26e530b807201d2984c2d7037121e643c86a10e214c1e1c183b8a60b00cc1dd530387fe01f2980d1ed036d4bfe3668710a5fb04343ac8752a5f713cc08952f98f961ad297bc4c501e94bd624391cca5e710bc24a52f182fa49543c881c704360bbc19d8376a5df1cd403c52ed89124732975d2e30e214ba639387aca5cf0df41e452d3a5a6029a131c4890185097e131870d04bd4b960d981850ca94b8e02b825b01494b862e383bca5bf026443dc87b0e814b1e39a807ca5630e0c1dd52ab8b8e4a4e1c183bca4ff1974132526f85361c7c14c438987120e1c365425d84ba4b7a92ec16f0e8d492e03a924b24b147fe1458376a3f71ee43d651f3a48a1ce403a487d89520e64263487b8e6a01d243cd2d3094521de3c987cc862b4aec3c291f524b10c3618686c306290cbe37c832e8e87020c3a1477f81061dfa0dec067037921be033925c8bd701c42f5472380d21c8a281c5030a0921a61c591f2842b021c10a4867819a4ac2432c47524dd2186041929290b717fc8ff407f80e201fa42cc071258d214e04192aa909b016c93f484587fe47ea03cc06300f101d6031807480f7018c03d407780c601da0a8c08502a1071e03381c6813b020c04e40a18106028210bc087042d054e042815282ab02140aa43cb80d20f2a1e4c0690791026604180988823022420843c780d20f1a1e7c069079d0f3603483cc839b019c0e641c980ce07220e5c0670395044e0328112821b0194086410f80ca043a088c0650221103e044840e8137020c04d409f8106027a10dc087043508660438218907321bc430483390de211240bc86f10711fce43d87f28f3721ec3cd401590d200523f5c869102d1d5e43487568e8f21dc3a3472190ee1c823e9c8770fd51f2e3e987ca8f6f1f4c3db47a38fa61e8a3c7c7d30f1d1de63e98778904b20cc412480d906620323fcc8330ff11dde41987769097216c429484790b6211a3fbc85b0fed20ee42d883a8e4f21f4393484190fa2132418c87d10811f463e8883090371f4440d48038fa2200a3edc7d10fb520be417884a905b2164416481990b220623dfc8590f7d1c9643c87248faf21e43eb477d90f21df235ac8670d69218e43286b490bb218c35a472790ba1ad200ac72700291c9639280148e431c8400a436b867e05b413a836aa577019c95d525981ae019492c52c188f64b02911c35f2445483e047920ea417023c905520d811e4832125c08f0495471603891c4884b024421240a9811602a22e6c6cf0b990ba636982e885d71b4c17541d580de0752213c091084d10ae048842a83bb01bc0ee41d980de07620ebc06f03ad)) (q (ReplayFast.packedGroup 6 0xfb41f490070b0616048025007a016162c8035583804e005c29683b8ab031c9c435542b9d2a0f947494e9780d63a5c74681431d2a0f94a1540098fc61f848fa927500120432abfc7b30f1a0822abec3e11e4555ee2cc85ccaaf31b1435f85069e073c0c77555778c7a18ec2cc85d0aaeb09dc9575573aae6078c0fa90ff0d4e4342ab9d08b218607a435390a0aae31ebc16a556f8abe4f62ab5d56b080655b61f6915eaad7456c1f7916caad355a41fd83e322bd55a68a683ef22a9559e8ac956587c64542970c027002e4b82a8bd5152a2d558e011801726de0d7c08355618b8e09540db555f90fe1d1aaaec027002e198432f83baaab702fc0139552aab30e04207555782d65152780c06f00d63ba476981df1e0155560ce9284aaa7198432b8426910701ac0418089110639dc2268f0aaaa3497c2918884aa9f09bc34e8ef4aa9b54fc784554b80e201ac78483e71e254e2e0098005271555263718700aa8f10bc1df55458cbe172aaa1c03f00ee0e8c3eb8732aa8316442d9553f87d20fd48a6553d80e254f41f483f51fdd54f6038806b1d220f74747494b93fe18bc4a5551faa3e235aa9dc803092554e63338710aa6f0c648ec55358dd20cd4381553389da40529c0c37d270154c64c1829513fd54be038806f00d63b84a96d08903ea433aa95c07100de01ac1f283ff1dc154a60ef81e31dfd549e9f9940ea2f301b482882fb0e2e45e2a92c2ad033a1644a0795238dbe47a2a90c07100da12b4283551f93d207144a4551da34e49ac8a249fb866e06e24a5c9fb1296071446d4f0383be3c0aa8dc4510e2154661af87109fc73f8c74581f11f95545e037806b1db6432c0fa9086aa2b07a40f19096aa27199c0d693f105c95446037806d056a0c4aa87c5990bf954361e2839d2299542e038806b1e1207a488d5509802e00940dc8363036d51f6384947ca56b1cdc3f183e92569541e37a838c8e471c8c0e455058d8a1b240c85503846208b415e950186c20d5aa7fc37d07be0f1a977c49325de2002a7ed1ef07a953ee24483d4a9f31134a7bc385084953d606a816102a50a761bc8201053953ce29a8154a9e305ac06b8112a9df0e4c36554ed84e60732a75c5330676053c0ae8ebaa9d305c408954e7890a193c1c98426a953147ca4c811f295153964258642a9c7212c411499b8dae1b6438d871d19a64d0c145899b19d6267c34480c28b5f1eb43db872710ea16bc37d54e180de075c01580c2a42b0acc0a792149a93164c2cb8d48a9bf20740b254dd812e487aa6dc4ad0dea1b2aa6cc4dd09c612c41dd54d78dd218dc37f54d5873a534e2c985b28d5b1aac3569488a9a30e6c30d85b2a99f12bc2c1858b0a9e4dbc9f55403a8064c62a66c7f910794fde2e685cb00be4fda9fdc59327f6190aa65c2bb01fa0baaa64c835298f210432154c58b2e190a90fc169243e132a967c01b259d530e29693eaa65302440479328a9830c940e290e2a97f23bc31289cca97b164ca5dc5b527e74fcc41f54b98116023c33381ad04cd52de2978702a96b0e5426f5355a6aa01e2a59c14f2916284aa58c02b03a952be29591d8a95b1b8ca55c5310e0552562ae9494a95312b42b986ed0a09529e43194a5901a131aa51c80d10c5528632f8710a8df51bc3da54958cc25252a4fc5b5293b20ec3d9549b855a0b3aa45c555291552662ad8fd78a3e4f627c2c08b011e3e140b08fd6a92f1ebc94254958122022c2508464a927164c2da54918816190aa47c6190b6952362058536a907024404685572905522e048808d0ae21542a44c4c9290f0b3ca42c7b7101d520e2578552a9031864477547f8ac21c622efc5df0d9551f69c28266a8f7198c1325479841e0d14322947790961f1aa3ac83b0b6551ce0cd940ea71b11cc9c654718f861eeaa37c80d099151b601c80772522214aa35c6e70e0551a638e895ca8cf1c744b854658dce14a438154638052047405c837726855186140818703ad517e1fd81fd0b622c6297ac27b28b12cae02c80a896472cac591839b1629063e08c84ad09b6141497a8506831b06340c786caa8bb1b2c0c7835aa8b7021c136874ea8b305fc0eb545780ce05e4390545581ae497aa29c427085a1564a035451811211d43a3544f86a20562225c55d08961c42a26c6a70551512e24483d8a89306041155447a23650b48a35445a88a3c0c0f690d2a88b08040f381ff1dd550d60369434a887164c2dc544180be4c72a1fd429018602341ad543d886610c47a7543b8e3e363aa1cc71b19b950de4048850a86b01c4284438f871e17bc1ea542f8dce50baa19c0390866026aa18c535081d50be292942682a305ac06b8150a85b09f41bb542b8b063a4a97bc04925ed50a6047828301851d561fc84c500ee1d5407a54278ae6141292fc06524bd4a86069816102d60544950810ca84b017c01a542382f608e494754218b46507e37986caa83b174433286670151506e136817b046a085aa0cc0c1282f4b240eb541581c204729fec48127f9504e1a8828306ed48361a8920ca8231ba41998702a81f16442da540d906220d293cc59124f1502e2ad8710a813156c26d5407896a153aa02c4af09b5500e142824aa80314ac9f553ff8cae1c429fec38b07a94fee2d9881710a14f1e16986b10b710f069e3843c876f0edc00f83c0a7f3016422693f7870a) (q (ReplayFast.packedGroup 6 0x1b4753802302e205ac78b8eb91fcb0d2c0ac444b9fb601bc038806b1dc201b47538db1017a1c447ec8efb04de112c0b593791d713f6e01380170ab65672225c06b00e23cac6d880ed017a018400b80250e223f64ac285c31df61374a6c80cf237a10bc32d844b08ba08b47948e7d1de211b4020958a9fa701ac03881431e113a4e035807100da3a9c2c1858b1e5e13ac79649ff8b96114636284e0852f27fc22882971fa6162c7494fd98d460a9a7e9c9ff08a20a5c038806b1e123c1c1ee858b1e19116622c95969d6b09bc75a4e93827a3a4a7e7c3e72af93a4e035953d1d253ad61398eec93ff0a5c2c58eb507ea27fc14b807122b204f47fc4fbf8476027275ac9ff08a20a5c038914d027a3fba74bc5990b9527fe75a83e907c63a5c228829700e23efc7e7956709e61284293853113fd3f3e74b829708a20f8c1f78fbf00de04f47e78ff70a4e3a3ca858fd89f8315943e887629f7f01b481b813d1f7d3ad674b829708a20f8c1f48eb51f8204f47e94fc180da3efc2798fc09fa73f4c75a83e907c6114474b80bf00e201bc0369567206e435c251950b0d4e44627e9c527052d3f0623b80bf00de01b40308ff31f7e3f3c25181730d4e565c7ec8f4f010656f275ac3ef07c6114414b80712ad204f47fb49ff94021c6c4ff4e91817a4d741504e8f8d3a5622746c5c7036d11462288143052d3a1e10791b0910b203c3db82d488a311442c5829688a30a5c038806b08a2135c7468fe507d23fa2228c29708a204dc7f444519d2e2214228806b07d23a34035806d1d4213cc0b984772b0a564438895631d6a035c08689e98ec627663e88568910b0a5c03881371fc921ce4cd86fa88a30a5c013801709aa567214bc027002e0a5c442887313b227a4228855b077127a6038806b13d23c241fc914c93d30fb41ef8f0693b321cc442829700e201ac7f58f0f22b656341f1915290e7221414b8e970ac250d405f807100de009c01180170aba156c25183b91d1e3a1c08383370662570c43986752a3e27a41e290f490e73a5c2b09435052e15742ad8027002e0ee474780231d0e041c19b95c305c201bc03584a7099220344398e9113b223b41cc8f2521de078c8594e918db21bec313871d11953a3e01180171d1e041c19b95a313be14545004e8f80e201ac7478e9107f23fba747c3ed07be3a3a743c07100d63a547fd83e31fe92216acd813528550a5e74b82970ac2163214bc06d052e22147e083ed1d0e04d47e14e879d2e3f0427994cf052e22141f68fd30ac250d409a8e871fbd3f4e03781351fa53f06442807100de3f44442807100da3f6c09a8fc09fb7533c44280712b7e04d47ed5113846e444aadfc29703d23a5c4428561286a1dfcadf55c39306570638e8a00ab7f01c409a8ffaab7b032c0f4826f0e8e497c398800300e954c639880749fa304d47e84885852e01c4a678e970ac250d4037806d110a456c81e90df2242542e2798e8783d2236a442c0711d2e1584a1a806f00da0fb481c90d92a161dfe27588da852f533c74b8561286a02fc038806f00da01ac7438ef51e123b6c7508f0f08ee13a41f583df04de05cc7898f070d36128c4ff84551cee10bc442806113060a4c14b877f0006497a743c1351d0d3a2e1f583f71e3d3a1ea678e970ac250d4038806d00d63a2c7488e871d2a13cc1f58e990d3654c446d54cf817a01c403594cf285656f47488e9507d649ac74c55bda99e50ac05e95bd07de0fb4935900cab7b50ac05e80711ff6100c9358ffea85701c4a1595bd1ff60ffc7fc55bd87da56ee1f49004a85701c4035942b1d21533e74b85612b76163405e8071299e04d4935956aa99f04d42b09435017a01c4036806b0046005c7848ea11e1e13cc1f58f130d4e0a94451836306c2041ca67936f12ca27dc0a78eb4ab7701c403581352b3656f47848f0f1b5a0f7cadd8f06ab7b566c03895bd22b638fc1fc95bb229956f6acd83e307da56ac8a995bbab4e474aacdc0712b3656ec1f683e922c956ee8ad95b987fe4562acfc07100d6563c42d959f07ca3ce2adbd5b722fe100c8c155b787f20fec8cd55b59cb60fe472655af87c60fbc1f6918cab5339641fa8e4cab1f0fb4ac7559f80e201ac42d8f3cab1f0fa41f791a4ab0f02f4935918c9d2f563cacf83ed07d23a5cac395a91d2e561cac7959f07da56baad9c17d037956c61399422ab5f160c09a916aab5b52742dd55abab22394aad4c13522c9567e74b95872b1e01c4acf95a907fe04d48ac55a980e204d48ad559f9d2e160cacf525b84e6496aad3c0bf08a6557425155a583c64d1a0c7c6f5031d27b64be829313d9568e289850f13e121eead080cb00e201bc8448f7d007a08ec43d8852ab430a340f4952eab3f01c409a915caa3b54748d1558fab0e3a5cac781352b3556762ae83b8ab3701c40358f091e1e0f94786558f9d2e160cac755999e620f7c7935597802e029aacac3771e2d564e37186fe920327fc4c182931201564601380170da21b3c1de558f80d604d4788558d804e005c22884d90771562e11b877eab1302f41534f339e6610d47405587826e3a5aac2c027002e0ef433283b8aa5701c403790f52a5643ca803d0bb07fe42e27fecffd07fe10048cd4ffda32a100c8cb4e979d2e01c40358e91200e3fe41ff8ffb0b023ff2803c0711d2e160c7fe4e979d2e) (ReplayFast.packedGroup 6 0x2841f48071002e566cab38e431f461a94ac486a30e22096405246a5804e005c22d8fd289ab02841f783e9052e01c40378017004a1a9439c959b2ace390c86e9169249a495c854911f25c2171c26a81b72a124caa39cc2970d4a02841f180bd00e201bc39c956921ae495c93591188e730a5c01d86a500ea009c00b95912b4e1ce43bf95170b8e0eeca84951a8eff02f4935473980e2162cab546a58e621d6405083e9052e01b4350959b2076034c2c0815122cd1a862c5806b052e03b422cc06d028d05460b984f30219028603880a108b21a840a8953f0d49054635080a100e211640a8915f08021a962c5915882a31a8414b806d00e2116481c80d3014201bc86c803b002e00942c59159019a05443988753249a2414853415188b2028414b806d00e240e406986a10b164564066858122ba05cc23886a506ce161c71f80170eb21d9493382ef0e72446ca23833b26ba1c447f2836120d602940a881611f3d1ce6038806f21b201840f4826f2abd1a960368071207201bc86c8061061a451c13b82fb11021ca2350c29700da116403580ed028d1166050829701da01c40368027002e1a9422c81430d4244dc81783ff080644d489d873907720eec2c194990b8e44e44b0877e8e7301c447f8f91018a569c03790cf2b2210bc39c8733249a3a3c84d4739818a01c4036902f01a601bc867803b00461cfc923809b013a27b40b089612136418c11c89e3220e4d1ca2782fb224d1a860a18459052e028401d8071004e005c065890101a61a8474688ff2a5607a413792570e621ccc39c9255248e1df43d489ed200e05e40e485d520360ef42d681a30466029280dd597002e0ebc052823326220a6a746c071002e453405346a19202032c076807100de01843508ffd1f62406c20190f9232609bc92b87310b063a348ce501b819601c4037806121ea464413792570e62160c74691989f63009c00b8f5d8882471c43dd3eb07711a8648080d301961a9401d807110f654ac0f492570e621ccc3ac873f248e1df44f690070d423ebc1ff8fb08d4305e401380170d4208ec21781a30b5a0eea43dc0bf10f61a6c251487bab4e564443d89611d1f171ca8491d290f7110421780d3019600ec03a87310e661d6439f924713da21ec13786a10b063a3a350c071004a026c04e81611f7e08cc11b86a120b248348484e8f80e201847d98fad1d1b05cca2849ed802e0094482d2e10b8e06e426082c901ed2406065803b00e201bc0368017004a408c82681e907fe100c8258075209e1ccc39c873f0f5223fc7ae8901085e0274119823b1d1a406a480c06d00e201bc811826f017e009c00b84a307761a3c2e3829b0476406a47fc01708aa029a350c07100da406c85680d326e51166050807108b2050cadb445981420a5c038845902864dda22cc6a500e203b405f80bd004a050c89685890b06138ca1a8e8f08b21a8425186650cd2196c116890113da241447f839d0a1e45fa4f6c07113da143c8898fb09d1f1a9403880bd00de01b40308143225a032cada8e8f209a43d4069925704de1cc43ac876526e645dc8e985831fca466483d816f010a49643a3810d05de158c1bb833b02a93a3e038806f00da0fe482290e901a6495c398875900e201b4822806f21d24dcc8b891d30b063f948c0907502de4d32352c0bd00e23a3c35295911fde49acad44e8f817a01c47ec8e8f0b164d749bcd37907ea0fec8cb5379a2fa10048c1535d817a009c00b955d054a19a433383ba9d1f01c47fe95a72b6d1a9603880ed017e009c00b935d1d1e050c7fe95b70d4a0ee41dd858909ba1b142e6844b84a6112a9bbd37707fe0fe48be5377a2fe0fd48ca535d817a4a7403880bd02863ff425082a6a5fb05c4aba514d9ffa1154adb4fef80e2564472f8fe987f639327e9c4d507713ad62ac846493c701c4011826f04ee09cc893944f220d2586ad080712a5e227e0f1909a88af01c400b8025270a3832225c017004a0b7c0d940a180e201ac14b8f09089601c403580a102863cb21b7c6f5062d02860358071004e005c22b84c1098a3c7c1dc855d2b0a01ac0388db10e2201ac038806d1d4e034c0378ee100463fa408687610f9e028475c81591fca0cec78b827705f60dba050c06b00e201b475380d3021a1d6c923873f004e005c1dc842f00de3b8404280a11cfa4fe422a80a51e523cac128825908da3bec75a80cf28a9028606980412542058405080f3067608cc164836488af01ac03880ed00463a4c22b815b1d71115e035807101da3a4c7e98e7d0a1a36c400b80a7014a19a444f845712c227dc0a793b912c92586334956f13c6053c9dc896088af01c4035845708b63cac1f88f1e913f228cab7889e9fa701ac038806d1d4e034c9bb8eb902d64bf47fc4e938a1a01c403693eb13be15b4284444b852e01ac038806d1d4e3c2407680270046005c7498f2b1fa63cb442284eb0a26143c1f88f2f1e3e112c3868fef1e2e453475c937702b24fac2a48361014a47841dc514d80d601c40368ea701a601bc77093730eb6491c3c98277002e3fe473e92e3014a094476582331de205e410a4ff98082058407a4fef80d601c405e8fe51d723fbc1bb8571066a283c45a814f12dd3fbe035807100da3a9c069801706760d840528e7d008205840a880f51fd71d5c3b44fe580463f927f4c06b00e2)))) (q (q (ReplayFast.packedGroup 6 0x23f604480870f32210432348d58106021c46a892111fa198432d8a25121a24ce9cf819f275a215a47ec9210106021c4eb88fd0cae067c4ea824327aa4e7a490c6630cd2275a46ac9211266197433489d5273e164c4288817124a2352490c9210106021c0cf82430f3221049cf89a50cb626fa499c8fd0cb6242c9cf859310a2205c49288ba92231c6c488492f857a0c3a492c19d291d248649089250cba196c47e49259242185c492866913aa4e7c2c98851102e16d40ce88d4924b242c9cf859310a2205c2da819d1175248630b80850112020c043819f04861e743cc87b1102e486442085b50b764e7c35786b1073a14f4169871b01da248432d8a2713d65004504492193a2273ca0089da87833ff48038937203a248404480830cce1974334892f126624941cd83c1273d407647882911181406e34b843aa00f195c499865f125e4e7c42a87f90112020c3308925087a198c478808710ae1e8c80385b10485401e33188f10cbe24bc32b8933273e214440b85930b6a066c4604ffd8106021c7fe89370cc6195c32f88f1126624bc9cf88570f4609027fec71f12353f961af83549fb7181ca394fd9898a03da7e9c02f003606e27dcc35706ba0d849074fb182fe07627cfc59b0cb2173278ec0cb0e453c468f981ca9e171b241894f0186fa0f2a756c485050a194c3464723a7161c8a754c17903c2071a752c17d29d93a8637684b50aee1402749c577280d3a4602d81069d1f0e7ca214e8d8ab613724f8c61713e13a0e1f4937894032804304862316352806590860d1a61216e500885a9cef0d6c1239202908b280479c88451e79283e5ec8d0701e22a2a500d58f1ff927de4f88d2b0c462c624f8c6250c422d1a4f6c39f073a2c4a445c0391115278e05a80b3038e25be927811092cb06040db4961895e153a4a5c6cb071224162d2803492030e0c8e248ff86fe10c420748d78bce53ea45fc65328a5227e0c3920a9117031496f4883aa5a07a444f488186c6544a40ac2a10cc60a9a3bfc22704c10a5e35f86b90d8a062413d81d681430164052409d810a035c0b5925080c301b404e806101420a5c44183ed07d241443bf858320a51dfe44183ed00da0fa482883e3208e569c6fc91d300da01bc44183ed204a0fbc82a83e3208e220480e81790ac250d41f490510efe40c413781e924ae2054398488380da01ac0378da31d563a741f283df07d63aa47528eaf2b4e1dfc74f8fdb0b0650d475684e90e22220474d81df11b522062e39508902b49540e483c511b51ce62af84e08e5312a426345858a92056a1a4c5850e21092e1a4824a8d4b06cc2e846a3a51e1e5ca2d406180c202760a1809c8d43020c0448f7e8a33235c44580f1117d135625f86ca80c30a5c06980a100de01841f6803b07c60fa4ad584d52b3e43fc8c38fdb0a324504065925703d209bc39887330eb2491c4f690c3268e05448bc91a28a3302f403780231fb23a44ac4871105423ee41b0825302b255cc84081611115135626a8583286a018405083ef07c60fb403790ef2316561ca85937e89ab0a5c0768583014201840698fb111fe135405083ef07d20a5c01d83ed017a01bc8d391011f76467ca8e80830702495c398873328ae491c4f690c489ab05cc23b80ef89e627a40a84061814201841ef83e500d603bc791806f1dca567c14b84ed013a02f47ed84d50a3216342b983351306252c46d868f052a0a9c77e45199fb601ac6d980ed00e201b45008509293215b445a89f12b0a283c38894eb01e225bc1af893889ab028403083df07ca01ac0778f231fb60a5c27680ed00e201b428a8e9309aa15cc28444d581da01ac011801713be27dc26e88a302b653ac75d896525423a0405280a706c246f2077c29700c20284276809d0b12160ca1a898311465704a1a84ed01a603b405e86f7066e24a446d80ef01e2277c28c84dd09c6205440986c1248e1d6437f815124d627b4780406181420a5c03584d52b3e3cdc1ee846f1e4a1a847ed86a50e7201840b886a31e390186069806b00c21ca404180891d063cd422695968e7301ac6da80bd0192033c7418eff1fb23a42351c06b0142135479b83dd1e4a3f6c35146a580d6028426a8f3707ba3c947ed806f1dce0bec78e86a38e2e1632350c06f00d63b9c05e826f253a3bfa26ac0a1052e034c0358023002e160ca1a8f3b02e611dc27981510ec61f4445185650a66056c75e81610a6a3a0c79a8447014d0276050829700da01ac00b802509aa3a8406986a12b363c341ee846f2a963c1c351817309e61ce477a809d0082011c73b95611d8d0276441842f110201ac26a829700da3a8406986a12b363c34050846f07ba3c1c351817309e61ce477a86a50eb61cfcaa5806f1db602f4030852d25c23b1c0bc872507023c2c2268e770192027492f82332a9e0a92441c06b09aa1a84acd8f0d01420f74ac18f069103135403580a10d423c341ee8f070106220c73b842f2b2d1ce6035806d1d4201bc76d8027002e09bc067925f2aa2220c21783b88d47135403586a10d46566a352c4d500d60284350959b052e01b475080d302a21a8e2c08f1089ab028403883e907de1354ab5858b22d1135626a80cb018a02841f483e30d46447c88c88ff1f1d1a8e26a80c501420f8c1f680bf0d461a9c25186a508aa162c8a946a58b163e92351c4d5018a) (ReplayFast.packedGroup 6 0x482e0cf82ad05a547ce24280c28d4b0e4c1c286a4a33f0ee42e8519980ae029a4e7c361017e273c8cc919ea3830bf48fd949aa34720f441f87b7101a45dc169519f812219ec9528426a33b11e42c6519981820a7c2138265003e029a8bbc6b30995287618e8b10939f0d842aa9177143a1aec4e75193891a1632586c32906562c328c5c32b160146062cc862b0b992b461968ad0a2ef15549dc514d897a055c2a74fcf833a503a512c479084d26ae0788fce932b0dc44c5c6ef0e31260e1cf9206912f0e2c2408426817f289444b80bf22ee0d8449b4897944a15649dc86cf06c21af41aa86b71356152c0a492ff082a02441b98371018601b4038914d0a16024c8bc88970e3a3a0a44bc98b1342225c4ca893f12fa260c2c98167055a1b6c253877710c545e648c89398e3a24e28bbc091090a459e14580c2926f24dc38c515d82b647f28a6c017004a06e4133481d903a4e6a89dc6ed0d95446e313860f16854466216847908d1444e04884db09ba0e14966510790a2205ca694e839392255c18d8060944b28947419058a20348741a24f6b89423daa741d101043e3a0c1a68361017e1214a1f510186c2440435b91b8a2030d8410f80bf0cf61c641a6943ea1f3302c38e8bcca19f007c0dc50c586520c7c60f50ad81da0b3a677c71d19dd02fe01380bea153047c2845075896e00d205fc0bf085941ae29286e70a01418e406883ca0b312141428231006610b2828c6c50d7e1402827c311209703840ad504790da1ebc40382cf0d661322822d43709913a5e3168e96a0831b7c7af503ba0760c9c18d8af2a0772c3c18e8c24a07300d4162885b89721b2a422c85b10894096254939b2436131a811c32706522d3a40ec81d02cd40769d292252509406e2cb92f8a00f0f142ec4ffd8b2e1b743934649907221443244ff9873a4822512ca251ff215647fe854e9f53163423483951f513ff636084150e320a0c118802528513fe62ac854f0d764ee27f2c31b29353f6618f949a9f9f1edca4d4fbf87663ee60d785d09f53143426684c701e2129c2938aa09edf2ad40788d649ebf20e44284a25944a3d7a7b5c5310b1930265e6871f18113d7e20a8091050a08c401280c2910b22142664e838e321bac7564a278dc61c62512c55906c20d4450ec7110d6e1c6250dc6012a4d286606692ee941707c49ab474380ce1d0a504c0491fb122fe24288be93fb1c14a3e49db819a4ad214ec2710539275e30894c093ab11c42b4418f8a46063a4e9c1732711274613a9040937f12249b1400f84de003a4d2c6c71f7125d62468e828eff19743bf496d81aa3fe2021c0431f7d25560f6951492430fbc7e74911ab5e56da485c16f29e523fe36894da91fb032498748e981924d0210ac27504292196034886490c300e443048d588da23fa456c27f2539214e300940e904b031442945e3856e3f9214bc5e3052d092e141824a8f8f0d8ca5c46518ca2483a350c28123810f063508657104a196450d83c111aa020c04480870cba24340cf824311fa1e82350c825078202140448083010e248445689bf12223e247b589751216227c48686a111d21f1c4bc896d06a23ea438c86ef0dda2554a0a82fb1ebd242e041808911aa199c4854975937e244404180890cc6197c1e08975036a3dca4bac65f0cc62692488c3c1104a24444ba890d11d21dd49d788b092eb25d44df8083010e0f0441289110cbe06d44d28f6e939f0d442a74975939e0f04412891112e9273e1e088d5085e00cc4e5c485084d26fe1e0882511aa10bc48880aa9357153c364835a934b26940ce8199120d2446456891111a922b646a80890106021c4564979810a021c9d24921904a0f0446a80890106021c49088ad944a22b432f8a19033e090c3d087f9087a0e6c4df4921878220944bc892111aa24442178083010e02240558f8892430f0446a88251222227c4bc89210cbe26ac34c81b5010602247b986a10cbe3e4c0ef89a4938b122c4dbc285018526ae46a842f01552696470819f117525e61e0882511aa244421780850106021c2418427085200cc00f854912ea02a47b34975850a08b2490c8d50ac224440428089121a23a4411853b0ae2282a474c083010e1e7c121819911d1244604480830cce198c485ca1b273e215447ec7f9087a0e6c4e248ad944a198c4854825878222b438f88250ac2021404489970cba196447e8799243214ec2b88986915b0f0446a8089010622b421d848f0e3e25d2456c8ad0cb219743fd87a30e3e23f6041808711ea24844c648ad904a22b446a870b010a022404188fd0b1a123421d939902c923f641288d511fa24444f549378d860d52490c19f048524464df80890106123c1cc843b0fea2024904852713f923f641288d50112020c29588fd0cb2248432e893712f2123c1cd843b0fea205c48849798e36272a49bc6170c2a272a488c5bb033e2442490c71b143923f638d8a26904b022404388250c8d23e60bf81d4904b2354044808310aa1fe421d848f0e3623f438588f91396022404188550ff210ec247848d087a209442b8779010a24842c685610ae2059429d88a6924314ac4db839f135523e633388f891fb022404180870c8e215c42a87a30ff2406c12048d591aa197c33289d70e3e25e246ac8d50106021c4e986690cc2196c4838a1b143223f4120829111c1)) (q (ReplayFast.packedGroup 6 0x15643678711145e265433a8407147a112c51f8a7914fe290c52f4a3f8d9e1c4451789950cea03c44428a3f148e329c6678ced1497143c253946f1fb1291e15680f10b2e1b7c32188510f6220e47ec84a719a928fe6138c211836165c25385111801112e2ac86cf0e2228bc4ca8675082a02442038a3f148e18c451395490696153c36285cd0b961104354844b2775291e38e8ab114d62a8c521c5970dbe0ab42538c04947f156433e8995082a0244442871d1d06030a442c0f10d9e1c443188a272a92564c1a583190a1a153c36285cd0b96064c1ca8884947b156436787110cfa10540488a3d0c62289c1a5854f0d8a172c22082a10d5128f68bc80c2945f1bb4749834b0e31285e1a389950cea273c50b8a2f14b629345558a81155e29a40cf8591152a1ecc41d85b50c0a2a3a517c5590cea101c5178a470b26190c4288817147a292c51f8a42948f265433a8aa914ce29f42cb86df055a1c743218aad10a2289c97f8bdd107128f60cf84a114c928be33a840714ae28f452c85930c86214440b8fdb145d285e1a385590cfa265433a8415139e101c5b780f114aa285c5238b7b19d2308c0cf82ad05a61ecc41d940f0c0a32a2523c9950ab23dac38e8c5b174a12842c6831b033e14345234a1781e226546718a1718a63f943da84a1101a4e5c7d44b618a1a564a5afc2ad25d23f9252ac0f10ab2265433a8b5f0dc6289c97f834b0a9e3a4c2528b61185e164c32188510f62202452a84cb033e0e745b64c2f99c2307c2cb86df055a30167af864296c31b8c0788995180a164c32188510f62202452a8fe50996067c1ce8b60980b03c433a8c051fca1ed440684c90a1a2902602cc4518a230bc2cb850f180341143214be5855a1b7c3934b5f81e219d45f28c050b26190c42887b1102e2d7c5bf920b184d2d7e0788fd9094230045af4c0599ce338460f8597180a3f625f2c0f10cea1c742508be50b26190c42887b1102e3f945b48c01833e29925f2cd93253a31542cb8c0529352dbe20a809116de24c487c8a2706e6030a5c5c3c30bb12dbe2ac8f6b080e2dbc5e88bc90b26190c428881708762efa5b7c675080e2dbc38e8c03180e164c3218851102e3f6c5704b6f8e3a2d725b3c5d30b9a0ecc9e149a980c226a25b1c2ad05992d6e13f86a8953b1bcc1894a9b8a521b9c37f454b8a961b2a532c593288616d41ca85ff08d21aa4049828d0c864f541224a638dea04642824a5585aa0b4c18c86b30e061c0428685ff0992418c2da4a4781e20b5444287b5072a1ddc234809302d129163178700948312842c64a3f8c0a53523fdc3350e0110ee30d94d4868f273c2038675132a28fc3fd8347148e2a7454d8a6514ee2a6452a819f0b2e30da1a3c9cf147e1fec4ca8675080e29041a38b8b1a76357c61f8d5b198a067c04b8591152a1ecc41d879f0fee16d4122843b0bfe48321a3c995080e0d1c6608b711832067c1568d490f660b3418e8b02868f2654203871d148a298c0cf8d490f662a541a38c40952b0ab418d82cc94c70d1c5c64a49855a0c6c0cf82cc948b0d1c6ae4a41939e28fc3fd8bc30e3a0d1c5f84a3f8d4a272a3fdc9cf132a19d43fd8b5b147e2a545268aaf14d22aac540839f033e1644156831b27e616e251fc407147e29f45208a750b26292251fc407132a19d45b1889714c6164c5228d49147e29260cf94c91d1d28fe5278a4b147e1b7c156853110ba3a842538a4894c70d1c5564a458b262914531819f186d2d8e38e8a7d148229d496f8a5e96b7294c38e834714b91fee33a89cf080e2d6c5b187fb196e2dec6718ce9073e067c04b8591087a53342dc47fb880e2d9c0788b6f17ca0e7c60080970aaa1fea600c34717492f964ca8675187235346a882ad1fca1b7c2c88a270aaa1edc35a92ff17bb12945ee4b6f868e36525b3cb670e3a32dc5bd8555073e025c3fd4b678e3a338a5b1c9cf16b603c44ca8897080e2f945b38b6316de0e7c6a487b310161334265850d0d66129c75082d3033e2dca5b7c593182e2dbc156819f180a0b4a5b1c995112e101c600839f1a921ecc40584cd0996143435984a71d420b3c169831b033e2d8a6a4c59329c930062c98995080e30040cf8d490d9a1214371842707220e4c3658643055621443d882d29a9330ec61bc2ad063630141664c01868e2e1a5eec34b0a9d2d9e2038675132a273c5ad80f117ca30045b38097068e03c494e8d9318aa165c36f82ad293615545ee4b67973e2d9c2cb8c04980335246008c05a9ca1eca5b3cb671fca2dda600cc371fca32ca5f2c0f10cea1c742aa8be50b2630041cf87fb012e2de45af86031fb25274a694c01996a305c5b786031fb2067ca4f4be581e2307c5bb8cb319c20ab436d8fd9012e165c5eec7ad0f6a1c9c3bb92a496b719d420392ef17ca2d6c6008c05073e025c2c8843d0fea205c2d9860517b94bbe33a840725de4c3c2c99311073e4cac04b843d298e1fc2995c34716b94c461a38be6a61f300c1a3c6cd090a1b8c51384270aaa0e441c992ff068e1b2a977c71d17822f245aa8bcb012e0e7c301843d299a534a970c05701514b7e0cf82ad063e4fcc74752cd872253ba95ac1c5012e3dea3fdc0f1087a1fd43fd88090ef2132c952c167094a05242a7529d98aa0c6c67346a58066007c352521b812e10f2907c6bb0e214836146848d0d51) (q (ReplayFast.packedGroup 6 0x571e379959f0d95571601d8076ab872bfcae0c329159d56fe4208644ab1f0e0ca7e4955ab1e3b1c4aa9086ab7b2fdc605cb37064e33525bdcb7b181556de5ab8bc52b6b0cac5825045a08a2f0c1968ad2840f066410355af83324a12ad6c3e708023c22ad5c5cd0d8e0b92ad4c59b0caa4a542e655a785720aec01a559f857e569aac7d59f2b1d569e1608034ab470a240eb4b5786522d5aad0d4cb05d60ae401a559f83ea077c76d559d9e26566e89181e921c5565e08c8a630a1212dc1ea558dab1a3322919c6f52465563e86589551de95636597832717e15116a228205040207bc76c558b81ba037c36555898c5a1b942fe5585ab0a432c0f88ef48ff71ba43fd558796a20c9c679558583d6080c76d55839596287650e8bb917a20c845704ae5895614f2565cae5159555f60e28208aaeb12ec21342a384f20a8a209d1e12026104c3bd55738e361c746558cd30a1e331aab7cc9f0a2632f2222c4450e2155aead682ccaad3164ca684cef8e3633ba445c23b1115559e0cf819d1591558e1c183d6aac3127ca1f555f8b26190a956c4852559557630d861d0c2a2c7aaadc40b1a85554603089c8aa9f21b437d554b8952129c6b5542b855a50aaa9ec71d0e362df2a97c4a9094e332aa96c71b0e3a331aa85c39f2a1554ae38f8cf0aa3f14c437f551d833a2afaa8dc4ab0e4d545e9468496aa2b10046d251938ac2464aa89cbd10e3e3032a23d44704891ffe3f687fe90a747a4429550b873a3402a84c5ff29e714c4ac954ed873e53b2a77ccc90e3e35924b9c97306320182a76c39d19ed538e25484ab1aa9536e0308972a9b30dcc14283548937126c06154cfa9c646da913c181244d521ea4382cca9931b142588c2ea98f1bc436589058b4624122d7c6db0b5d2dbe5b78034986f0e5461b54c187521382a5dc05f077600cc0db54b999be0c6c62754a599be0c9c5a052efa5de20d2883d10728b51a8e13686a28b5f0ab418f8727294e16bc43582cd0b621beaa37c837100e524ca3784c8948b1b945225485a90a132aa51d30f0f59218e37082ad10c552861cf839d19fd523e286880d0e5152262979592a90f5274a2147038dc6564c38185ff063252ea9d3d3a708711cbe3978834a8fb528c26552ad81224ab25b0c5ff16c12aae0ce8aaaa8e70ab43708838a8df03b40c982eaa8bb14bc26e545b8b261912a2ad45d155d511e3d1883ea86f2a54a4e9492a857067ca5e541f8b2e500636f81c50bb54fce2458a26a7cf1214966842ca7ab538c32153c380e2098a9dbc033097d4eb61b982850bc54e7e265906329a54e66302940ea717102c21c5389833e2d8a9bfc38d07b5296e1cf8a5aa6ef0ab42549488a04700cc81153738b2e529a9b1c5cb00be06ca9aec3c523354d5e4109178a69b0a545b65347896e44ea9a0c48308514cae25b86caa623101c1ca845ea61f486429c52efa43245e251fc2ad033228fa974c483084d4b7e1cc9208a54b16642e751818cbe4602906c65f0ba50dbe08c836ea417102c8125179895246da88cc01d00660ee2889c6cf0b32507a87cc3ab0ba12b2e5658323064a2b32565cacb065a2ea26afcae5143b357c18d8a1c95cb0ca4195831f15c94116194832b1605247e030891ea04700bc25f8c529fb3165c3224fa98c42182c6034f6b86ae0d640478f5f85860b1401a4ea18b3e0642747c2772b493a0e06082a29abf2bd41938c269ab744642334d4d86aa19443654d3b8d921b041b8831099c31b3ca504cb7870a109a629c6cf0586167c3654c5185560b32622c40b1a9d30fe32f92fe987306641664c37894a136a617c5fd184312241e94c05a3da06ca600c14917df0af41b8835697db0af41b8835497d70e4c2e54be9870a10aa5eec66327712e96a4e940e96f7408c6784027817e009c2ad8a2f27612dbe37985a50d952d5e1968ad4955f0d6c1ab828304592aae0cf8ac295530ff41fb83eb22f92a86363835494d3197c2cc862b0b95299e37886ca804f02fc25785570a9e009c25093b0804f299c2138033004e007c296911294cf11e49d8494b8de6252a532c50d09b9291e2ab84af00be016c27046a58cbe1a924d4c6c30bf90d1e15e835c817f0d1c5178a470cc202fc24289a894b72954a694a59894e295e1ce94d514ab529441e4a4d8952292e2538d6c948f0d1c521c485085129062ff9548817f198405f4a3f863a0b32517c479145d26a621689a9202528f602f83bc946f0e7c9f34a2f894210a250bc0c10541273e1948b089353007c052497d8aba29024a4c71d16e233046618c19033e180c156831f2a4d0d1e1a3955b012212149db44cda90e1332442c0f12346510a225c531242d0d1e1a3844b0cfa1054048888512fa030a442c347110a112c33e8995082a02444d480911292030a4d4c31b1352030a455c6c10e31221622583470ab2265433a89cf080e2d5c5f78bed175a165c36f864310a2205c419888517d61b3c3888bd5145e2fa41e285d90c262b4a442c67517da3f6c569444b868e156433e89950cea453420a8419139e024450b86cf0e2228bc2258a3d110a2a844558a81155e29a437082ad06361c745598631144e2d9c1b38193152a1eb43dc82fd038a28da442c6cf0e2228bc4ca80f1110a28fc6118ca919a2292c6784a3f81e21c7462d8d351af23f9428784a728dd28f649880c28897) (ReplayFast.packedGroup 6 0x4a4ab1ec6cf0da24a4a51ac6bd0e1228d2884c6b70d7601b40388506946b4424a3149df959e03c451a4929809258f2451c6d10da6277c45180f112515b3e36886d3197a2f140788a78ad9b089c11481b6a517438c81f82fb2295081e94582068bb70ab436f81c5063a30e42ed96cb90621eb2b64c19d063a0ab4a5e56c7864e4a1285cc4f923d50e461c8854508593b3e76783ed21714c1600e9304ad8b015405456c385720b92b60c6670b9944c61fa9130ad7f157c1d784daad7b122cb05494bab3e252ab5dc4b52bb9401e0e282b305f933a6305900698d72de4674820f18d53c0eb5d8f031da95aeeb5d81e903c6428ab5dd08d03ea434a82bc16b02de415ab5cc063019609b405b56b7895a5ad637a81190a0d5ace2aa815aad631c2c3878264a78b12b49e2472f8952164c1cf85b308161cbab57d4990ab6147cb56c05d09b55236255948c8a97152c1ad56ab8cba089c1ac83550d8e039c2c28654a4df08ec06387830f4e49bab54c6650ba55a9e06d80df0a9d4d662509358ad4b023c1429282ad47451c2eb90d4ad4309dc0e55273839649cc780569f818a01e2b4ec68d09161c62b4dc2850461589e36f81c52c4d5a6623d83d884030804b4d96992246077c871569bad3607dc0f290caad37425c0f5908684035a6c10081fb03de4212b4dd69903c207cc8695699a14642340f390aaad2f157c2715695873616cab49c52b0dfd5a2e00f91ca8c131824b4556918036472ab45d68b168e2d443008b4aad1f2d1c570819f159136462c892148c2b06640cd8c028c13364430a8b450c122d0a30ac6030c2a2d226c8c6110c3a188c6c8568d80a23012b45d68b1b2e18346c9568b8c0e18646cd56898c3e365aa58d4b1018559c601e9670ad0f080c03e5685807a01dab41c3ed21355a060f49618acff00b41dd409980720262b3ec0d7021959ee0c6822aacf30d449b44f2f9e5e14d47945677890653dab3ac53302b559ce37b863cace307d403a566f83e2175c391566d89da145ab35c03900ed59a6072811caccf11e465b5665803659921a1c2b30685599601883ba8fb71f6c3a256638b3218b42e64281830e0a040ea566189020e2c1ed4013801a004c0de4297852e4bd42e8565f8aaa15c42a7565d8512076a8cec56f233a1532b2dc0f1293547ee8fd8a94acb307440d9565786be0baaaf7c331056a57bc93156558d8a153c2a9839325d1594e2418424aca31b243618504abcf1b4caf3559b88461532947c05f1f15498e19895d4a43b487429c4f1d80e65614acd47ef84de3c723a4c08d24c5027e1c0847300d202240b587510e921fbc3c9873f081e4a3c0a7809e8e97018c3a5564f83120762b26c08f0116097c45e47ab8bda473214dc0cf0536125440187aaac9705cc27595e0ac9311dca7f564788de13b4a7f564580d64b12b21c08f0502030ab20c47307020f1ab1fc0e10b091d5601d8754a5f705cc97d563d86fa0f7c26283a092c3155c4b047e9900e1fa2326c64d084d51fe1b3947eac77032c03c536783c64d9ab1cc19d143558de3f191f5021958d60628039249558ce3298426ac630f8c8c4562f89da422ab16c603281d58ae038806f21b213cc8705457855e1c9a9b3c03d28ae4d9ab14c2ab0e4d589e159836905f95896106945aa7530d849d455898b3201c40379588a027199c22885d0945f10a43308a2f2025540e142818d2a05588e2fc95a2ac4306e40db961f86c60ad4b0ec33105cd276e23789da93a305b44e8400f85ee003a7dfc6691f7d41663299058a7a719949e9477f86c21dfa021c0c7008557de2aa8e92aab7199cafb540586be556a978c5572809455e374833529551ea6236915688c709cc978400980ca0022230c4630e16118214ec2710e9e1ea414e561b87ea00fc03b56198f0a1cdc03a80050391555e0429556ac2f0a2c513561581e24a22b09c3630e21584602e83b892a32544611560fa4623166909928892a70a14a6c835901ce056a4a8cc5912a625449da560d8a5a3a3262cc71f18b1582e13f80c2ac13022c0488466ac0b02340488552ab93244479295c91e79046e08d85072ba21412b01d6032c0a2f1ab03c1150625581618f8c1cac070ca41918bb0ac0316741d685caabe757cc66455ff8ba617342ce83b8aaa31c74aa855fd8bee1b2aafdc4a9099557e625784b30f7957de2cf81a70b9957d60948508a127167c849532b8dea4caaaf9ccad0a1e3352ae0d5f3065a5702af9cbbf06562bfaaf8cbe7064e2ca28c5d18b178157be0bf9232abdb2f1c1958b06abcf0ad4a10423f841e08faab7d56f0a221454650519f8f6e21d437d512197820e645df510d875a12c4270485b8de2216a884c08d011e0d6a849c65f233d3e5e8869121046e3e927c5c0912bcd3dd67ba91091f2e08e48504f759eea08d411d8f8a9eeb3dd411b9092abd702e415046a58d4a109aad4c59b0b9a56a4af4c05f0b9523f602288fc845f060411753638d8e060c9b1555b856e0b9a6b6cd6d2ab635e2af3c385006957962428424abc710ac2ce83850ba1467e00e8033233d5786069810cabbf0a0c11855dd87221092aedc06d01ca41d408e55d98a5a138aaebcf0f224207a486f4c0796960c9c60355d5823248cc9ef95d3850e075aae8c48707a9573e18b8338ab9b106422f55cb851e46a2ae4c3e11e59292ea718a4b1ab1))))) (q (q (q (ReplayFast.packedGroup 6 0x80c0f880b90032023c015808d029a25c45208021068e20ac15081b3210a0c0484b4021812a23bc0f881fd040a05344b88a41017602e40108019005617fca5883391e3a421c40a82a1037217f4290414d917223bc1088a29012a08140fe820303e202e4015814d03ae07543798e7d0ebe1f1c49d92850f5a48643e094b3250e0d9c9a1948b0e322814509856124211d7e05c808f005602341508913041e423c8829061109a3e12109d5af25aa08fa108d715143e181c30c8a230cda28aa0a6c8b9012a08440a6808b011a3df482e81611fa1053604a83ef1399052e0a5814d24a10846031809101160204047808d21b63dec82d90d9218e031401c814b029a11cc1c082110426494204ac0950bfe1fec3af482b811e023415e91fc8ebf23bc3af8a230c2627323afc0950cea17fc3fd8e72860702e41534095860617fc47380952bd60c0c33387c72a121486045808f12b2288c4778339127628744d186df038a14841568ec306c20d9c13382fd032647ea290c0b906ee00ac0ee8959134624ec4b88a2306360da4b514095a6720c0c04a852110ee20ac520875e9057022c047866711c51d7e00c802b0366080448488bd0c2623ea290c303017200ac2ff81d50bf90806045808f013f253c04f8e6f046a39d204fc23704723b1204ac3032e2a02440458081011e02342ff8201136222244ac8a29134626f4290946312e226a41b48eb71dde39e478c8ef71d4608441078213018e11cc1c0816b01ae027c05b925108161d7c04a81528a435c5405c808f011a0d64415870d0a4126f618197151452268c4ac80b9011e00ac04685ff144607742cb89bd12e229041ae835912761b24363870d0e1e58142e68a1303262a543d68be509564d0c50249bd93520da42eb8edc93630c0c05c802b0bfe1b8c4d885991ed526c651385ff2b265c5405d80b90d1a197c2bf86a89353023c0468ef124e23ae2290c8f92af508062ff8521134623bc4ac86cf0bfe08044b883691351080601080bb017252c4047808d14820d7476183390d921b0cb468200935325644778321004202ec05c94b12e2a28a404785ff11ce288c0e296a321920ce410787c71225239e01080bb017252c42fec5990dd617f2471c36104c921de05c83769057023c046835d134a26a22b5cf430b623d3a181d33906051486ac981452a910cce047808d06e20d1a181c52113f6238cb8e97250bae0bbc05c808b0032023c015808d0bfe552419981d703723b0476b8eb31ce205ec11c83031dba274443b821486070c0c38b8e9d0ad63ba2290c9fb11c614842eb8a150bae20aa290c5212e3920ae4de861f11cd148601480b9005607744158e9d023a1394290482b817200ac0ee856b1dd2148427685811dcd148601680190bfe20ac30283eb07c2287c4fc8ee71dbe14841de482b939a2a6c4d8456b811a3acc0b580911dc60e04239802d003213cc29a856b105620a43f087ed078e103c1f0842f07763b7a432c16b01ae13ccb1b88649d87023c04692429cfb287c477861f139939ce4d1871f14552906047808d06be4fa24fdd509143e19d4a408a2a929f39cc761823b1dd9238e048808d1e523ae4471894f143e39f4385870f2652290451487171e5e284ca41855913f627d273ec08d1d72023c7788db1017239f438b86751e2e2904515833f0e1a25c49dc89a3054a244c1498efaa4e30cfc78b4f6b83aa17f273ec08d1d720244b8f4a41811a3ae40478ef1004200b400c8f171ed60cfc4b849fb93ba5c8cb90494f8bfe1b9438083350baa02e401581d51dc200644fd808f1de207944a7927124b5253e0478ef102fa023475c808b1cfa02e411c95b1042a0cecaca48e3ae3a5c9447186070c0a234a471ca410172006401588e303ae3b840f281c51d96253c19981b8ae4b287c30388eeae4700b400c89dd077e102ca418a12ae430e7c78f571f8aa23cbc50949fb93f63b2ab8ec8e7142a187c4de4b678cca2d9aabfd57f05a15c6e9fe934f08c90b1e0198031058d5c6633285caa8e712ac205947310a2190a228c55f075e11449e95395806212ec0ac9394ae2f10542b7854c858b00c411382c5263247f4242815708495c56047809126313ee633383b51f715c4e11383612e23029c133570f8b3e069c9e9570d8e36334ab85c39f29a55b5e6dc96d71ccd20969488824ae131c7c5e856f187d20fd4b788e5eadaf0fa472f55b581a605cc0864b578d9a5b5c5ab8c0b98160ca4ada4b578d9a1b4c5fb8b5717895c1e1f48e5aadaf149c36686d32dae560ab7bc69d0c795b3e06680cb1c69573e35b86bd0d9a1b4c9dd92b32b9d509e70786a71c0d28d636786cd0c79228e28688a3284e5b3c08c8a34a84f143435b86bb284e5b3ab6ac44d20e528d651a96f6ad9f5b3c38e96d4ae0b1c74666443f887e53342dd57038d620b32b80c7dd10255bfe353863cadfb017c0dc803307795bee9619640adf3111c23c84a2adef1c1c9a196f5a5ba4d6ab79c59123d347a42d956f19cae017cb1e56ef99921c6c66356ed87f20ffc72856eb82f25ba613781c8adcf343438d8d0eadcb206428b56e38fba1f52b70c45520e55b7e0b895e0adbb0334b0d56d58d9a1b4cb6a48a3a212228ab6dc6cd0da21b4c6878be101e22a4ab6cc71d2add5b5e35d857314c55b565fb86cd0da235540788aa2ada704a428256d180a6) (ReplayFast.packedGroup 6 0x1a9ca1383f507d2382c7068457076e119424092b69bb7376c038829f09124e5a6edcf6704aa012c36886d31c1a0fa434e8e1313be376c7bec055020d277e36786d10da65b6c507861d13bd3dae24180c29ecf0954720c69f1c1d37feaa3946c9bfb01740834df78d9e1c243698663277a4adc6f8c08b11c6099a025cdff026a3d9c14f802f0d6e1af46ff80d90da61b3472095830626075c2ea82ef01b6012c3678fd30062006c368868f0d3e588c6f8803d03f23cbc1de8dfd07ea37da6fece01249637d26f8c6cf0da237c46fe8e0f1c1a496423783e927021d8c705880325e64b3a797c6d303f2570c7974f678d6e1af46ff80d90da61b3472095830622012c018801b004600a433180cd018a1c1c36786d1277604dc24f858d1ba20ef4241845f014d3906025801b004600a49de8e41019a03147218dc9093a029a720c04b0da61b3c7e98e09004600a49de846b0062006c368868f093e390c1de8e3d1c820fd499e4f29893e3bb47214e41ad0a586c75986a71c8537fe06886d30d9e3f4c0258dff004600a49de849f059600c400d868f1c82383c23586cf0da20ef470583f5267a586a720c0d10da61b3c7e9804b1bfe008c01493bd093e0b2c235868f007a3ca434e8eb31c813cbe36786cd0da634ac590819d17c13ca6025802300524ef424f803100361b3c36883bd1ca2517c34e8e669bef0f8c72c42cb8d9a1b4c11980ad019a03146f58dd1028604ac1248e431bee38a4ac182ef24ce1d6470781f9059537fe6ff804b00e61b4c3678fd301a2384401e8f0305de04540a38df91e32499c8fa87371e5201dc03d80cd03fa39943538e689e53012c018801b0d9e1b4475983bd0d4e3c7672983f51cc93c6617780b1015a05c4ad28e4b06023872781c6cd0da60ce4ac18e449bff012c0118029053e1a3c6ff849f018537fe28686d30d9e3f4c01180290e0e16340618487090611ac6ff81291dde376c6f5803d1dd93bbe01d88a31dda39642768df69ddb03341ff8e4189324a8c03b4dff8a1a01cc36986cf1fa6034401786cd028e0454070958303aa37fc7218e091c7e390470b8085019a0ffc1c093668097006c8e5804b1b661a9c75986a71b721b4c3678fd31b4a006c01886cd0da20ef46d785b103cb329438e8d2a8097006c01886cf0da20ef476381151b46019417786d30d9e3f4c6d280d1004600a401782331b5e012c34e8db90b625af46db817324ce1d6c39f877d26d6367c1248da9010e05ec39281a306fa07946d896231b4d3b1e36686d30672560c6d64eb7a51a125273ac6cf0da21b4cac883b7246a3adc1de803300624e14083963d005a00cc2178eb3053e1a3c9de846b0cee075c73a8ec7019a125440087352d0a01dc01d8dda9ceb1b443698db91b6236846d385d71ce93b1e36886d31cce383c6f581fd13bf277c58a4eb78da21b3c1db95910e0e0a7c3318019014647cc2324eb39d663adc763869f1cce394472c83ef246a36ca775c4a1076d3b8e36787090da2099c4fe8a3c9daf518497a82669d8f3b1c010829f27853b1e75b8eb3053e395c7338ec72c793ade75b83f907f639a40a18eb707f63acc73383e31cbe11ec76b8fef07f239a435b86bd053e3bac1888ee301164eea775c47b09f60f4c01688589dc73adc1fd86d31d66399c1f18e5f08f63fbc3678709053e198c95b826711c6216275bceb31d6e1a7c7334eb787c23acc75b869f1cb13ade0108eb3053e3adc42c8db29daf1b3436983392b0639224fec033003e27f275bceb3053e472c00c80531d6e21647284eb7853e3acc8e580191d6e007435b86bd0d9a1b4c1fb8ed71cca588c0a2812f0626560c7214ed7a3963b1e00c88589d6f21647334eb39d660fcc1ee83f107ea397c7348db9028a472c724801f16ae30862728c209d673acc94d8eb71d86395c2008dae9d870164b1e4eb7891a5b5c1f384011b613ace331848d0e0e1b3c38486d11d6e0edc759846504ce564424292b69d6f395c20083fd1b5e05047294eb38e0e1b3c36883b700be11941c283bc9d47497c0048e8980220f1a73ece7d2156438c0f18f129cfb39f40f881e51d8d39f684381fd1db5081673e908d040a3b0273ec1f903f63baa73acd09151a03c45ed4e71a88a5614ace47999fc61e6474c81e91fa91e663cc81eb1d1102567818e75012a39c47818e75012a3b1273acf0303ee07f40f28ed89ce307ac76044f5878a12ac27a4e6f87d20f7479349bd87e6465229fd3f7076d1126224853f2ced008601089bd1cde1c7433a89929cdf0084308860f11a5287620580971f6928562cb949093f712b453349f986520c7c4a149d1812e3e4a4dec021137a271c31188d2937b0084313862111d525664ac88f693630cc49eb49a9812e03c40b4499f894e144426448e78cca239a4acc89b133226244bd895d129f083c048808b011e023404b8f891ece102c0a7896a92131c74337899891cf157c1d7960891c7006401581b891131c7438d899e90ef102c9ea8536909b09d4936479983e2080c7e54021804202ec01685ff0f322a6c1e94799909a19d43cc484da97e28aa3ccc021005a0064015802929f91d7e11f820f2b7e1e622fec16104851486045808f28f508462ff83ef26f10086a848020829b022c047826501160064047802b0cce06e412f409583e2080c0fe908480430254477820503fa)) (q (ReplayFast.packedGroup 6 0x39b414596451ea927f60ed8f45028248d47ab8f4f13fa09bc0f38ded1bef49a47a14ded85ee05e475489e30f121f9ca7f41db851a01ac1e182890bd251840eb81db28b205047a3802b057e3d0c12f8f57027e049c11a8f4b1e7e07cc2768ac10a124c6c9e74debac820e466de84ed0721378e06680789bbf0e446eec02100d6378c1c08f531bba12146ef85d71e8a37a614480c29bbf37642378ddf0799379e177810e9bc737642378ddd078e377e2768dbc9bbb00846ec846f0fc220046ee8ddf1bb63d226efc06b2c1537763f188191bb2122c7ac84e9027e3d2c37c851c9bb7033c34a84989bb30fa41f28e6d072305047ab434d89060e42125c34d04961a1473b4dd7810e56ca6e8c57f1eb100060e5886f24aa0004a984dcf8882599a6e5c47308de3d4c7aa80912c8936fe2a492009b7b049c79f4db7a4d239b2005c00100164d526d1c48700e2179c7ad80211b431a2c0614b57a55e3cfa4fec13f1e95277e91a8f4e91b70fb41f48f570afe3d52426c12d1e9517969e892868bbf17942ef46a7a6de137233bc6771e4a0fa48c3467787ba0f8c79b451999922a140788bd0892f13fc36543dbab3e4f7a180c6f50a090b2e2558876853f164443b4247a87a3fca05fc0bf200210d47aa40bf886e10c47a9404b817e0b2c0258135028604a46d08db51b46228c27684eb1b6236dc038830080971a7405f82cb0096369c1238db51b5a1b347598db90df207bc590404b859602fc76386b70d7a0a7c037804b0d4e36e4010849f266227f2025c247017e0b2c763804b053e198c24b81d12c460f6a24bc7070e121b443698ed701163df40a39331091616321edc2cb017e091c6d68db51b6636c41f28b570da21b4c2768da3023e3684b6d85112089091e16580bf1b5a3b1c35b86bd02560c4c5ab84e5048e36c46d184f30b0236da165c2cb07b6050478143db8da61b3416595830672049c6f993351bc201ac1ed88a2859704fc1654457828239121edc4ed09d638fc7238301890e37da165c12700d61adc35e83131bee506433b8df6848f122412342498d9e1b4c0bf81b8848f588c2fc803307b506862768110817f1b4c36681a106720bbc1238249011602fc02587070d6e1af4119868f026a050c09482cb06020c5c959846b093e16342438eef1bf23c647258e6501a60334715808710990c0636886d30602115c28c867b2775115e0fe81e30d3a387a165c7070d7a1c2435d8ded1bbe375c1658dd902b2056c1aa919d0602573c6ee80712212078c6f384ed11b50b2e0bd82ef24b21d6c3b08793248a08546f1830126be37720d0c6d30da2012c1238f7d0492022c05f829f04660b2c22b812b266211ac0fc803d0e0e1a3c24f858d090e125c839842f13be01ec50c87330efa06824efc9df1dda0fb472c49dfae0e399224bcf2f2dda3c7222bc6d30d9a560c04586b70d7a0c4c33d92b28597091c04580bf007a0a7c34782cb02564cc4722846b1e510b2e36986d10096091c7be8de10492388c04580bf0d1e0b2c3538eb313bd0b2e6f08df301a601cc0a381931c860b2c03185811c8e11c46de87310ffa115c21784969b7b391c0b980d3010e1d643a395e102a209d4139962b1c7e38ec24493ba88af1b3c368961b1b95068671481a11bd5091e05f803d0326012c384866304ce37a422b80cd00ee1cc43ac8dcf1ba21b4c366833905de04a41238dbd24b236fa6e8cf2f1b91373e22b80cd1bd202fc01e80770e661cfc119946d26d610bc6e88f2f1b9d37466f4823310c2115c06680bf007a01dc399873f26d651b433187090326099c0258dd1026a37a41198457019a51b421780bf007a01dc399873f26d61b3c36883b71bc9374621781610d9e1b4412383b71c01091e047944f048e056a6e7c6cf0da2372e1db8e3c88af37a43318709017e064c133804b0466115c09b8135023e373c36886d3020e005c02e8dca9b9f1adc35e86cd0da60c44ac182811be6372471d8e17018a0bec7474dcb8e0e50a424f8dd10b1a0314a3684831cc1115e22b869f1bd5115e6f486630e1202fc0c98267009608cc34f845694170e2c8e249df93be39224fed3bb0621115e0478dd110c20584701944f02b6091c7978e42848f1c1c35b86bd0d9a1b4c35d8339028604a418b919d256502fe6f480bf019a376c720824713fa1b3c36988e3053e1a3c6ff8a0b1b9e372cb0d873b10061254235846f08ae030a6e7cddb1c821b3c369805f0372198c05f848d0e0e1b4412389fd077e119401284851bed282e36786d1085e282c6e2c05f077d282e2178dc51b9600fc2188dcf0d3a12146ea84270cda4bd4a7d8dc31b9a05f41398a0a9bff02fc6ed8e41048e27f4369804b0da208cc6ff8ee3086e3a446f2869d13be395a771c0cd28d937fe06686cf0da2017c6ff40bf9bb6390412386631dc602fa73ac0c528d902fe6f480be9cc3394421a8e609bd31a7475940bf9bb637a411980c528da376c05f8de98d3e374205fc42f1bb6390412389fd009639d405f8de9086a1a7c7284de98da21b4c73086a71cc63a444ef8de8817f1c1c36886d30d7602fa73ac039048e08cc31f866d25ea1a7434f8e1b1cce38a40be827303e2085c954969e817f4ba421580bf02b2153a720ce411bb637047b380c5046651b421b8e0b091a1a7473a4f679bb6198c38482670e0e1b3c368828d1d66) (q (ReplayFast.packedGroup 6 0x3d647a98f5502e6022437c925f006213941eb407980f2121c7ac80e31e7e11ac0b9847b1eaa1be406880b109023d4c044926c80f3006c03c91cb1cd901e613c8f4900620f4c27283d501c63cfc068807909f23d640b9811323ea1efc2ea80b12d02071e2fc8f4480f309e47a487bf00620f542ea83d301623d5c1b591f50e6e5a047a285ed1eb6100cb43400580f200140e3436b81c63cfc06884e5021d09e60718f3f01a200c43b7827b04fa09e47a28f4d1e8e0f4c1ea84e50baa53a49278ea4843700bc2b540e58eda1f3c3cb87690f0605f417d8215038e0a3c1b540e3816203440188dbb01c2038c0728f41010a159c2f9827f05160a141448f491e9a3d1c7a287bf067e019c2ef821b1ea23b1c7ac84971ea6242c23a92528437159c13f8f4905123d142fa828b1e9a0a147a3821b0f033b8c95d45f583d2079c4268e6c8437159c1448f4500ce03847a0828b1e9a0a147a3833f02fa09fc7a487bf0be6030404280b101a200c43c087830f261d9c93a821b02aa11cc31f8f008bbf159c1448f45050a3d1c0be827f1e921efc1458f4d018203847a080e501c602c46dd85d50bea177c7a88f5b03d639843c381c89dc70bcc7714f018a6610b47a94eef88063d5a2f9c0e11e82008c014816f02da3d6498d8f4c8acf00a401180c30be63d142fd846b00ce03847a080850162122c2428f591ea605bc29a8567016d3b8e0948f4a9daf07c403e4e6182da02c4068803102fa0cfc6eb925b02aa11cc3c085331ea61e4c216863f0435125e1eb8e61092d3b1e27e83d69d6700a40118ea988d6030a747c64f1c831c4c36545fb804600a437c80c308fe3d522b3c82d0acd17ce08a8e40861717cc2fd86ca81630c2c33f80b104d639de01781d69c8300bc0ea489f9c82044a185c0b104d60344017889f08fe122424584851eaa3d447ac8f531cee07741778dd906163cfc27992fb1c8347dcb20430b805e02c41358e7703ba36ec07080e506160c247a695031c8139de344889e93a7274c79f489f84d61dbe0118029018509de2f895fc816b540444f835c81633d141378f49005202c413b8f4d00464eea058cf45090a3d4c2458f5904e63d1c13b8f4d016a02c413580d1005e1a14118833b06a23d0429a890b0ede1f442b34e61890a193ca294e4184ea3d1a6fbd3031ead377e0f4963a9bbb09fc94147a5810e08d43d2400980120f1a6dec7171e99368e27283d28df3033437c49fd80ee001c1e4482f87ba4c9a3dfc0cb0df3068473646299e023d3a2b5c2ef03a90e460de8747000a54c2197c4ed02863d5a131c27b282d07ee237803d0802378c39d8803019a1a4424c41db8512122434641a1827e0e447ad86291ea207ec0a08f5707d60cbc1318f4d1e9606840938f3f05ea2b9a0d0c3911eb605047ab8f4b0c523d446ee8f55246a3d3c19782631e9a008403582ef0ad63d0c6de817109da06840ed87631e921f9c13d9649258a3d622b5c2ef0c523d441c88f5b03f605047ab92351e9e0cbc1318f4d00a205fc09396211e7e16b40b881a10ec220bc2b585d52b4507ee1c88f5b027e3d2c0fd8df68c530cbc96496228ad70fdc37c8628865f3d142b58f4902823d5c4fe8f51091239047a3817d04de0e447ad81eb004201ac093813f1e7e3d2c17b81c701861e1414587bf1e9a0de419749fd87223d6c0f581411eae09bc2eb83eb246a3d3c093813f1e7e3d2c27682f724e515ae1c88f5b004209fc153869f1eaa377c7a884891b450e462b58f51072222b47a4456ba396007c46b4391872227f46de4263a396007414381d704c617a47ad4263850e00740eb80531e9e01447a1813f1e9617fc131856b03f64a947a883e11631098e0358021050e098a725c38d07a93906244806b1c77023c4db4e2b8516235c244802d018507360e6924f29e125be79f85d509ca05f44b7828b1e9925be135817112dd388e79f8e0186123d324efc4e509e6277a6f4c1731e7e049c6e5cdcb1cd9374627e8f5892df0bec4b781cc9b4701ac06141cba58601f2098c06d05de11ac0938e6d02623d5c0e58f5108e638047a98f45012237a20e5c11908d60f640368119024e04c40e58f5502523d2c7ab8e6d015e0bbc2ea96a50bf2179c7a38f451eb63a940f684031bf1072e237846d08e23d447a98f591b465982098c1271cda02bc05a846b02320bbc0988f4b1ba23d54237846d1ea23d4c9c996611e9e17542fc961b1e8a1cc40f69255039537460988f4b024e39b405780b508d604647118f5108ee3742711c2ef1b764e4cb4c83d31e9e1754379838d007e0c1c7a281ed1e21380e38b8f589c0302bc05a846b07da11cc7a9809101860a1413f8f471e9205f40f48dff838e37e6924807c9bdb0e24a124deb84de033c24584851eb23d4c044846f00d237646f587e124ea05cc6de4dcb9bb23d2406781f5007a01e439887dd091612147ac8f532c8213cc2748f3f13c704ac7ab49df823a3cfa0edc1f313c63d144ef87e30fce47d439d94f1021e04447a08003015a05c40b9808d00ea3d347ac8e6d050e076cb228f5b1bbe3d524efc9e31e8a277c73680cb07da59c43988759021e044400880b3078d277e4ef84771eb20a246e549dfa9fe277a4f1c26f05ee05e475489e30f0a1e2492a91f50fce1cc4a78810f02223d040088003015a05c40b9808d078e01d47a68f591bb2) (ReplayFast.packedGroup 6 0x9e214ec171060a3d32125c1871e8a068473680bd03d20f0c002824b1e9a0a2c14e83051e7e4cc40468f4102de380a182c1731c050a760c38f45010e11bc0d08e6d07d202f413781e90f7e09e6031876a8497061c7a2817d010e11bc0d08e6d07d202f413781e90f7e018c3b581a11cda0fa405e81871e8a09bc0f487bf1bfe05c479f81871dc63d120c3c289030d07ee02f85c7261237b20c3c1871eaa01bc07180212505061e03780bd0f7e0684736806304963d6c01082030d2a1004061846b067a12247a88187091612140ee8f591ea60bbc13c808903f63cfc18283091e960a747a641fb89e6227cb2080030fce1cec0fd433d9eb60cf42fc8f50867b17540d08e6d080202f43df84851ea64a9c3f3873b2d0d092e2f4824b1ea202f40d08e6d28b23d0c0fa81d7030e5382125c5ed04950c1e4ea8f58817b02f47a4428d8882128a0fdc3e91bc502f605e88ad1eb502f60d08e6d004202f42ea828d060e3d1403792f51e860cf47a88ddd03f50cf613d824a860f02f401085d71ea2072e13f93c2817b068473681cb00de3d140f888e5039602f433a82a6853306240eb41fb83f63d52141c3ef0e45072e01081a11cda377413f8f5501861be42008489090a3d447a992a70fce1cec141828d271a00f47a192f503963d12146c1a11cda07c40fe8f4525ea3d0a141c0211bba3d540d08e6d090a3d4c2448f51254e1f9c39d848b1eb2100437c81cb1e8a17dc03b81a11cda01e46dd8003007e00f47a78f43247605fc6f682ef060e274a0e5c1a11dae39b20dfcdd11e7d02de23783dd25cd00167a88f45000a06fc7a1400584de01a437c846b00f212142458f531eb202241c08dd9016e1d3c3a39275248a1cc43f083c713be0bbc0028db6816f05cc79f81a1016e39b40e59640837f0a346f58dca830f0a342428f5309163d646ec8381011205dc03486f908d601e40df817f030e3d0c7a3826d046a37a43d2874f24ea1a8c34a87970fc2506c1e383c90c82277c27884ef09e64af479f833d1c0109e60b981751c45092e24494e0846307a43df92c684370e0c6ed88d71eb507269fe8f52838f3cfc0b88b5682ab473c7a740e58b361742071c0e51e923d6c071847f034239b40e381e902aa3d120e3c58b1eae1efc34d847f039208c47a387310f22086c7a28289038d08c60d08e6d08fe01f41fc83ed1e9e4cbc7a8421ba4aa496c95d85d502523cfc17d8f4d05161a3431f84628393068473683190d3611fc04782852d4a4cc403880611e7e3d440a18f5709da01f496196411ea63ab432985d51b9e18a20e3c06f0bd2590ca2c868d1e8e3d0c31f941a81c703947ad8f4b1e921a6c23f858b1eae072407180c3011e3d1c0e38f450bd21a348ec821a838f3d2c0f38f5703921efc34d847f0462495439881a1038d08c67a5925b2576175417b868d1e7e4764998821bae2a18ca0e4c7bf04d60a2c14282891e9a3d1c7a282f306f2079c95d878324aa1e9c3988299046a3d0c93481c79cda01f41fc83ed1e9e3d440dec38311ad055614485e929c1039613f926b1eb5038e0358458816f13a44f140b180f200ac00c802d012200847a98f5b08e63d442f394fc80f336ec01880791ea202dc7a080e701d202c4235847708e63d647a985491d1e10b2058c023005203947ac91e5038e06f40aa8f4501c63cfc05880d105160a147a68f4702e20bec93e41c78f7e09fc7a44155851206f40aa80791ea2038c79f80d1005e068473683e91cee17541e687e323ea379c0ea41bd80f23d440718f3f09da3d5c07285811eb105560728f59004600a4061847d1ea9044e14481d481cb03947a480e31e7e05cc03c8f5109e602c4068827f0bf6497c05b8f41006200bc04380891e8e044c7a940e58f7e02dc7a08031005e039404380891e8e3d4c1428113890a194c1188157085903960718f3f016205cc03c8f5109e6034492f40138fca004c1e740b7816e008c014827f0bf6030c0718f3f02d6021403c8f5100ca02c42358485091611fc3a88f531eb23d543f3838109e637641e340b79e921efc0718f3f02d602c4042806502261d443e880b71e8a039417d8f4d0e2e3d6403c8f5101c63cfc279816b0ad1044e0718f3f016e3d1407282fb06d503967a480e50f7e3acc08940e58f7e02dc7a280e31e7e05ac03c8f510162034401880c105160a147a68f4705f60cfc072811302aa11cc2998f530d0e10b2089c0e31e7e02140b580d1016249b205bc02300520a2475480e300f20a242fd8f3f02d602147a88065016203440118029016e47d410d92fb23ca3d6203cd6911cda044c2ea807905de038c79f80b10062008c0148dbb092e3d1417d8f4d037a02b40b9816b1eb23d0424380e701d2504c9dd8f471e9205f40f481c924aa1cc403e83d30bd613e47778f5a837b125c7a296911cda044c0de81f10bce3d6a0dec0310052008c00d80e31e7e01e417d8f4d0162044c2ea81c72d2239b414182ef04f23d241bb8f5f10b23d5437c8dd71e8e504c7a080eb010a12e40de81791e86092c1e9427981c63cfcb488e6d0226175405880d100621efc0f484892c3247d413c428384fa0a0c7a48f470f7e07a46eb44978bf2044a0e3c1c706d70dac7a641c7822601e40718f3f05f6071a1b5c46b004600a48b342799b460432089c03107aa038c79f80b101a211ac243848108f6)))) (q (q (ReplayFast.packedGroup 6 0x4b4256ed2f11b9e4efa43ec51510f9299e33493b893db1644a004931926230224f1d1672685277e293850893ab1b44a0549d3a8ea202a49ac5910c0a1762498c931126a4ed210dc21b232926de2578a47260125be251858c83bb07748d7835482c703c40b1490b876e0ef402c91e091cb2dec5868add065a2f3246dc8db179e30341918bb691b7236c612832918b9236e18d831f19e5227e0ef926e90ff09a412f83612d352166b5e86a8909b157c26d47e58b32299a3efc60d283d1f6e5d282d48f9f0c44189828705311efe32f85cc83bb0a1c0ee47a78b8618da3d2c40b299e190a3cbc14f0685039632c80e484131e2c10447898566217a24ac46f09291e1e02283a10fb6026a3c2c19f106e1ebc3c1d7030b691e0619a94648edf44f486081df21f513c654d833883df07bc278476da94234341cd8d3c8d331a64388476b8b221b7435a4769855e55aa3afc5e92cb91d5630195268e8f3c8c2198f208df31be43a38b248ea30e341e9474f805e00cc88c8b6707791d2e5ec8bd3073e2f523a3cb230df20e6458c472380ba4c7237cc9ed16451a8e2348559085a1182339c47709d20f1cb8085168ce31bac38c4645a3fe1c62057c7df0e660f1c05780768c8311e4212456588ea1592314c0d50ea9085623a9430821705f408582148bf70e7c9cf45f781be41d22fac227058a45722f9c64528ee0d022efc2b52bce2dba2ebd3c1035a04c22b5c055014d06fe0d6870b0e1e06fc9f882ea8ad312f425d91c28acf1954133848529f108162b386010c162c620f7ce7d03de08122b3cb1b0c2e2d0a278ce7d040a07b40f08ed489df00cc24bc28504550cbe0ce832f05a9118e017801b036d1166a2385b4879f4f042e743cd8cba089c1b08266879719848dc43c997f22b5c5ac8fdb17f50e46339867086f30d8cad382ea86d7173c2e986c70e1a0baa19fc39f0b650cf615a833101fe0ba2197d49d0b6d0c2602d8051028d0c1e15a833124650c160ce94bc85f70d8c9f14283850619d44cd429d8cd2097c134870f06c2416423242838dae1c7466c4279812201bc14491f2849711e42238428846b02447b54005800a3e6c7bb82351f1908f636086c9062108c63679538843719dc1fa8f2c8393198c33484a2838f102c9d3948c837f0eb41da84d92b4106862ac8154830f08f496a82cc82ab1b4cb0941318cce1742071c75701e902f628889828167197411386548163107499d40798356041417540138d8e1afc187400b8b2e1d7a003c0db02b50016002910b0472428a002c23b046e4252001c2b72cad00060008f51091200047a8800700063cfc0b88f4d02d63d04046807102e64c6c7ac4003800600047a88071017a061c7a281a11cda07a403c811d05de00143989255257638ec7a34005800600147aa80011ea2068473680bd030e3d140f4800f27263d3a001c0051eaa00047a88071034239b405e81871e8a07a43df800b1e9a50a47a380030baa496c92a8731002613ec6fb4013830e3d140008f5100e2002c7a694291e8e000c0038f3f02d63d04046896f0185000e0058f4d000e000c1828f3e800700147aa800300023d440c38f45017a1efc0d08e6d09f63d5c1ff93fd04623d4c4008493043650f2005c00700023d440b88175037d001e0028f55000600047a880bd030e3d1413781a11cda07a43df80071e9e00fc1fa874b001602242ea81c8800f00047a8838300263d1c04780011ea201c44db80011ea212047a9808901620f5c2ea80068163139405e81871e8a09bc3df81a11cda018c00180011ea212047a980890ea21f440028f55090e0c1a009c0051eaa000c0008f51017a061c7a2826f034239b40f487bf00c6021c6eb92750baa1cd400792ed1e9d003e01f83f51bc5001600180011ea201c405e81871e8a09bc0d08e6d03d21efc031847b01c6008406182851e8e021c00292751bae1cd42ea938302a900160008f5100e211ec071802101860a2c0024007800602f40c38f4504de068473681e90f7e018c1c840059e9a05d40094003800a3d6405e81871e8a09bc3df81a11cda07a400181c71e9a00047a8807101624c6a002c0bd030e3d1413787bf034239b40f48003038e3d340008f5100e211c423a8f551ea60a2c932400380023d4403881a11cda02f40c38f4503d21efc03c8131023a13ec27e8f571eb211c423a8f551ea6038c058926508065a1c98f82850e623d347a392550f01000603c80010166000c00384e502620472000c1871e8a00147aa800f034239b405e81e904de00043df872307da3d5c0958f3f02e6004e2c18f588003061c7a280051eaa003c05e826f034239b40f487bf00f2000c00384e5023a0bbc0004007800601b4009847308ee3d4c0038f58802700147aa80bd030e3d1413781a11cda07a43df8013001f175c0714007800a3d540d08e6d24ca236c0028f55017a061c7a281a11cda07a407182850bae3d1c92d878924aa1f9c39883cb000e377a001c0051eaa02f40c38f4504de068473681e90f7e3cfc0078f4b0496175407183ef050611dc7ac832f1b7a07a417d96a10f0a49548fa873129d2000c6ef424b800a3d5405e81871e8a068473681e90f7e038c2eb83ef04963d1c6fc925a849726ecb524005878602f40c38f4504de068473681e90f7e00141f4846f04963d1c0478285018601b479f829d10fe) (q (ReplayFast.packedGroup 6 0x597a21cc40b0e1e1c9c41c87f1104210e48c9948c8fa32a141b189d90fa222bc5564a1b950a22d638f8ab4915f0d8c52e836114e20abc5428a3b033a21fc3d9883b116a2ad450d8925115e2ac245ac36314ba28ec0ce836114e20abc25088b513cf19bc55948b58e1e1c34a5e94870bfe0e5478086a88fa322d445c970f0fa206bc8d9852d2d7d1f461d788b511721c3c9e986c50fa1276652e8327147522be2c9867f156521fe19395548fa31384098810116dd1e6631d8f9e8f27053c5de4761978e294c0a78bba8e872ef42bbd4711d1d15967f29225177909467df825104b650749fc933a84e7467c944423d895a3f5c2918df91d660e0c26d4219803259fa0edd6e110fd008e01183611059043e2b9943481af07a437c4023804619d408c86f501ae14342b9810f0a1105f6045825e821f1c3c2c68505096e4d3a011d4a906c215dc0ae811900461bd417780d70a1a13941b1870f0e1a08642b9871926b60dd4a1a8a630a12477c1b396a509124b749cb92650caa0064010868d03b617542f3867726ca472c18c825f032605f4087927b1d7e417c0f488c2821f415c06a823d021e3abc7b1902b204e00ec0f481610e8508f63b0876323ea49143e88737047a495c7528ef2847b440c2b290fc82fb434c8349035221609cc0be42198ae60d842bb815d0232035c28683630e1e1c342c6943514c614248ef847b1e4212e408c86f505de1c641ba89e328524e5c00c80210caa041c34681db0002179c8e58fc91d323f1415387992c69008e3c0821906c2519c2b98022822300c400f81068047008c06b850d0e1e1634a1a823c8047035c28683630e1e1c2408c8793115e005c011806b022122be45785732ca122beb7a93ce8f27046437a84ad1bce526478c952101f61e4c4828f0a8f2723fc3c9959e90535744abc4219a95208623c9c3831bf11d9e38491810b320eb4ac58d3c847b04a43b3850884330d8406b850d0ae61c3c2c6823d0432142211ec23d01ae15cc387850d0b1a50d44c0876788f6278a11ec3610ae61e4c11e4163829e58549098162847b0d841b1857701ae15cc414850d0e1e50d42c682330ece0864284847b105a298c45791db13462f4428c80c3246208f43b983190f625852457c51518be2efc57f814f01e20cac62c8162905b47fc9a1421984324d0a414c79319be145465147938dce1e043224767950a14545394287a43a0d0a06bc70f0a4e035c9ad423d847a0a1c33b427180be4aaa136ca51065229aa06bd36501ad0446083814681af035c1b0857702ba149c272826d05de04648088583286a420c28481731e42044483f876308ea2762136c52706c215dc0ae80d720ca13948ff907104e209b48368583026a04a409f9435210614248078fc720223af479095e100ca032c83f9261011211d493a426d863251ac1b183610aee0574ac1906c81af4d0c06b85270ae650d42bb84e506c208642848f2104da09f49b0426da28a44fc797903081af149c2b99435295215dc1b0870926860864b28850923be035c79091ff265611ec4f1802111ae468210cc11928c64c7a06bd4350aee13941b196510a1211eca148f3f01ae414c0b7853508ea1594414882d0ece39f4755813f026651ac7e18db729ea48cc7b08287272d035e27294350a1211eca148f3f04da1c348ef84070caa15dc1b1823302d630243ad876323ea1e4c3e8856501ae0864aab8e7d018e3cec94d8fba8433103410c92dd029e22ba06bcc090eb61d9c0b580d702a64b7400c802913ce24b408380f120153cfe88a90291e5f05bc29a84751e533f0460445658a6a15926dbd03d20a614d46db4f21a4ca0e2c9008683269d3c769028dfc839b0314985417d82fa073278cc4ad28113c46b7a87188aef0d842bb45b1a07e40642d89036977b0da41a145778aee1bb45de86449e171b1c3e74305855e0c12281c4b50a053b5e10d8cfc95a30ca45684e938e1e1c342e880e52ca9321e25086a8977b12d438787090aee3a4c76b854d090a4dd41c793e094df321c53780f11779140e281854c9e0715b44be4f0184b211a2777d66509c1140e25a940726ea140a771d4e70a993b5e25a8e93275644ea76ac59b0e1a17349fb94029d8f05642a94eb381f6040401a494b822a252a56ec55715b939be1f38e6e93f71b444fd441988324e52754c3612d553a3e19096269cfb021cb5c4e778aaa4672736c4732ab139862ad945c905f11bc41741a18cd2068271dc24d244d076e2fc81da80f30d8c03c4e238abe5302701c5552e2d242648488889c0319849ac4dff818a59aa6fcc5232d6d37de27496489bd7155c9df4de98cb24cda6f3c4ad2d5d378e2ad95d892a70dcc4a947a988d61ea26ecd0c52539375e2ac95cc9ba3186c88d4dcb9f8257826ded1eb120211926ddc1b503720604b584db7ac0652e45ff4da3a9ea3fac4b64d3d80b648a2604c16b2cf9026611b8098851b11e41464bd98a921dea5e6c2850ca64e8233bc6c11e15086e10d867707da0f941ef8f228437086c5e683f907e23caa5e6d17d07fe3c7a10dc21b22fd2edeaa69158974b156c295858c93a71644301851113a52dee36f900696df03ec9e04b578dca543cabd88f9851223e24e9c9d3240d06460e881909687274c7fc4b258ab614ac8ab96692646137205ad04b01692c8e3778bef057a0dc48274b0da3d6) (ReplayFast.packedGroup 6 0x25c12249398c0e5492492c6072a81247e2a0893691db101c23248d18d923a32465c55527fd043e2ab93e480e3078c80f406f8d921382036d177059d018641b87af2e06249200bc8cb11da005c18c83352aa1009629893f4802f23b418c80612052272419b88ed063201844a294f311da0c6448f806111a2232c00b80250bfe043c4d7806d032606e454a86312b121ecc4e189bb0f1a0a548d4406d91da1bf418c806111a2232c813807100de01b4318862f136a26ec0ce81c5211258bc80a410f91da1bf408740ad815a01da476c8cb295a554449c893f11961c74a5688cb12ae0c8447650298e3a232a49cc8cb295a24e446594ad064e0ca447650278e3e270a80cc1e71d892686b6682b71f6925ce3318154927f1bbca8842f5873e274a179c2f505e6409a48cc55b0b190bde17b90e691972684a6d893f2032536c4d089732a22246419588caa0331bbc4d094db127f24fc19288ca93432684371897329562682808c511240d403e0fa8ee6a00f164430085b2a0030d7c1e54ffd895e46d27fccff91ffa364c30f8d309ffb184c3038d2a9ff32c845a38605169525d64ba8f392c62465a737c655050a59ea4bac9751cde3cc27f9d0970dfa42824ffc665075e157c4ff4fef828248d42714c538d9e314c81c4feb8cbe18c429793f49a7b1b44ac584d31a793f8e2cf817f0b993f5e04680c2987b30f418d8cbe8f471e8c7d180cf1f1d1e8e06380c9223d08fe3d1823e9fab3f544fbd55d13ee34a43138b449fab3f5469b968916a13f564f889f70c322c827e8c4812d7647aa7e5c09700013f261de83b90cca55ea4dec3e113793f1e8c6919b07ba46927a2c3311e8a5882751cea319561c6c6564fc5865a3f12751c71d0e3e34da006d56f19aa143c66440099d46003400445458a8a120caee4fc58c460a548914fc3911239ca7e0cce70e3e365a7ddc17f2b453ed61b083549f2720c42ee4f8d9652354c30c8d4a9f130a3c14a8ba69f0b0a541498a2c9eef156c2714f6ba36613827b3c4ed09d644e27b0cf611ece33541928b049ecf0c8c1908b369ec71c6c5874f6195d631241968c1a89bf3acc26f4f5b856a0cc41884f59895632fa7abc6cb097b12f425d80349eab3d5462a8aef065a307a7aacf55168e0c846734f55864a0c8c5844a5f98ba33cc1b48c9a946328c47aa8a5f064a2a127aac321065a29aa518ca3114760c8c5194f538e3a1c6c65c4f5194ba3d3e51d832715093d36ac38c0c9e9757c465d4f4982fe1d340dc836305cd3d1e5a88ac905262c427a2d22b0e1a172a7a1c4b528ca1b9c2b696d29e83134c8f148778b2e21da79fc71925ba163279dce911bfa1742374c3350dd252da22dc45b20e53cbe24280b29e4335ec1e28d9a9e0313cc6e54ef386c2089c93f4ed582b60d7275fc4852c653abe417939126d53a96045825f1205271604789c49cfb021492e4e6d89d630223f7c3e90fdd36de94c86fa94a3009c6f548299052477a17bc2f72085286e02983be93cf12d4282406b82920a2c03588b52916030a45ac4210aaa15bc2a848afad7a1c623f4d1f718111f4673692b92c8119062ae84a109a11166147819b08b1134623280a108bd10e607884a7073e51f214ec4ab029e1e92128ca9304a22ab421c8a9f00462a8c1b18a5d06c229c45428ff9115e203a128ca1b0c822a5c0118aa308722a7c253836314ba0d8453882af0e1e1c34549850f0cea12841288ab104b21b74234839509a2529a128c641152e286c25087e914762a4c3e88ab10c26008c55183c50dba10e454f84a706c629741b08a71055e0a7495f858f0b2e0944559429d94361c343208a970942008c55186dd08722a7c253836314ba0d8453882af150a478414e825f083a29441068ab320360d023f4c70f0e121c3412e825308d2171c35447d18e1a460431582530d51101628792090fd21012320c7d1116a190454948b586c229c41b18a5d00462a8c21c8a9f116a2ab43e88ab10dba10bc25382af13ce2a4c76a839926e62aca4f3c50f152522d60118aa30fa22ac421c8a9f094e0d8c52e836114e20abc542876b115f1edc45a47d188722a7c1b08a71150a0d8c52e8023154622bc55a8a9325be203c3db87d1155a22d643f8a3a8fa3460451d81932d8d190621c8a9f00462a8c1cc850f094e0d8c52e836114e20abc55886dd294e18ec268c59713cd10e638784392bb210e438784d10a5a136a268c4af154e134425886c501da22bc55a836314ba0d8453882af150a008c5518a3b064e4a243d68e7d156619b4099802315460d8c52e836114e20abc3e88a97115e2ad455387ad1cfa2acc3d9883b08722a4c55883d716de086c5568641280604c2457c71f150910e6542843911691fc60ce86190ed110e61b18a5d150a28ec1ca87d1152e0d8453882af00462a8c4578aa709561fc4129866f156639f43d6887f155a460455886dd0b2e14b421c47f193ce1f4454b836300460d8453888af154e1c3c6db8a9314ba2a1451d8327072a0abc551840b1cfa1eb43f8887f059a10f4556819301260eb48c0825f07ae2ac4a3083c521e2077c8994e7d895619d47fe8ab0915f2a1452e8e7d0f5a29444574e7d94ba2a1451d8327251203b4a614db7acee471c9d84c59890a53da528c36914a229aa5b7c6050b225a52528c36713b31bbc2b88718915f1f0425792870292))) (q (ReplayFast.packedGroup 6 0x596c25494848d6b2a445ef80f1094e132c40787b71fca1ad254ac0170dc615cc2928f10951b0cdca5641558cd205524b7c57326b611fc4b74a8b8ae24f2252ac5712cbe55d42a849838dc6155452a40bd817a32720afc98302be005ca4593b4817b02f465048538b221b74429498393063a8c0af85590dc62956298901e946f4da42a849839d46057c298883290ff28dcaa748338aaa15c480f896f0d8239da3a1d2f917791c0e0a787428be71574250866103cb25f420980a509a2007c3bd415f82be07942b2c017292a4ed21a1d3cb068507968448ea32a123a8c0af907103ca15942f98d2917062f7c157819f0a62564c38186370b261e9633f8d328be71b8c83a871f177e455ca8f863715fe3054b64867f1951159684781e50be632ac5ef8a9101e2053c2b286b5a2ae30ca2f9c0170d9a41fc25486690d6a17cc38f89770aba46e4419802306ce32849f98a270dc2158490a8da10b22329a2f9c71f14e507960f285f3211d08fe11f94928be712a483f87a519562e0c8ab8c33056617cc6998a91029e2ef43e2867f1a5e16444c145f386d20acc2c9820f0be51e9625486b50e3e2db42ae8a73029e1e94654883306ce289c9a1867f0ac2328465386e11b2120ce00b814f12ee12a437182870ac214c479f47a58566164ca3c46b58e3e1aae8ab8c1483cb1b341b191ba82bf07940af86ab19ee31cc67a8cf9193a19bc35a8cfc8f033f6c0cd828f047f08fc41f46b58b2612a433a8cfb0d6a455c61446b585661b7c35a87cb177a053c54346ab83ca057c3c08d051a0e19bc685887f18ea1e942558d030d5612942058b150c0e15cc2c9955f10a220cc5c5906a90ff19d468447a58b261e940a78a888f0307940af8a550cde2a2c54a87810cea34723c0c66f15162a546518d1f10fe129c68887810ae61b8c322487f873e2a346168b170c0e296ca69850d107e50443db887f17ad2a561cf8439152a112c6964a9589522a348ab8c30951b164415986df294e2d848f44a8b98f210e463f4a558cea31ec68d84a91a4a19bc69385970f4a053c54541e583ca327438e8d0093d30acc36d883893071b7c41c47298c3a180c58d45798c222c620f2c1e51a461c7465141e582be079439489830cea0e7c2bc8cad1952329c30184088af315e41cf84090e3a34d24c1cd0f0e3a327a394c66f02bd15e638e8ff882bf33fc847907f1d46057c844843988160e7c10285ff2b2614343948d491015057e0af8d330e3e32a2204c40b27f50816205839f27f5057e67f815f193e44140afc205081219fc0af907f073e10e46908d1d200e20f44068a950a1a131c4c184a5285e344221cc4a920fe0e7c21c84090cfe440c83f839f081219fc7574439881219fc5468c72881319fc83296e7040a18cc304815f02920edc695839f209210e41cf8d211a5e1024aa0443982be0e7c8248c77073e05248039059081320f44068835243212a49cd87290a72132c20484eb02e627a4b2542058cfe33fc84482051d46274c21c8a8d094a41fc1cf85791a5e43f428684c7101620ecaa08607163d15e684685790c02432221cd0891d460814252907f073e10e483490fb152a34742868a55200d10e683f8ea31a4234bc87d8591087139ee01793b6951b31ec82f8c7493a71a14aee42058cfe33fc84489d320fe0e7c82f82051a4234bc2548e7a840b274c83f839f040a3474803883d101a2a5428692070a4a3442102d07f151a18641024a8d93a641fc82f839f076e18dcac990770a1a053c394880b1076401c5464579873e0edc31b95930af2415a82fc39f18f2320463e90c1200d274e33f90652dce18cc30483b7212a4754695839f20ee417c4e990e6a12b18cc30483b71a560e7c83b90951a42439e640814f1521425682c839f20ee415c84a90e6a20b1c7c68644398d9a19740aa8711004610e2881cd2f1cf743f42868729101620ecaa086071cf541a6366865d02aa1c44011906893a742544e94c778e3634c24e9c39f190631f487389d3200e31dc41e86ed291e140284ac14f212943ee254839f1d5e32045c18d2f21f643f669785912b26535c2ff8c33067e0acca9150fb8a1a1ca4405883b1fb62c7a757ceaf0e3e329caa090c1907a2034394850d15293abe7578204887310e468d8d051a423444a7684a720d110e683f908909520e7c8348c811a5e2a445ef8d17055e1b7421c5069a0d2432430090c10e3e0abc5df50e7873e320c63e89d30ae631da864c71f194d43062c891e90e3e1b7465050958e362a4a67fccff0e3e3272847cd21211b1c7c65150899a1a1c7c64f50838dba164497c507f9a5241d638f8ca4a0e33204834c71f18bd4196680871b19fd417e69090598e36348a82bd18f230a14d483b4d2b9a561c6c6944aa1844e2a84059505381522cac02b80e4a09f4f6c2a65043a7921b1481bc559083a02c4b3c8550a06b343ca858d2aa063005c25e959b0069193e2aa85710d8a193c2a6502b8dc6155c295901ea053005c96d50278aae12bc2b8852d1cee50246f5858d15ba110433784a2a03f005c2b8948b1e7d40562ac92d89d5f183430c8d249cf7081458f4ce98cca47725a1c66123b92a5631b95929393005c0458f7d006a46cc4e1c3a9109926ee2798eae8e8f1d1c73d49b58b2e33a24d7c1ad0cce56aa4abc1df1b4d25161e290f2927f0e742c88b42848b) (q (ReplayFast.packedGroup 6 0x2c3a8cec4b918e946560788000a2371b3c2e0911a9dc71b142b88ee2a3271b6436b917d8e3a333a8bbc71d18dd459e1d59718a00f1c6c8035161a6321a142124611a8c218428a8c5992a1e0e0c6174623a2a2188a8aeca3315ee053c583515180422c6a18bc6ef2d3a0a2418b49df8232277a08dc4b9023544163329104a12b0eb484a514f875e5c62311c6f70e3a3a8c31386228b9f00842ff85cf0ba61b142ce859f0e163acc270513f897a153289ec2b50206587289cc1370b19188e3118621161d28062ce859f01f918460eb827b04c1183e30786f714022c7c3088d2e8c1f189c310860f169144ce1988f9d18e9188e57f8623195542562cc83b52129447e21c8eb32c19076eaad85d31f3e076a08dc6f50235446e26786caa22b4ba4013510ba3320992884c6cf004217fc6d08ded2a89441601085ff0ba60eac5b35103a6c61732880d269028d20a62ce8828893b127406150fd8aaa1c42763c0210bfe198c63d86a89ba31c7458449cf939e2b624b0c033003e06da394c9610906155a2bccdd10e5237442bc4557895e155c2a9cec701b6154a87dc6c50a99439e5558ad6a1831b4425786caa12b1b4421c8e76a11f4b2c187507f828604ac189507588c612fa838c7050d5141ae330864081fb041407e43a98abe41a426e84db07523aca834c55f096210e475983b109c5168e2d286c50b463acc26e506584c21e94132490b9216380282fc5f90a114166b5684dca0af128442c897ca073036c3de501f8e3a2f3a803c71d15053e8e2b98f3e962b2c5494440fd81fa00d27d0c555203d3e7616096069ee71c6c38e8ce49e671a2c777c689018539fe73f8c15064a2bfa73fc323065a2b9a69ec4b71ebd34a62549485251134960188158990f19846434d098a3e3c62618c10329851a0e2ae81548d031a0434180c293730acc4a3c20f18611e9602b81b882bf30ac0af86e90f49234e82583168f4b30ac0af852f2b2617fc68387a5163619bc4dc8923128e2704b6488d29a0f14bc69e4d05a36a056c0038eee98e7083c32445798af23492618c40b0956053c880853c985730c44e68c2a98631c744bb8c2b96361e92528c66f0ae2294258ac14f2945210641a884128b51e960af8b150f4a32944bb8ea32b2617fc2ad85db0aea30ac5df86e9182a2bfcb648ca90d0e030a615cb151a7a3a8a3d2cb151d46476419b95930c6e17fc0af86e90e3e34a45ef8c33163e5b243d24c01895e4fac5ead36f2cbd2e2e0a791b69703040c4d84b1582be14ac75148ed990632b41b48c348e971d2c476843308623e72476d14f086e3e823a3c7471e6610c421b8e7e8e973e8c8b0843522a11ad6153825e8bb71b8c79f42a584fe0a9222cc2a704c10b1e1638750867f056c00384630005057e5c586cd067e327c68386b502be2a3458a85db0cc212842ae8c73186219d45ee8d030ac215c46848b811a0a16447ed8607106a116490c809311da46b22edc33f162a2f543668d070d6a057c3378d0b0b261d2c2b885550cea26545ee8d0918562e0430385da8e970cfc35a8d07151219bc6858cf517aa2c540ce867b1a0a10a4205874b170206d404b80ab1ee51d2e0af86b5067e341c67a8bd5193e0d8433a8d09162a0c9c0ce874b0c0e52f441a96c90d6648646158c01236d40062c8809708b134f619b91d88e97181c492940f033a1d2a00bc0171a793dae00b8f6a938b005c4e24fd7802e3f5a7abc0171ead12f600b84bc9e7f005c79f44df802e137a629c01718a508f600b823c915f005c4574eb3802e3aca3b3c0170ecd252e00b894a93c7005c4f14f8b802e4b7242cc01710b106fe00b81be879f005c1e74379802e0de22b4c0170ad1175e00b85d6846b005c11a474f802e1d3a2fbc0170bed241600b89049ebf005ca6345df802e177a7a1c01727650e4600b83909c57005c7154ded802e37b20fdc01703f53c4600b928e9bbb005c6ee4eaf802e459a1edc01707b539de00b95c69b43005c9e04d91802e40e23a4c0170e91352600b96bc9a5b005c7c54d2b802e569a24dc0170935349e00b95609a3f005cacf4d1d802e3d7a5b3c01716cd346e00b92b69a23005ca144cff802e50fa63fc017277531ee00b93bc98f3005c9cb4c77802e4c6a63ac0172385030e00b80c2806b005c01a4439802e46ca19fcb8b0d6a057c63a833f0ae631cc21c433f802e1ad433e833f292a4eca19fcb8b0a62564c2ff94ad06321ad490b915718f231dc63a867b0cfa10e42b8833f094e12a4688433f867e2f4c6148b13127233ea19fc39f18f6132c405880f10761edc19f95410d620b3c5ed4c7b802e03c449180c28873005c29895930cde1a6c2c68555276a269c4d98439138130c600b84a10cc219ec6184c798d6a227458d4c77951a2e2a63ac6b513722c6a5ebc84f10852e2e35a8b8b17ad31ce00b8c2d0942198433d8573186319f43379397004e4782616c6d320012f5e4bb8b1a97171ad438e8b61939a2c6e00b93b496330dc49a1476d802e0adc1af867b268619f4a1f46b5a112005c35a8977194a3a8c5468bbf0a62455cac98c1515fe17fc31b96c90d1232a434380c28d6b3a8c366815f0e3e34a45468bdf0d6a15745338b83033e14c48ab9593186618dc2ff94370f491ad638f8a9102be3a8c5468bdf01e234a43b686b51a2e15cc2929465132a3d0c18c8c331a42) (ReplayFast.packedGroup 6 0x32c48d98c6485f30d0428982f8868329cc6538c5f0e52165c4f487f485f30c6436d86230df621b443887f3108e0d04094872905f22de4885843b19b10be62cb83c510be413417c85dc8e532db46518c9d0877102c90d42738dee560c05e86db0c4609cc31180bd08761b6c37b8339023a03b43948bc516e62c1465082ad059e066433a92bb0f6e333c41888750b2e071437d85dd07da55fa394c55b0a5a1b6c3948513177e0ab4167867519c21eb465383650b2e294439384ab19451ca636d86fb22da21b4438862b0f5e211ca4d872888771b6c21d8273aade1bec43688710f5e201c423883d04e632f241ec43d240e0e5453483412cb61ca65669259177d10f633a8f1888771bdc19c868f0d9e1b6c296855b17762f7408e80ed08760b3c3d687b50f6e1ddc43a86fb087a29e46328c012462332a21ec52d0a2619d46008ca71946165ca8d443b8ab614b45e28bbf1802144c353876120d904762ad8fef02390d06519941f14fd09ce9548bc4817b09cc05e86f71ea909ce05e86f704e63d843118a5902bd09ce63480bd064a2c0a05ecc6904e61b6c311843b199a330428886fb10da20dc3e188070e36339421e8341185a02f221ec6d306c60f2c05e443b98d209cc36d86230b261c6c21d8cc719a64a0c253851110da21ac3c491fb0e5110ee1398c6924161b6c31192230876210c43686fb0a1a144453c8b73160a10f49398cb0887b066ca49883d0ff2164c1cf8097087a102c665940123ca333a911c6232452488a939c97d0ae217ca914cb71106e524c0cd8b02a4171c6c36d862306c6482c6638cd325061444914443b906e10ec0af520b8cc60d8c36986db0c4646e4905922390da55bc37d520b8c46201c41b80bd24e93d66a978f5898d309cc36d86230dee14b42ad810309ba138c252839518d2482c15992ab1ea9482e18c9223064531a638d8c690a5a040c36d855b09c60e5431194d3107621c437d815f0a2616ce4c28b1b24e116be520895884e71bdcac182730b5e2f2453e8cc10b6603c43da880d241516be139871b0c464acc2c982ad297a067458185af160916ce5e48a7d2cb63302139c6f72b0609ca08ec52d1d1a051c259811c84e714b436d86230e36057c13992730a261bec43688370f5e16cc07692b7254e31a22d9c71b0c464a64a4d85930b6655a45e78bc1072a4bc42f942738e36156c29686db177609cc0768e8d09c612941ca92ab18d3263c58d8ce484e72eec2ad86d10db64aec95c8c37199a2f24672851317ba09cc6344c378b2616cc61b8726a5731b6c41f883b0f6e21c495c52bb8db61eb443592b9a9361bec2898bc4a56f0ab4959c91d255f2c6c5e752ab8b2647a25ddc55b0da20ab45dd8bdd179d495e36382fa9e33327c66192571605175e1d7810e837f0ebc2eb8e231e321ce203cc1bf0f8e06b403c82fb221a0ed469552a9acb629e2953c593106e217ca6984a529690b0e1618223253b001c1ad5299a9362f2252cc51314b14a3e1d58d2aa51b459c63a8b669967201c253885f0b2e329c96f8cb4817b130465994d501794a0e37d85112e1949d693a8cc0a4ff4684658527d8cca55dcb544cb39982333465292df196549d66579569193d49ce5e28b73285633325ddc2ad177549c638d94a919a549be02d89649baf19941d58dd6a4db06745b14b93851e2e4a933d5770ba549961488b72a4c7331c43f8cb8a4bb0eb469552599796495e2cb8627838a0f142ee434194fa31a431382b306820d141b38149029e335cb2f8571115548f691e82810bc525ce2aa8972a4a7102ca72880aa4a31c7438d8c249ff332bc2058cbe97770acc5dd4a01880e31ca2ebd3d311ce2804228407986c6532c2eb81310d8e01e21c7c489071d20a62cc88289f471bb47d14ea5811e3a922bcc5791ff1026606280988e9f00ac3a74b67a2ce2d9a490c6c312412d0e2508b4295430d845504f41870e3d028b3c59d22cd388e2588e22829702140a5489f84de227a920c0632481177e36985dea49f022c63f4b578c5a2d5a925c3ef2cdd26de36889b68e9f00743a746a7abf21a9a924c4012de1491632e9712a4870ad4931523b8cb256a20dfc7c7037d175e3e385d6936b1b744da522f8e3a1c6c67287852a79407e38d901ea4570ab491786faa45321b443587298b26129cb14946e8aaf155c213936f0e51248636489212cbd489e1c4922580ba0efa90ec4a310894856365838909a6584267fc37319fd3d667ac8cbca42715c432240fd896203f2905cccd133e3302902c6eb1ead47fe081949884ab095405451fd99ca180c67551aba3562c3c1928c24a3f70d7c63751f388164d2a2d7c511094e16ba8f2c6eb1f4128865109342899b0ab426651e19ffa47f28efc137280926be1b189aea3bb009c2a851c3835603fc00151b38b2e102c63951598dae45625c5c4a9171512d625a94070a9a4dd444b8508a35f053c90551ad856e0d7c8f893a106a90c8e192832315ed31ce1598c72a2b31b6436d8c46a2171c7465a4ee38aaa3b8a795d10b04c1133607884cc9e3f040c0014f19896631d2787c55727d5379eb00911e924315c44904c538b321bc4256851f1bce3c641d68c5292430d3c38c42118422248478f83f31e55338ead68f0d07de45625bbd15b07de3c3a313cb7719c6083c63446218c4e18848cf51a18d9e19948dc519f8e3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bf41f88ef8936726cc77f4edf8c7637a2766c9ab169d3a2e369913b268e46721fec845260e0f3e76f83cf08060fdc1fe8f229a7b57244888e8b14fd30a66148ecd07c60fd48ba4c29a2e63c541f491709803300461442478b42216c69e8034817f02fc1238ff093f716844fd4edf879e3b7c1fc83f11e713b7e79383ff23113b4e31d85cc9da300c41de4cb389b61c2c2e843f39dfe45041f49136879f32cc1e783f307ea3cf21e7cf3707f646921b5cac90c3e2e82082c36b020a0f3a766cf1707ba3c6a50eca1d22d933966728eda9d63017c1dd4df18abe119a6bccee107be3b7a67dccfb1dca0fe48764cfb87fe0fc476f4ce5a1b20fa486e4ce3908a057a659d18d230e10047924ca7994e54a476881e92141329e868900f2115328e76890c307d242ea635c05d077927061db821a936744c48a0495f98d63b9a47dc9c1134e257c47d889d129e26ca635d0ef07ea43fa634d0871ef608e48634c1198223b941f28ee098230fb41ff90f29803071467d41e7abae30040f381ed1dfd300677381ff21a12ede5db8ee697d33b9c87a83e921fd2eee6bc8d95127e36625dbd0ef07c643d24ddcf97207a45ac7d2915b22ca26ec8a94b79871a47bc3a84acd83fe07e40f6908490cb3a6c7588ecb1d9a21947694975807600e40004211842225d253fc9112b31294628683f907da44b40fa90ae943b55b47894a01966e0f145a549e999c627a24cfcbb7133e559478649f993f23c341f28f0893f30fb4adc49e99e2645a41f4915e93572ca42058b409353083c5c6499faa7e0f7478349998f16082a4a1c3c50809236e3778fa088a3114447383af0abe19948868d5b00ae3dacb8780a49103155443f8571146e12142138d2514a921fe1b889d8909f20dc42794d32622557a43ed421120a39da43ac6d70db2333a121c193048520f63b6886a817b02f43fac71d24a2250c58d479ba50a30421bcc36306f21f1c0d6888105ca03fc947476d8b2e515a0f2c1e5202506fe4738103037d1ca615382648c8f2c6c67745fd8abe1b4453340bd8e3a02f22d7c6af099502f605e84b5896a33ba290c51110fd12d64cc8b1a83cb06bc7b54123811e022c13340bd824602f425a80bd0bee0792206c40d1dd90de60d6866905d60de436390f886f306b43e382eb06f21b1c7df41e5824602f40f284b58a4e15741a2c8891f450be629184ad1099079617c81230cc202f4293855d09423c0c0f242f9824602f401182f90d9e0f2a17cc3450179048e38e84b5017a048c17c85af23fe149c37685731e7e1c2c38785210bfa1b1436484b9096e31d42e8961105d517f637686d30a0a412c32282b728a9148605e84b50a420be48ff86230e36331c65c8cdd040a339225ac0bd05f2149c25a4521817a17dc17c44b58aaa15b425a93710ada225c28490a90252501217cc71d0246148417c86f70e3654f446d8cc719722f3c541965b0f6a1ddc4d445218e3a048c17c8b1b003200a4045898111ee226c48e810701e2000404b897a82471c74091434580462c6c161c663011e37c2091c0bd0a4e188c37b82f90e360d1429081ad024617f46638cb9150633742058ea3058614541cc8c6f0c4f053c81245fd817a188c17c83450a421f1c58d4521817a0be438d85270dee14845e788db198e1bb47d08a832cb61ed440683408a431bdc19c80bd004619d4b2e8b1b0a42264c46788ad13ad0d1638d8527068a17dc6728cc719721bb41cf8fa1081233722fbc6ed0ae61db432243458dee1c6c2fb8bcf11b6331c1a28a83135620fa2fbc6db02be2c6c4c78981123a25ec4fc851510fd0b0e0d687c70cce1b4c01182b72386000caff80f9058617dc7af863a824715542b6812323e212d2091c55526e215b444b84b50a12048c001443dabb614221a2ccc719ca5c2c65c4341998e32ac65c887d19b90be6a5480bc84e707147c140bd8e3a02f203cc10300f105562cc9204817b09cc05e83251ec502f636d80bd04e60be41a086230dee1c6c6638a8319a64a0c436879b0f86201c808899f072a3a8c96f8cb90aba49f48d0815503260d7ca9e8c6f0566083c2fe834486831bdc2968c310ab6040c03c84e3075e2cac5f4871b24e254f47518a8319ba32e42898a1c85f309cc36d86230dee0be438d88db179e331c5419283245a596a191c9210d950be613986db0c461bdc56583390e3649c4751811d179e144c076922a85e3239cb8790692d7d09ce05e86db0c461bdc13982f92ade0d0418c83251cfe3d8458184a70cea2c2c2cb83c5087a2aec1919207294e202c17888470bb90c8e19286db072a0e645808c2d1c022804191443d86c606b444082e5072a0aaca53434185f202f4139956f0db6188c37d8871108e0d0421e8b050cea507c667443d90e2211c436884f100e1b6c311843d094e481c4cf839501da29a43948627185a380420386430c8e165c635462790da201c96f8871108e32cc65a8b010d62189a3f9c67b08591ca640f86db194e165c42f87890556317c1af8c2d0006480c6708c9d029215548db8ca2868321b4403956f06c606b44b991811eb20d0465e8ca1098e0e6493f4341835a21c4423886d100e1b6c78c9011133e0e54076925702610be613980bd0cbe1b6c2968c310ab6040c03c8e8d221a138c25284b3072a0ebc4ea85af06be31d408e918107ae0be45b98ccf1996) (ReplayFast.packedGroup 6 0x47416f863b1bd20e5422687bf166e2cbc590850f0c4d1efe31d860f0f7e295638d91aa8f7f0aa47f691230f7e28e47c28a328f7f3e9c0b0815d20dd0b7e07582e905ce500c2cd811d0e1a04b2075c0eb0a6615c42aa94c314be19bc05e8aa9093e128452a941505be5a641db90350af218e48c18ff7231e412423b81731e010b7e2508ee30aaa338416f869b0f7d2aa62aa857102861632500cb4f15922bf45948b211402083c04b8f8694bf530c18c9137225e193c0af80bd155253bc3048a5f19da24fc66a4a5f817a53bc30490f9017a2aa45dd94d520da1c7c41a8a5f1b3631743dc8b7aa26f15c489791a10cca18ec16f85cd0d7e1912897c1431065363630390ba9933363464c49b996822d3c51d8b3715ea2bf44dc8b289b1b363462d40eb81d644bc33781430be544c66c68c988c4f2d045978a3b0c4e2bf2897c0eb1f0219bc4a78b1aa21731cc7d8857698e7197c84995e303b215da4a3caa7152e2a8c5388ab114d62acca71840b0dba31ca2bbd03d16ce3dfc88282b31b1a3a1c2bb8946a20b30d461d8c49189e316c87fc3990a1e46ba6c6cd8d0e0636627bfcc97182632446428c99038a102c04b80ab1efd40f65b58ac89f0319bc05e4b9d99be339c5888b7f184e33b466a8c7119e612ac81e40eb973a03ac31a8ba31b2e3f047c08b1116fe309c6768cd518e23d6481ec19b20793e065ce80eb0c6a2e8c671c71f1b2d2e8eb06852d0d8212c4322932d027e160c6714b9d817a03ac31a8319173a2a2c277960d0a5a1b040af94fb0c8a04fc2c18844973b02f40758319151614b42ad89d309c652ec1754a8baae62a2a4e9c70f0e1a583429686c513a6138c32a930504552dae5b48ba316d6293c3818b9c80172d3c5a58ac915fa3d1c00540eb81d60b7c8d08f811cdd43b621c960c9f0303ac16f91a10da6166c32c9083281604b27bcc2911ab3071404b8f7896cf35646208d61165e1c0c64443438e3654f438e92512ae62c3c5418cb919d6025c0e28f80825b18ec9fb40eb85d61c341548799017a43fc885863b24fa17341ca874f0d8a1944876834303b2057409680eb16ce44140458004825b04b404a912d8e3e2c42885c7991cdf02f473750ffac1a1b14769501182b2404287cc71f16a131ce2cb8c729ecb07140a780971ec943ce8868960a0ef522c7994aa999ce41dca3b8aa8a037339c64a8d931aba315483b8d95149a1b7c159901aa1df13542e8506d98e21c7c64d4d979b3635ec64d8d651b2e31743cb84a720d91e5e55a8c9b14be31743cb8d8ea0f7057c304907b0e3e339c6768cd5127e332283dcd651b2e0e741a15039826e309269bc3950686558c81c8ea30e3e2a146768cd518e2337c00683c5029e04dc83d4343956a35ec64d8a5f1aca31746c783431a6d43b65b48b6b149e2dfc5c28b8d172a2e741b48343a412053c1a150d18936104a861d6170d1941a6a0282b706be15542b8913920d20dcc69350698cfa46b26aacd551ac20f1468750359e0e40d24d4cf07206e42148348a4d0996202c402883b0f8226a45b787929d271c3474985d1011a36822a9c6c10d861afc172870d0e1e17442a991191a59251e4a38c96a177325c5588d771b12315c6a789b9174542be2b8855510664dbc2a786c120613f667ec815e8f27325c5588d890f26315a773cee71aa540f615988529fb318cc09b8133207a0f3a554cd951b263f645548d94a0ef41dc62a50859a96365464a8aad18aa360c5d089b91ae1251e5588d771b12353c4a38ba2a0ef365464a8e8717413eae1db815f0c66182478390851fee41dc0b08faaa10b2ac45518a9f127e2ab2841c6550d0e51224a7ca29117225c448989dd129e284a737d0370e3e404a176d161070a4c62037c6d305da1c343878e6f00de1a14a7b5069988235646aa8d611aba322483494e320db0acc84150699882358c5c68e871911413638f8caca07b5a6469e503796fe2a146138cbb19aa31c466f89b919e140c62c08644a04b1c7c67650139b3a354c62e8d7b174e2ad46c789b919353db65bf8a851976337c638814f012e3db2808c6c12cbd1f1e3e38da0a01f1c7c65d4ff1a48a01541e644d5871213527f7c6c90d8639bc49096770c893f1e00c8f6a9f2f15cc7cb4fa5890a28da7cbc5272b2d3e0e69e815e9ed700b41de96089ec340a401a92cd0caa08ae343822a9ebf149c7d14f5593b215c42aa8375273a28da79cccc70a22334a793c71d0e36494465c8cdd198e33ac15984a9073e5bca637c71b22ed30964908fa105d22f563608bd495173dcc38e8a8b0e3631ba545d1590e36309466e8ceb23fa334c15984ab0b225604439464f8ae2193c545903711553c962b885551dfe40c2791c65b23713c660038aae9e2713749ec86c12991106e98e841b076d3c361da925c80df01bc1744aa9992a083c5d0441b877a1afc20d49a9935232124dec38d23de4dfa4d4ccbb18762e1c7438d508b4f358c4d48c8889df169c20dc4ef08350f9e1f38aa91e1a46241f2918287cf3f1c4de918707ce45fa786c3f107be465a783cf071e1a3572281c56d0a052346296810311a1125e24b933a9e1b0e641ce8d4a9e0f0e6c1ce8d3e9e07244c10789709dff15548a648d191a20b9a20dc41b26753b9e1cf8d649dcb0e342834cfb912e19b49fe495f99f6257a4d9c9b31dca0fe41ff912e9dcb)) (q (ReplayFast.packedGroup 6 0x1a1c34280c285d73a2c175425580ae095215dcb4505762c9a17ac63b135d0ba69128dc505d50b6e205806e85b30a445bf42b38e36467a0ecc20d080e4c62005c82d001504b633f80bc81d72e9c64d8ab51b3a33cc6c7820f029e0a3c830400b801619d4005868901d61a2c73980c2820b0aa45648b4f15fa28ec7a38b41041e053c83040eb817a19fc005407996522d045a38b4f040a2cba037d4c517ae1f7a005c079020a002c16c80bd00de1a0c4b982db14960ba407581d9025a0acc62b8c1314d630ec6278607029e4bbcb8542b38b2601bc17a82ff0566105c41c8ced0f8a1e4a17fc39f0b26325c6468c91038a181c4928a5b0e5e20d42748f9283b302f40378a4b05b60ba40758663035a424caf181d905fe304c8828a6a85ff0bd417f8417156235dc6c490ff1a61105e15985970f1220e43dd88211d1e337c5c58a8485ff325c6468c91190607142058399078a43acab190f085eb321454b8d4f19761c0c6a342e9817a2d3c5a58af515fa28ec5888b410b2e0acc0a7874285b301e4082800b06c61a0c16c8921225e42bc17342d9817a01bc52582d901d60bfc2cb82e91892304c5358c3b053a313a174c59720da0acc17a88390c1a0ba217fd0251b350bd60e2859725790ba63e2879685b302f42bb4079801601e4331836313a904b60968c9480f3002c03c863505b10b7616f8c5c85b3002c03c836302062e8c46842b983b23ec4b61410580160d8c369865d21fa0412115c4e705fd041615c822b0da6002c1b18f23020a0b64337860905b604b40378a4b1b2e0b7416fc71f184d0b76159900f073e47a42c8902485b726e466442d9857219bc83642bb965a2cd417a8b48857319bc15d822f0da6002c1b18f23020a0ae48ac8f26857708ac2bc42b9845608fe3378f72845f19bc637422b801606b4174412d9b062d1c5568d9318aa1c0c673410580161b4c32e8363281501be0378c490dba315a037c6df0dc235da005c12d00de002c3618921020a40c42f94105801624840968105017a2e74671800b02061b0c36490311d1904b600582b900de1b1c24b84170d0e0244061406f820a002c490806f017a421481b8627207a03ac1478d8d033608fc16f406f8016248408282b90d8e1b0c364866f04560aa431a8609025a08bc5ce903d057601bc67142bb85ba5b14002422f85760414005866f124208ba15dc12d020a002c33786090c6a0aa415c89210d8608ac36486c700de0b74b6280052a7901be2ad84e100de43cc758412d820a002c337863512420c6416c8ba302590416005810505760b6c8d042d78bae114215dc6650d8e17342e883b3075634aca4a863a820b002c15d8921020a0b7416b80bd129e31d44e983438ab6443216bc10525c2002c16d82d7057624843de86d30d921b0cb27866f0cb2502c38887bf0b0e0d0a082c00b12421b1c3698419017a04144a78627206e197c48585d11e1a31cc4a341058da6002c20c8921020a274a20cc6c70cb23fbc07241058576106405e894f1e1a18ec0824419ae2a3c3407243cb8cb207643af8fe281d702f462d8cf122622aca005c00b01d604dc08ecbd51f4103ae20c800b0da6040c07582e31f62258408e83cb0cde02f4215901b0c4e40dc81e89471efe32643c090ba81d7047407582e50e1e1c340058103083203b4369815f0836128432091390cde1c4c9f3441b8cde02f44d4411d8016040c20c841b017a047220dc6d3001603fc08184190aa613bc1eb841b02be18d48e581371a79154e1db8fd8883303ac00585532342157433282e32072106450084a1227248fc2094a01883202f4005855323420b8c0759039020634dc93e4553801603e408180ff01d61b4c20c89d31dc615548578ce105c63a4c2a992148ad3522c612936f0ad2597a4e9c0bd206e189c81e89470e3e404c521910a93732d9c54f44198cde10623dfc5770f7e242e5b58b7e8f7f15dc15487bf146241b43f98cbb184e33b47b28cde8fe71c7c1908c5c8f7f1a8c65d8a85184e4ad467646a3851e1c7c7c78d53012e2ad22bbd12d16a1106600582e90352166c32c908301f23c4476f42e98cde1e6216fcc9714e232148008c70825b2a2c08ecd970e3e2e72075c135001703ac173870d05d204b423189610016047416f901124250b7e250866f0be61fcc296890a823b03ac17382e9025a002c4b0870f023a15c433789cb146d047607582e705d204b40058fb10cde02f45219037207a26e408e841880173ec40c982a90c6a1a8c2bb864f017a0b7c0054577823a15da351c6a308c620cc80890308d4739bc4e98577a0f608be52a8a8a825b03ac173870f0e1a0ba40d8812d045e1284a4a86410aee1efc2b885690c9e1054351854e8f7f19bc3f94577870a02945a1422f8e1e08bca4585710ad219bc2a7854d1a4a272a117c22f023a3ec433780bd148640dc81e84198aee251a117c11d0e1e1c3411784a1292a1efc2b885690c9e10642a78e030d474b8c7eb86a30b8e2d6a3dfc66f017a2d3c5888b4b166e2bd45648afd165e165c36e82b31d0e293497c422f8e1e4b843df948b0ae215a4337854d017a08bcb308a0114751efe33780bd0c4f26e4564412d81d60ba409682a91f6218ec16fd2691ce104b607582e9032604b405e800a825b03ac173811d0e1a0ba42cd940305be193c09642df81d60ba41739403080e) (q (ReplayFast.packedGroup 6 0xc4c09081030da64d1438783630552025409081251e7e4c5c127815e812b023c04a42f58cb2114215dc00306620f9c37782b5062604942b4800306620bd415486ef056a0c4c1f38121024a03fc0818f9d0da60aec0d48497137a18ec7388d3d09ab2bfc38f8b1e8577000c19882f505521bbc15a831307ce048407f8103061e0dd47ce86d3268a1c3438790ef0d8a166c6d0859d2cf6022c04a85bd1ab60aea1f3c003056a0cc43778f9d02b20c3c1f38f55116a522c75743e78006587c4d884d512c218d41f38331056a1bbc7ce84bf05d6014402f907f0015135600184d50da60ad437783311f3a587c173870d136206a40d884511ea913563698003056a1bbc1988f9d2c3e0b9c38689b1035206c422883e7092e18ec4d881b103520cc415a82e70e1e1c34b0f8f451b42582415d449b8176472c90e88fa892f170426a4451ae2a3d821f3c0032c3e26c437782b507ce43044db85c1021d0f9e0018331056a0b9c38789b107ce107e02f95d887cf0f9c0018331056a0b9c4d8961f0dde0c3c1ba841f087b5884015870f0e1a1bbc6f1852d29763cfc05290d0883f000c4d883e72c4200ac17f43e780060cc415a82e70e1e26c4b0f90f30dde3e743699133035206c40df80bb2e2a26f4251863b11f6472c422911b04210e3e7ba964c812b00840458094871b023c045872886ab023c04580b90d690cfe4ac871d129d025600280952c990bae369930085d300a401684be85c3199476942d992c241d215dc889129d0a06b8a82fe849f1c8c69e41558c76002e0af8d3d269e0f3c0af400380061bb400582b706be2904369857302aa470c2938fa104e62c6c127835a84e746d48258504849f15cc37682270446093c244838d144217bc6c8424f887a14020aac003049e17dc0aa424f80061bb42938fa082ab002c0018a410ae61bb415b835f02aa0d6c94e85ab236a412c175838f0a150556001800b06be0adc36986512276149c9a3934302aa1a2467f41558006002c5208fa30aba1c2ca54857326860adc1af863b29f64f6c284815f05d24c7c1f340a994762ca404b8ac880df220c77081df1df5000e0058a4100060a040d5806f034a12f415b835f0da615c487e85551dfe15341278035083e33fc1aa4003800601bc00580a905021564520857102aa0dcc24d8aa923be16320aad3a30bc502a600580a9050201bc00182b706be1b4c87e866b27460d541b98d27155241a2001c0a900de002c15b835f0da609cc9e6865d02ae405400181ab02a9000e7f8800284e701bc005835f0da6405405482d90cae0aa4005828125c248f433f86090c6a09cc00582d90152195c33f863505c20a0491e82a9067e501422882ba867f456405486090632139a15dc71b05750b86618806e85b3002c037835f0da643f20aac00b056e0d7c52086d32d9a40a41aa86550e2a152a054c06f00160d7c36980a90ab21d72054c2d9017a0a040d681b10152002c520806f06be0adc36981a902aa48f487e85c50cbe15dc154849685b3002c520806f050206c40d48f2480f33e2403c8cf28503002c270800280f33e2416c406f801601bc616800b00f20d7c36991bb00dd01e603c855300160adc1af833f05c24a7203cc00b06be01bc36991bb0aa618d400582b706be0cfc94e828100de0aa42eb80bd00f206048f88139012a15da2ebc00b06be1b4c791433f801601bc1af86d32376002c001806f06be1b4c19f8553801601bc1af91a0867f16ac0c08f2300f101be005806f06be2904344895301850bee420949285c349bc00582b706be1bac52086d31e3e03e407f89050d96478c019867f1e3101e615b835f067e2aba037c00b056e0d7c17091c300de4a740818227017a0bec2a983b70c72057c2bc944b206a460c03c80a7230a19ec5174553835a138609a91f088370f148c842fb80de0b8400591c301f20bec7ec8103076d0bee33381ad0f8e3b4a037c00b083601ba03ccd6d078a36246228d9880df138400582b705c20bec31a86092386154c05e85d700f201bc30783d70062029c0ad8faa8c1f057c81a91830e3e3c8203cc60900f1175e15b82fb076d154e15b82fb0006470c4d0837323320a9c77944e180160b8400181a523862904876442b942e346a170c00b05c2106e5208b1a85c3002c15b835f0552106c94e96c5050213842bb85d708560b842a9442b8836002c15b835f253a13842bb8281055210aa2ebca85197633b46798c271ef22dfa2a9c71f0fe61a8c5d344e1856e0d7c94e828105520acc21582e10c7611460998e70885747c409c863b0129106e154800b056e0d7c0018fb125c2138420d9203017a056c018842b0aa61144037c0bd19da01bc679455385523b345648a3b16523d1c4e844e18c76002c00192e11f62501418c82a90c121384139c2730aa516ae15b835f067e0d6a2a9c2a9159228ec5948f47012e3e6a270d15909c21824273c71b0e3a3dccab9926289c3156c29694bb09c5106e00586d306be1964a05863b00064b847d882a9083615dc24bc27308a233b43068cf288a31c7c5d38ab51aa631746cd828f1ab109ce2288a85197633b46138b7f012e09ca228c71f174e31746cd828f038a434a20dc00325c25014307871d0e3632e46698a83198e2df404b851102863ef2037ccf1184e01bc65d8cf10816337a20cc3ab24f9105e8f685aa85ff) (ReplayFast.packedGroup 6 0x1d848bc8bc6871b04941a4866f06810d261a4952d067a5b6436781b10392424c33e838d03ae0e240928349067a188c38e888110ea33146318cc317863d6441e86fa871b0d24337952c86930cf4b6c8125067a188c1a486d9094e1bec43688070e3a0ba21c4c6ef057a0d841b88bef132a2f742a0818886931c741a443758956515a1a4cbc5049e29e219ec1b106920cf40d8867b1f2d0d260d880e50392008c97682310afa277a1a0c71b067f1c745e7832b1ec50c5638d90070e3a331c1278bce839307240d8831511021bdc38d953d1d4633bc803871d0682331c65c8cdd10160e6404b840b27d90cf651085730912277a18ad093039206c433e822d0cbe0494440867b2bc63e5c1ec831505ea411437b871d1eb20cf41958aff16020ba41cc880b0fee23945838b01146610ec55d433d92622f0c5298bbf178a2d545e58bc1178e44841e28097081645ec5958fac86631b6436b887506522fd218ad6d9039204940d882ef0c461c7443a8f590df621b4438886b100e207c423881105d232f464f8cbf16e233145e18caf19860f147fc91b70b2e42dc27b85dd2222066418a42e9898e132489080f114e60e6453a418b8d7e1b1c367830f05d204540c542f5a08a1444adb42eb910601bc76542e98d8a3c2a173cf0f27d64bc41c2855685c712b49e28df90232574441483ad19650b86ac58f3a83230afc0c842d98232051cb5a80532b1d0aee08c85271051093e07886ad208e1bea114c0f1290a596a108c46f1dd9083e33f863a83cf0d841138566839b20940e641d38e1e09a20e7d24500b20f320e4c66f035506c605e867f017a19bc0d841bf8cb25c54367940b10660d948b08229223d06c605e81ab8dee1e620d2d461039e11620c4c8d32a01055e1989344824b1bdc00541038aaa153a07fcd3f012e2e3207cc1731b9501e61b8969c801b01e47a3400b80061bbc198800b14820d7c1b88bef23e250145918bed125e055c0bf80ff05765182005c00d0cea000c127800d0cea000c006867d056a0cc437786d30016587c1b1810301f203fc17281ad28b2069418989bd024a048433781ab034206220d5c0030dde0ad4198867d28b20c4c09081250da606ac7a08389082d062691381aa8017000c006800b03121bbc15a83310cfa516418986ef02563e820c4c0030dde002c4d88095826e3e82005c095001a002c4b08463000619f415a83310dde1b4c3378417097e2c6c08188d1003210f2005c0950006003415a83310dde26c40c48313024a048400541ab8c723e0a005c103000619f415a86ef0da63d0c31c8723005a002a082cd3d0d36086a04ac003056a003404a81a903621bbc198867d28b23e7488486d305ea26f408281ab1e86236c2b282e9092e1b2c2df926911f6244453f8f3c8357000c15a86ef001a19f404a945920fd04160018331056a1b4c37780950362003433e94591f3a06a417a8b1b186206fc19f40eb8116329c1c74095800626c419880952072062204ac00306620ad44d886ef023e0c4a006c003012a003418381190ae6149c82f400d812a41dc3698003056a1bbc0e9800d034a06acb0f810301f203ac5bc9269035a1a0c08292271f05041636981d3001a06b4001961f0dde0ad40818683244e025434481a506c603ac93480f90356057c5bc821103920d22075c1d3001a06b431e400d80060ad40ae81d3012a1bbc369800d0d42079c16c810301f203fc3a6867f071a125c33296c50552083c311810501d61894826420f85523a8c10781051eda1c7c075420faa7a33bc38e871b18de083c6638cb90732443a16cc1e703a6003404a800306621bbc15a86d304ee17c42fc867f05c20b6400686d3012a000c15a81d304ee1bbc19881e70be217e433f82e105d21a24173870d071a04547578f5a85c30b9c387870d096612c4170841f1e910b8663a85cb036206fc88d849a83cf00342f48094801b000c19882b502ba074c377830f06ea51241708103012a2a7409081250cfe0aa475182e3020a03ac0f3871f00190b8eab9871d0e36079c58742e180060cc43778f9d03a6025415a86d305ce1c34170833d071a258425f82e300320baa1c6c599092e172a19ec00306620ad4173870f012a0b842968f1285c3074c04a8003056a0b84171802b00320ba4889962085c7025400182b506621bbc18786891d5d0b860018331056a0b9c38781d30dde0b8401580192c42171c83f84e285c3000c19882b505ce1c3c0e990f30dde44cc31e42bb897a177a0e9c00306624d141b182e10d421b4c15a80951362040c07c870d05760aa431e81d30116008400288bd121e244c7e288f683a7025400182e10d12074c06142e180060ad419880951362047c54e42bb8dde166483b90ee812b0254001824f8662490c01595ef268a1c3c7af4095812a3eec00180950312236c001809503120cc415a89b1067a093c37786d3024a1f3c25d8f550c9e0eec7ec41899362040c37786d32b4639ec0c4424f812a093c0d495a2849f000c1988095056a1bbc36989b1268a0cf408180f90e1a062c17093510ba1062e0c58da10172075a04ac00306621bbc15a86d3061e3e74189837507ce040c07f812502420aec31a809505c6093c0d289bd1f060e246e28ded0cd20e32127c0030dde0ad41988313024a03fc081896105d6236c8f140958c6a000c37782b50662)))) (q (q (ReplayFast.packedGroup 6 0x136a0dbc2bd06e24ea20d2c0a51be1055e14f8019005606942d681b705da055c5c0810f0e1a1c3c7e3429f8dee002c14f41a5824a069212bc66904ae043a184c08f011609920e8c4970abe1bcc0e842d9a46a051a0d2c1a50cea0d020e8c5a3185e07441d441a589ea16b418c850b0a4e0bb418481a50cc6415c08741a58a16149c08d95c1063216b417683090232008c27a862305d2043c82286690a2a0e740d2918d0cee37f43a782d88a170eecadb834109ea188c37b95c12896144c1e2919b0a5a142c82243bb87760ca41968ada831f157c0c745219f3a00d227ac6f7001613d2285ca590cde239227ac2ed0b5a2c6cb3943db865a2b5a184c119025a0c241ed8d1f247248ca270c371125d05f6047817c8837106c72d412d8066433a001c4f50dee000c09644bf872a16da096c50b0fea148415686db1f0202f427085410e361c742ae864f19ba153c25f84ab025a14b467585910ed647a43db8395293603b4b4b454f8e3a1c6c663824f0a1a0d14ab945419f02401a290cf81203d142e30d84258b5a057a20ec41d084a2a82270c5ad0dee002c38e810f0dee0ce438d80bd0cfe3ec47c09251161e33ac31a89d6896b13842dd410f8e3a06fc087898f16363dca20bc23f01790cc638e8416843b1dfc10e804b1195087610e92450d8e007c1984417a9521bdc00581bf021e29f45e48623082e0cac58444179982105c652410f821e108637b800b06470bb414fcb1b068108be1cf84ca821f043c38e8f5312f62c6a10ec3cd248a4f349d4877f249e006c0ad96b31e5e15bc21090fa821f1bdc005821d045e043c28586ef0646156c1b883330c4606fc37b8c2b1a0a0e6c1a3820d220e191a087c71b0e3a188c087866f2a7a2f3c3c2886d071221ca117c21d0a1608bc38e89950ac212d433a866f0c462c6443f8f5910ea15042908cc3198a0a7c65f452181e214842fd8cd08a8329dc2908a78896b1c6c38e86231336498c58c9572845f087428586230e3a1c6c5e18bcf163219d45e288750a41087638e854109ee08bc25a85930c4606fc2ad94a90a960874a698835107e20ec3db8871251203b42a786d91336261458d454fa8ae1bec2528a648a97257458d8c6e8a831c7427b822f0a16188c2a082af0a9652f40ce8a330a9e534c41f87b72c2a2c0a2a7c39f1605152e6628a8111020e7c0788d2919b515066368a6d18c6164c1cf80f1065e2bda27bc71d123a1c6c957422f8e3a08ba191c6d1095e3b8c191422f8c4606fc27b871b0a960674117821d0ed1142e37b850b00062b2a285c71d0a82142c60b80bd0dee002c5e0819d055a1d5465a871b0cda32e22a0c71d0a82142c30e81bf0a9e067425e87b3107608742dd454f817a1bdc005871b0a9719bc5e745418a16187405e81bf0dee002c19c8ba9033a42ac33f863889eb13d4565450b8e3a02f427bc71b0cde2c3a27ac6f70005139e04b840b1f6d13862d6821c89bf181c4f644bf8e3a49c225ec31d24d9126e18d926c823700c408d441f83d2107a0c8c5a50321125e25889c288c7341c0054459951a002a228c76714d1076e33381da887b01544e4430b8da20c2a21dc617127d109638b9042883f11bc3f7438d871a3d2a20dc3e31ca5105e28a824e87cf089c754893686930ab41578ae28597165c165410fa48a073c7f8801b003e043c19886c702b64f32198c0b31e5e109210ec39b02bd04e691a813909c506fe09281bf23020d0410e4315857a34ec889421d837e16641988131036246041aa8315212a064410e8eee866306fc8c08125068206fc8c0833106920e2637b871d24e2144c7514349837e4604092862310e621b43d783890e361c74a9e834918dd0e260df81b10b320af488983890ba21c344ca838f8a8e2fba1c4c1b1037e1bcc19882bd22260ccc1b891810552425426781d1211e329c1594349961e56bc5e74331837e46040928341062b06fc8c083312ae606fc8c081250c460c52198c1bf230204940d88623062a14342b9896f13be298c38585e727b50b9e696913e85c7464c37d41a5834a18420e4c56f084237aa0dfc38905c607240d8812505d214b40df838f0dde0cc4173855b0e362224677871d06910eee585832b17950e3e0df83890362220418b438d95a2462a1c4c2e3024a19f47a182ed85da0cb419488c285db247419588ce85c706c40df88810392156c176850d0dde049417183170e362224677871d13360d266378f3f24e232e45e78ceb19ba0abc2b084ab0b2e47ca171c2ed05c60cf633e8f430e3a2614289897685db06c40df888103920bb437786230a5a21cc43588110ab61bdc38d88890e3a266c7518f3f24e233ac66e856109e90c5e37782bd06e20c5cb4e8115050a3b52176c1b1039206fc32f82e31102578c33d83d9110214b458d871d121225ec4c4898512ee264c205841a837f06c437781c9024a1b3cb8a80e50b360ed41d68d1f0d964304267843905da089433781be85c706c40e4852305c50bd6256852309bd0ba62ad818e839306c409281c906920e3419e82e906620bd438d8cef200e1c746378881179e32e46758cdd055e165c0a7952d2a9620e49ab42f586320d844408b2285d304941a4833d06620e340e481b10d9e1bdc849904511ca56dc17a84a70cfa075c1c4871d11020e3c40282e8871f48641c7832b15ee1db4585438f9782) (ReplayFast.packedGroup 6 0x1b04b49862f003200ac23181b906aa156c29584e3072a48d4a5780b9054e0c642568b2502be02ec36486d10ea2023c33f85d5096612bc0ea80eb0216191419d82e90c360a6c4418627919e1c7c475429b84020a6c481461b89d20fb41008ea485d3024404682e90c4e0fb47428ee90c362192313d0f71f66186c85e410b803200ac0dc80b903aa023c04685830e2e304476a86410c4e0f941ff8ea71de23ae478b82010215189e00c802b03720d54313864711361c7c4594647811a053ca7583ed20f11906010893d122e25ac4b496c91191189e010892d140e066c3b446258cbe03942e8859d222918761b0865f044e1a7413245a7835e069c01a447792ea01da1c9c0132b050dee68e835c85373cb42758ea683db45247829147222e43548a584770b4d070e36591ed01ce3c420e0ca251b9e2faa0a5c66f13960e141c9814b0ae24d020a5c65f0ba2172c318800b0c4e272c4c587190d361a7436a86ed24d2197c2e586312b060ce405e80270c3a052c4cf88ec8297197c2e885cb14d23ec40138233032618c42ff837b0c3a30a414d81c10c4a052c0f481ed1a622f6c63e8d15224e44ac2748db6838302f4590414b80c6064c31281c303d207040e281ed224a44a48938bab14c2303c01f846f019a052c93d4625a19a07fc19c90d485371874614865f0ba229a47d8868f1e2e3c6c76e8ef70c4a11bc1378c010535189e24286a48c4b10bc78a865f0b96174434d8f1b086e466473c461d94d24ff224ac3dd0e8a200c3a087d90fc20df405b84950746175434785ad0c69186e0bc889f03be5ba2308c6e50c5a1bfa307c62d2d8107860f0895488cb022c048846485d33e647f0903305d24a84833460ba79a1b1c05945fb93223e8222fd1eb2d32558c22f45ef894215743308c870bfe213a163c2c707a5178e3ef96cb2935174e2cf87ff11a907ee10c9665260a07ea2e7c5e72895169e065826f2495167e236843110cd12561ee8494888b1d643ee84f308ee3a240a842e985d24512221c44308890ba67b3903309d240ba038c07105d2167c0ef806f09da3a722cfcecb09da3a6a174c88303ea07a4a99407185d213b480b80711d3d040e2c08159020515be14a8ac1160a0a4c59a4295852a4994669456994a20ba41ef8ef88183030415344058c624fd21ddc01b1da10d060ad8aae86570fb4176c3e51df90ba6037909a85b32a446978c3319021c0c6904295852a2e4a15dc71f16690a5e23f90c28447436423b90e0802711640099157038d07ce7818a28838f0bb40f94191953e35542d380ff1f0d062e6a1850f1a01004e00991570015004e799801282af088c0c84115838e158479f40138026055c8ab83110cce0c6408a852702320aec174811b1e760b6414b41159636455c19584390776178c29083c502ae0c440098319067e18ec305818b2ab60e543778115080a0e32195c15722ae0c440098b1b0cce18ec1a0955b1bcd0c4619585ee8317556c33383110ba6172cae981af03151486adb95bc88734114ac643118cce172c2ce831087770eec6038cec867f0cfc7a643ab96162c0c4a18b04852f44042e841d18cce518414b8f2a822b0eac0e883b302290f6e26d83ad1d650c4633385cb0ba61afc0d78520822b00d408a8f9d2ba60c421a0c667035e0ed493343298cce167c0d385d0862f1b147dc8438862b21fc18b401396360d04009430fabda0ca41ed40b58ab614b488f8439075a136a009c0130ae64d0c4ef84891d5d004e58d85fb06320aa48ab856f1ea200347a6801320ee02d41b2815d23420e3404b871f20da337c0a780ab1ed102d615e837109c20c5433f80b4802717ec8ab831900263d442b7838d012e3d3400695bd0552178c31d848f061e02acb4c8f911f360f143128b4a861f3e548a18b2b2d8a4b847d485cf0c1615a47ee4013a2ae1bbc33291a10c760d942de837110fe1384144801285333ff4003960c80271b3c14c863b0026440c18745fb82ae455c2f745f7886e05a2202c48f080917c62ad823c8bdf2d1c601832719cd178eae0832d96422f841938cac8657273c196832b179116f62de859f229d177e3798a690c5646048a8805f2cb1175e02b80a48b7b459c75989fe8a8312bc2a0456f8ade2d722dbc3af24f915063688a47180913d631687008533075c73d829883a30eac1d98d1e82af455c005915702ae07440f9c8ef12760c9c4d141d19636055c8ab951322ae055c7a78b1b0b7a055c8ab85ad02be561c7ea81d12b1a03c41ce85b7033a44b20e8c15722ae561c38f815722ae52a46059027294a12ac377855b0a5a3cfc2b095870b5a18f47ea815f162206740e8838d0736123c2dd81c7106a150427a41d1a95214b436882330cd246e40e891db03e633b22dec15722ae2c6c2de45ab855216aa2dec5ad036a559c154800d0b5516de8d185ba8b573f5431e90a28b4b40d41db90b48b4716b430f815e8aef28ec3038ab08adf2b241938b7e8ad335840788ab08acf03c459741f9971a03c4527419ba1ce2aac0cd8b5883e70abc42941e183c22b3480c8ec083c307cc0f081f91db1155e0a792868aa720dc9cc454f8c0a129a285c39d0a1515060a7930e8a2b1c7c6cd44a7894e143c52b450b878a1b74903880b108e24d203cc2bd036e0d84a6c807889eb31c40db8cf088cf47ac6de846689c31bbc270429faa0a)) (q (ReplayFast.packedGroup 6 0xe44144830d017900e607f80a912fa1634036810f0e1624645ad80390322030c244862302c6469c8cd811f2152186c317419180520084748900c807316342aa897d007202442428391085100e60368623031625f4036810f007237a44718390807325f448c858d0aaa01b40879269233203fc054818b0d1e00e47488029163500e600080bf2006402474c803919ee103467e418b81fe02a44be806d021e466493489190d1e3c741db805f077200042e3838302c6188c7ff90091d3200e410841638c46403207fc97d00da043c934891901fe0edc02f85c707f903fe4be806d021e49a448c80ff079e04142e7848913c503fe00c802d07fa0ee446b8104815324640548923135a03c444e40a9923201b40c5863f017a19ec757898a80db1634387870b123225f40368193015249a40b195930bfe18c434e88e3036a3cac10680ff141e0bec0c5c18b03220e44685419181e20e4454740ff80da02a44be89190b1a1c2c93481632b261c3c0c88bd301fe33d20b1d21702c60edc97685c7108903fe2c6870b00da02a4387891912fa03fcac981918c621a741db8fd3025a06d47958e911c763afc05f40ff8b1a1c2c0369269015224644be80ff03220edc2e395928323058c9f78cf882c70f3c072810481ff16b407f839d02bd03fe2d683b7242e064c8d1944324d2238c096839129f63b5a054c06d032624644be80a90b5a40d407f816313ba2a5c69f8885072235420b1c0ff123225f405485ad206a01b40c981d102c505a653580f11881058e0b18169045e1abc8d185b882d3343c0b4883f0f6e0b541698013055a31020b4d44316de358c3368d6082c7202c407883b0f6e4f1a054c0a901ff24ec58d40a9923201b40c9858d0aaa25f4054816301fe06440788a9707322a4a07fc163072a01b40c9858d0aaa24644be821d153e343c69f843905aa1ed43bb8169012603fc0d7926907fa041446b91d5022202fa10ecb6112fa058c1cc89dd1635058e2c6855502c607e65098b1a82c72464036858d12fa058c0e8c19101e222e458d419193ea2c6a0b1c1930aaa1c3c0b1880f2bf62a7c6878d3f0872583c16a8c890f6a1ddc0b4809301fe06bc9348b2f07fa1a742e3862b03a218744d98a4312be07a43a3416383261edc1c982d4815340d45568d831aba12a407884cb101e1edc16a82d300260ab462a406d8b1a1554387870b123225f40368163206a02a45568d4b1806360c6ae84a901e2487c26594dd0126202c4078ba104ce212c3bc820d246246fc64a821d1b2902a64be89190b1a01b40b1815f206a1554054893b15c22ffc5f3861f0812062e1c88930815325f448c858d00da058c0af9035076e1554387870b072602a430f819d0b4a429485890b30c720f941ff85e7027e3b2a054cb29165e28ec5a080f11a5212a490f822f15fa024c054880b079a099c4259625169d058eac9816302bd01c60388ca682c703944be8919076e086c8e58019163503962e788d728d61b9c25b96d280db1634385840512fa246484991812b4616342aa870f0e1619dc34e806d01ca41cc78e92ed246a09a41aa816303162b8452e8b5d194e01bc04b83e507da3a020c5c18b165e28ec054919483170d54653806f033230441f281f903be3f720b1cb2917ce06645c340e592fa24642c6870b0e1e155484991812b4619dc34e806d01ca174452186c70b3a235c828821b26fa472c134813f024e006c3288393068226ec3a5818b032101b65f0832d164234045498d0f1a46058c07884a919061a8407285d10c4a34d42c7840b0c861dbc42888570f6220243bc85f700d91a865498d01072a41cca6e8269170919de8c08f9f241a17341ca923525da163c828884514962f846808a931a1e348c69a80f124a6132a327c019005222e44ee893b13ea041c30ac0f1017d00e601c80411d310bde2a4965285e74a2c17982f68b7f30445f444f594264a0449d44e1836a384c20cd68f08321854ab38b5c88332d1c30a8ba085fb1bdc20c81be85b30c64a5642b78e3e2efa0f3c1e7044f1c7c0e741e7802639fc18c94ad1959073e07e8ea28163199c2cd822701ca079c05881ce8353166431686e511f230ba07ec15f0dc60bf45ef80fd066e13d207ec2fd17be32ac58f82d919024eb415b86e302be1b344e38d2f0c9e47c4a02954923b2064c0d681a90b7e516407685ff0a1a2e0c36584e1051e129407e8c332352343426488070f15193e17e833717bd0bf66558b1f05fa2e0c8ab82c90c9d0bf6a7982d91902057c33b8d0d22ae30cc18d82ad0bfe18b46978b1f05fa596c54842fd8dbe07141b087b30f5a211c3dc82fd06ce0f9ca0f8d328cef455c61982d91902057c2979593163e17fc3168d2f038a081c5c186670cd70d844ea465786c20f9cb4e4207863628fc147820685b332ac8ab8c3308b22f7c19d86e302be0c6c58f951f0c5a34bc7478a9105b21eec81587af2c2a3432327cc3317be1b8c0af8a3f03320a3ca8f87b30bfe18b43c691a91a5d18be3178ca08c1b183414881c5040e28fa317c4251a2618bc38e8d190c8f18c4a79464190da064ca4b421385220664109462f8e3e345a30dc4e909e64152231c3e908ed0d566518ecf07fe0f94765410b82163cca19ad5bb1ff50ba675e83e51d710a6e83c83ed21010756762909b07da4282085c10b0c5a5222085d4af066a) (q (ReplayFast.packedGroup 6 0x4ec86f84ed021204940908f7b247e19a41e180d121ae385c284856d0046001c8e8905b06f24372090c13b21be034486b83df0786048486e811f204213b431785830a1104962b58f7b024243741e1811f204204942c18222824b15ac7bd813b21be034486b83df09da4c9c3f187e710321cec28e8dff021e49a476d41218276437c06890d707be11bc18380c90d3a124c76d880102421f84b23902081a303442ae855505ca4364195812518b2436a195c32d05cb03442ae84d907065842092c61b08e6034422d8f7b0276437c6ff84cb0e7613a440190e1065615ec86e40d18276437c06890d9024a4374b708f7b05ca436c0998edb099613a41a0c58321c10cb686c813b21be0fb433b42e581a2436409d90df246a3b6c1f6812521ba48d476d838508825b847bd80d121b237fc39b881905ca1304b0842e58276437cb3685a4824b034486c813b21be0f9409288010e6a0b9486d832d1ef637fc30d432d889a15aa092c0d121b20494196813b21be0f9423781331db60334249842f2c210cb609d90df07ca11bc1c290db05ca200433b832b819a0cac30e849285cb04ec86f83e50fc216bcb204125a1b204ec86f83e508de04941c2849721b641cc7bd80c90866010c2498edb10020b943f0832c824b130486c812505ca3b6c09d90df07ca1672172d0d90276437c1f283410c5d049626090d90276437c1f2846f09ca145c40987eb0fba2004b2090db215215b4241965329f210bc7bd80c90925034630d80d102760f3c86e890128ca0494269845109425afc172445181a2049426991cf12021bc423d805d2562128c670862b08a2008487143cf88ba3dec068838300ba04ec021842f0866436c04884811a5a47548e68125260a0f4c6298502808704ec86f83ff1bfe1cec40187330e7e0314249846d21b6024402183cf2195117609d90df2dc243740998edb019a0ffc19588010e6a5a1403e908724ee06f473840d1870604ec86f80d101b2036c810905b02d611747bd8615021a1d8c401867706575b8486e856b0276437c06683ff065511761c180d92042036c82d816b01be0374068813b21be385c30a810d23ea1cdc0998edb1bfe0ffc201821da1ba438c0f9c47b0bd504ee70b821d03e604ec86b805d09ae0e0c09292932c2203742ae866508ce5c6c2cc885a8277096c10e813b1db61a74238846d21c242e486d41f383e6096e2c590dc83e715ac2ae923f043a12340f9851f09ae2c320f9c48d0ad6157491f821d02763b6c0f990d725a21a7423890b921c107ce12d8055043a0e0c09280db20b64bb40f98fc884b715ac2ae923f1c2e097210ec13b1db643642c590dd19ca11bc066869d21ae135c350842f043a124c2ea88010e6a14d46ff96851ef6421c91f845d0aba171c12d92ff0c711a8634e90d7019a41ccb088f7b070a37fc86d873b086654ea34ec3072dba4a8c4334677a46a3b6a195c42f089a0caa04cd0c70132432a328d0dd1db60ffc67284fb21bd14068ea85008c4b37fc062933e88d7333c3038ccc80f73b6c03d8dff08d518762198f7a8c3704cc76d45e1a70e302229acedb0e6a37fc03e846b9ef639c493b81ee86f31fa44174307885e10dc2b58f7a85cb18f47ea90e283e70364810816b01be03741c18e170bd61784434846b090e0f5c86d90e109ca14d4794412583e601749498383077219946fe928d1a5631d4092837905ca48fc387971b0c5a18ac00682a9219507ce02e838307724a4c015808f005202ec010971529fa431c6fe83d321c618b41bc8a41060e02f40f9461589ca13ac1e9848721c117deb6e873b10061cdc40c85170b3e1394184459d8b3a16be27685a5823e40822ced6e513b5163e23092d10e551456b80851a89ab07840e6c23b0399132e1f696fb1bfd103614290c6881309fc2429330880b032475b809a87fb04ac81043cf88e2352487043cd886e1e1a1d5d29126d50d06276812120410cd621283a2865b1394b20432ba1b611b4249430d8d2a2c7a184d1eb21b50b4e09790208577259486342958b0a416a021ce75008608cc11b9087179a431a133c56d238d044e7f18112843b11bc066849310021f8439a89fc842337bc38841ff893a3ad20ecc1b50552428a0e8c71f1af5064619a8e9483173dbc606416385021a3207fd6150f5a48643e0939b03b24e9207ecced0a2a288c58d40e58b7202a640685ae80db455c5d2858d0aba564c07291d9027e585c22c85550e1e1c2c01c95f500d901be4e0815e80db47640949593115a04d43af806f043603f40af862f05024ab403685d100e2163c5898acf162e2b9ca398b1c80df564c3af91d9063222b42ff839520e60edc2e38b5704d202a407f816305760d5403782950656329a0b1ccd3178a2c145b98c1b0c1a333a07fc071017e1c7c580848f075502fe5798adf167e2cb451c84ab045102a6317807109a901b68cc871f008b32745df8c9f0c2a29ca01cc459000324644be806d021e49a48cc80ff0152062c01c85ff0d3a058c00080bf20163fd48028e951fbe0114238843714322f4c67a8a8703fe093a05fc0390d3a16344be806d021e02fc1c8870f0e16023c00c809106124b9205fc1630cf6062c07f80a912fa1634036810f2332155448c8a43017e33d44d385110c5e02f406186792b2d058e33d897d00da043c48c8e91026a047c01480c31d5e) (ReplayFast.packedGroup 6 0x1a6caa9853f0b360eda029c4791db6001c07191c727d6014c14640e3a1be001c7e6803b21ae0fe426280770e621cdc3ee8819013737dc28b90d909ca282a029c3850d36554c29f83b70b8207ba020d6fb00ed004686e805302da3b6c02090cb0022438c73884010619004602090cb02da3b6c00880f300be001c7e6809b01aa416c06990210b8e038c4308233046e0aea071cedb00be023486e8e1719ca0ffc328838304e2437c1eb9415099e252a020c16d000e3f3404d80d32042004402980e304660104672865107063a0c1e9404182da3b6c0038fcd0136035482d808d01a6408486e80410c4a10cc20490da81e705b4029812501c73b6c0038fcd0136034c81090dd10c20ffc09590de8137004402990dd000e3f34020809b21be038c1c280f302da3b6c3128dff10c210bc399924701ea130499081258466024c09282a318d1054e2178153076e47ac02f84e5037e14720b6d2350021054e1c2887b23a903ce1f280f921b1038e04d8011000e3f3402090dd21be436c219867707fe189204dc01121ba03240038fcd0082050476d809b21b610cca1986250e8233943ab9261262a03d487084c1027600fa04dc1411db6004486e80c9000e024c09091eb21b2118c39887590b0243840a883fc8023437486b88e91db600441f8811e8023437486b88fd0e821d5c4748edb000e3f34020806b21be004426084c301c603cc0a990d9013600fa0a9c8fd0e821f643f0873d086e020c034816d06fa20bc05b83a30e421b740cb8601056249e2071c0071f9a034c169401191fa1d043ab80c900820f3400880f480d723f43a087570192131497b80110799014e86e80c9000e3f34020815321be014c86b83f1098a23f41e687410022038a029c15321be1a3c86e80071f9a010402990db086611b420283ff0ced014e035838302a6437c34790dd000e3f3402080f90396438423884051dda10bc76d91d500a621ea0e5c06b01f20e0c33b81c38122001c7e680411bfe189421791d505ee14cc04c905a80d7054c86f868f21ba03240038fcd0082024c86c83e508de1014217843321b602441c281c308920bdc2a2967725d2416c26e853300d63b6c04c846280d70e14035814b1435070e86e90d908de437c1f2868f21c23bb424c8edb0ffa11140b7c1272041054e0a0815282db11bc0b6409b8192001c7e6804109f213ec87090210276034c3ad873f248e23f404d80f521ae10bc2608053260d05b621b83dd0809054e34790dd0192001c7e680411db623a486b81531bfe189439d84331006436c09091eb21b211bc24c4153a1ba3b6c47490d70d1e0324672840101f20e0c87190db0f5250cc21995168277001c7e684e509f656d481041259db6421c86581e11115048627280071f9a048407c90b909f6438481081732bc247d439b8dff01b1048612d81211db6148c092412189ca436409080c9000e3f34020807708de1cc43ee83c700220ff44ed91f50122001c7e696df02a2435463b90e0824b4fe47bd80c9024243642378141024e139486c809120421424241823504d600240b88eaf21a9048624690d907ca339408fc14121bd03e607c811f0ced03e687080f9246a048207cc385090247e49fe91eb000e385c09291d5112e3f4429985430b42070c07c90dd051a4604a4c83b681f313940038fcd091a11c409d80f9204104ee00384fb0ca24f6402983b8824b47ac27284810882113486e8f7b019211c40929021246a1942092c083000e3f34069817324be09ac7eb41219db647ac27280071f9a00ec82d8121085e110422690dd0ca23dec064902102c2178404d4121a3d657dc8ea411fa3d642e486f83ff04ce4372084c4fd23d502660038fcd02c2035439887330eca1cfc04c8152820f4374077c58b21bd02660038fcd02c205bc0b690e121aa120c6888c7f0131037e1c280531eb9037629991c681b7034c077403f807e0e0cab1868907a503460108ddb0396432a01fc03f21ae437406880d982823b6a068c043061101568cc810e80875b74951859e807f001c01f8147007e408486b90dd21be0fc40038fcd098a47ac68190db09d610c48708cf50afa163a01fc12721ae437486f83f1000e3f3426285f71db5001e2d280d921b2034486b813b21be385c003803101ba037c06d905b008604cc76d803f00aa43740f9807b0e621d6430a8c0880ab04cc76d800701b6416c06c90d901a2435c70b96dd0e621d644df84e51811010e06f80dd0062036486c80d121ae04ec86f8e1707e20fdc10e400781a2435c09d90df000e0fe430d400781a2435c09d8e17000e43842c1857d21ba0c1c0998edb00863dec91f856b0d0609744e28f7d053e10f2003c00720b604ec86f84eb1cda1d8c8fa881b0e6e145c260861b1bfe3dec91f82230ad5001e03280d121ae0424870817302663b6c00390dd08e21a72003d36f01a204ec00392f102663b6c19d80d921b2385c23d8fd704d60154083835f25a6474c7bd8dff018a1cc4a2890db0716110c326405584d6015402d8f7b210e37fc398879128461032084c585000e436c29980d121ae160c09990dd0ba63b6a06cc0d121ae04ec86f83df01b213042ad84db01be047c81084ed2cda204c3ee8759088a590460490e1052a436a06cc12502423dec91f810920420364111c6831ef9042609d90df01a2435c1ef84ed0c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x15402690d706fe001c7e680491db600ec39987d706690156020804307a6007c02690d70012436c217843501d1014e00490db009a435c1bf80491db603341fa8431084a550a021c04d21ae012476d80410012436c23d804321b901360208383184201040de80491db6438c02690dd00a64084b708f7b00aa100c0774055800e3f3406980491db637fc3988759021a05cc1a04053808211ec8718021000e3f340248edb0076002486d808926da4cc4870826b08ea014c86a81751bba432c73880cb2481014e8718021263d013687180071f9a012476d803b0082002486d846d019a100403b873b10060342024d235000e3f3486b800921b6012486e84310282437c26283f1009a33d494d8460809b05040038f768093050491a816f21be435c934908700ea001c7e680d300ca002486d837f0092022402987250eb60132029c00921b60dfc21a80071f9a13140248055074a034c0cb80f700a61d4a02ac0071f9a1f54029c759009b592c1a0404180a6013486c800921b6001c7e6805521ba049c76d8ce500760334020405580a6013400490db21b20e040038fcd024e3b6c095803b21be132c1f68f7b2c8202bcb7087e30fae435c40c8929098a10bc02a851a80a7436402990df09d24384026800921b611cc2c190dd07ca037400490db000e3f3401d80cd008601dc86b873b1006124c217843301c1014e095804da1b24084026805309da047a029c04d2042436402990e1000e3f340a090df01c648d486b4053a1b2002486d902100a659042c1858121ba0f9486f405786a2577a029c0071f9a034c3f191f502a23024b6f90e120b643540468c76809b408486c800921b6001c7e68edb0076014c02b804d2c81015e76d90d919ca0fb40774053a042436427984ed21c2160486f404d8fc61f9c8fa873b015a5782008c67507b10026004858b21ba014c008804c807f14cc216401180120ff400480630022435c02b8edb2dba1cc43ac8151007d018e0038fcd01a60ff202bc1410011014e00890d70012014c39896dd01b1014e272801121ae00243ee8759105e436427c813b21c101368f590d88023002400396d51ef604848f590d90022437406481411db6339423b873102564084222803f8b024382008c58b0013015c0048f7b00a6013400890e121be001c7e680a7088e1134b4b90dd21ae0fc426280630a2e139401f4063800e3f3440987592c9605ba02bc0091ef6014c026801121c2437c0038fcd21b213a4053842f088e113486e90d7105e5b8c4944053802243840048f7b21be101c76d8053018a032c86e90cb088e026c12a90d907da13a40038fcd2dc2043c86b84c50a2a37da008c0071f9a00247bd90df00c610bc223844d21ba435c0088edb2dba1ccc3eb892921b204240a3401180c600247bd844d21ae111c86e842f21be001c7e6801121b224a43ea87dd2c8e05ba008c06300123dec00880a300fd00460038fcd00123dec031844d21ae111c86e9697085e004482d80d5014a001c7e690df098a01241f8804d00ae3b6c84396dd0e661f5c92383a71412067ca8e406380123dec05580071f9a039c86b80490022416c06a808500123dec11980f3003e013402b92e91db6421c31f8063046a09ac11090c702f6085c3ca8735002a5b741be90dd01364362079c00901d3029c7bd40e7801203868398f7a81bb049c76d40db86e60d72008c0091ef6024400890e10a9216140ae801b0062039c0528bd918ee4ea2008c0091ef6101c00890dd018a15849be844f0b19031676d80cd00a500460048f7b080e385c23c8447002243849be80a701563b6c029801f0196109c865865d04b2474a04cc4c507be19ca008c0910a920bfc1254009a1be02440038fcd01b63b6c06280e121b20fb46ff800920b6058431480990022037486b400981b6101c07990e10b06101c06d80f321c23b6c86f80e121b20fb406290dd2c7e0022070c40701b603cc8708edb21be001c070905b2c7e051a070c38b018a001c7e681610c52070c07c90d681b7036c1c580e92392038490080910d0103a606d80071f9a385c008816120b6049c06fc38b090247ac8fc80df0b0a279c0ad40df871612048fc93fd23d60244017801b01d2039c28282471b7d036e86f800721b203d486b80df21ba0f9406d40f5a1b2437c0939021000e3f341ef80e30682036a071d64b23ee37da06dd0d921be001c7e690dd002203240b0905b024e002681084ed08de001c7e68e1701b643842a482350b0a15f40ae826b00620024b29877b02e24b641a590d481b711bc0b980da81c3001c7e690df01c2110486b84c5071612048fc91eb080e038c87089e7024e03ce76d80c500a5038e29980071f9a13f42a4902120b605ac6d140e1890233ec251409b9c2e111c8ea838b090247acb7c955321fa008c0554075a5363dea029d0df21b6001c7e68edb0076014c86e83ff00ee1cc43ee809b00ea435c2628df70bee436204dc48521b501d686f805321ba3b6c1ff8471000e3f3401d80770e76200c249842f0e621d64b2590210e6e2064048806329ee4fac061826b1cfa416c07083b72232054c78890d9037e13a428e4053a1be001c7e68edb00a61104b4b84a121ae0fe4262908880a7437c0038fcd1db600ec02980750e621cdc3ee881901c6435c1fc84c50135038e23c8007070a471c6e793eb051a) (ReplayFast.packedGroup 6 0x179407680f129322cb2073c71d16a1038e28780dc81c308a41cc80dd95fe089c06cc00102bd013631681a922ce48dc3339601009901e6371807881ab0dc415e838f1a99034633d8ec680ef01dc05840cd833a0a3c3c28998819306742a940b3863a0714003403ba0ee00ea04ac52d022101fe6dc8e5f07c6395a01dc5550ae200ecb5380b300fe191408e86c1020501fe01d8983001615542b896a70266522c04a86c10d7e1534b2f80c90b1a1d241b9807f1d5a0bfc49b8dcf15ba1c340888f3b02a9032609b803a812b025401dc03b016727642b88995291615547d28eae80c73abc513403b80c600eca45867b1d5d018e01d85710e321b0433d867d1fae597a01dc03b291615c42aa8063144e1c649a186c10a9a597ca0a82ff04f202cc30480c90c6a0bca064c0bd05b902ce513800b0671018e01d948b0ae215547578f8b0912163422c8531155205040af8633072627a201dc03b04fe00042b8855500c612140b140638aa2153451b86c10e320a941a582308077000436785710aaa00ec6f593710bf615442a6858b0d821b2425d87190c8a0f5ca09834b263243f48d080bd0a6211640a1814101fa560c06483952232170c2e481dd1ce202cc03140c9933e3a8a01dc001090a058c0008485291615c42aa961700761a1c4f1800b0d821afcb30965f282a03241c98339019a162c6e79101026103362c681411d4618ec4f440c9890a522c4f1803b0d82597ca0a85712c2e1a1c05e86bf0d86002c144828b00023ab40648427196e00c4066893702b1033600f8031246e3a4a064d661001600042b88555234219941b2914d019a03246e7863b2e3103262b885550b1a2aa40a080c8819b175c05085d08193002c000948b0ae2155467483b305ce3a842e3800d072607b473890cb205a3bd43d192fc818b35c449c8b36815f4f4c0df408b8aba299a022c4df281a550201cc29700d900b65598aa708162a5a012d5e90b99008615e8188800b002c1c940018cbe1b3c00080050b8e00842ae92eb1685008601085890b0e15f401c402180421a6c0024021800a191c000802d035a0e4c3678bdd0cbe49a42e387110cfa097401185cf011602bc09a80210286138c58d8025008902be00285cf0c8e0e4c00092690b8e267c3a589a71635022e3378a43029622041bb402d800a000493485c70c8e002c91b88d700160e4c0108b1b12ee009638e89cc804304140a1899e800b197c002858b16b61aa42c380010542094c11840058002197c36780050b0615f442c86a90d32094caf540058cde197c4be80390b120704012802d000a3e2c367836700024b8c32381930cde00841b18bdd038e022c38e825109ea25c2045c95d11362624940891c8043008405e871d132a2562010c021122622e451489dd09ce284a016c65f0d9e474a002c98b000219bc323870f0b1a001434f80bd0cbe49a40898e7111de2c6a012cadd015d001638c8135000225f432f86c10d7e3a342e5805f077200b458d40018cbe000431880248003002c00085610ae615c48c0866f163652540df80fd1452277450982cb140900060028565037e031438c867b1d5e000400c802d0116024429683b90c9d03162b281bf0cbe1afc37785cd0ba21d7c19c9235115a2c6c0f088ee800b197c2c585830b12001435f869b0b99001625081bf093e460433787191e7e34449bd869b03b6022c0108004815f070482740639476018c17540a7829e03fa04dc6cf0fc9009e330809b015e1564053866f246e41ac0628bd9004d03163308559014e19bc2b891dc815f19bc2ac86610146338405380af069615c401388ab0a9902ce57a8b2115c22cbc4fc84cc815f028c2ac86610d9e029c8ee809b0b0611946eb80af0ba20ecc0508d1d1d6a0d3472040af8e2e2692051c6610ab219bc05180a70ae2009a056ca5d15662ab453596c91475028e05186610ab202b2051c0a30cfa1272056c01929063daa053c6d32a31028e04d85590cc2134204dc6610ab20d8404d87110096028c4e282608147028c330855906c21c4467081a10586026c053821f049a07fa053c6bd06c20b0c63b8fb48147026c1b086610ab2152420a871106c21af4a808d1106b5026e04d855906c21984907854c813710740d08026811b1ddc3d0407f8cde009a03dc55d152901de2cd80b3034e06bc1628423006901d60528d5a80c72a8c1e28a9280ab5aec2804053a0762b7a020c3270081013674b966316ae017c983404987f20ffc84c91cf213d010e021871b00863dcc021953d0086407c1c98043009206d43c2871d10da21cc286804d068a0e2479c404d8aba043a024c9f7008700340da84190b550106009832116a500ee2b8828b0e3100261a482ce800b0014489400780923b6c02690d7000e0fe41fa8106800f014c8708043009a435c0248edb0082001c09d91f50e6e5b7412d40078086013486b80490082002486d80071f9a437c9ee84c5028e13fc01d84351ef610bca558d0f23320cc201dc043000e01347e690d721be13140248147022e002486d805321c211d41bf8edb00760e843ea87d3081e0854299815b20b5014e02180490082001c27e84f9028d010e021805321ba013486b80491db60fe4077404380a64374020804307a6007c0038fcd00923b6c01d8e1700aa57146ff80cb1ef6432c9a980a510f201ea02ac00921b6)) (q (ReplayFast.packedGroup 6 0xbd481f916d254a17e403280d3098a4bdc54c800715121d4c0bc83970e41005600a858322d101a6243847d22be45a400ac023246a45541be80692396013c7f69269215600dc94d8fa7086e23f41ee874101ba01ac3ec916d074604bc2d8819501a60052073c6eb0dc603f4377845901cd044e37586e301fa1bbc22c805318ba039e19c965d0165026e2b38ae0811b35a46218b3101662fca044c31923b21434aa485ff08b252bc2948089011a24c404d8321178a2f245e581111785026e56a8ad3094e2b62046c31d0636039a044c31908b20e4caa485ff002602240468aeb15d22bbc2538af0811b004c19381131836308c2538c1e811311645d78bb3175a04445da40878e3e32fa042d43b19bd020e3038fce80ab000431181488047008c38e805480ef01dc2fa4081857a0d742a3867080ab008c02a871b1339015644c80550cde265a02ac08111ea116448d80550119020604184591236021c0448085013640744ad8027130e02044bf855f0da22f7204dc459123600044c6819d11990236000898c8113008c009831f1281020e0118001131a188c0878193010e19bc17d89968047022446684590112246c08d8941004623d40418087147e066496b408980460224046845911e10236044802301361c7c4868001120e455c29888f3242e22ec443849b0c0e1ecc41d8fce81130224042808302ca020c04387750f3e090c0b78087023623143b887c12362231c0468319063647c4460408d8ee61ec40b7808d0526014c08d88c50112026c22c88c12cb6292446c8feb11c1023604480850106021c120808d02c905be0418087051e090404487a10eee4eba0b3c19900a5046e8ab809a8113026c044915711250226011888f11321164448888d06360ab40418087051e06640c34081810a0224041881c8047026c371845900761b3404080850112020c1e080230ab614ac9dc8f3f0ac2046c413853b114e24ac4b387c912f1046e22c83c10046026c366855b277202143bc87cb02de046c4bc8bbd22ae245208dc0850106059444a4023813600ec04080850112021c0b387730eea1dc43d8884b24321f040b8939b0a7a046c35784ab12f227844b1852500f6008c32589ea82e3026c22c803b114e261c49589e501e23f948ab894c82cf116401d8085010605ec0b888a71256059c4f2417b810a020c44c891b02ce25fa0b8c459013602140449157275e22444508893111a4e6c41087b1093622a4000871f116105be48d897912b505b6372862d2a3d046e22c89268137026c45b80850106537c0428089273627cca548ae5140504661b980c281c300ec521409b8076284202ac083010e24ca011c6ed00461a141f3871704e60154305405986aa16fc0ef81e3194e0bb41754035a53e09a2018c0330cba16a4112802e805300a404d8031004644f401a8df907a21bd425686d123da238c7e98ded05e900d69e28df9090e1b44a8383d4805300d40148523023200c437a8023095a1b449ee84db02021c2c091971101c20634759403580524f146fc8487013600c401184ad260a599410c8383047a00d4ae8870b061601641b78c7f04d100a62918119095a19a417c930d0762008c09180310dea12b426b850706020e0cae884ad0da200a443e409b806223fc08c8523105100c615f82b5004617c405c814d102a2752017d5e50ca900a60188029005e3acc1dd809b027a046a04dc4b9058200bc04d411b89720b041dd91130235026e04d95d482d705fc3d24159a3d64714230415586ce0482072c19d073e0b443d987b510760392028c26900a236ea0a9cbb71af20fe41f690e882a30a44122414b98fe22ba0a4c87310da1ebc16a871b01d1051eb6c8147029101d6178807482931c742d941478a265b640af8001071101d62af849705ae0ebc332810125e201d20a2c69300a504ee06e81cf05224d3209cc71f22b904de2448e4a82631bf42b9869b00d904960ef8ec881cf039c58240cf9262188ca4940c7a71e033c0638e8082430ab48e0411f805600640d9411d8b2212f40ce8607293d045e15c8006815303c40ce82d5065e02a43da411380260c7460c41118a1e142a086c59b229d039e06e8b031612142c5854053961e039c22c80528213004c61e4107802609b203bd71500ed041618e860c82071d7c08940ff98de41b207cc0131bb103de00990c481eb166430740f391ce16f2075c0131abd03a680f8c0c81c7023c07540e1896e3b9206dc145027102fe19481e480a703cc0298adf147200ec59f8af311d602fc59a94a900f62cb459384a901c102fe56f80e915f614c401d8b3f01e62bcc58788eb017e05240718b2d0ab6176c2ba80db0a6203cc57986e100762cfc2559593055a1eb43db872701ea18b45a285930cfe2d3207ac03b167e12ac5a4876b0b2e2d141408b4c81c703cc579805315be28e4b2d80f10f6a20340719220817f00ec59f84ab01e6014c56f80e915f614c451c8af3161e23ac07a8b2d017e596c3d687b524321ddc29c853d02ce158421a85db0aba2c9a07ac4ab0a62156c2ed82990ac215d429c88210f62036e7f280ed1cc21b2406189c501b503a62988a3900762cfc0798af3161e23ac0a78369177a1f143d8845915be014cb0a80e9165a2cd42ad84ab050e15842ed40f3961e1c748ab8b5081df03c4254814f162a51fc2f240e99472) (q (ReplayFast.packedGroup 6 0x330433a8cc30c061bdc5b88bc308721e144a4886d011903262c886130192210ca004025804a4a52013c027015f48bc80f4081815e1bcc06880cd04661b3c2cc82bd0d960dc434580810076408c33f822c815f03442cc80af019a08cc07540cd81a21b3c2cc86f3057a1b2c06d80cd1056039418b40db81b6033606682c90bbe54f2075c6cf0b321bcc15e86cb0cfe0dc434593a10101036e06883612342036a072c1a702ad036e379859901a21b3c15e86670d964f6c2f486f30b320264068882b0d9e0af40df81a71eae0dc401040d181a20334164808d10da1ebc00980db037e064c94282d50e36000453740db81a2036c0c991812ae6034406d819323020394799871b13dd0396332859901b6064c2e883b3072a460417e80cd011a21b440386230026093c2cc86cf098e481c25288a51ced036e06880cd0026023443687af250a0b2416a871b0cea29ba068c0cd0592166405780d10bbe023443687af0326004c9428c6e81a30334009808d10da1ebc2cc80af03264a14a3486cf0de6069c18b8c510d95033600080c188b2407a04cc1af1f7e06fa046c08d0c46004c04c833d0cea0b8a04cc08d0cf619d47cb408d8132023438e871b0c46004c22c86ef10e600ec80f8cdd018252a4a9680ef200d02663118013013221cc58c80c1871255ca04cc9950c46004c33a8573028e0b8a046c71d0a95022636782e08047008c437401b80363912037c0010c7501961cf819d0092039435886b30b72418c1174051862e0f6c26e404988b201240288321064a2f44298805106420124192953717a1014622c832300260c6402494ad1771012616c80ea808b06640a840418082011403495eb16350106022814908b216b404480510c0a01045e38b5900ca2ec400981b503360f2456b883f051e1e3c851820b1fe60124b41406588b201140cd804508b201045ac8bc702920144302940f107e1e3cae58ad6808301a4037804102625192020c06508b201140cd805102921814020940f107e1edc2d681b50112512c0468319271230745768099188502360a4808928960194b2e8459008a066c2d681b500a20234a5783c5214e04440844099851e0f1484d4065aa6a01bc37e94ac808301bc028804502920104a9a86fd295e51945c48111171d01060378045158611645ba8041033616b40da80510b22052430280892cba2d9406480b30dbe01940e288430dfa17741f6908a80df01a4337814900a21814044804508b2066c037883f0f6e02645838b75147e1fec60e409988b201140cd9549063205240288605011201a4337806f107e1edc2d681b521460b341558099217e0f1454d8b31051e2e3a04cc6e30d9a04da028c08908b22fec0288045029211642d68cd9172e067c0da8b3b064e033414780732146425c37e8ff300920752028c14900a2022633a806880df524c6c28b991fb62cf2022c0690aca0112028c61f0c0a2cea022c069011201140988a9a808b0304034867b0cc611642d686cd008a14c45ee8361242e156c161944b00de31ec028404581120c64034866f0182052422c80d10a62455c90b867d01b602645d88bfb17c60e6c02240db91be3d0a04cc19d0132527408b4051a5360142060c0690a621a6cac9408980d2552434d80690cde47640348a45029216b40448a43295e14a40a485ad076e01a4522944b133e4a6c3a58d411a7254346a24099a73202641cd8d448133510c9cc8d84810f1c7c043406b80d601a404c808680d7021c298861128960304035808722ae05840a485310dc652ac8ab951f0c22597438f8b0719b207141e290f50a1e32fc2ad80db02a6171c17540c181820c0c371814a81533cb437e8f30810f455c66e80871aae14c422c8bfd02ca31340348d810dc61b34ac986110bfe361c59f86df038a081c5cd80a90e1e056c6478aa512a603c40aa865682b7071436f816506d204840788aa48153199c0b293b9154a323c07883690241021e62680691b02283422c8bfd0d9a0524a57852f06323374a448611167e17fc6c3965d0dbe07141038b9b0cce52a46b5944b078a156c9dc8c8f06d2048487280ed285a39841a18de3246a0bac25985a680d3056c043845917fa05940a480691aae0e74371951f0bfe2cfc0548aa482cb004c18d8c4c82b71c7c043ccdd160e01a40438459178d021e0a48617010e06741ce85bb107e1edc25e9157183901a62d6814902b6185c03486e90a5e564c31b867f0e3e2c1c60e96c919b501a60ad845900d1058638f8c1c82b714bc22c8bfd2b2617fc2d686e9189a2cfc31b96c90cfe362a0a4d08d028303640e7412f8e3a319a093c71d178d046e38e8cdc822f2d8c3cd40df86c20f9a069c36701e2048204cc71f19ad01ae38f8cca80d31c7c5e34065838a184c064819d0411013e1b18337022d007e11b823b2121006e4518de0802b472c91a804f22aa3fb400a916f0036457c00f814122d9007e1be8098803700548b791cb009e006c91a929b028245547f6916d098a3e9c7248127207e592c3ad87ed248e25b4837815b01be14cc8b1843506fe11d42074015a396013c91a801f00364a6c00a8fed22aa3e9c0b08141024e41bc8b6903f02b616142999163086a01948af83df09da1f42032d3712625005601191cb009e3fb491a915524d242ac01b801f00320074034801522be0f4c27e84f92ba2) (ReplayFast.packedGroup 6 0x1b34369862308323704707929b2a2900ce36786cd00661a7c7ea4033846600cc047401d846610ac00e408f8da201ec047401d8126001c00e87070d9e1b4438280d9076e119c06e812107de48d407041218e0e007438280930d9e1b4406c83b708ce0374003923501c20fa409082391c2600cc70741219c5a00cc71440e19b5208e46d240d98126001c00e87070e0a036408b846701ba0f8407041178d9e1b34368811180f640d2070c0d901261c1c38280e108d2044411c80331c5904460198e1281c31b3c36686d1021e40d206ece0d0472389a06cce0b0472389205dc08f009609fc15340b98d9e1b347c640338d9e1b34b7f401d817200cc025801d0d160a9a05cc6bd017209f413d836e81730a9c02582a0811f1b3c36686d309c10076383801d011e3d7a048c6d100f5023e35c8705011e024405c80bb0caa1a32066c6cf0d9a18e2028c6cd0da60e4a026c3f51cad007600e804b00671b3c36686d10da606d419c83931c1200c603d8418803b012c35e801d26920dba00ec26304f6075c00e80330d9e1b3436880070af20ef431c8e571b7253ec1f18e5e800f1164003803102be000486481ce8063045c07080d902be598c3168a9b0099001e06e80d902be00040e7871f007642343718459177e25dc0f385d501c21b340888c9d022e3054b2e951f0dbe04140e282db000e2db465486fd006229cc028803901de03c462f812106ce0332028c55b00a1045e8ab80d8822303640af8001039e1c7c35580d902be00042ae81cf0e3e00ec84686e308b22efc0f385d50d9a0bbc08281c52cba547c5b680070dfa299c5398c5f05e203bc01c40cda7720d8432b8111050a254c066835881c3050422c82b701b2045c371815f0cb232a43328c9d0e1a1c2c1188b6d187e073c070803b211a102c06e82a90276547c0cc85c52139045e385870d01b2057c61f822680c3012403041138b5a175431b40d981b23a8a06ac9950dde0352088c36129b2195a07cc6f708b206dc3378042804b19642cd86f7035618ec01240f7811e024499d40e78006105a062c02b00325c540dd40b3a50a03fa03dc0b300f6023443687af0c46004c37b84592a5a407c803824f2c2a051c58c80fe8167116400080ad96365254471810e80f702f433780031ee6116405e867f00020f2c37b83390e361c7480f925100a6013e0598cea801301ec004804f015a19bc37186eb01fa11640628c030dda2fdc074843b17c10316371800108b2544a056c00900f6116404ac66f203d01ee22c86e30dda1bbc01d804f012a01ec00080ac80f70254027803b0dde1bb400180f7018a144438e8cd7183e01ec53e40c580065c12056d0070e361c74ab9925101e20cfc9bb8cdc812b02541408008812b002433780c50dc61bac07e86ed02be475c30483c5012a40d41db944b23050256371845900861b8c376804f0dd603f40af91d70c1203142ae80090cb6117c05686b71e460f1422c825101e23ffc09e809518d6457c8c1839d01f1031637186ed0076292c37580fd0dde031462440ad8a1e4d72004c6e30dde02f437580fd00121bb40278459015a2fdc60189310a9e2f82056c0e70dc61bbc05e803b0dd603f400481110dda292c027845917ca1eb41c9965b155a15dc05640e78dc61bbc05e80090dda1bac07e804f12a2312462a854f1869002600484590dc6000408980e880131b8c22c81170246039cb8491a10dc61bb401d8a4b0dd603f437784590012313c5b4825106c205a41c9960f182500262cb86d5055a2f9442f87ad10861f7c0048b95136a2e12004c25106c20e4c04d800881cf1bbc371845912a224c40738b4e82471b8ca9586e300761bb452586eb01fa116437786d502462ee45ff8be705b62b82091c59700760b7c156885f10ba210c42587df1356531208bc6e308b25c2437186ef05be1b8c37681170e3e335208bc2ad0dc61bac07e810500761bb452586d5169e165c42f8843136a0372027c04f000254b4371804f000253ba027c03b08b21b8c37786eb0dda013c07e8a4b17e231046ae8939165d04462c885971b29042619c80b281cb18ec8a740db829a238c12b812281a30004040863a819b0d3c1a9891e8193333c06480cd1ade11645fa80d11666036c8ab8c472d9219bc6b940db819a35bc30f862e81a345f407e40cd999e0004064c71f1ae901ee078937680f3000403c404f8e3a00e602796ef22ae034466180c9009e331c64f807b195e123c0668cc901a2330c60c84590dc62f0c581965d038a02cca8f86fd01b600e42ba84a280730a0401c40db819a332406d857300d9036e0688cc3193e32f4a25894480f7013c66380d11986306403d8b7108b22f0c0828b0280f729dc33280cd19921b340688cc3193e30644c08b032cba00ec8dc855d00f6071465f836108be32f4631815d078a053c82e40d181a2033466440d182da2c0c22c8cc10cfe33145e1804f198e327c30b96c918310336027952c819333040688c19009e331c22c8bc316060ab4b1c404f96060004660804f033a11645e1404f809e33240648c19011a21b441b8001198219d4b168cc28193013c664800119820bbc001404f993e00046608b030cea03340689157198630640e2804f01922f0a068c049160503360008cc116e211645e180cd199219d46618b031fb620fc3db8a3f22ae3062066c6f70016)))) (q (q (ReplayFast.packedGroup 6 0x1b34369839308ae003a00ec13f001d004600786cf0da25b42007c0110046001c01983ed07f20ffc007802d09423962008c023000e00cc008800f0b06007483881bd2dd9008e0038011004636d401a8db1006236bc1ee857f1b6500c601180310d9e1b342bc86391b7100c636786d100461b4c01896fd003a1b3c38486cd0da21c1436980bb1b4900c6008800f091619e463c40238022007436786d10046121c01880351c6e394c1db8ec3070647342178dd3147a00dc0e68e10806b0044007801d09f215fc2e790708063008c00383f50062003c250811680630044007801d20e2399427c85ce805b001c36786d1076e00b4008857f0061008e0118e5b0b020042011c00700220fa41f785811cca39a434d800e8023003c36786d1004600cc003803500223bac016c41b07f20fb47264011807a00d400380110066008c00787070d9e1b3436886d30d7612841db804b009a0fe402b92c12d3247ac33681351c32153472781471bca00b40f4809a80af1adc35d96d2809b1adc35d96d30d9e1b441db8e53000e012c96080d71c39012e03f804c807b00d40038023001e007436786d11c6e3bac02e4037840607d405c85ed1c2500d60a18011804600cc0088051003a38bc36786d10256391400383f907da100c71e8e3f00ae0edc23d8271085e023c3d584d51c11004635b86bb0022149c28240118066008c0078011006a397436786d1000e0f8c25083b71ca900d672380130d9e1b34368847b12020f640038e550cda128405e8f06802300d46f980330046003c36786d10022001c1f184a1076e37d201ac0330046003c01a84f3006e004636786d10942127c1db804b0022393201bc6cf0d6e1af436686d11c7e11ec48083d923d6001c71e866d1c020fec81a80bd1c924b0418940358066008c00786cf0da212841db8007093e1adc35e86cd0da6148471e83e307f640d471f8e4907b24b043368313017900ce01186d1001e1b3425086cf076e04446d740319c9a39441f48dae8047003c33a801d001e0334838400f8062008c00e86cf0d9a00cc2ea800f006a014c01b8dab1c423854b67925b24aa1cc403e89f1012500de366803500a6003c01985d50062008c00e86cf0e121c14369803d036a41940bb80372d9e024470d96e924aa1cc403e89f10c7a399a048c0070d9e1b3431e9248806f1b3c366803500a6008c06c403580621b3c3668035006e1b3c366820303d2024201ac01d0d9e00c43668e15006a024e31e8e38801f008c00e86cf0da603740da8181252e08cc9c2805f001e38d46d58dc7016e38c2007c00f01ba06049c2805f0d9e1b4c0da8233252e00c4011809303d2386c6e18e19016f10dc1fa8e748127003c36780310d9a00de6d380350125003e36980dd252e008c0c0938500be00dc36781b5046600cc018801d0d9a014c07080c7001e36cc6cf8daf0d2a4dac21b8db9092a179c6d8400f8e0a1c1c23486cf0da2003c37c8e50801f175434a800f1cae386420f85e71c99003e2ea800f0e621ccc3ee873f016e4dac6ea85e71b99038600e8e351b56371c71883ab001d037600e86cf0d9a00f451a8fd51c7100f636680310172014c01186cf007a03666d98695012500f636680310172014c01186cf007a386c34a80918c7a387a01ec0330d9a00c405c805301ba00f42ea80230d9e5bac92a87311bbe27c406c863d1cce02440078ec31cad03762ea8031004636947028e0f083e1a5470685e71c2502e605c80dd1b4a07a470240dd83ea255a05cc01d1b56381c0f18e14806700c4011801d0d9e1b3431a86091b7238e47338e1f03d21a5c0294031803a1b3c38486cd0da21c1436980b90c6a1824a3080331c2609840184033803a1b3c38487050da605fc01940d980461b3c366863d2dad02e62fc80b9004617a4b6b8006817709a401840b98046007438386cf0e0a1b4c05d8e3501b203740b58e3108d202e46e340d981b2007405d8dab1c0e07f402940d9803a02ec01186911c6902ee01180bb01b21a542fc8e5907de001a06ec05f0491036605d820300a502ee0118db30d2a1c1c36787050da6014c0fb8da5049205ac02f84691b3e36bc05cc4370c4602e2011c0bb0045024600e86cf0e121b3438286d304d2010a011c0230d9e1b342c5863d1b72384c73480570121024e31e8db88123001c00e86cf0da20fe41f68e4d1c660edc22a81f5085e07346e6405d803a36ac1fc8e3080af11ec38387090e0a001c03f93932c7a139402e88a30421008e0498022806b00740f881eb1b5500ce83281b48047001c51a8033012228d4003801d0d9e1adc38487050da611ec05d8db91c7201fc065804d036a04b41ea83d30baa13e427d8e6b1bf605cc2fc8e1f03d2008c23a8e632df2099401a8653117e015c38c402384de1b4c01182ef09e102ee36786cd1fa9024e02f801d0d9e1c2436887050da606d40969385077e115401a40918d9e1b340288dad012218f47244091803a38bc101814480971b3c36686d10da60c4421c839f07190076048801d000e1b3c3668fd50096188c1b540918d9e1b34b7b80910175023e71e84551b91007636786d3046606d400e407f88060fe472b404d9ca60fec734403380fe00cc7f48db080670f841f78dae803b08cc00e8033009a1b3c36696f6809b001c0478e671baa4a6cb6b8db91d860132047c0070d9e) (q (ReplayFast.packedGroup 6 0x116400e953523b2011c00395930ebe4ccc011839500320c6401d801b027e016405089c5003e22f455b8ab9158228b458d8f3305fe12ac11487a7158a104c5638abf011e2af2025c0472b2654d400e875f004600648ec80170dc61a6c23f81290b06162425196171e7e114c025804d1f8d012e34d9235000e4ccc1d786371e66038c31382eb00e20fb41008902808f008c8ec85732be9007e7ba809f07fe0fb47d7801f2269008e00e81bd2b250076023800722ae007400c9593002e1b8ca2685830b121c642ed869b0ebe38ac0118626808f0074ac9806d00d615cc2e74019ab26476400b8459036a171c00c8047027e01aa00cc01708b2564c0da85c50096005c22c811f0e1e160c2ed40178a62564c00b869b08fe006422c85830b12585c2ed88e3009b18440b14017803214c422c8017008e238c00b853108b20064023812d009a1224031404d8ae64c4a023c61100da15cca254017808e006429891d92b261b8c22c806b00be171c471812d037201340c2818300da01dc034857d0aca005c028810b0c6d01ae10d8006808f14c400ec13f23b1006600e827f0a624764ac9926b054e000490b867b0262159463d82192896001c00c91cb04350076371817d008e097c00e89c50a623cfa023c531008e1c2c387826102fa1624035857500d901ae14280c2808f14c40be803b0bb615d463c8067008e001a033c36112a5011e94d915702fa176c2ba91d92b262a54119803b0dc611640ae875f00d601cca7c96e100b216fc1aa8135025231e4839826b0aca014c023806702720ba475d406787fe04e414d404782f2019c2ff83f30322011c03c80cb249a1cc439992550efa5bac08981a280f302a479a8f371d563af41c0847309220272039d15702fa2a5422c86e30bb615d4035929b0b06086a011c153194e0bac2b48a5107be049200ec70b03a5005603f8083003a334c04280870896005200ec085199a001c30b8459178a0074658868f002a2c140ce802300f21e2c045856f036a0aa410581d900e6425c0038ff30dfa0ffc1fc81d5213e240484c408b805a3194182867f19a100760418085199a001c2478617073600ec00d801d19a2534ca66938a803b3334003839b0c2e123c00e8b73033e10fc04b8a78803b333432e8a79003a00e42ad803d18ca1fc45824085810a00e422c8bc5003a29e2042c085196211645e2808b19a200544c2852b0c220324047c52b0ab600ec2ed801b0ac2285443b8851094a1acc3d890ad1cc102163328459178a00540008cd3011633445828a79003a00e41d782d71d2e03b406485e30109022e4c282fe810711645e2401599aa11645e28521000e020c00a808d10da20dc3d7808b1962043c0c982cd0d625344666871b0002334a045c08f199a33540418015011a022c436408f8106335400a80d101e5022e22c8bc500462c12041c07b19a9008e41b802301060322043c079160901fe0248b048047168c0ce883729263344336802319a501e6666819d0092032403c8cd50eaa0ab460d808d10da20dc041407980fa03246668079007214ac03f80ed1d1a129449c80858dd2306a03fcccd08d6067402487db019101e606484a91272455c60d401d81e2130403d80090076335400d80ef18ca2c1403c82d50f661ed43c6880d244257ec28695930bfe00746668611000e03248ab83f92afa306a03cc1930076006c0ce8199199a2dcc00080f5016200b403c8cd30192334465882db183501f601d801a801f003c06a4077801e07ea035c00f058d01a6007944080c3003c992405d801e46e202dc00f14cd015e00793fe80ab003c13b4051801e0972026c00f23d9012e00791d28083003c388403d801e4ee201ac71d18d900c615e8076802b3e0407386f7002a03cc10780bc802b003c073802b007a171c1d685c10b9200c47c0842108b21bdc003852d017a5c5401a80b5095e07248f68621067247e400a916c807b00ac0c9842108b2039c37b8de31a1203b40a38054806b5c540178181016900c601580e7076a016c6f1402b8362039a00ac421000e143401586230dee11641c98339002900ae50e8b7707d6100c784401b8056006c01880848067123c00340318036021c019401b80021a3c018802b08b200f46c18b3917f2455c2988035242e0ab46be81c50dbe0524a56965d2b2619ec309813107b2006c33783c51afe43d42cb85dd1086212442f872d045500f6020802b03f100ce0158459178e337c8ab8531183a00cc000921719ae336408e8b06806700f40198cd6807b2c1c0158cdf22ae30742988a7b08b22f1c018861119b21b7c0e2806b29524d0c0698038806700ac0348cde80630124009845915ae2c1c18d8aec805701ec22c830f0066000c046862310da00ac0878193024e1ebc41b9571059a03b435884bf1bc500ae38d802b0a5a0ea4a4a8a0c805700c4015855b0a5a00dc08d4031825e00ac01880330006023443682af0c4620dc435855b050614b461b8b1b05fe362a01bc00f17ba0e442f940359896000462640338e3a335c000943880631164093402d801e022a011c19d00c100761ce80068037359c0008d6a8023039c1998b1a801f007402880070046003c0088e3f07be48d471e4011801e0044721847b00365a2c1e9401b801e008c28684e50266006a008c00700460f941f88e3f002238f2011c00f027e) (ReplayFast.packedGroup 6 0x9c02a86e116bd010600394a908b201841b08019000203b4020807f00fa275420586670006164c00a84ab009e1c7c0238026809f01f4255836113aa199c001859301da11640308035008f0ab43708649041a583436491e080830004010400780fa00640038667000601ec205859300021164321808310a22154254839f040a20243fc938b045e1a4403b40078002008422c806106c20064020804f000e011c3da88550816116403086430d62014600282ce808f1164030800100420d840208007009e020c40680472bf5001e000845900ee001c03c404f800201340038050806308cc00084590cba006c03083610062019402040318cba19aa00dc00101fd001e2ae845900c2006c177845900121c2c1568007000600c40368019009e019c01c840b0952016403985990d120224048839306723f9a02cc59720825312003c07f0036020c2548459073e1c7c02c80670032001c9cf406d8e3e003e22c870f009a012c00f833f01d201dc00d960f095203fc0078027008e08a2007c021001d0196004805908b200c4001871f0096007c19f802f00da006c07780ff0102037a02cc4590062000c027855b00ce00e403280228063156c04d809f01421c2c22c859b001202240128067009e016401890531f9600a2018c459006219fc081803500e6042401140a1813e026c22c870b014203fc38f80310cfe009c08180730212014a050c09f0e1611642cd855b00120224829871f009a012c0378fcb005d027e22c80608137116403084590726026a04ec0250636041a04dc01b0ab6026c04e871f0049027600d855b014e020a04dc04b014e007a04ccf3305fe01cc50a801880f7000403f401580f6005204ac71f0051024e242809080d7163c03540078c2e001a048c5330851023e299815c8037155400d4021836e0082046c049060901d6296807481170124109401d870e0072043c04918710216024963880c30004074803b8e3e00f2015c3c5000d000600b856500c200ec00d80170002000c33a866f00e60064205955f10a2205c015406180c22c6a041c0390e3e007a040c03b003612a422c80e9067e01dc0258d29045203fc1b8802680ff013438f804e80572dbc0034003800600aa03dc00303a101e6001816880ef000c0c54073800603f2038c0032be501be0018f6e80db000c773400d80060032034c00304a1019e001851880c7000c8f340618006277202fc003145501760018d7a80b3000c6384055800633ca028c0031875013e0018cba809b000c6a9404b80062ad201ec00317a100d60018c26805f000c5d3402980062dfa013c00318b900960018a848047000c588401980060064678402186e200ec15e86ef2a02019c01091b500aa5a7200cc00314521c7c58d8d9c802312bc00d40038032043c03d80230022000c0d3859b01325c5405a40198006009c37b806f0046000c086807a8007008c001823e8023116427b807b0046116401281b5021e009c00186f7000e15e431c80e700222e7c00c84ef29f6063c5c88513078a14b48cd401981ce03e4011401188b200940da810f003221b43d780e70dee009c31c85790006008c0088421033256bc61c82d5055603e40768e23000e53ec64990bf078a01346454025800200a401186590b36009c0d58459246e1bdc03d86ef01ca1504012802e80530044011871b08b2009c37b83390796000438e804f24a1009e33f80238046000c7b9802308b202b2011c001017a01ec01181932952020405e808d10da1ebc21086f7062a02cc06040238dee16dc08740118022000415940119ba2000e0088013000500460018023021e0044311808d10da20dc0c984b480231c6c38e802308b22f0465c8011004e3182008c5ad0021009e0118003021e1904046402380f6008c2fe803b007a012c001808d10da207c3e1886b05de10bc00d80350052009c25585930b2a1c74540814f24224e94943853d0ac605d413a836d08221fb43e64029806a01ec0258003011a21b43d7802300521c6c942819d00a6237458d4035806a000c03d8623011a21b441b94d3072a0144296884c806b012c001808d10da00d40769571033a00f457c40358006188c046886d009600f441b8035033a01640258035033a01ec01e873915f20146001808d10da008c8de805118dd00d60018623011a21b401e8837292600d202cc39529a62be201ec0230cd201ec2af803d00960164001808d10da1ebc6379285033a0aca02cd4950721012e22c80950095015e334805c80a32d0c12c85ee8097000c311808d10da20dc49894d3072a012c58d901e8097008c33485ad01b61c3cb0440278db20dd2011c0270aba008c22c8365000602344368623002616b403080ae804f008c22c83650006023443687af106e188c009810f0326524c2da86b1059a24c403d85ad0ab6015c057402380f6000c013804b0b5a11640098623011a21b431f8022809b27ec0c74023821e02bc48480a30045012e22c8027000602344368623002616b40628b1b015d009e22c8003011a21b43d788370c46004c013810f03261e0c067402780f6000c046886d0c46004c2d680270a5a17cc0574027800602344368623002616b401340478732001a01bc50f000d008e2ad802280573f0450f8b1a804714b401b401f80f6359200ec4d318d50066046802a802f14c4025806d002e))) (q (ReplayFast.packedGroup 5 0x164436e80190e3e000402582af001201f4255960f23d203b40034019804a01f40a7808f20f9004e00480052952157c334845f00e61164290802b00c2027403e852d029e1a9c83e40118002002c07f400d88b20032007c0011f863cca005c0050012157c02d8005001e1afc0098003001e1bac03985910002002400286090daa1b042af94a90032002c26d839529a6005441a802b10621762007c0090a5a003c36280050022004e07b82fe802300240078001000a157c008969707623f0c79f89c500250046004800f0d920014080801d00223ff41ab8cff0962157ca5480a502b2121423f806a802312c4008870d034a121401f40138962157c79f8ffd0aea04641bd400f80020014004855f0016137424b905901f63f0c03e8f3f1a3a59d44e2857502320d72005c52d00130004009800b001e08cc0008013003e0014004801a801f0004009800f0017002c074400f80260004037802f0042008c16a87b5101a004c000806f003e01f40079221006e0172011c0130002059a009c71f08b2000401c8025007a019c03e800f09520054013801300e24882009c07d0952116401e8005101e20343db8863006a004cb0a82d501fe00b401140278d6200dc264880f0f6e0142011c0310051008602480528037000422c805700fa0cfc03480ef00c5003e00280010aba3f0c7af40058002006c02f80052952003c7af40058002006c02e801b0002116419f807d009a0014074805f0096053cb0780ed00ee14b4b06855b0d823cfc2b092111046212c04c401b8036008400280190066000c22c871f007a009c0114033800201fc03e8459000a0064000803b00e61bac1c980610e3e3f0c01280ef2c1e00e407694a90ab602fc296801500660e5408a403b800a01f420594c510ae1f2c2cb800108b21c7c03080250aae0a741b393430029009e30c808c8037008404a8019000a009c045801a804f116401d40218cfe11640308005055e01cc00d80850502000a00dc71f004500360008042800f0e546f14005800e006c03d800d000a000422c8021005e03a402981990552010c0258097048a1e743d88a3f05aa009c076806f06e22654b068de30a8e02ac1da8347252a3dc2010c4590e3e00f438f80290e3e003401080318332008a006c0010019008638f8023004201cc03e80050002116415480430cfe0064049840b213a44740758338804301f408285d50e3e000422c80210f66208c04386b3008600d44ca85610a6e21dc20380190c7648ea010c79f008a0092003c001006203fc00c8001000e010401094a908b201841b0800100fe005403e89d50956199c0018593008e1c7ca398034808f) (q (ReplayFast.packedGroup 1 0x600494a90002003c039800300560052001c001001252a400a801100061164002800d00c2002c0078001001218cc30480132952157c334845f00e6) (ReplayFast.packedGroup 0 0x2e0014000800900ea000400488e705fd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36472 : (runProg 6 (evenMask 217) (s36472,get4 s36472 0) p36472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h100 h112 h119 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u80 (R u76 Z791 76) 80) 112)
  have u78 := (R u112 (R u80 (R u76 Z797 76) 80) 112)
  have u72 := (R u112 (R u80 (R u76 Z802 76) 80) 112)
  have u96 := (R u112 (R u80 (R u76 Z803 76) 80) 112)
  have u48 := (R u112 Z2454 112)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36472 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,Z7158,(R u1 Z4 1)⟩,⟨Z988,Z4614,Z988,Z988⟩,⟨Z1837,Z5404,Z1837,Z1837⟩,⟨Z2667,Z6262,Z2667,Z2667⟩⟩,⟨⟨Z194,Z3915,Z7388,Z194⟩,⟨(R u71 Z1167 71),(R (R Z4987 u78 78) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z5529 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u119 Z2863 119),Z6726,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u76 Z481 76),Z4218,Z7627,(R u76 Z481 76)⟩,⟨Z1372,(R (R Z5116 u84 84) u96 96),Z1372,Z1372⟩,⟨Z2236,(R Z5661 u100 100),Z2236,Z2236⟩,⟨(R Z3119 u128 128),Z6836,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4432 u96 96),Z7800,(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R Z5248 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u112 (R u80 Z2487 80) 112),Z5825,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3500,Z6967,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3737,Z7217,(R u65 Z24 65)⟩,⟨Z1053,Z4699,Z1053,Z1053⟩,⟨Z1911,(R Z5438 u96 96),Z1911,Z1911⟩,⟨Z2683,Z6450,Z2683,Z2683⟩⟩,⟨⟨Z272,(R Z4083 u78 78),Z7518,Z272⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R Z5025 u78 78),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨(R u112 Z2070 112),(R (R Z5589 u96 96) u100 100),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2916,Z6754,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z574 76),(R Z4267 u100 100),Z7693,(R u76 Z574 76)⟩,⟨Z1399,(R (R Z5136 u84 84) u100 100),Z1399,Z1399⟩,⟨Z2271,(R Z5684 u100 100),Z2271,Z2271⟩,⟨Z3317,Z6857,Z3317,Z3317⟩⟩,⟨⟨Z885,(R Z4462 u96 96),Z7838,Z885⟩,⟨Z1734,Z5301,Z1734,Z1734⟩,⟨(R u121 Z2544 121),Z5958,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3533,Z6995,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,Z7262,(R u1 Z40 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4924 u78 78) u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1951,Z5471,Z1951,Z1951⟩,⟨Z2738,Z6546,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z332 71),(R Z4127 u84 84),Z7552,(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5064 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,(R Z5611 u96 96),Z2136,Z2136⟩,⟨(R u121 Z2956 121),Z6793,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4319 u96 96),Z7723,(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5170 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2325,Z5717,Z2325,Z2325⟩,⟨Z3375,Z6885,Z3375,Z3375⟩⟩,⟨⟨Z921,(R Z4500 u100 100),Z921,Z921⟩,⟨(R Z1764 u100 100),(R Z5341 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2596,Z6046,Z2596,Z2596⟩,⟨Z3589,Z7046,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3837,Z7332,Z88⟩,⟨Z1124,(R (R Z4954 u78 78) u100 100),Z1124,Z1124⟩,⟨Z1972,(R Z5510 u96 96),Z1972,Z1972⟩,⟨(R u126 Z2812 126),Z6654,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4167 u84 84),Z7594,(R u65 Z424 65)⟩,⟨Z1328,(R Z5086 u84 84),Z1328,Z1328⟩,⟨Z2187,(R Z5638 u96 96),Z2187,Z2187⟩,⟨(R u57 Z3034 57),Z6811,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z657,Z4382,Z7754,Z657⟩,⟨(R u126 Z1535 126),(R Z5210 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,Z5781,Z2401,Z2401⟩,⟨Z3428,Z6913,Z3428,Z3428⟩⟩,⟨⟨Z972,Z4555,Z972,Z972⟩,⟨Z1821,(R Z5361 u100 100),Z1821,Z1821⟩,⟨Z2642,Z6130,Z2642,Z2642⟩,⟨Z3645,Z7125,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,Z7165,(R u1 Z12 1)⟩,⟨Z994,Z4635,Z994,Z994⟩,⟨Z1873,Z5412,Z1873,Z1873⟩,⟨Z2671,Z6362,Z2671,Z2671⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3966,Z7494,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z4992 u78 78) u100 100),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5549,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6735,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨Z493,Z4236,Z7639,Z493⟩,⟨Z1384,(R (R Z5121 u84 84) u96 96),Z1384,Z1384⟩,⟨Z2240,(R Z5667 u100 100),Z2240,Z2240⟩,⟨(R u126 Z3206 126),Z6841,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4440 u96 96),Z7810,(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z5269,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 (R u80 Z2495 80) 112),Z5830,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3506,Z6976,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,Z7234,(R u65 Z28 65)⟩,⟨Z1067,Z4716,Z1067,Z1067⟩,⟨Z1921,(R Z5443 u100 100),Z1921,Z1921⟩,⟨Z2690,Z6474,Z2690,Z2690⟩⟩,⟨⟨(R Z296 u72 72),(R Z4099 u78 78),Z7526,(R Z296 u72 72)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z5042 u78 78),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u57 Z2089 57),(R (R Z5594 u96 96) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2930 u128 128),Z6759,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4278,Z7700,(R u80 (R u76 Z578 76) 80)⟩,⟨Z1407,(R Z5146 u84 84),Z1407,Z1407⟩,⟨(R u76 Z2278 76),(R Z5695 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3324,Z6863,Z3324,Z3324⟩⟩,⟨⟨Z899,(R Z4474 u100 100),Z899,Z899⟩,⟨Z1743,(R Z5314 u96 96),Z1743,Z1743⟩,⟨(R u121 Z2551 121),Z5982,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,Z7003,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,Z7270,(R u1 Z44 1)⟩,⟨Z1105,(R Z4928 u78 78),Z1105,Z1105⟩,⟨Z1955,Z5479,Z1955,Z1955⟩,⟨(R (R Z2744 u54 54) u61 61),Z6562,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4136 u84 84),Z7569,(R u7 Z338 7)⟩,⟨Z1288,(R Z5071 u84 84),Z1288,Z1288⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5615 u96 96),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z6798,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,Z4330,Z7738,Z599⟩,⟨Z1475,(R Z5184 u84 84),Z1475,Z1475⟩,⟨Z2336,Z5738,Z2336,Z2336⟩,⟨Z3384,Z6890,Z3384,Z3384⟩⟩,⟨⟨Z940,(R Z4506 u100 100),Z940,Z940⟩,⟨Z1788,(R Z5346 u96 96),Z1788,Z1788⟩,⟨Z2605,Z6062,Z2605,Z2605⟩,⟨Z3595,Z7066,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,Z7351,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R Z4962 u78 78),Z1128,Z1128⟩,⟨Z1976,(R Z5515 u96 96),Z1976,Z1976⟩,⟨(R u126 Z2818 126),Z6694,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4179 u84 84),Z7605,(R u65 Z431 65)⟩,⟨Z1338,(R Z5092 u84 84),Z1338,Z1338⟩,⟨Z2194,(R Z5643 u96 96),Z2194,Z2194⟩,⟨(R u121 Z3048 121),Z6815,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4400,Z7761,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1554,Z5220,Z1554,Z1554⟩,⟨(R (R Z2426 u48 48) u63 63),Z5791,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3445,Z6921,Z3445,Z3445⟩⟩,⟨⟨Z976,Z4570,Z976,Z976⟩,⟨Z1825,Z5373,Z1825,Z1825⟩,⟨(R u119 Z2646 119),Z6146,(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3653,Z7132,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,Z7184,(R u1 Z16 1)⟩,⟨Z1038,Z4643,Z1038,Z1038⟩,⟨Z1894,Z5423,Z1894,Z1894⟩,⟨Z2675,Z6386,Z2675,Z2675⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4059 u78 78),Z7505,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1195,(R (R Z4999 u78 78) u100 100),Z1195,Z1195⟩,⟨Z2049,Z5564,Z2049,Z2049⟩,⟨(R u64 Z2895 64),Z6741,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4247,Z7667,(R Z518 u12 12)⟩,⟨Z1390,(R (R Z5125 u84 84) u96 96),Z1390,Z1390⟩,⟨Z2245,(R Z5672 u100 100),Z2245,Z2245⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6845,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z859,(R Z4451 u96 96),Z7819,Z859⟩,⟨(R u65 Z1703 65),Z5279,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z5854,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,Z6985,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,Z7244,(R u65 Z32 65)⟩,⟨Z1075,(R (R Z4906 u78 78) u84 84),Z1075,Z1075⟩,⟨Z1925,(R Z5450 u100 100),Z1925,Z1925⟩,⟨Z2703,Z6502,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z314 7),(R Z4111 u78 78),Z7541,(R u7 Z314 7)⟩,⟨(R u57 Z1244 57),(R Z5049 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),(R Z5599 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),Z6765,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4298,Z7708,(R u76 Z582 76)⟩,⟨(R u76 Z1423 76),(R Z5157 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z5700 u100 100),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3351,Z6867,Z3351,Z3351⟩⟩,⟨⟨Z910,(R Z4480 u100 100),Z910,Z910⟩,⟨Z1756,Z5319,Z1756,Z1756⟩,⟨Z2576,Z6002,Z2576,Z2576⟩,⟨Z3566,Z7018,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,Z7283,(R u65 Z64 65)⟩,⟨Z1110,(R Z4937 u78 78),Z1110,Z1110⟩,⟨Z1961,Z5494,Z1961,Z1961⟩,⟨(R u119 Z2758 119),Z6610,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z387,(R (R Z4142 u84 84) u100 100),Z7584,Z387⟩,⟨(R Z1312 u58 58),(R Z5077 u84 84),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2166,(R Z5621 u96 96),Z2166,Z2166⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6802,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z620,Z4354,Z7743,Z620⟩,⟨Z1487,(R Z5190 u84 84),Z1487,Z1487⟩,⟨(R Z2345 u125 125),Z5748,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,Z6894,Z3390,Z3390⟩⟩,⟨⟨Z958,Z4523,Z958,Z958⟩,⟨Z1805,(R Z5350 u96 96),Z1805,Z1805⟩,⟨Z2611,Z6082,Z2611,Z2611⟩,⟨Z3613,Z7100,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,Z7366,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R Z4977 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z5519 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2854 119),Z6718,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z459,Z4191,Z7612,Z459⟩,⟨Z1343,(R Z5098 u84 84),Z1343,Z1343⟩,⟨Z2206,(R Z5648 u96 96),Z2206,Z2206⟩,⟨(R u121 Z3058 121),Z6822,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4416,Z7769,(R u7 Z722 7)⟩,⟨(R u127 Z1592 127),(R Z5237 u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z5805,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3451,Z6948,Z3451,Z3451⟩⟩,⟨⟨Z980,Z4582,Z980,Z980⟩,⟨Z1829,Z5380,Z1829,Z1829⟩,⟨(R u119 Z2652 119),Z6178,(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3671,Z7146,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,Z7205,(R u65 Z20 65)⟩,⟨Z1047,Z4679,Z1047,Z1047⟩,⟨Z1902,(R Z5433 u96 96),Z1902,Z1902⟩,⟨Z2679,Z6418,Z2679,Z2679⟩⟩,⟨⟨Z268,(R (R Z4071 u78 78) u96 96),Z7514,Z268⟩,⟨Z1203,(R Z5015 u78 78),Z1203,Z1203⟩,⟨(R Z2055 u48 48),Z5582,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u119 Z2908 119),Z6746,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4262 u96 96),Z7689,(R u76 Z529 76)⟩,⟨Z1394,(R (R Z5132 u84 84) u100 100),Z1394,Z1394⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z5678 u100 100),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6850,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z875,(R Z4456 u96 96),Z7827,Z875⟩,⟨Z1723,Z5288,Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z5864,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3527,Z6989,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,Z7250,(R u1 Z36 1)⟩,⟨Z1082,(R (R Z4918 u78 78) u84 84),Z1082,Z1082⟩,⟨(R (R Z1945 u46 46) u54 54),Z5460,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6526,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4116 u78 78),Z7547,(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),(R Z5058 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),(R Z5605 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2951 121),Z6772,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4306,Z7715,(R u76 Z586 76)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5166 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5709,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,Z6876,Z3357,Z3357⟩⟩,⟨⟨(R Z914 u84 84),(R Z4492 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1760 u100 100),Z5325,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6022,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3572,Z7027,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,Z7313,(R u65 Z68 65)⟩,⟨Z1116,(R Z4947 u78 78),Z1116,Z1116⟩,⟨Z1966,Z5503,Z1966,Z1966⟩,⟨(R u126 Z2803 126),Z6634,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4151 u84 84),Z7590,(R u65 Z415 65)⟩,⟨Z1317,(R Z5082 u84 84),Z1317,Z1317⟩,⟨Z2180,(R Z5627 u96 96),Z2180,Z2180⟩,⟨(R u57 Z3021 57),Z6807,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4364,Z7749,(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1497 u125 125),Z5200,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2382 126),Z5766,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,Z6898,Z3422,Z3422⟩⟩,⟨⟨(R Z967 u84 84),Z4546,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1816 u100 100),(R Z5357 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2634 u55 55),Z6106,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3635,Z7120,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z164,Z3868,Z7378,Z164⟩,⟨(R u71 Z1158 71),(R (R Z4982 u78 78) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R Z5524 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u119 Z2858 119),Z6722,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4207 u100 100),Z7616,(R u76 Z469 76)⟩,⟨Z1355,(R Z5111 u84 84),Z1355,Z1355⟩,⟨Z2220,(R Z5657 u100 100),Z2220,Z2220⟩,⟨Z3091,Z6831,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z814 1),(R Z4427 u96 96),Z7787,(R u1 Z814 1)⟩,⟨Z1611,(R Z5242 u96 96),Z1611,Z1611⟩,⟨(R u112 Z2481 112),Z5812,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3458,Z6960,Z3458,Z3458⟩⟩,⟨⟨Z984,Z4600,Z984,Z984⟩,⟨Z1833,Z5391,Z1833,Z1833⟩,⟨(R u119 Z2658 119),Z6218,(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3677,Z7153,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,Z7161,(R u1 Z5 1)⟩,⟨Z989,Z4615,Z989,Z989⟩,⟨Z1838,Z5406,Z1838,Z1838⟩,⟨Z2668,Z6274,Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3931,Z7392,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z4988 u78 78) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z5530 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 Z2864 119),Z6727,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u76 Z482 76),Z4220,Z7630,(R u76 Z482 76)⟩,⟨Z1373,(R (R Z5117 u84 84) u96 96),Z1373,Z1373⟩,⟨Z2237,(R Z5663 u100 100),Z2237,Z2237⟩,⟨(R Z3120 u128 128),Z6837,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4434 u96 96),Z7801,(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5255 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 (R u80 Z2489 80) 112),Z5826,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3501,Z6969,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,Z7220,(R u65 Z25 65)⟩,⟨Z1054,Z4704,Z1054,Z1054⟩,⟨Z1914,(R Z5439 u96 96),Z1914,Z1914⟩,⟨Z2684,Z6454,Z2684,Z2684⟩⟩,⟨⟨Z292,(R Z4086 u78 78),Z7520,Z292⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5027 u78 78),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R (R Z2079 u72 72) u100 100),(R (R Z5590 u96 96) u100 100),(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨Z2917,Z6755,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z575 76),(R Z4268 u100 100),Z7695,(R u76 Z575 76)⟩,⟨Z1401,(R Z5138 u84 84),Z1401,Z1401⟩,⟨(R u76 Z2272 76),(R Z5685 u100 100),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3318,Z6858,Z3318,Z3318⟩⟩,⟨⟨Z887,(R Z4464 u96 96),Z7843,Z887⟩,⟨Z1735,Z5305,Z1735,Z1735⟩,⟨(R u121 Z2547 121),Z5962,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,Z6996,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,Z7263,(R u1 Z41 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4925 u78 78) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1952,Z5473,Z1952,Z1952⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6550,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z4128 u84 84),Z7557,(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R u121 Z1279 121),(R Z5065 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,(R Z5612 u96 96),Z2145,Z2145⟩,⟨(R u121 Z2957 121),Z6794,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4320 u96 96),Z7725,(R u80 (R u76 Z591 76) 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5178 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2330,Z5723,Z2330,Z2330⟩,⟨Z3378,Z6887,Z3378,Z3378⟩⟩,⟨⟨Z924,(R Z4502 u100 100),Z924,Z924⟩,⟨Z1765,(R Z5342 u96 96),Z1765,Z1765⟩,⟨Z2598,Z6050,Z2598,Z2598⟩,⟨Z3591,Z7049,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,Z7346,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1125,(R Z4955 u78 78),Z1125,Z1125⟩,⟨Z1973,(R Z5511 u96 96),Z1973,Z1973⟩,⟨(R u126 Z2813 126),Z6666,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4168 u84 84),Z7595,(R u65 Z427 65)⟩,⟨Z1331,(R Z5088 u84 84),Z1331,Z1331⟩,⟨Z2188,(R Z5639 u96 96),Z2188,Z2188⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6812,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4383,Z7757,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5213,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2412,Z5784,Z2412,Z2412⟩,⟨Z3430,Z6915,Z3430,Z3430⟩⟩,⟨⟨Z973,Z4558,Z973,Z973⟩,⟨Z1822,Z5365,Z1822,Z1822⟩,⟨Z2643,Z6134,Z2643,Z2643⟩,⟨Z3647,Z7126,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3712,Z7167,(R u1 Z13 1)⟩,⟨Z996,Z4639,Z996,Z996⟩,⟨Z1879,Z5413,Z1879,Z1879⟩,⟨Z2672,Z6370,Z2672,Z2672⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4050 u78 78) u84 84),Z7497,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z4996 u78 78) u100 100),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5553,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6737,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4239,Z7641,(R Z514 u12 12)⟩,⟨Z1387,(R (R Z5122 u84 84) u96 96),Z1387,Z1387⟩,⟨Z2241,(R Z5668 u100 100),Z2241,Z2241⟩,⟨(R u126 Z3207 126),Z6842,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4446 u96 96),Z7812,(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),Z5273,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 (R u80 Z2498 80) 112),Z5832,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3509,Z6978,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,Z7236,(R u65 Z29 65)⟩,⟨Z1070,Z4724,Z1070,Z1070⟩,⟨Z1922,(R Z5444 u100 100),Z1922,Z1922⟩,⟨Z2693,Z6478,Z2693,Z2693⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4106 u78 78),Z7529,(R (R Z297 u72 72) u78 78)⟩,⟨Z1235,(R Z5043 u78 78),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R (R Z5595 u96 96) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),Z6760,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4283,Z7702,(R u80 (R u76 Z579 76) 80)⟩,⟨Z1409,(R Z5151 u84 84),Z1409,Z1409⟩,⟨(R u112 Z2280 112),(R Z5696 u100 100),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,Z6864,Z3326,Z3326⟩⟩,⟨⟨Z907,(R Z4475 u100 100),Z907,Z907⟩,⟨Z1744,(R Z5315 u100 100),Z1744,Z1744⟩,⟨Z2556,Z5986,Z2556,Z2556⟩,⟨Z3551,Z7014,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,Z7273,(R u1 Z45 1)⟩,⟨Z1107,(R Z4932 u78 78),Z1107,Z1107⟩,⟨Z1956,Z5482,Z1956,Z1956⟩,⟨(R (R Z2745 u55 55) u61 61),Z6586,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4138 u84 84) u96 96),Z7578,(R u7 Z340 7)⟩,⟨Z1302,(R Z5073 u84 84),Z1302,Z1302⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5617 u96 96),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6799,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z602,Z4334,Z7739,Z602⟩,⟨Z1476,(R Z5185 u84 84),Z1476,Z1476⟩,⟨Z2339,Z5741,Z2339,Z2339⟩,⟨Z3385,Z6891,Z3385,Z3385⟩⟩,⟨⟨Z942,(R Z4507 u100 100),Z942,Z942⟩,⟨Z1789,(R Z5347 u96 96),Z1789,Z1789⟩,⟨Z2607,Z6070,Z2607,Z2607⟩,⟨Z3596,Z7096,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,Z7355,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R Z4964 u78 78),Z1129,Z1129⟩,⟨Z1977,(R Z5516 u96 96),Z1977,Z1977⟩,⟨Z2821,Z6702,Z2821,Z2821⟩⟩,⟨⟨Z436,(R Z4180 u84 84),Z7606,Z436⟩,⟨Z1339,(R Z5093 u84 84),Z1339,Z1339⟩,⟨Z2196,(R Z5644 u96 96),Z2196,Z2196⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6816,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4408,Z7763,(R u7 Z716 7)⟩,⟨Z1574,Z5233,Z1574,Z1574⟩,⟨(R Z2427 u63 63),Z5793,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3446,Z6926,Z3446,Z3446⟩⟩,⟨⟨Z977,Z4575,Z977,Z977⟩,⟨Z1826,Z5376,Z1826,Z1826⟩,⟨Z2647,Z6150,Z2647,Z2647⟩,⟨Z3661,Z7133,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,Z7185,(R u1 Z17 1)⟩,⟨Z1041,Z4644,Z1041,Z1041⟩,⟨Z1898,Z5429,Z1898,Z1898⟩,⟨Z2676,Z6394,Z2676,Z2676⟩⟩,⟨⟨Z247,(R Z4063 u78 78),Z7508,Z247⟩,⟨Z1197,(R (R Z5000 u78 78) u100 100),Z1197,Z1197⟩,⟨(R Z2052 u48 48),Z5572,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 Z2896 64),Z6743,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z519,Z4248,Z7669,Z519⟩,⟨Z1391,(R (R Z5127 u84 84) u100 100),Z1391,Z1391⟩,⟨Z2250,(R Z5674 u100 100),Z2250,Z2250⟩,⟨(R u127 (R u119 Z3254 119) 127),Z6846,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨Z864,(R Z4452 u96 96),Z7821,Z864⟩,⟨(R u65 Z1704 65),Z5282,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z5855,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,Z6986,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,Z7245,(R u65 Z33 65)⟩,⟨Z1076,(R (R (R Z4908 u78 78) u84 84) u96 96),Z1076,Z1076⟩,⟨Z1928,(R Z5451 u100 100),Z1928,Z1928⟩,⟨(R Z2713 u100 100),Z6506,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4112 u78 78),Z7542,(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z5052 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z5602 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),Z6766,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4299,Z7712,(R u80 (R u76 Z583 76) 80)⟩,⟨Z1424,(R Z5160 u84 84),Z1424,Z1424⟩,⟨Z2295,(R Z5702 u100 100),Z2295,Z2295⟩,⟨Z3352,Z6869,Z3352,Z3352⟩⟩,⟨⟨(R Z911 u84 84),(R Z4484 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1757,Z5321,Z1757,Z1757⟩,⟨(R (R Z2581 u54 54) u58 58),Z6010,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3568,Z7019,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,Z7287,(R u65 Z65 65)⟩,⟨Z1113,(R (R Z4939 u78 78) u96 96),Z1113,Z1113⟩,⟨Z1962,Z5495,Z1962,Z1962⟩,⟨(R u119 Z2761 119),Z6614,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4144 u84 84) u100 100),Z7586,(R u1 Z389 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5078 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2171,(R Z5622 u96 96),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6803,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z621,Z4356,Z7744,Z621⟩,⟨Z1490,Z5193,Z1490,Z1490⟩,⟨(R Z2346 u125 125),Z5750,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3412,Z6895,Z3412,Z3412⟩⟩,⟨⟨Z961,Z4531,Z961,Z961⟩,⟨(R Z1813 u100 100),(R Z5352 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2612,Z6086,Z2612,Z2612⟩,⟨Z3620,Z7103,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z7367,Z141⟩,⟨(R u7 Z1141 7),(R (R (R Z4979 u78 78) u96 96) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R Z5521 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2855 119),Z6719,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R Z461 u12 12),Z4195,Z7613,(R Z461 u12 12)⟩,⟨Z1346,(R Z5099 u84 84),Z1346,Z1346⟩,⟨Z2207,(R Z5650 u96 96),Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z6827,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4422 u96 96) u100 100),Z7771,(R u7 Z723 7)⟩,⟨(R u127 Z1594 127),(R Z5238 u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z5807,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3454,Z6953,Z3454,Z3454⟩⟩,⟨⟨Z981,Z4583,Z981,Z981⟩,⟨Z1830,Z5382,Z1830,Z1830⟩,⟨Z2655,Z6194,Z2655,Z2655⟩,⟨Z3672,Z7147,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,Z7208,(R u65 Z21 65)⟩,⟨Z1049,Z4683,Z1049,Z1049⟩,⟨Z1903,(R Z5434 u96 96),Z1903,Z1903⟩,⟨Z2680,Z6430,Z2680,Z2680⟩⟩,⟨⟨Z269,(R (R Z4072 u78 78) u96 96),Z7515,Z269⟩,⟨Z1205,(R Z5016 u78 78),Z1205,Z1205⟩,⟨(R u112 Z2058 112),Z5584,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2910 119),Z6750,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨Z535,(R Z4263 u96 96),Z7690,Z535⟩,⟨Z1395,(R (R Z5133 u84 84) u100 100),Z1395,Z1395⟩,⟨(R Z2266 u12 12),(R Z5681 u100 100),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6851,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z877,(R Z4458 u96 96),Z7828,Z877⟩,⟨Z1724,Z5289,Z1724,Z1724⟩,⟨(R u121 Z2538 121),Z5866,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3528,Z6990,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,Z7252,(R u1 Z37 1)⟩,⟨Z1088,(R (R Z4919 u78 78) u84 84),Z1088,Z1088⟩,⟨(R (R Z1948 u46 46) u54 54),Z5462,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6534,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4123 u84 84),Z7548,(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),(R (R Z5060 u84 84) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z5606 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),Z6774,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4308,Z7716,(R u76 Z587 76)⟩,⟨Z1447,(R Z5167 u84 84),Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u61 61),Z5713,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3359,Z6878,Z3359,Z3359⟩⟩,⟨⟨Z915,(R Z4494 u100 100),Z915,Z915⟩,⟨(R Z1761 u100 100),(R Z5327 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6030,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3574,Z7031,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,Z7322,(R u65 Z69 65)⟩,⟨Z1119,(R Z4948 u78 78),Z1119,Z1119⟩,⟨Z1968,Z5504,Z1968,Z1968⟩,⟨(R u126 Z2806 126),Z6638,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4154 u84 84),Z7591,(R u65 Z418 65)⟩,⟨Z1319,(R Z5083 u84 84),Z1319,Z1319⟩,⟨Z2183,(R Z5628 u96 96),Z2183,Z2183⟩,⟨(R u57 Z3022 57),Z6808,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4371 u96 96),Z7750,(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1498 u125 125),Z5204,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5775,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3424,Z6899,Z3424,Z3424⟩⟩,⟨⟨(R Z968 u84 84),Z4547,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1817,(R Z5358 u100 100),Z1817,Z1817⟩,⟨(R Z2635 u55 55),Z6114,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3641,Z7121,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3875,Z7379,(R Z165 u12 12)⟩,⟨(R u71 Z1161 71),(R (R Z4983 u78 78) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R Z5526 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u119 Z2859 119) 127),Z6723,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4208 u100 100),Z7618,(R u76 Z470 76)⟩,⟨Z1358,(R Z5112 u84 84),Z1358,Z1358⟩,⟨Z2224,(R Z5658 u100 100),Z2224,Z2224⟩,⟨(R Z3095 u58 58),Z6832,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4428 u96 96),Z7797,(R u1 Z817 1)⟩,⟨Z1659,(R Z5243 u96 96),Z1659,Z1659⟩,⟨(R u112 Z2482 112),Z5814,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3488,Z6961,Z3488,Z3488⟩⟩,⟨⟨Z985,Z4602,Z985,Z985⟩,⟨Z1834,Z5392,Z1834,Z1834⟩,⟨Z2659,Z6226,Z2659,Z2659⟩,⟨Z3679,Z7154,Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,Z7163,(R u1 Z6 1)⟩,⟨Z990,Z4616,Z990,Z990⟩,⟨Z1839,Z5408,Z1839,Z1839⟩,⟨Z2669,Z6350,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3939,Z7490,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z4989 u78 78) u96 96),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5540,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6728,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨Z486,Z4230,Z7633,Z486⟩,⟨Z1375,(R (R Z5118 u84 84) u96 96),Z1375,Z1375⟩,⟨Z2238,(R Z5664 u100 100),Z2238,Z2238⟩,⟨(R u126 Z3204 126),Z6839,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4436 u96 96),Z7806,(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),(R Z5256 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2491 112),Z5828,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3503,Z6971,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,Z7223,(R u65 Z26 65)⟩,⟨Z1056,Z4711,Z1056,Z1056⟩,⟨Z1919,(R Z5440 u96 96),Z1919,Z1919⟩,⟨Z2685,Z6462,Z2685,Z2685⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4088 u78 78),Z7523,(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1232 u72 72) u96 96),(R Z5033 u78 78),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨Z2083,(R (R Z5592 u96 96) u100 100),Z2083,Z2083⟩,⟨Z2920,Z6756,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z576 76),Z4271,Z7697,(R u76 Z576 76)⟩,⟨Z1403,(R Z5142 u84 84),Z1403,Z1403⟩,⟨(R u112 Z2274 112),(R Z5693 u100 100),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3319,Z6859,Z3319,Z3319⟩⟩,⟨⟨Z895,(R Z4471 u100 100),Z7844,Z895⟩,⟨Z1737,Z5308,Z1737,Z1737⟩,⟨(R u121 Z2548 121),Z5974,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,Z6997,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,Z7265,(R u1 Z42 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4926 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1953,Z5475,Z1953,Z1953⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6554,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4131 u84 84),Z7561,(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R Z5068 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R Z5613 u96 96),Z2151,Z2151⟩,⟨(R u121 Z2961 121),Z6795,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4322 u100 100),Z7727,(R u76 Z592 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5180 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2332,Z5727,Z2332,Z2332⟩,⟨Z3380,Z6888,Z3380,Z3380⟩⟩,⟨⟨Z926,(R Z4503 u100 100),Z926,Z926⟩,⟨Z1773,(R Z5343 u96 96),Z1773,Z1773⟩,⟨Z2599,Z6054,Z2599,Z2599⟩,⟨Z3593,Z7051,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,Z7349,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,(R Z4956 u78 78),Z1126,Z1126⟩,⟨Z1974,(R Z5512 u96 96),Z1974,Z1974⟩,⟨(R u126 Z2815 126),Z6674,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4170 u84 84),Z7598,(R u65 Z428 65)⟩,⟨Z1336,(R (R Z5089 u84 84) u96 96),Z1336,Z1336⟩,⟨Z2189,(R Z5640 u96 96),Z2189,Z2189⟩,⟨(R u121 Z3046 121),Z6813,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4386,Z7759,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5214,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2423 u48 48),Z5786,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3441,Z6919,Z3441,Z3441⟩⟩,⟨⟨Z974,Z4559,Z974,Z974⟩,⟨Z1823,Z5369,Z1823,Z1823⟩,⟨(R u119 Z2644 119),Z6138,(R u119 Z2644 119),(R u119 Z2644 119)⟩,⟨Z3649,Z7130,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,Z7168,(R u1 Z14 1)⟩,⟨Z1023,Z4640,Z1023,Z1023⟩,⟨Z1885,Z5415,Z1885,Z1885⟩,⟨Z2673,Z6374,Z2673,Z2673⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4051 u78 78) u84 84),Z7499,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R Z4997 u78 78) u100 100),Z1182,Z1182⟩,⟨Z2030,Z5557,Z2030,Z2030⟩,⟨(R u119 Z2874 119),Z6738,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R Z515 u12 12),Z4243,Z7648,(R Z515 u12 12)⟩,⟨Z1388,(R (R Z5123 u84 84) u96 96),Z1388,Z1388⟩,⟨Z2242,(R Z5669 u100 100),Z2242,Z2242⟩,⟨(R u126 Z3208 126),Z6843,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4447 u96 96),Z7813,(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5275,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u112 Z2501 112) u128 128),Z5833,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3512,Z6980,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,Z7238,(R u65 Z30 65)⟩,⟨Z1072,(R (R Z4904 u78 78) u84 84),Z1072,Z1072⟩,⟨Z1923,(R Z5446 u100 100),Z1923,Z1923⟩,⟨Z2694,Z6486,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z304 7),(R Z4107 u78 78),Z7532,(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),(R Z5045 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),(R (R Z5596 u96 96) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2941 57),Z6761,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4284,Z7705,(R u76 Z580 76)⟩,⟨Z1412,(R Z5154 u84 84),Z1412,Z1412⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z5698 u100 100),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3339,Z6865,Z3339,Z3339⟩⟩,⟨⟨Z908,(R Z4476 u100 100),Z908,Z908⟩,⟨Z1746,Z5317,Z1746,Z1746⟩,⟨Z2560,Z5990,Z2560,Z2560⟩,⟨Z3563,Z7016,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3801,Z7274,(R u65 Z62 65)⟩,⟨Z1108,(R Z4933 u78 78),Z1108,Z1108⟩,⟨Z1957,Z5485,Z1957,Z1957⟩,⟨(R u119 Z2748 119),Z6602,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4139 u84 84) u96 96),Z7579,(R u7 Z341 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5075 u84 84) u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5619 u96 96),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6800,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z605,Z4339,Z7741,Z605⟩,⟨Z1484,(R Z5187 u84 84),Z1484,Z1484⟩,⟨(R Z2342 u125 125),Z5743,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,Z6892,Z3386,Z3386⟩⟩,⟨⟨Z943,(R Z4508 u100 100),Z943,Z943⟩,⟨Z1790,(R Z5348 u96 96),Z1790,Z1790⟩,⟨Z2608,Z6074,Z2608,Z2608⟩,⟨Z3608,Z7097,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,Z7358,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4966 u78 78) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z5517 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2852 119),Z6713,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z440,(R Z4182 u84 84),Z7607,Z440⟩,⟨Z1340,(R Z5094 u84 84),Z1340,Z1340⟩,⟨Z2198,(R Z5645 u96 96),Z2198,Z2198⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6818,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4411,Z7764,(R u7 Z719 7)⟩,⟨(R Z1578 u63 63),(R (R Z5235 u96 96) u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u112 Z2428 112),Z5794,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3447,Z6930,Z3447,Z3447⟩⟩,⟨⟨Z978,Z4578,Z978,Z978⟩,⟨Z1827,Z5377,Z1827,Z1827⟩,⟨Z2649,Z6154,Z2649,Z2649⟩,⟨Z3663,Z7135,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,Z7202,(R u1 Z18 1)⟩,⟨Z1044,Z4676,Z1044,Z1044⟩,⟨Z1899,(R (R Z5431 u96 96) u100 100),Z1899,Z1899⟩,⟨Z2677,Z6406,Z2677,Z2677⟩⟩,⟨⟨Z265,(R Z4067 u78 78),Z7510,Z265⟩,⟨Z1200,(R Z5008 u78 78),Z1200,Z1200⟩,⟨Z2053,Z5575,Z2053,Z2053⟩,⟨Z2897,Z6744,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z522 76),Z4255,Z7682,(R u76 Z522 76)⟩,⟨Z1392,(R (R Z5128 u84 84) u100 100),Z1392,Z1392⟩,⟨Z2256,(R Z5675 u100 100),Z2256,Z2256⟩,⟨(R u127 (R u119 Z3255 119) 127),Z6848,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨Z868,(R Z4454 u96 96),Z7823,Z868⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨(R u57 Z2515 57),Z5858,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,Z6987,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,Z7246,(R u65 Z34 65)⟩,⟨Z1077,(R (R (R Z4909 u78 78) u84 84) u100 100),Z1077,Z1077⟩,⟨Z1931,(R Z5452 u100 100),Z1931,Z1931⟩,⟨(R Z2714 u84 84),Z6514,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4114 u78 78),Z7544,(R u7 Z316 7)⟩,⟨(R u121 Z1265 121),(R Z5054 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),(R Z5603 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6769,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4300,Z7713,(R u80 (R u76 Z584 76) 80)⟩,⟨(R u76 Z1430 76),(R Z5162 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2310,(R Z5703 u100 100),Z2310,Z2310⟩,⟨Z3353,Z6870,Z3353,Z3353⟩⟩,⟨⟨(R Z912 u84 84),(R Z4490 u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1758,Z5322,Z1758,Z1758⟩,⟨(R (R Z2582 u54 54) u58 58),Z6014,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3569,Z7023,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,Z7288,(R u65 Z66 65)⟩,⟨Z1114,(R Z4942 u78 78),Z1114,Z1114⟩,⟨Z1963,Z5497,Z1963,Z1963⟩,⟨(R Z2770 u125 125),Z6618,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4147 u84 84),Z7588,(R u1 Z392 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5079 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2173,(R Z5623 u96 96),Z2173,Z2173⟩,⟨Z3018,Z6804,Z3018,Z3018⟩⟩,⟨⟨Z625,Z4359,Z7746,Z625⟩,⟨(R Z1495 u125 125),(R Z5195 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5759,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3413,Z6896,Z3413,Z3413⟩⟩,⟨⟨(R Z964 u84 84),Z4539,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1814 u100 100),(R Z5353 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2613,Z6094,Z2613,Z2613⟩,⟨Z3632,Z7105,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3864,Z7370,(R Z162 u12 12)⟩,⟨(R u7 Z1143 7),(R (R Z4980 u78 78) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z5522 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6720,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4203 u96 96),Z7614,(R Z462 u12 12)⟩,⟨Z1347,(R Z5100 u84 84),Z1347,Z1347⟩,⟨Z2210,(R Z5653 u100 100),Z2210,Z2210⟩,⟨(R u121 Z3060 121),Z6829,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4423 u96 96) u100 100),Z7777,(R u7 Z725 7)⟩,⟨(R u127 Z1597 127),(R Z5239 u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z5808,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3455,Z6955,Z3455,Z3455⟩⟩,⟨⟨Z982,Z4584,Z982,Z982⟩,⟨Z1831,Z5385,Z1831,Z1831⟩,⟨(R u119 Z2656 119),Z6202,(R u119 Z2656 119),(R u119 Z2656 119)⟩,⟨Z3674,Z7148,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7211,(R u65 Z22 65)⟩,⟨Z1050,Z4687,Z1050,Z1050⟩,⟨Z1905,(R Z5435 u96 96),Z1905,Z1905⟩,⟨Z2681,Z6434,Z2681,Z2681⟩⟩,⟨⟨Z270,(R (R Z4076 u78 78) u100 100),Z7516,Z270⟩,⟨Z1207,(R Z5017 u78 78),Z1207,Z1207⟩,⟨Z2059,(R (R Z5587 u96 96) u100 100),Z2059,Z2059⟩,⟨(R u119 Z2911 119),Z6751,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4264 u96 96),Z7691,(R Z545 u79 79)⟩,⟨Z1396,(R (R Z5134 u84 84) u100 100),Z1396,Z1396⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5682 u100 100),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6852,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z879,(R Z4459 u96 96),Z7830,Z879⟩,⟨Z1726,Z5290,Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z5869,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,Z6993,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,Z7253,(R u1 Z38 1)⟩,⟨(R Z1097 u30 30),(R Z4921 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5465,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2718 u84 84) u100 100),Z6538,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4124 u84 84),Z7549,(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),(R Z5062 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z5608 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),Z6775,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4316,Z7718,(R u76 Z588 76)⟩,⟨Z1458,(R Z5168 u84 84),Z1458,Z1458⟩,⟨(R (R Z2320 u46 46) u61 61),Z5714,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z6879,Z3372,Z3372⟩⟩,⟨⟨(R Z916 u84 84),(R Z4496 u100 100),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1762 u100 100),Z5337,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2589,Z6034,Z2589,Z2589⟩,⟨Z3579,Z7032,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,Z7325,(R u65 Z70 65)⟩,⟨Z1121,(R Z4950 u78 78),Z1121,Z1121⟩,⟨Z1969,Z5506,Z1969,Z1969⟩,⟨(R u126 Z2807 126),Z6642,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4156 u84 84),Z7592,(R u65 Z421 65)⟩,⟨Z1322,(R Z5084 u84 84),Z1322,Z1322⟩,⟨Z2185,(R Z5629 u96 96),Z2185,Z2185⟩,⟨(R u57 Z3032 57),Z6809,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4372 u96 96),Z7751,(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1499 u125 125),Z5206,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z5777,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3425,Z6910,Z3425,Z3425⟩⟩,⟨⟨Z969,Z4548,Z969,Z969⟩,⟨Z1819,(R Z5359 u100 100),Z1819,Z1819⟩,⟨Z2637,Z6118,Z2637,Z2637⟩,⟨Z3642,Z7123,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3881,Z7381,(R Z166 u12 12)⟩,⟨(R u71 Z1163 71),(R (R Z4985 u78 78) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),(R Z5527 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z6724,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨Z476,Z4211,Z7621,Z476⟩,⟨Z1363,(R Z5113 u84 84),Z1363,Z1363⟩,⟨Z2233,(R Z5659 u100 100),Z2233,Z2233⟩,⟨Z3117,Z6834,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z823 1),(R Z4430 u96 96),Z7798,(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5244 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 (R u80 Z2484 80) 112),Z5823,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3489,Z6964,Z3489,Z3489⟩⟩,⟨⟨Z986,Z4607,Z986,Z986⟩,⟨Z1835,Z5394,Z1835,Z1835⟩,⟨Z2663,Z6238,Z2663,Z2663⟩,⟨Z3689,Z7155,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,Z7164,(R u1 Z7 1)⟩,⟨Z992,Z4628,Z992,Z992⟩,⟨Z1871,Z5410,Z1871,Z1871⟩,⟨Z2670,Z6358,Z2670,Z2670⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3955,Z7491,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z4991 u78 78) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z5548,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6731,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R Z491 u78 78),Z4231,Z7636,(R Z491 u78 78)⟩,⟨Z1381,(R (R Z5119 u84 84) u96 96),Z1381,Z1381⟩,⟨Z2239,(R Z5666 u100 100),Z2239,Z2239⟩,⟨(R u126 Z3205 126),Z6840,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4439 u96 96),Z7808,(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5266,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 (R u80 Z2493 80) 112),Z5829,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3505,Z6975,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,Z7225,(R u65 Z27 65)⟩,⟨Z1058,Z4715,Z1058,Z1058⟩,⟨Z1920,(R Z5441 u96 96),Z1920,Z1920⟩,⟨Z2686,Z6466,Z2686,Z2686⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4091 u78 78),Z7524,(R (R Z295 u72 72) u78 78)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u96 96),(R Z5034 u78 78),(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,⟨(R u57 Z2086 57),(R (R Z5593 u96 96) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2923,Z6757,Z2923,Z2923⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4275,Z7698,(R u80 (R u76 Z577 76) 80)⟩,⟨Z1405,(R Z5145 u84 84),Z1405,Z1405⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z5694 u100 100),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3321,Z6861,Z3321,Z3321⟩⟩,⟨⟨Z897,(R Z4472 u100 100),Z7849,Z897⟩,⟨Z1738,Z5310,Z1738,Z1738⟩,⟨(R u121 Z2550 121),Z5978,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3547,Z6999,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,Z7268,(R u1 Z43 1)⟩,⟨Z1103,(R Z4927 u78 78),Z1103,Z1103⟩,⟨Z1954,Z5476,Z1954,Z1954⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6558,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4135 u84 84),Z7568,(R u7 Z337 7)⟩,⟨Z1282,(R Z5069 u84 84),Z1282,Z1282⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5614 u96 96),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6796,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4324 u100 100),Z7734,(R u76 Z596 76)⟩,⟨Z1474,(R Z5181 u84 84),Z1474,Z1474⟩,⟨Z2334,Z5730,Z2334,Z2334⟩,⟨Z3382,Z6889,Z3382,Z3382⟩⟩,⟨⟨Z938,(R Z4504 u100 100),Z938,Z938⟩,⟨Z1787,(R Z5344 u96 96),Z1787,Z1787⟩,⟨Z2602,Z6058,Z2602,Z2602⟩,⟨Z3594,Z7064,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,Z7350,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R Z4960 u78 78),Z1127,Z1127⟩,⟨Z1975,(R Z5513 u96 96),Z1975,Z1975⟩,⟨(R u126 Z2816 126),Z6682,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4172 u84 84),Z7603,(R u65 Z430 65)⟩,⟨Z1337,(R (R Z5090 u84 84) u100 100),Z1337,Z1337⟩,⟨Z2193,(R Z5641 u96 96),Z2193,Z2193⟩,⟨(R u121 Z3047 121),Z6814,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4391,Z7760,(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,Z5216,Z1553,Z1553⟩,⟨(R (R Z2425 u48 48) u63 63),Z5790,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3443,Z6920,Z3443,Z3443⟩⟩,⟨⟨Z975,Z4560,Z975,Z975⟩,⟨Z1824,Z5371,Z1824,Z1824⟩,⟨(R u119 Z2645 119),Z6142,(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3651,Z7131,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,Z7179,(R u1 Z15 1)⟩,⟨Z1032,Z4642,Z1032,Z1032⟩,⟨Z1893,(R Z5419 u100 100),Z1893,Z1893⟩,⟨Z2674,Z6382,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4055 u78 78),Z7501,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1193,(R (R Z4998 u78 78) u100 100),Z1193,Z1193⟩,⟨Z2042,Z5563,Z2042,Z2042⟩,⟨Z2878,Z6740,Z2878,Z2878⟩⟩,⟨⟨(R Z517 u12 12),Z4244,Z7665,(R Z517 u12 12)⟩,⟨Z1389,(R (R Z5124 u84 84) u96 96),Z1389,Z1389⟩,⟨Z2244,(R Z5670 u100 100),Z2244,Z2244⟩,⟨(R u126 Z3209 126),Z6844,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4448 u96 96),Z7815,(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z5277,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z5835,Z2507,Z2507⟩,⟨Z3515,Z6982,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7241,(R u65 Z31 65)⟩,⟨Z1074,(R (R Z4905 u78 78) u84 84),Z1074,Z1074⟩,⟨Z1924,(R Z5448 u100 100),Z1924,Z1924⟩,⟨Z2697,Z6494,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z306 7),(R Z4108 u78 78),Z7539,(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R Z5047 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R Z5598 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),Z6762,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z581 76),Z4291,Z7707,(R u76 Z581 76)⟩,⟨(R Z1419 u12 12),(R Z5155 u84 84),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R u76 Z2284 76),(R Z5699 u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3341,Z6866,Z3341,Z3341⟩⟩,⟨⟨Z909,(R Z4478 u100 100),Z909,Z909⟩,⟨Z1755,Z5318,Z1755,Z1755⟩,⟨Z2563,Z5998,Z2563,Z2563⟩,⟨Z3564,Z7017,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,Z7276,(R u65 Z63 65)⟩,⟨Z1109,(R Z4935 u78 78),Z1109,Z1109⟩,⟨Z1959,Z5486,Z1959,Z1959⟩,⟨(R u119 Z2757 119),Z6606,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4140 u84 84) u96 96),Z7581,(R u7 Z344 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5076 u84 84) u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2164,(R Z5620 u96 96),Z2164,Z2164⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6801,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z609,Z4348,Z7742,Z609⟩,⟨Z1485,(R Z5188 u84 84),Z1485,Z1485⟩,⟨(R Z2344 u125 125),Z5745,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,Z6893,Z3388,Z3388⟩⟩,⟨⟨Z954,Z4515,Z954,Z954⟩,⟨Z1791,(R Z5349 u96 96),Z1791,Z1791⟩,⟨Z2610,Z6078,Z2610,Z2610⟩,⟨Z3611,Z7099,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,Z7360,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4976 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R Z5518 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6717,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨Z457,(R Z4184 u84 84),Z7608,Z457⟩,⟨Z1341,(R Z5096 u84 84),Z1341,Z1341⟩,⟨Z2200,(R Z5647 u96 96),Z2200,Z2200⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6820,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4414,Z7766,(R u7 Z720 7)⟩,⟨(R Z1579 u63 63),(R Z5236 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u112 Z2429 112),Z5802,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3449,Z6947,Z3449,Z3449⟩⟩,⟨⟨Z979,Z4580,Z979,Z979⟩,⟨Z1828,Z5378,Z1828,Z1828⟩,⟨(R u119 Z2651 119),Z6162,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3670,Z7145,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3727,Z7204,(R u65 Z19 65)⟩,⟨Z1046,Z4678,Z1046,Z1046⟩,⟨Z1900,(R Z5432 u96 96),Z1900,Z1900⟩,⟨Z2678,Z6410,Z2678,Z2678⟩⟩,⟨⟨Z267,(R (R Z4070 u78 78) u96 96),Z7512,Z267⟩,⟨Z1202,(R Z5010 u78 78),Z1202,Z1202⟩,⟨(R Z2054 u48 48),Z5579,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u64 Z2898 64),Z6745,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u76 Z523 76),Z4260,Z7688,(R u76 Z523 76)⟩,⟨Z1393,(R (R Z5130 u84 84) u100 100),Z1393,Z1393⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5677 u100 100),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u127 (R u119 Z3257 119) 127),Z6849,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨Z873,(R Z4455 u96 96),Z7825,Z873⟩,⟨Z1715,Z5287,Z1715,Z1715⟩,⟨(R u57 Z2518 57),Z5860,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z6988,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3776,Z7249,Z35⟩,⟨Z1079,(R (R Z4917 u78 78) u84 84),Z1079,Z1079⟩,⟨Z1937,Z5458,Z1937,Z1937⟩,⟨(R (R Z2715 u84 84) u100 100),Z6518,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4115 u78 78),Z7546,(R u7 Z317 7)⟩,⟨(R u121 Z1268 121),(R Z5057 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R Z5604 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2949 121),Z6770,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4303,Z7714,(R u80 (R u76 Z585 76) 80)⟩,⟨(R u76 Z1436 76),(R Z5163 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5705 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,Z6874,Z3355,Z3355⟩⟩,⟨⟨(R Z913 u84 84),(R Z4491 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1759 u100 100),Z5324,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2584 u58 58),Z6018,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3570,Z7025,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3809,Z7290,(R u65 Z67 65)⟩,⟨Z1115,(R Z4946 u78 78),Z1115,Z1115⟩,⟨Z1965,Z5501,Z1965,Z1965⟩,⟨(R u126 Z2800 126),Z6622,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4150 u84 84),Z7589,(R u1 Z398 1)⟩,⟨Z1316,(R Z5080 u84 84),Z1316,Z1316⟩,⟨Z2177,(R Z5626 u96 96),Z2177,Z2177⟩,⟨(R u57 Z3020 57),Z6806,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z644,Z4362,Z7748,Z644⟩,⟨(R Z1496 u125 125),Z5198,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2380 126),Z5765,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z6897,Z3415,Z3415⟩⟩,⟨⟨(R Z966 u84 84),Z4543,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1815 u100 100),(R Z5355 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2623,Z6102,Z2623,Z2623⟩,⟨Z3633,Z7107,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3866,Z7375,(R Z163 u12 12)⟩,⟨(R u7 Z1146 7),(R (R Z4981 u78 78) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R Z5523 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 Z2857 119),Z6721,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4204 u96 96),Z7615,(R Z464 u12 12)⟩,⟨Z1349,(R (R Z5102 u84 84) u96 96),Z1349,Z1349⟩,⟨Z2213,(R Z5655 u100 100),Z2213,Z2213⟩,⟨Z3071,Z6830,Z3071,Z3071⟩⟩,⟨⟨Z811,(R (R Z4424 u96 96) u100 100),Z7778,Z811⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5241 u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u127 Z2439 127),Z5809,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3456,Z6957,Z3456,Z3456⟩⟩,⟨⟨Z983,Z4590,Z983,Z983⟩,⟨Z1832,Z5388,Z1832,Z1832⟩,⟨(R u119 Z2657 119),Z6214,(R u119 Z2657 119),(R u119 Z2657 119)⟩,⟨Z3675,Z7150,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z7216,(R u65 Z23 65)⟩,⟨Z1051,Z4688,Z1051,Z1051⟩,⟨Z1908,(R Z5437 u96 96),Z1908,Z1908⟩,⟨Z2682,Z6442,Z2682,Z2682⟩⟩,⟨⟨Z271,(R Z4082 u78 78),Z7517,Z271⟩,⟨Z1212,(R Z5019 u78 78),Z1212,Z1212⟩,⟨(R u112 Z2064 112),(R (R Z5588 u96 96) u100 100),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2914 119),Z6753,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4266 u100 100),Z7692,(R u80 (R u76 Z573 76) 80)⟩,⟨Z1398,(R (R Z5135 u84 84) u100 100),Z1398,Z1398⟩,⟨(R u112 Z2269 112),(R Z5683 u100 100),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6856,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z882,(R Z4460 u96 96),Z7837,Z882⟩,⟨Z1729,Z5298,Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z5954,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z6994,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,Z7255,(R u1 Z39 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4922 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5469,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2719,Z6542,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z329 71),(R Z4126 u84 84),Z7550,(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z5063 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2131,(R Z5609 u96 96),Z2131,Z2131⟩,⟨(R u121 Z2955 121),Z6777,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4318 u96 96),Z7719,(R u80 (R u76 Z589 76) 80)⟩,⟨Z1461,(R Z5169 u84 84),Z1461,Z1461⟩,⟨Z2323,Z5715,Z2323,Z2323⟩,⟨Z3373,Z6884,Z3373,Z3373⟩⟩,⟨⟨Z917,(R Z4499 u100 100),Z917,Z917⟩,⟨Z1763,(R (R Z5340 u96 96) u100 100),Z1763,Z1763⟩,⟨Z2590,Z6038,Z2590,Z2590⟩,⟨Z3585,Z7045,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,Z7330,(R u65 Z71 65)⟩,⟨Z1123,(R (R Z4953 u78 78) u96 96),Z1123,Z1123⟩,⟨Z1971,(R (R Z5509 u96 96) u100 100),Z1971,Z1971⟩,⟨(R u126 Z2809 126),Z6646,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4160 u84 84),Z7593,(R u65 Z422 65)⟩,⟨Z1325,(R Z5085 u84 84),Z1325,Z1325⟩,⟨Z2186,(R Z5630 u96 96),Z2186,Z2186⟩,⟨(R u57 Z3033 57),Z6810,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4376 u100 100),Z7752,(R Z651 u79 79)⟩,⟨(R u126 Z1533 126),(R Z5209 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2391 126),Z5779,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z6911,Z3427,Z3427⟩⟩,⟨⟨Z971,Z4554,Z971,Z971⟩,⟨Z1820,(R Z5360 u100 100),Z1820,Z1820⟩,⟨(R u119 Z2640 119),Z6122,(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3644,Z7124,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z3903 u84 84),Z7384,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z4986 u78 78) u96 96),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5528 u100 100),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6725,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u76 Z480 76),Z4214,Z7623,(R u76 Z480 76)⟩,⟨Z1365,(R (R (R Z5115 u84 84) u96 96) u100 100),Z1365,Z1365⟩,⟨Z2235,(R Z5660 u100 100),Z2235,Z2235⟩,⟨(R Z3118 u128 128),Z6835,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4431 u96 96),Z7799,(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),(R Z5245 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u112 Z2485 112),Z5824,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3498,Z6965,Z3498,Z3498⟩⟩,⟨⟨Z987,Z4610,Z987,Z987⟩,⟨Z1836,Z5395,Z1836,Z1836⟩,⟨Z2666,Z6254,Z2666,Z2666⟩,⟨Z3690,Z7156,Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36472 ok36472)
