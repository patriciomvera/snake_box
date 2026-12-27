import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s16103 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128650377510984) (lf 90117) (lf 90117)) (lf 7449600047) (lf 999920078253867210) (lf 98965106884660)) (node (node (lf 81000834017446539126980612) (lf 936839987327189000) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1414164371814629418) (lf 131407344681134) (lf 112159514984524)) (node (node (lf 102815008792731) (lf 114354578456598) (lf 102815008792731) (lf 102815008792731)) (lf 13222035588) (lf 3490077) (lf 85768350105628)) (node (node (lf 810742502000967812) (lf 7305793463174249873470) (lf 810742502000967812) (lf 810742502000967812)) (lf 5436465227) (lf 3359067) (lf 100061330178102))) (node (node (node (lf 1204359) (lf 7517028436) (lf 1204359) (lf 1204359)) (lf 106114751783085) (lf 6510338129) (lf 100064887046198)) (node (node (lf 1187979) (lf 1071965570347876360) (lf 1187979) (lf 1187979)) (lf 12953559221) (lf 16040845503) (lf 7516880907)) (node (node (lf 12684861595) (lf 999883785980280858) (lf 12684861595) (lf 12684861595)) (lf 40136939708425) (lf 3522861) (lf 94564443127852)) (node (lf 1400875) (lf 16040714443) (lf 3424615) (lf 918836586081779770))) (node (node (node (lf 4630618117) (lf 6845923424) (lf 4630618117) (lf 4630618117)) (lf 12282388627) (lf 61029808136231) (lf 105558753935371)) (node (node (lf 1140957193) (lf 882782497342144524) (lf 1140957193) (lf 1140957193)) (lf 12819325103) (lf 3514795) (lf 9328951392)) (node (node (lf 12819095707) (lf 909818389160460326) (lf 12819095707) (lf 12819095707)) (lf 129206509461699) (lf 3473723) (lf 864790092018352180)) (node (lf 1417261) (lf 114912791199888) (lf 3449251) (lf 105558888316992))) (node (node (node (lf 1188989885118226438) (lf 114354578161672) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 34638441930791) (lf 131407411765419) (lf 9060483144)) (node (node (lf 82814444134824463330082835) (lf 7453376395475658784780) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 14161584323) (lf 3178773) (lf 6862963500321660567580)) (node (node (lf 12013838499) (lf 999895880608186416) (lf 12013838499) (lf 12013838499)) (lf 114912724082885) (lf 3195211) (lf 1053941275965521972)) (node (lf 6936768500368374268044) (lf 65426780905495) (lf 85771236016156) (lf 105560633294912)))) (node (node (node (node (lf 155659) (lf 112156629188684) (lf 155659) (lf 155659)) (lf 16040468655) (lf 999919527894007962) (lf 981883680853491723)) (node (node (lf 112711552966797) (lf 891809487940616200) (lf 112711552966797) (lf 112711552966797)) (lf 105015911276715) (lf 7583965233) (lf 5772050443)) (node (node (lf 6862900449933387776138) (lf 891820483057057814) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 56630687899719) (lf 3162407) (lf 981870488190664732)) (node (node (lf 10847144907794593103878) (lf 8191291225207982391364) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5302214727) (lf 3490139) (lf 100062001283126))) (node (node (node (lf 1335435) (lf 6711672918) (lf 1335435) (lf 1335435)) (lf 106114751766673) (lf 7181492323) (lf 100064887177270)) (node (node (lf 1695889) (lf 738667307118788620) (lf 1695889) (lf 1695889)) (lf 12685058205) (lf 925793) (lf 6443155467)) (node (node (lf 14832345229) (lf 936838887815708708) (lf 14832345229) (lf 14832345229)) (lf 1477220814650114056) (lf 3375413) (lf 981879283209945132)) (node (lf 90067113590792198824411146) (lf 1712209) (lf 3457387) (lf 102261292974138))) (node (node (node (lf 13221798021) (lf 7517028448) (lf 13221798021) (lf 13221798021)) (lf 1482805) (lf 13208400238163494748198) (lf 105562176749632)) (node (node (lf 5435957257) (lf 7453178237092054122508) (lf 5435957257) (lf 5435957257)) (lf 35738356228145) (lf 3260681) (lf 128649974775819)) (node (node (lf 1581215) (lf 7674701309857208188966) (lf 1581215) (lf 1581215)) (lf 8634004080183119200394) (lf 3350935) (lf 98963563282484)) (node (lf 26941055082509) (lf 5839167571) (lf 3383707) (lf 1053947873035190336))) (node (node (node (lf 352267) (lf 130849265860616) (lf 352267) (lf 352267)) (lf 93696104730989123407855654) (lf 1071986469458493610) (lf 9328951368)) (node (node (lf 46732801187861) (lf 114354578456596) (lf 46732801187861) (lf 46732801187861)) (lf 15235342531) (lf 3211543) (lf 6863008536317934354460)) (node (node (lf 15235080355) (lf 7674737344151785357360) (lf 15235080355) (lf 15235080355)) (lf 121510062301381) (lf 3178833) (lf 1053941276368257076)) (node (lf 8707709974640019669132) (lf 12618104422856248573974) (lf 981879286095626284) (lf 6443139144)))) (node (node (node (node (lf 548883) (lf 6443155540) (lf 548883) (lf 548883)) (lf 12819226791) (lf 121510666272924) (lf 98963563118603)) (node (node (lf 139275) (lf 114354578456584) (lf 139275) (lf 139275)) (lf 855787295844221098) (lf 15168323762) (lf 9060483156)) (node (node (lf 8043618172539877081226) (lf 1071971067906097174) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 98531217821735768226848774) (lf 3309863) (lf 85769423978524)) (node (lf 11745419427) (lf 7449731143) (lf 3375461) (lf 100062404018230))) (node (node (node (lf 1597603) (lf 7517012054) (lf 1597603) (lf 1597603)) (lf 3691421747) (lf 195719848542276) (lf 102260219002891)) (node (node (lf 1302663) (lf 76969572204556) (lf 1302663) (lf 1302663)) (lf 34638576148527) (lf 3162371) (lf 9329049686)) (node (node (lf 4228112411) (lf 7674737337554715590692) (lf 4228112411) (lf 4228112411)) (lf 99740291233317385788735498) (lf 3522869) (lf 94565516967980)) (node (lf 102815948431523) (lf 62128917192781) (lf 3482023) (lf 102261427273786))) (node (node (node (lf 319495) (lf 76967156219912) (lf 319495) (lf 319495)) (lf 1387139475112869908) (lf 1630363545429098570) (lf 105562176880704)) (node (node (lf 14026940557) (lf 7231889365801174908940) (lf 14026940557) (lf 14026940557)) (lf 12953559217) (lf 3244301) (lf 128649974808587)) (node (node (lf 1581201) (lf 8191291208715307974694) (lf 1581201) (lf 1581201)) (lf 44535388921925) (lf 3227975) (lf 98962758074420)) (node (lf 97318390292645) (lf 14698569875) (lf 774704907143184412) (lf 105560633163840))) (node (node (node (lf 1400971) (lf 936833390257324040) (lf 1400971) (lf 1400971)) (lf 12752183462) (lf 15906726061) (lf 9329049672)) (node (node (lf 10256777031044682629126) (lf 936859778536783892) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1613893) (lf 3326231) (lf 819740900531290140)) (node (node (lf 55528894341157) (lf 936856480001851448) (lf 55528894341157) (lf 55528894341157)) (lf 130305886822541) (lf 3391829) (lf 8043645207327418089526)) (node (lf 3288719399) (lf 1558297154224275482) (lf 94565516541963) (lf 119853210615880)))) (node (node (node (node (lf 1138821) (lf 6845890644) (lf 1138821) (lf 1138821)) (lf 62126769446957) (lf 53332690001951) (lf 100064618528822)) (node (node (lf 385035) (lf 891817184522125320) (lf 385035) (lf 385035)) (lf 12953559227) (lf 1941725) (lf 9060532308)) (node (node (lf 156132597514252) (lf 7305676349792728727578) (lf 156132597514252) (lf 156132597514252)) (lf 13356253318) (lf 3375405) (lf 864785692898099244)) (node (lf 1368229) (lf 14966989007) (lf 3506533) (lf 864793388674187322))) (node (node (node (lf 2483101701) (lf 119853613318234) (lf 2483101701) (lf 2483101701)) (lf 12550840499) (lf 195719848296484) (lf 102261292744715)) (node (node (lf 1695903) (lf 909804095509004300) (lf 1695903) (lf 1695903)) (lf 12953575607) (lf 3252619) (lf 119853479051275)) (node (node (lf 6375858207) (lf 8191147093527231856678) (lf 6375858207) (lf 6375858207)) (lf 120410282221763) (lf 3277113) (lf 837768494254080052)) (node (lf 8633859947400709554314) (lf 101553901350691461298454544) (lf 3473779) (lf 105559559307328))) (node (node (node (lf 1188959098322862084) (lf 76969572139016) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12617949362) (lf 131407546245323) (lf 9328820296)) (node (node (lf 1204243) (lf 936825693676175372) (lf 1204243) (lf 1204243)) (lf 5033730115) (lf 3260687) (lf 9060614246)) (node (node (lf 2885984291) (lf 7674728333653995716650) (lf 2885984291) (lf 2885984291)) (lf 1495239061920104516) (lf 3408201) (lf 98963563397172)) (node (lf 97318390243469) (lf 186922681532436) (lf 85771235786780) (lf 105559962157120))) (node (node (node (lf 42334217674757) (lf 936838887815544840) (lf 42334217674757) (lf 42334217674757)) (lf 171528109367350) (lf 62129856929895) (lf 112156629106699)) (node (node (lf 50031738724379) (lf 936839987327189014) (lf 50031738724379) (lf 50031738724379)) (lf 55531042086981) (lf 3375389) (lf 837755300114546716)) (node (node (lf 12148056227) (lf 1071965570347876408) (lf 12148056227) (lf 12148056227)) (lf 8707854109071898132620) (lf 3539285) (lf 100063074910262)) (node (lf 4228243499) (lf 121510733373595) (lf 864790088797028363) (lf 128649974775880))))) (node (node (node (node (node (lf 155653) (lf 112156629172300) (lf 155653) (lf 155653)) (lf 11879702699) (lf 999920078253867162) (lf 98961684070411)) (node (node (lf 95118293082253) (lf 999890383049900040) (lf 95118293082253) (lf 95118293082253)) (lf 1414164371814629402) (lf 7584211025) (lf 112157702848523)) (node (node (lf 120407060603027) (lf 122052099375126) (lf 120407060603027) (lf 120407060603027)) (lf 13691822212) (lf 3522845) (lf 85769423847452)) (node (node (lf 1368103) (lf 7674728344649111994430) (lf 1368103) (lf 1368103)) (lf 5436465223) (lf 3391835) (lf 100062001266742))) (node (node (node (lf 1335431) (lf 128650377510996) (lf 1335431) (lf 1335431)) (lf 12953460911) (lf 1859683) (lf 100064618643510)) (node (node (lf 1187975) (lf 999913472794427400) (lf 1187975) (lf 1187975)) (lf 12953559213) (lf 1949918) (lf 9329049684)) (node (node (lf 103914386186381) (lf 7674728324857902694426) (lf 103914386186381) (lf 103914386186381)) (lf 44535120453641) (lf 3178801) (lf 94565516869676)) (node (lf 32438747504683) (lf 14966972615) (lf 3457383) (lf 102261024522298))) (node (node (node (lf 4630683653) (lf 128649974808672) (lf 4630683653) (lf 4630683653)) (lf 12550824099) (lf 65427854647335) (lf 105562176667712)) (node (node (lf 3288473613) (lf 999876089398607884) (lf 3288473613) (lf 3288473613)) (lf 12819325087) (lf 3178761) (lf 9060532320)) (node (node (lf 14966579355) (lf 936839987327336486) (lf 14966579355) (lf 14966579355)) (lf 129207314800843) (lf 3506491) (lf 918833285130944564)) (node (lf 26941055131685) (lf 14027440272) (lf 3187075) (lf 981890277923520576))) (node (node (node (lf 1138699) (lf 107756703105032) (lf 1138699) (lf 1138699)) (lf 34638441930775) (lf 129207851638955) (lf 6443040779)) (node (node (lf 12013756563) (lf 7674737324360576057356) (lf 12013756563) (lf 12013756563)) (lf 15235326147) (lf 3227925) (lf 7084324429206577840156)) (node (node (lf 15235063971) (lf 1071953475719856176) (lf 15235063971) (lf 15235063971)) (lf 114912724082829) (lf 3244363) (lf 98963563479092)) (node (lf 8707709976289488486564) (lf 12618104422856248672326) (lf 864785690750451723) (lf 1053947873438023744)))) (node (node (node (node (lf 286731) (lf 112157702930508) (lf 286731) (lf 286731)) (lf 11745452199) (lf 14832853197) (lf 98965107015732)) (node (node (lf 6346382602072256233604) (lf 936845484885409800) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 105015911276699) (lf 1666396739890462770) (lf 119855827861588)) (node (node (lf 8043492070650799079562) (lf 936856480001851414) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 56630687883331) (lf 3211559) (lf 85768618639388)) (node (node (lf 10847144912192639614982) (lf 7674755370644922777670) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 6375989323) (lf 3539291) (lf 100063075024950))) (node (node (node (lf 1597579) (lf 6845890646) (lf 1597579) (lf 1597579)) (lf 12953460881) (lf 15772442819) (lf 864793387331960843)) (node (node (lf 1302667) (lf 747674506507747340) (lf 1302667) (lf 1302667)) (lf 12684992669) (lf 925761) (lf 9328918614)) (node (node (lf 990895282651873420) (lf 999889283538419748) (lf 990895282651873420) (lf 990895282651873420)) (lf 1663051) (lf 3424565) (lf 981879284283686956)) (node (lf 90068884478223274941366282) (lf 53331750395977) (lf 3506539) (lf 102262098280506))) (node (node (node (lf 1105927) (lf 128650377511008) (lf 1105927) (lf 1105927)) (lf 31339638579237) (lf 13208400242012120989734) (lf 105559559241739)) (node (node (lf 5436219409) (lf 747674507715854348) (lf 5436219409) (lf 5436219409)) (lf 4362543153) (lf 3293449) (lf 128652189450336)) (node (node (lf 1286289) (lf 7305793449980110340134) (lf 1286289) (lf 1286289)) (lf 8634058124478226456714) (lf 3547567) (lf 918833286741590068)) (node (lf 1351106279510458404) (lf 6107603027) (lf 3178881) (lf 105560633147456))) (node (node (node (lf 614411) (lf 747682203089190920) (lf 614411) (lf 614411)) (lf 105015642841255) (lf 1062978719843958954) (lf 9060532296)) (node (node (lf 10182836931262867980292) (lf 891820483057057812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 14161633475) (lf 3227927) (lf 7527091322972686172188)) (node (node (lf 12013887651) (lf 891817184522125368) (lf 12013887651) (lf 12013887651)) (lf 130306155323589) (lf 3244369) (lf 837769591886659638)) (node (lf 8707709976289488437388) (lf 1794139) (lf 94564442800139) (lf 7516880968)))) (node (node (node (node (lf 548899) (lf 7516897364) (lf 548899) (lf 548899)) (lf 16040452263) (lf 1826911) (lf 864791188308672523)) (node (node (lf 253969) (lf 122052099375112) (lf 253969) (lf 253969)) (lf 855787295844221082) (lf 7986798679) (lf 9328918612)) (node (node (lf 1286173) (lf 6272640667264605274138) (lf 1286173) (lf 1286173)) (lf 98531217821735768159698950) (lf 3326247) (lf 85769423994908)) (node (lf 12282355879) (lf 7449862223) (lf 3391845) (lf 100063075106870))) (node (node (node (lf 7158066364012550996100) (lf 7517028438) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3959857203) (lf 195719848542244) (lf 102260353220619)) (node (node (lf 1433735) (lf 855760899175251980) (lf 1433735) (lf 1433735)) (lf 96111964126363120197550110) (lf 3187075) (lf 119853210615819)) (node (node (lf 6375596059) (lf 765703199876530214) (lf 6375596059) (lf 6375596059)) (lf 113813212455107) (lf 3408183) (lf 94565517017132)) (node (lf 129204227498147) (lf 62128917192777) (lf 3359091) (lf 102262098362426))) (node (node (node (lf 581639) (lf 76967290437640) (lf 581639) (lf 581639)) (lf 1387137825643986964) (lf 1630363545429098538) (lf 112159246352456)) (node (node (lf 1450129) (lf 7453250294686092181516) (lf 1450129) (lf 1450129)) (lf 106115624304816) (lf 3162383) (lf 9060614244)) (node (node (lf 105563720745104) (lf 8781587019075087368230) (lf 105563720745104) (lf 105563720745104)) (lf 44535388921869) (lf 3260743) (lf 98963563380788)) (node (lf 103915728511147) (lf 119860928987282) (lf 810733698323546123) (lf 8634058116775067467840))) (node (node (node (lf 1663115) (lf 1071941381091704840) (lf 1663115) (lf 1663115)) (lf 104465887019174) (lf 15906480301) (lf 112159246417996)) (node (node (lf 10256777044239291965446) (lf 999883785980035094) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 46734412161093) (lf 3162395) (lf 819740900933943324)) (node (node (lf 10773132750418740527108) (lf 1071964470836232248) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8707854109071898132676) (lf 3424597) (lf 864791190456238134)) (node (lf 4228259887) (lf 1558295504352788506) (lf 94567329038380) (lf 119854284357704)))) (node (node (node (node (lf 1204357) (lf 128649974775892) (lf 1204357) (lf 1204357)) (lf 11215908654132681342992) (lf 14967070927) (lf 981884780365135883)) (node (node (lf 385031) (lf 936853181466918920) (lf 385031) (lf 385031)) (lf 12685107381) (lf 1941693) (lf 128651921014868)) (node (node (lf 1279038238836817932) (lf 7453250302382673575962) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 13826056326) (lf 3440941) (lf 8633941012189639344172)) (node (lf 1450151) (lf 16040730831) (lf 3539301) (lf 864793389479493690))) (node (node (node (lf 4630585349) (lf 119854284406874) (lf 4630585349) (lf 4630585349)) (lf 12148170915) (lf 61029808365639) (lf 102263641997370)) (node (node (lf 1695919) (lf 936825693675880460) (lf 1695919) (lf 1695919)) (lf 12953575599) (lf 3260675) (lf 119856096477274)) (node (node (lf 1302683) (lf 855775192826708006) (lf 1302683) (lf 1302683)) (lf 129206375243971) (lf 3309881) (lf 8043645206227906461748)) (node (lf 8633913991695816810634) (lf 14027440332) (lf 3506547) (lf 105560633049152))) (node (node (node (lf 9740205138888510980100) (lf 936825693675814920) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12148162724) (lf 131407546245291) (lf 9060401224)) (node (node (lf 1543675923) (lf 999876089398886412) (lf 1543675923) (lf 1543675923)) (lf 5033746499) (lf 3293455) (lf 7517028363)) (node (node (lf 2886000675) (lf 7674737340853250474026) (lf 2886000675) (lf 2886000675)) (lf 1495239061920104460) (lf 3457353) (lf 981883682330198068)) (node (lf 130304007577741) (lf 52232641470535) (lf 85768349646859) (lf 1053947873035288640))) (node (node (node (lf 42334217805837) (lf 91263223513096) (lf 42334217805837) (lf 42334217805837)) (lf 171528109367348) (lf 61030076833839) (lf 112159514951756)) (node (node (lf 85231410240267290920763402) (lf 999892582073188374) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 13691822274) (lf 3391773) (lf 85768350007324)) (node (node (lf 12148121765) (lf 936859778536783928) (lf 12148121765) (lf 12148121765)) (lf 8707854107422429315212) (lf 3359063) (lf 918834385179476022)) (node (lf 7449468971) (lf 122610245066955) (lf 98965106786356) (lf 7516979272))))) (node (node (node (node (node (lf 286725) (lf 112156897607756) (lf 286725) (lf 286725)) (lf 11879702695) (lf 999920078253801626) (lf 98965106901044)) (node (node (lf 112711552868493) (lf 891806189405683720) (lf 112711552868493) (lf 112711552868493)) (lf 1414164371814563866) (lf 7584210993) (lf 112159515082828)) (node (node (lf 120409073885339) (lf 130849266139158) (lf 120409073885339) (lf 120409073885339)) (lf 47833655337027) (lf 3195173) (lf 85768350122012)) (node (node (lf 56628540137507) (lf 7674737351848366751806) (lf 56628540137507) (lf 56628540137507)) (lf 6376005711) (lf 3440987) (lf 100062403919926))) (node (node (node (lf 1597575) (lf 119853210615894) (lf 1597575) (lf 1597575)) (lf 12953460909) (lf 6913040483) (lf 100064618659894)) (node (node (lf 1302673) (lf 76967290503180) (lf 1302673) (lf 1302673)) (lf 12953559197) (lf 1949886) (lf 119852807929867)) (node (node (lf 121506572230797) (lf 747687701855387684) (lf 121506572230797) (lf 121506572230797)) (lf 44535120437257) (lf 3244337) (lf 94564443144236)) (node (lf 32438613270563) (lf 16040714439) (lf 3359083) (lf 102262098264122))) (node (node (node (lf 11074117765) (lf 7517012064) (lf 11074117765) (lf 11074117765)) (lf 12550824083) (lf 13208400242012121219142) (lf 105558888153099)) (node (node (lf 5435957261) (lf 6272586616372495335436) (lf 5435957261) (lf 5435957261)) (lf 7084410014100092207262) (lf 3211529) (lf 6845890571)) (node (node (lf 14966841503) (lf 999890383050047526) (lf 14966841503) (lf 14966841503)) (lf 129207314768067) (lf 3522875) (lf 98961818452020)) (node (lf 26941055131661) (lf 14027423888) (lf 3219847) (lf 105559559405632))) (node (node (node (lf 106507) (lf 108856348950536) (lf 106507) (lf 106507)) (lf 31339772698647) (lf 1071986469458690250) (lf 9328918600)) (node (node (lf 14161240211) (lf 8781559983183671934988) (lf 14161240211) (lf 14161240211)) (lf 13624729795) (lf 3277077) (lf 774704904257503260)) (node (node (lf 11476983971) (lf 7305793455477668479024) (lf 11476983971) (lf 11476983971)) (lf 112713566560397) (lf 3342667) (lf 98963563511860)) (node (lf 8707655931444491223180) (lf 12618104422856248672278) (lf 94562832187403) (lf 112156629106760)))) (node (node (node (node (lf 548875) (lf 112156897706060) (lf 548875) (lf 548875)) (lf 12819226795) (lf 14832853149) (lf 98962757812235)) (node (node (lf 7526974222789667537028) (lf 107756703383560) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 105015911211163) (lf 1859763) (lf 119852807913483)) (node (node (lf 8043618172539944263818) (lf 936857579513495574) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 98530627489893313900199942) (lf 3227943) (lf 85768752857116)) (node (node (lf 10847144912193109417990) (lf 8191291226307494019142) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 7449731147) (lf 3318163) (lf 981884781841825846))) (node (node (node (lf 1335443) (lf 128649974775894) (lf 1335443) (lf 1335443)) (lf 864788446912544912) (lf 15772442787) (lf 102263641669690)) (node (node (lf 1433739) (lf 765688905285664780) (lf 1433739) (lf 1433739)) (lf 1564735) (lf 794689) (lf 9328951382)) (node (node (lf 1302559) (lf 7305793448880598712356) (lf 1302559) (lf 1302559)) (lf 99739700883462732043010058) (lf 3473717) (lf 94564711661612)) (node (lf 90068884532267569981440010) (lf 62127843418185) (lf 3539307) (lf 981886980059775034))) (node (node (node (lf 73735) (lf 128650377511012) (lf 73735) (lf 73735)) (lf 31339638464533) (lf 1925227) (lf 105559827677195)) (node (node (lf 1187981) (lf 7453232280287582666764) (lf 1187981) (lf 1187981)) (lf 12953575613) (lf 3326217) (lf 7516979211)) (node (node (lf 1581213) (lf 7674728331454972461094) (lf 1581213) (lf 1581213)) (lf 8634058124478159274122) (lf 3162439) (lf 918833287546896436)) (node (lf 1351106279510458380) (lf 6107619411) (lf 9060286475) (lf 981890277923536960))) (node (node (node (lf 1155211) (lf 84666153648136) (lf 1155211) (lf 1155211)) (lf 12752183474) (lf 1071985919098699946) (lf 128651921014856)) (node (node (lf 47832447049751) (lf 936856480001851412) (lf 47832447049751) (lf 47832447049751)) (lf 15235375299) (lf 3277079) (lf 819740899725983772)) (node (node (lf 15235113123) (lf 936853181466918968) (lf 15235113123) (lf 15235113123)) (lf 114912724033677) (lf 3342673) (lf 837769592691966006)) (node (lf 1433647) (lf 52232909840411) (lf 94567328907308) (lf 6443155528)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119854284357716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16040583343) (lf 53332690034775) (lf 100064618414134)) (node (node (lf 385041) (lf 130849266139144) (lf 385041) (lf 385041)) (lf 855787295844155546) (lf 7986798647) (lf 9060515924)) (node (node (lf 15944730714125) (lf 747682204297248794) (lf 15944730714125) (lf 15944730714125)) (lf 113263053914246) (lf 3162411) (lf 819749696624312364)) (node (lf 819750800901554310) (lf 14027448523) (lf 3424613) (lf 100063075139638))) (node (node (node (lf 872488965) (lf 128650377510998) (lf 872488965) (lf 872488965)) (lf 3959873587) (lf 1603336999258325028) (lf 981886979388424203)) (node (node (lf 1695879) (lf 882782497342128140) (lf 1695879) (lf 1695879)) (lf 106115691405495) (lf 3195139) (lf 119856096346202)) (node (node (lf 4228112407) (lf 8191120071929467584550) (lf 4228112407) (lf 4228112407)) (lf 120410416455883) (lf 3178809) (lf 6863008549512073887796)) (node (lf 129205167038635) (lf 53331750363153) (lf 3391859) (lf 102262098395194))) (node (node (node (lf 1368199) (lf 693631310173929480) (lf 1368199) (lf 1368199)) (lf 103915996995749) (lf 1630363545428901930) (lf 112155286896651)) (node (node (lf 1712273) (lf 7674638245168773726220) (lf 1712273) (lf 1712273)) (lf 1597507) (lf 3211535) (lf 7517011979)) (node (node (lf 1335331) (lf 936842186350592042) (lf 1335331) (lf 1335331)) (lf 42336231399437) (lf 3293511) (lf 98962489655348)) (node (lf 97318390292621) (lf 186922681647172) (lf 864776894657298443) (lf 981890279399964736))) (node (node (node (lf 1155085) (lf 882795691481792520) (lf 1155085) (lf 1155085)) (lf 35737953558581) (lf 130307833036972) (lf 112155823800331)) (node (node (lf 84023517546408279781031942) (lf 999889283538255894) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 55530505183301) (lf 3195163) (lf 819740901605031964)) (node (node (lf 10773348923200854310916) (lf 936857579513495608) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8117504253868195217548) (lf 3473749) (lf 864791191529979958)) (node (lf 7449485359) (lf 122610379350219) (lf 819754097288069172) (lf 6711672904)))) (node (node (node (node (lf 1335429) (lf 7516979284) (lf 1335429) (lf 1335429)) (lf 11216124835161333678096) (lf 14967070879) (lf 100064618610742)) (node (node (lf 385055) (lf 936856480001851400) (lf 385055) (lf 385055)) (lf 12685107373) (lf 1810621) (lf 128649974677515)) (node (node (lf 156132597465100) (lf 8781415875692177211418) (lf 156132597465100) (lf 156132597465100)) (lf 113263053914246) (lf 3457325) (lf 94564443029548)) (node (lf 1450149) (lf 13893198023) (lf 3359079) (lf 102261024423994))) (node (node (node (lf 1409392645) (lf 119854284439642) (lf 1409392645) (lf 1409392645)) (lf 12148170899) (lf 61029808365607) (lf 102263910432826)) (node (node (lf 7600842271574581133446) (lf 999876089398591500) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12953575583) (lf 3318163) (lf 9060515936)) (node (node (lf 1564831) (lf 882796790993584166) (lf 1564831) (lf 1564831)) (lf 129207314784459) (lf 3359035) (lf 864790090944610356)) (node (lf 8633913990596238000266) (lf 114912791199888) (lf 3539315) (lf 8043699256020504772672))) (node (node (node (lf 9740205138888510980100) (lf 107756703088648) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12617949348) (lf 131407411962059) (lf 119855827861576)) (node (node (lf 1812111379) (lf 7453367388276404027404) (lf 1812111379) (lf 1812111379)) (lf 13356277955) (lf 3326223) (lf 128650377510923)) (node (node (lf 11208532131) (lf 891809487940681776) (lf 11208532131) (lf 11208532131)) (lf 1495237412451287052) (lf 3490121) (lf 98962758172724)) (node (lf 103915460010125) (lf 52232641470487) (lf 85771235885084) (lf 105560633245760))) (node (node (node (lf 80999653353768227677749252) (lf 882796790993436680) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1531963) (lf 16040943823) (lf 112159246549068)) (node (node (lf 85232590831888008332066826) (lf 999895880608120854) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 112163408068740) (lf 3440925) (lf 85769423749148)) (node (node (lf 11611185285) (lf 999913472794427448) (lf 11611185285) (lf 11611185285)) (lf 8707854109071898083468) (lf 3408215) (lf 918834386253217846)) (node (lf 4228243495) (lf 122610245066907) (lf 98960878764043) (lf 7517012040))))) (node (node (node (node (node (lf 548869) (lf 112157702914124) (lf 548869) (lf 548869)) (lf 12819243183) (lf 990912328639266970) (lf 98961818288139)) (node (node (lf 95118293049477) (lf 936842186350477320) (lf 95118293049477) (lf 95118293049477)) (lf 1414162721943142426) (lf 62129856716849) (lf 9060401236)) (node (node (lf 120409073868947) (lf 936853181466918934) (lf 120409073868947) (lf 120409073868947)) (lf 47834058006599) (lf 3309861) (lf 85769423863836)) (node (node (lf 10846928735012479320070) (lf 7674737355146901635140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 7449747535) (lf 3473755) (lf 100063075008566))) (node (node (node (lf 1204363) (lf 119854284357718) (lf 1204363) (lf 1204363)) (lf 11879686289) (lf 7181475939) (lf 100064618741814)) (node (node (lf 1433745) (lf 693631310173995020) (lf 1433745) (lf 1433745)) (lf 12685058221) (lf 1818814) (lf 9060483158)) (node (node (lf 12684861581) (lf 8191102056431446442020) (lf 12684861581) (lf 12684861581)) (lf 1477224663142154308) (lf 3309873) (lf 94565516886060)) (node (lf 58827831877675) (lf 16040845519) (lf 3441003) (lf 102261024538682))) (node (node (node (lf 13221601413) (lf 128649974825056) (lf 13221601413) (lf 13221601413)) (lf 6863008549520194945170) (lf 13208400242012121219110) (lf 981890277923356683)) (node (node (lf 3288473609) (lf 7231817308207136849932) (lf 3288473609) (lf 3288473609)) (lf 1581121) (lf 3227913) (lf 9328967776)) (node (node (lf 1302685) (lf 1071947978161717286) (lf 1302685) (lf 1302685)) (lf 8043708269824413548682) (lf 3162431) (lf 98962489540660)) (node (lf 24741897609229) (lf 1728595) (lf 3416479) (lf 105559962058816))) (node (node (node (lf 221195) (lf 114354578178056) (lf 221195) (lf 221195)) (lf 34638307581975) (lf 1071986469458690218) (lf 9060515912)) (node (node (lf 115460667555987) (lf 91263223513108) (lf 115460667555987) (lf 115460667555987)) (lf 14161600707) (lf 3162391) (lf 774704905331245084)) (node (node (lf 12013854883) (lf 7674728336952530599984) (lf 12013854883) (lf 12013854883)) (lf 130305886871693) (lf 3490125) (lf 98963563528244)) (node (lf 8707709976289488486540) (lf 12618104419007622332438) (lf 94567328809004) (lf 112157702848584)))) (node (node (node (node (lf 286739) (lf 112157703061580) (lf 286739) (lf 286739)) (lf 16040452267) (lf 14832738461) (lf 1053941275965161483)) (node (node (lf 7527046280383705464964) (lf 108856349229064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 102816351084699) (lf 1728691) (lf 119856096297044)) (node (node (lf 8043618171440365453450) (lf 999913472794427414) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 98531217785703672605851654) (lf 3260711) (lf 85769423945756)) (node (node (lf 88859811120685952352403462) (lf 8781587036667273412678) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6375989319) (lf 3514795) (lf 100062269800502))) (node (node (node (lf 1597587) (lf 7516979286) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 128658095751330) (lf 102259413696523)) (node (node (lf 1695883) (lf 792710503452540940) (lf 1695883) (lf 1695883)) (lf 35738356244535) (lf 211113749512256) (lf 9060614230)) (node (node (lf 2080595991) (lf 7674728330355460833316) (lf 2080595991) (lf 2080595991)) (lf 99740291179273090748661770) (lf 3506485) (lf 94564845879340)) (node (lf 102816082665643) (lf 44535388905489) (lf 3285391) (lf 102261293056058))) (node (node (node (lf 188423) (lf 128650377511014) (lf 188423) (lf 188423)) (lf 1387139475112869924) (lf 61030076604459) (lf 105562176798784)) (node (node (lf 11879456909) (lf 8191102043237306908684) (lf 11879456909) (lf 11879456909)) (lf 12953575601) (lf 3195149) (lf 9328967780)) (node (node (lf 12953297041) (lf 7674737338654227218470) (lf 12953297041) (lf 12953297041)) (lf 1679437) (lf 3211591) (lf 98962489638964)) (node (lf 1351104630041640972) (lf 14698569923) (lf 9328918535) (lf 105559559422016))) (node (node (node (lf 1269899) (lf 891797393312530440) (lf 1269899) (lf 1269899)) (lf 12282380454) (lf 15906726093) (lf 9060614216)) (node (node (lf 10256632915856606773254) (lf 936857579513495572) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8338874188302428700867) (lf 3293463) (lf 819740899860201500)) (node (node (lf 1351717) (lf 891820483057057848) (lf 1351717) (lf 1351717)) (lf 121509793800333) (lf 3375445) (lf 837769593765707830)) (node (lf 3288719403) (lf 1558297154224275530) (lf 94564711235595) (lf 7516897352)))) (node (node (node (node (lf 1106053) (lf 6711672916) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 53332690001999) (lf 100064618512438)) (node (node (lf 253963) (lf 882809985133166600) (lf 253963) (lf 253963)) (lf 846779546229620890) (lf 7986667575) (lf 9328951380)) (node (node (lf 156132597514260) (lf 8191102050933888303130) (lf 156132597514260) (lf 156132597514260)) (lf 113263053914246) (lf 3309867) (lf 864785692092792876)) (node (lf 11879637157) (lf 14027448519) (lf 3457381) (lf 1053942375879884854))) (node (node (node (lf 1409359877) (lf 119853479100506) (lf 1409359877) (lf 1409359877)) (lf 12282405043) (lf 1603336999258325028) (lf 102263910301754)) (node (node (lf 1433759) (lf 891789696731086860) (lf 1433759) (lf 1433759)) (lf 12953575611) (lf 3227907) (lf 119855827943514)) (node (node (lf 6375596055) (lf 792724797640802342) (lf 6375596055) (lf 6375596055)) (lf 129206509478091) (lf 3227961) (lf 819754094670823476)) (node (lf 6862972516324592599178) (lf 101553901283135817486237712) (lf 3424627) (lf 918839882200711232))) (node (node (node (lf 1630343) (lf 747674506507681800) (lf 1630343) (lf 1630343)) (lf 103366241173668) (lf 1630361895557480490) (lf 9060384840)) (node (node (lf 14027202705) (lf 891789696731381772) (lf 14027202705) (lf 14027202705)) (lf 4765294659) (lf 3244303) (lf 9329049700)) (node (node (lf 2617548835) (lf 999892582073303082) (lf 2617548835) (lf 2617548835)) (lf 44535388872717) (lf 3342663) (lf 98962758090804)) (node (lf 130303739125901) (lf 186922681647124) (lf 85770967253020) (lf 105559827939392))) (node (node (node (lf 42334217707533) (lf 891802890870751240) (lf 42334217707533) (lf 42334217707533)) (lf 171527639580724) (lf 1957999) (lf 112159514853452)) (node (node (lf 1269787) (lf 91263223513110) (lf 1269787) (lf 1269787)) (lf 55531042054213) (lf 3244315) (lf 837755299040804892)) (node (node (lf 11611185315) (lf 999907975236206648) (lf 11611185315) (lf 11611185315)) (lf 8707800064226900869260) (lf 3490133) (lf 100062001168438)) (node (lf 3154468903) (lf 122610379350171) (lf 864790093561856052) (lf 6845890632)))) (node (node (node (node (lf 1597573) (lf 7517012052) (lf 1597573) (lf 1597573)) (lf 11879702701) (lf 122610177917086) (lf 100062001020939)) (node (node (lf 81605370723245044590002182) (lf 999906875724562440) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12685107357) (lf 15839494332) (lf 9060614228)) (node (node (lf 10537361549) (lf 936833390257569818) (lf 10537361549) (lf 10537361549)) (lf 44535120453701) (lf 3506477) (lf 94565516771372)) (node (lf 11812520100) (lf 14966972619) (lf 3408231) (lf 102262098165818))) (node (node (node (lf 2483134469) (lf 119854284456026) (lf 2483134469) (lf 2483134469)) (lf 12550856883) (lf 56631493189671) (lf 105562176553024)) (node (node (lf 1187857) (lf 1071933684510261260) (lf 1187857) (lf 1187857)) (lf 12819325111) (lf 3416479) (lf 6711672843)) (node (node (lf 1826975) (lf 891803990382542886) (lf 1826975) (lf 1826975)) (lf 120410416439491) (lf 3440955) (lf 8633941016587685855284)) (node (lf 8633913991695749628042) (lf 114912791199888) (lf 3252619) (lf 8633995066380284166208))) (node (node (node (lf 1188989884648439812) (lf 108856348934152) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1499191) (lf 131407411962027) (lf 119852807815179)) (node (node (lf 1812127763) (lf 7674728317161321299980) (lf 1812127763) (lf 1812127763)) (lf 13624713411) (lf 3522835) (lf 6715389547731715719196)) (node (node (lf 11476967587) (lf 936845484885475376) (lf 11476967587) (lf 11476967587)) (lf 1495239061920055308) (lf 3162443) (lf 98962892390452)) (node (lf 130303739076749) (lf 52232641372183) (lf 85769423388683) (lf 105560633278528))) (node (node (node (lf 81000833945388945089052676) (lf 891803990382395400) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 34638576050203) (lf 16040943791) (lf 112156897542155)) (node (node (lf 85232590957989897410068490) (lf 108856349229078) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 112163408068740) (lf 3473693) (lf 918820092602056732)) (node (node (lf 12148056197) (lf 1071971067906097208) (lf 12148056197) (lf 12148056197)) (lf 1695823) (lf 3490135) (lf 918834387058524214)) (node (lf 7449468967) (lf 122610245001371) (lf 918833285130780683) (lf 7517028424))))))
set_option maxRecDepth 524288 in
private def p16103 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x26b400a49fd819a0f0a4f2c03105fd276e27384e093af0f7c07a45698abe15a22e5c545091517162e282c48b93056c2a68a01035b061c0d6825f04fa0b122e3c4c700b5171610a84a283cb02ec16241e388e2078a0f0c1e5093607820eec045019a0774093c127011515fe2bf85b28b6f16dc26845c388e2079a28ac0690386056428a45c193ca01622dfc1270252127a2dec2e305c212420efc04503be0dc404745bb83be28b22dcc05913ca27a22dbc4c700b114560f785148b6301444ed44bd80a212f202ec05300b906a603481a88b5f01ac4eb44eb80a627f21c5c38b09d516a602b8a228b4b0194507405f809a017a02dc04d00b503ee03380fa830f01440c3408180ca02020d5c069035503f603380fc81ff019c07f430f80a60c3a03ec06500f90cbe035832e861b014c186431380a60c4a188c0530621062e028818a831f01440c7418d80a2063207ac04f01e903c602780f081e7013c079432d80d60cb203fc06500fd06b603481ac866301ac19845a18b8216da2cac5c10b41163e2e0859489f7171c27d44b78b7e12da29bc5bf0a6d138e2df84e28abf170c50444b18b8612c22a5c5c30abd03862a580e08a8b152c2a245318a9614c2290c54b0a41140e2a585028aff163c2bf45778b1e15da2b3c58f0acd15762c7855c8a03163c28045a38b6216a22cec5b10b45156e2d8855a8b2f16c42cb44bb8b9212ea2c6c5c90b4915b62e4859c8a9315242b6453b8b1a14ea283c58d0a0d14e62d785388a0b171428244af8b9612ba245c5bd091516ce2dd848a89bf16e424544bb8b66122a070c4df01c1005625d8014896f12dc00a44b1896200522b0c0510ac127a606f804f13d1273614d89cc937f01c44df49bb80e226ea4dec0711379265606a89a2868f01cc1a3408f80da023a1a4c0730691065602a8194837f01c40df41b780e206da0dcc071037106ee03881ba88b701c44ca41bd80e206f218dc07108b50236036808c811701b4045410b80de042a084c06f0211043e037810e8633015c18c431580ae0c6a172c2e50629264e02a8992945b077424f45158a2a06aa515c42b006528a6237849e8a3b16c428e4a2788e6078a18ec05706390efe06a83be944b099407745658a921592279c5c309e5265e0378143144113660388996831301440c4409f89b2027a511c0d7072e02f2510c0d7143f0e6405e4a1d844602f2272c5af09c9286e02689ec943301a44f94a178a1e130a505c00300b3013402c49f5888a16d42cf49d785b6282a25ec4bd013d15860fb89d68a9f153c2a8c5c50ac1135e038820301790d2e039834a89a7027c4fa80f0800f027c26984d70b8616fc2618551000e0c321a6c0730699285602a82050179284e13380ee9423099c4f94a0f806a0202506c381009a0b6c191830e8ad315a41db4007800e016a26ec4dd013d282e22783309413134c04f49db93b606222dac5c70b6a122a4f5c0c701dd135602684d493cf131c292406193d60182288c04d00c1135601c805881df0134077858d0a22061c007800513cd03be02684cb09de03ba25ec4bd031912d600a809f09aa12d228bc58d0a2d155e2a48556940f131c26841a984fe06a2284c3cd082a0fc20ecc06d019e076428449cf813e273c02d44db89b6027a2b8c5c70ae128161198250936b08cc14145158a2a26d410d4a03873602f2500c5c30a2927f60ad8441031d14362df850c898f16fc26349f3809e027c4fa80f48a7b172429e44cf8b8a133a4f0c48b13c21642284c045011512f64f9850c896701444fe405d8a12144425984bd0986155402e49ef89ae027a02ec9ef00b927fe2df855093fb056c0c444eb85b60f7c18944b9809e031c04f84d309ae12cc25c84c309d603be02c800301dd27ee03989f9872a02f24f8c9f1013d27de2df84ea93eb13ac4f9c5bf09ad27c626c89ad01dd149e25e852693df001c18744e78b86139a4f6c05913d7027c4e7c9cf0985278e4f1850893d304bc077454d8b86142227ac5c509e9143e2e1854c89ab171426a410d80de0432276c4ed0b5e143a4f3c0ef00b2279627389e38b86130a4f0c5c90b65276603889d893bf013c07749dd897a14424edc511013e12f426d49d9841a06ea4ebc15b030d148e10d809f0a46273e2e184d2822301bc0884169939e14f20b3c16702d2124208bc0f9022d2756249830907c5274e11b825893a30a7c4e649cf8b9214a24e6c23904b1272e1e583d68b6f16dc245458389fa15ce2e085728b0316042e484f8897f0fc42c184bf0afa0f924e4c2830b1316242c78542938f15bc4e2c5c90b01270e1f1856f0af717242bd49c185260a5412181b8898314bc260857707ad14ae2e0852a937f05b410781b8937b08340db49bb841606e21e2c46f08160cf41b943bb877602a41e249b987920f524dbc07102be08340dc499f85ca267a4dac5c30a4526ce14e82968a8f170c2a349b18546127a4d7c553135b16bc27649ab853608e412b4163815e02d4019416182c2058c248431580ae0e7418a49a9874e02f24d3c399134b04fc20f49a387320f0a4d0c0b702a5267e039839d068d267603982df13390c5e02b82dd062d26761b08395068d266e20782ab093d2666207849e88b7116c4cbc20f037526560b281b68b27171c2c9410b81ca042a4c9c165041606521f7c415079a0fba4c8c309064d) (q (ReplayFast.packedGroup 6 0x2d405183c304e110f617b894a84e302d4058841f00aa009400b8271094a1ad435882b904de08bc3368301087a18fe33084ad0c7d10f634d843d0d8612b4327469b8d5e12a4353443d80ae0c244c78987087a15fc1e4869f0d2a11e417a869b078a19ca2bfc4930afe2752336c0550cd91ad602a86b50cdb254c02a888100ae253c012801706022534190866b0cae19bc3298479078a19b235ac057004a005c1328867121a2444220830112160c8433546b18c2a186435883090c491ac630b861500ae009400b862306021ad2138c05700aa009400b84a104e21ac430a86190c2e189431183010d8f0c2435ac2f7130d1ac602a86b104c609944a446b180aa23e413089068d57015434b895112fa09944874697816a028c1e1468f80aa19ee15c82708cef07c42d8405d80ba06222e3c15703fe06222b5c5c70ad519660b1831c8c6f0e9418e462987fa0442310c29f133117ce1f680fe8bdb04bc06f80f48bd3013c09b84da85db0bb424845e787fe267a2ecc1f7031d17461f5811304fa03e408688708b9f163429444b585322a1a08cc581023112be17b8451884e10c2211c2b9094d0f1e19e837a86b310942188359077b159c2cc43af88f210a4228430792e622541908978860b21ec49e8321127d0bf64998941089e251a0d2ca810b3501ee0368071044a05ec0f0407780ee18dc254863c80ef01dc03d41a38816069203dc6ab09521ac203cc07300de10342024077829a01ec05780ab00ee107c310806f00f21764349868f082a03e449088f304ca245a03cc62100ee01e403d80af0156107c11a82c700e601b41e482fd060e177435a80f90346129c0d282ad060a126414183770a7e0bc453e4307882a12a435d4305815e02841e142fd80da01c417e8307060a24d40e281c712720674493430780e223ec0e281c711fa067447a430580e209944ab81c5038e25840ce892a85fb236c4618265119d01ee0568029032901e605780ab083e08d403785ed0ba2179c2f480f90796105449083f111e6098c4e440778c4201cc0378079080a101c20983c700ee17b425485f280ef069405780a100da00ac00c83bd05fa01dc2ec86930cee196403d83ab11be0bd434b4077834a0c142548076834b02bc050807300da00ac00c81a4860b125c11a86650d8e27542be85b5084a1b020d2c3c306020dd20d1c6650b9e02bc050807300da018c015801900e201bc33d83bd05fa01ec17988c711be234446088dd025e0e041d783ad0346157c25740798c42125c11a806d00560064038849908160bf403c86650bda1774349867b05e601ec1e4842311a2069c3654079881612a42f986a300ef1a1405780a100da018c015801900e201bc18e83bd05fa19c417983ab1246242c4ac898711be04bc06f804f03460694182830700f201dc25a46218c4212a4314442380e601c423586c108460be42d9c5b3159b15dc1ea4acb886614b62cb852c959308c41284ac7884e10ca562c5310af12b0e20984a69583069c14384530a83168c2a04abf8b2e10c255ec53b09952aee0ad84b095730f0c1bc4ab7808e023a0b5c16b02da12422a7c38905b60c4c2a78330956b01440ab84b095670e3416d844106252ac606f84d2955f07f409c89ee82e7055c0b94aad82820a340844aab81a62aa609e80bc954f034c552c13f01792a8e1d283149543080c0e88a9982be06da4b5c13d153125764ae896b153f04f410382cf058910de21384368cfb01245184653953a194c17b867c953b0be4179866691cb035406688ba86230e0c19188e506212a6e01a835300fd03ee09780df01f52a6610382c4952f01c410680bc952b031c02c4a9381b6037c4534a9181c60442269c04f09a506ae0f78159038606aa547c3a306292a3611b8a8b85520962544c141051a083416241db851a26f2067c1db019e023a543c2b5047e0a42542c42508652a0e1e483d6860715b42c842fb8b1e169a00fc2fb003e0c0a540c531049d29fe11c829694fb15cc1ea4a7b8542127a53cc23704b505a60b48a04936706d44d94a77881a04142014a7580ce01ac4ff83cb0b0a15cc1eb46db853a127a362c6db0d8929ce074811a94e314840e74a6f8a7a13e2536c1b508cd29ae0da829094d308cc14346db89521b6a532c06b00ca2992530c06b00d22982533c22505a529961d8835a94c7019c032811894c3109c22b49ff87960fca2aac0510aaa27fc4ee89ef0016062252fc06b071a157a52ec06d019a02f252dc40b080d2966023808c91ab032406080c711a9295e1d1813b07fa107a50fc13f01aa287a52ac04f07be0e2c4d780f48083030c1aa80410101294e01d8321142f0c3c472ca1700b52386472844111c1042e1fe810a94a3098c4ef4a4f81c608e40844a4d826a099c4ef4a2b821204340728400885b130c02d42e9885a28aa173c2e905ce124251ec26714790b46168849e949708dc12b4a4987460c72523c035064a0d5c02d8a45940e01fa521c20904592906237846a947f11f425141ad83ee056c034805113de136c2868517035928f606d89df09de27742b04a3b84c21582504c0c1141128e60a282c4946f081c0a28a20935305144d44a3585ae0c32519c03700b128c62de8300945f09944f449a9842a26a2516c07d01d6138c26849db93b603aa511c2330501283e12f82c4941300d402c401581e2) (ReplayFast.packedGroup 6 0x29d22c1c583150519d615186748cff00bc1a6458f8b4e163c2284675844a07aa0a3c147017919562bb85988c9b0e8410781bf00620d32314c0d507850bee21382fb095d115e1e589ff138e0f5217dc2fb08ad184618484448c1f0bdc4dc45f38be617fe25584ad0ec517ce39e84a90e8117c62f884ad0956212a2f8c7db09521f8a2f7c165041606fa2f5c13b02a517960288aae8623032418845af826e29522d6c135147907260f889ea807f00fc0e44133826617ca1e3c40b078d05ce01c81728b57081c55545a5826a29422b3c0c5148d06a60fc81a88a3f0e242d744eb83f613aa1c5c05307150cb61c0832c88b7084c0ca43af818216921aec1430c51042e0a1810a86b3117c4df42198416116a0e7c95b12b20c8444341cd86b201ac0328069039a08641d784710be21b540b881cf06ba147a28dc44100b9100e0828403091e0a5a28cc06700d229a21d7c2190dba0d6410c83af039911561d18316875f01ac03286d514c216ac1aec56706ba0be4350428586b6193210cc359043212a4142435b82e2073a142c1cd00d6019403486c908e217ac35f8171039e147c2b3835d05ea198a10cc06b075e073403580650b56159c1ad83ad14ca198a0e6c51b0936019c03280690cfe11cc23785ef0daa1b4428c81cd042e086432684550b5a151416982ad056e0a1431c451980d614642c683af875e1b1228dc06500d2146c2f2868308de1b742f88a6102e229c42d645e588e61a0a28dc5ff0a36179423986548a37146c21286c48a3701a40328171039e146c2c784328bcb17942ffc5ff095217ac23986788bff01940348171039e146c28c858f0b1a10e453082f70cea11bc34e43598bfa0d642ff846f0c1a183c53085a70b1e12bc30143598bfa184430682f500d60eb41ac86c488ab01ac034848508a923e6254861091eb0ae42524127819a049a479c26501b600dc47989df013a024c0c689e300b123ce01b84ef135a2774264818d012a016213cc3a1041e1184240405d84f201722ecc15b0bb118a6072862891bf055c0fe8186865b0b641a8832c91b705944dd488388de10ac19d846490db00dc54a464982ba065208fc64906420c8c485408d823e0232435c3cb07a9219e1f5841e8d2b097c544464f8d2a1a5c448864f063e231c4464695918e1a5242cc13707be03c234ac64f06420c8c34b89708c9f02d405180570c9e231c1f083c312e919ce09a857c8c9f015c447464990c618fe18f886683930724040462d818e07c42af84d30986282a2ebc15b0b6112ce0fb84b28b9b149c10d45bb8ca619cc17a86948b6b1544285457d83fa284a2b4c473136114ce190897080ff16dc03f44b189ce277a21dc2db065909c60978ab0830b05c421c404b84e206140258057004a005c21d888f06020f8221dc025002e0c8c18f88f287cb0f84447404b830a09c4025830b070e0ecc34886a70d7a1b0c1e482f7084a275421885930af90e1e01280170602015c02a869f0da61b6435782f706122424132894a8617236c30e404b830a0154137822f00961a4435386bd0d860f24183404b84e2012c0c284ad0c920ecc3284307884a15fa13cc013000a285a0c2c04b0c7d03b621284308097012c1388025002e234418088de80970b1c13883e5019200dc0a6804b030a09e402d80ed099214e413d427984e2015c02a8025002e0c8c134c3250602252a0c2c0370192015c012801700b2132429c827b04f2099418080ed06460c9448440ed8cae03a42eb404b87ca00dc134814d04e2032402b804b01da25dc481832301b6173432b805b0cb6175c33584c3061603a425885fb030a1a6c30a40ed8192015c01280170d1e0c041f0866b070e03b4250830687c30c8c192896e870f195c2eb80e90bf60a8412e819d05a50c1e01b8057009625e4482830712e6036c2e6805b0c2a0b5c2618185096103b6012801706021a3c0648057009611dc1c3844103fe129447f896f055a0adc192895d0b9a195c32d8615090e2a74076856884d3053401b82710192015c02a804b11ee24fc4a283830646173432b805b0cb6175c34784c707920f8407486150bf603b41508259139a27bc117862d056224ec13484a10a66251c2da843b0cd50f9605a80b1004a005c32786570cb605341e485d701d217ec34d82a104b20974247822f149e16ec1f2830111262234436841f0ca6045452d840b10b20d9c24f45bb816a02c40518055002e220c435841f022a215c046808b081616ea1f2c65b0c2a125c13283e50cce15f42da84250cd523ce180888c91bb102c53d464f84e20154463864f111a218c43e82650d1e237430e464f84e2015c02a831f111e219443f82650d1e193c30b48df80ae237c475c323064a23aa46fc05710bb217c18f885c91bb0ecc34f86270da60bdc446826510c5236e1d9862691a31984467c4a90cdd231e01280170601230e191897691830b5c52941a5834a2a12451c425150a12544f04895831e13b407a46cb881a127a35acac514091ac602a82bf04e708fc13946ab89521aba34dc0550cdb08dc137464f85ee188a138c057004a005c13884a70d561a5c451898d0d620ae41808989064218fa321c4ad0c8509c605a80b1083e028c012801704e2193c1e183011122015c4ba80b5016625c419086570cd6194c22083c5090225fa327c0b5014601541e1894284e3))) (q (q (ReplayFast.packedGroup 6 0xadc2ca84a7094a0a644c6410b851e042c14846ab85460ae453346a7856e0b4a34fc01d13c91a661d389788caf195c26a41e7893212740f3469793720f244e143b9895a0ee228dc3910a351a46060805a852f0a5c240468b841e06fa343c397062919ae15e84a68ccf0bd4218466181be03c232ec16b036d086e0e281ef0435196e0b589bc8caf279c10d430f85b60e241874653872a2412141c2350505190e0a181088c7701a403388c48a2b22bc454851511591876018802f048e16f2009c06903de070c291400d801a004c2d8460b8546299a302c0e9159118061c083b6830301240c045fb8542274a19bc3c3066e0dea2fbc04911b50fc62c483f08beb04ec03780d513f116ee09d81088ae301344e7443d84ca15820ddc38905b60c320b6c1bb036e05b42324269859a127a0d6c13713ad02ce08f86ab023e012c20984a30d2e15c40d688cf0096047c20a8697016a02cc0128017060212042dd85f507660e1c18541ad823e012c20984a30d2e15c405a80b300aa09bc11781ad0cb610541e4865d118e12043358667078a124c21286530b6506b6358868f023e10f4025841309461a5c2b884a70c86012c08f8417082a106434b82ad016a02cc0588057004a005c2408301089a16ec3a189b90bea0f7c2b783b3076a09a429e863b035a288a2ddc2f70b760f1435b45f580ae1d0c1ef89868ae3104c25180b50166015c3438657082a1a2c463869f09021a6418483b3078a16ec4c3443d8c0217ec302843d0bea009400b86970602015c02a804b0bee27222acc5710ab117de17b860a887b047c347843c8a130ab4561443d895a17da216c0f90a110f7601c8ab50859047e08f86a707ba012c1ef86910cc2015c02a8025002e1af4180843c84d3015c02a887f016a028c0128017078609a44a743dd8096104c02a811f12121874137822f0d861af433084250d4e124c18483dd09be16744ab84449213047c132864f0cc1047e05a80a300ae009400b811f0cc20f0c4868865064a0c04484411f816a028c1e18661004a005c180811e93ab0a7453549c98e8609941ef894a938f11c453641c984ca07224e0c2a904b91936230864c807f030c01f43c788de0f1a1c3c3870c9d172602789f086ef07dc2e4437586ee12641ba426184c2237a114c3250076016a110c229044202f24dfc4a3042a129a12bc2a702f6095a4ddc2a7093d267e06a8a02931f0af425284a7131b0b4c4bcc209154d0af615e82bb017925ce1cd84a292d301b4039837a80bb07dc02e4967827604420e5c1a70395173e2e7845291b701cc46d446784060824233495b840606da488c1410221236e16f803290c702ec0db482781b603c23e9c20d037d1f3615487bc84e30f7c13847bf9116259c19089688f7b1dcc12c47b7846616ca3b9c23b047a00ca316c0510c59052e1e48824828f052c0a3476d846608c43b647718e9a0eac3a447439216218c19189088e7f0b7418c473b87960f24413471b87960f243e6461188f2184221bc43710d51c66213817104621d0a2f9c17902fe00ca2c7c58f052514a64ad852884870be417b87e6820b090c14f8911020a236a121c2430be61f5c25588448be7090c25484ad0fbd12fe1e684be84e716642bb886a848727442f982430e3212ac398817104e61dcc2f889790e36207238cc9d10be6090c38c817104e61dcc2f887cf0f8a1c6e11884270792125c3a144378caa10da121c9d1131e26341218273095a1cec38d87bf0e7e1f4c0b8899e8e77109c39d83cb0f6d1cee25687bd0ee21f3439d82f90462125c4b9498f84860a7c2068475093d1ede25684af131e1eda4c6c4ad09521f2a121c4ad09521f2c4e887d1095212b413987750be608c412187d5079617c421384970b660bdc3dd474389761644563455d894e165420f43358aba1662149c42708a5090e207829f020a0cd4149848f0486296c53b829500e6104c20e82c1009626ea121c243051226322cac4a5052f0e9c2534293881e0cd414f87430b2a0a5c1498023041a0b0c4ddc14b01790cd620d8335080926c6173831c933f0be443589998caa10e24c7c2f911f92636252820f03712626255881c92f31f3c4bbc4ab105d25ce1e485b292c311dc20984a292bb0e9c20f495b938a0fc2139c2bf04e5244615b891086930e7c1a4495985e626e24abc4770945254e09580cd011d19de220867692a301b403980a1015e2ae23a1c06f005216521d8c3b107661d0a46dc2b7120e12941d3841f0156236a4a4c34b12730e7c49ac3a1094524ae214847908a5249e03780710529248e037806d0255244614a8071122124864fe837a922f080c0dc48db8286236a3b9c79309561dca488c2b713820a5410784a4921f02ec20f429185220d642484907856e129a482c2df0691236e05b8145138109ce11f829f0522236c1394903847e0afc14945a7847e0afc1484595852e0a4c10681b8888f09842d38595088d23f647e845091ff0f24257c2f7095e23f6566859888af0bcc22b48fb832a067a3f1c2f707a91f6e02483008ec7033404546d18da2166239ec2c3094d1b7611884950975100e03a811c849f08c413a824e877b0ef422842ed881a0a7c20142eb85d60bb2128c2510da214ba36ac53104a50ad614c823f056a0a4a368c57707b11b2615f84a68d7f0be44dc469d94e629bc28c468381d2) (ReplayFast.packedGroup 6 0x13b40d6410781ae22bc45281370b4a22dc1ef809501b2082409984d301ff026c453802f005a01a403588ad01fe22e206bc0f1001b229409b85a5116e0f7c04d88a7012a00bc016800d088222fc06b806900d622b445c820f01ff0e8423081bf020e0d3206bc8a5012a04dc2d288b707be0364269400d8aaa0034189409b81fe13ac45f809b1156229409780670b4a22dc04a80d90042009c0078209026609fc05e80d711760e0c13885c90b8222f213fc4eb117e229409780670b4a22dc027809506fe0e841d3839b09ba22e445e88bb0aae0b6c1ef8909061903fe452809b115618dc45780ff01e227742d288b70042009c00789ae81ff03c427588bf013622ac452812f0b4a22dc04a80d9005e02ec10a820f116622b4133827f08be277407f838907d622e423f834c89d7026c45588a5025e169445b809508820e442d784eb115e03c44f582670bce22ca275c5af0176169445b809b1156229409780d9001e080c10388ad1166056c13f82670bda13ac45e850b09ea219c07f45af8b4a22dc04d88ab088222942d780e78c6e039a2d7c8a5013622ac31b89ea81cf169445b88a501b20084013800f017e037c05e88bb07320e5445e85af1171026e04d809f81e2225204dc99f114a026c10888df1165026e4f888bf00ce22940978095009e03dc4cf809f135a169445b80d9005a003c0ca825f0482026c0d680e7117622f41e88399083d27c603388a5025e0254027899f013e26b406c802d0426065412f89de933f169445b8021004e003c1c88383117e22ec109899e93d7169445b839113bb2294033812f01b202542e449af86fe0e0c47280bc91bf04bc033804f012a036404f89ad096e277a31bc2651161179e103820d115e22b407885d68b83099c4e445b9914a0084013800f146e035c4598a1504ce22aa243c487139d15ae01d80df0ad60edc45c834f0bcd1696017831889ef016c002818689db13b42ec44b78c6e229222fc4f70a1a056c133818688bb242428d885083ef117424841338042009c00780bf01be02f41cd88ba8137214404cc19b043902560f6802d01320654120825f026622fc04d8099012a066c45781ef115a117c24888a501ca229c42885b900721692099c133013106e601c85c113bd026e04c809b117e04ce0fa8894813702640f680d9005a026c1cd83a5074e0e8445d88b7117a22e40ca825f121222941ef81ad135e06ea04dc1ed090102660108027115607f40f888b3115e16ac45581ff117e0e8445c83a5116e0b6c1d388bd03ee22b40f888af03fa22cc04d809903da0364016847d037206fc0e8827d051a22a44538157026613dc25b803910a1195e22f84908bdb07fc1ef84410bd9151e45688b30986153451d88b088b7116c0cd88aa88b7214406f8441117e12841c0c8b303fa229409a8a2511610ace4ee85d8825b0c5c45a40df81922142007c85113d6229400788ab04ce151c27789dd001e22ac133812d0afa237c06388a9033a22ba007c65709ce037c45888b3001e151a078c0c710a1037e32b84e7056604b40a088a51526037c07888bf0702116a4f5c13d1165195e26188510336066445788a909ab031c26a42b3833222a415988948a8f04ec32b42b390a200e412f812d018e0164261854709ce27ac45982b3116127ae0a0865793d62292159c0c7059207cc32b82b30382070c456827d043116960cc88a881bf04f406f80670276229a100c5a51161037e42888b3040204ec09f88a7117a0e4c4f880391152065c06f80c7115d27c609f88bd07260804027812d017202944f680c9078622ea4f5c9e9114d270e26a88a881bf037c033812d0b9218de13188b08ae303242b84381806218dc4f388b686af066c0cc8851115e22a401c818f116e0c8c1c189570986280428784e70a96270c4578213090211340d588ad132609e412f88b905b606ec19883eb114a0f7c4f488bd114e050c20f418f80720ea41d28317031e22d4226832512ae130c500854b035622b413c88b906ae0b661c082d9065d22560cd88ae831f084c1d28480801f098c452400b826a013c133800b13de27cc286800f031d002e004800b112924161088905115517b60c784ed0bd9279e1ef89e5894222f24f1c9e300b503ce273899304be03cc45249e1817e14420fcc06903f227ba2b0c5611159275e1c18381116e0b9445c49cf894222fa4e4c4a11165270e48488af019600e402d84c30a1e087445f83a7074222f44cdc8b9037626361ef88a492f3003c0c349578192016a484c32310a1175e03485d6920b2144478c0cb03fe194e191851a82730d843294131827204c445e83ff114d1cde45e8527826e22921dcc1351149087645781f501960c8c28d88ab090e0e0c0cc88a90072016c26584cd0a4e15241dc821c85af110416b8391062505a60b489b486af0d5c478835511750d5e1ab8351117115ae064856b0c030d44300401180220c3238ac7370e2a05c43c748db81c60422467c01d00620c02463c42901f22b023a2c3cb09831304129407b88e6266a037c06f00f601da14dc53d136901be038806f053629fa36ec031005e091a361c17b1381190e01783cf14b6190c20043af940e0eba35ec75907661d1235bc3ff1349062e0ab818a8863278421841eb8fd203a437d4085810a07aa358c4250db90a460648228850f08cc0d38286851f)) (q (ReplayFast.packedGroup 6 0x8c0788851009a066454788a9117a00e41c2805d117e07d429382e5117201ac4f6405d804621440cc818f1151008e02e88bb115e027c011405d915e008c1cb83c28047008c07083c2804722dc06b88bb004622e44288a0d0aae133419180df0a21008e45b88bb0706214419180df01c2035c0078073142a22ac011809b00ba22b204dc0d710a2080c11681d1114a22c445482650135008e070800f00e6285445588b701be035c42880f5117e082405e802301fe22b423081bf056e0e0207fc38310a20c8c06f805c81eb07fc07a40e1916e035c07040f590a2037c32940e1817602d40578851001e06740cd88a9115600e407088bf0b8e144c2a68557098603d445d8a21072a22f445c838b114903d6191895681c3214401c8021074e22ec45e898d0621035e428819b1156067445888a90072035c07088b7088203d445f8021148622ec191845b12ae22f4261850f0a9a098445980ff0742266a07fc441117e08240078481089a11c41bb849f03a622b2070c09f0d0e22ea04fc8511162066c45580df013e0e8c1d288bd117e07fc45281371449027e428819d115200e40cd88ab1162003c18b88b5064a255c261854d04c222cc103809e81af067445488b1033622ac00780e10446035c45d80f5116e027c06f837f07460e7445e88b900d60b3c45985e50a1a098207ac19b1156088c06b88bb10a20674454803911620c8c4ab84c30a9a098416788b281c3127424c8851033a22a401c88b1033622ac07f80bb06fe035c45d80df045a07040f481a1020622dc2208443087e0c8c22d88bf12ae03d445e83a10986131445c850f0a96141403582db037605cc1ee83db07be092c26f848b0b46038414983ed0661040e45d80df10a200e41d288bf03fe0e7445c806b074622f41bf8851009a149c4f640ff878622ec24e849910a206744548039033622ac00780ff116e015c18b84d7116a07a4192822d12ae081c2a340ff878622ec24e849910a206744548039033622ac220832308b622fc4ab88bd1486130c0f4850f04f2266a07ac1570072255c0ba85070995027e02b809f0179035e0078021117e110445b83970b52027e015831c8137062c01c89e2813309e403588b8812b22b455688a6801b0354006402187522394006c39b0785002e2be88aa800f00bc2d288b70136229c07180e5000e0dfc1c8838f071222fc45e88b907fe07dc1a640078042009c007800d117a002c04c88bf074e02f447285a5116e242404c88bf001a22f442888a5012a013c081800b013e03fc06b80068133002c00688bd0042026c45380f5115e265c45d85a5116e0264455809f012a117207ac5a5116e0264455800d117a002c0108027143e214447888ba8017040c04c88ab0b4a22dc4528095020e03d409988bf0882002c4598207041a22bc4568905096622ec289855715660b5c45c899d116903d605d8103013222ac00688bd0b4a22dc45280d90126037c07888bb115e16e4104820301ea22fc45684ef08820aca099c103013222ac452809501b2085410788b3115a04d41338a18820f040c04c88ab001a22f404d88a7114a025406c83ff117201ac0838133117e08544598135142104ce083809b114e003445e83ff11720fac08180991156169445b88a5012a1104005854f1166113c10688ac820f02ec081800d117a229406c809301be03c445d88af0b72082410180f5117e22b42748551020d040e04c88ab001a22f42d288b7001e040c06f80f1013e22ec45780bb0b720824101841f117e22b422085d90b6a041a081c5a5116e229404c88ab001a22f404d88a7012a00840138133026a22cc2508851117e040c50f88bb1212146a081c0a70176269415d81030bd504ce04c88ab0b4a22dc09988b3031a081c1068215115e22b445f806902b619da0c6c1f901fe063445f41f9813222ac0fc825f026622cc2d288b7001a22f410280991156026c45388a5009e025401685d70b6222b40ab828d03b62a244548aa103820b1c29188ae840b11044e741f9826622cc00688bd03f2273a099c5a5116e229404c88ab009e0254133813303f222fc07f89ef098e1434102830909ee2142102c095013212f445541f9813222ac2d288b7012a110425e818d8b4a22dc04c818d115504ce04c88ab0b4a22dc0998069115a083c45f818d88821b12099c09911562294027809513de143409988bf041e1582099c5a5116e0254220818c820f026c45385a5116e0fac1ff851f1171026604c820b115a01a404a8205115e03c4452804f042222cc09a84dd0aca084c45f80bb001a22f404d88a70b4a22dc0d689a511720fac28f40d7826a272204cc851114a003445e809f012a03640168133020e04d445984a1117e035c2d28099116d06b61cf86b68267003445e809b114e003c03588b9073e0ffc20f41078b92097c0ca40d7801a22f40108027143e22ea04fc021004e003c05f80df017a0e6445d400d81ae027c12f802d001a22ac073c2110329027e00688ab01ae229409b85a5116e0f7c04d88a701ca038c04a80d9013e27cc034806b115a22e414685ef08c6124206bc00d1156027c45985a5116e036445284b7035a27dc00688ab026e026c45380e3009e00b40fc88ad041609b40ca400d81ae22bc2d288b7020e22fc2208133114a039c00641338b4a22dc45280d90406081c45688b304ce) (ReplayFast.packedGroup 6 0x16b44b6404f827a0b3c103866d0589010647488d9007a019448089cd0492030c020815f04322a644de820f128602dc0f6896d12fe04d4133804f123e045406d89db13d1013e474890101b601644e6810d0b920e341c9821c80832364474810f12aa0714474803d01861344040834f049203ac08a891f00b227342dd80e304b2127409d810d005e006c480804f043625d411181ef026e25f41ff897b00820bfc4b84223871e0e2410ec97d07fe25ea10dc02f05ca2924515410f898e21b444840eb838a030c474803d1202036c51640b180b201143b1409191b6043c058840b03921dca02cc2a904b208f412e8113139a23a41248891009a00dc48080db01d6138427284c900b2017c43680910182193c4af88d91542065c0368955128617cc16a8aba842f0a9c0bd825c80fb036c061803d01d6138427184e709a201f40e289550432196c4a18a4d12d907be03481ef13dd038621182b901c108564dc8559064d08462128666841712ac3d94209827a02fa102c0f90796080e1f8828284031cd437480e90ed507e635a89ca83ef15bc156829a83b70abc14141d38f4a1be4074873883a32b1412940df81be101a087c0e3021d041619a832681eb03d408241c98672190a0dec0c3043506e61c4843a83570d4416c400988e600220c7c0350d210636032863a831709041374189883a1cf20c3c0cd14b10236066808c82eb04bc330417393ee14344bc8a4c82cb011c16f836505fd05861f28974820b0414239862082bb1d84254876882b70d9c1a441338266183a0abc1930901053e23986da8273256417985750ab62642099cabf0ae904c607483d8820f10cc2968106825b042405e841d0cd5042620d8a3e820f08cc129410381ce067a07fc0e1094d03d6237862081e70adc070890681e30a6435340ef84861fac17a880681c30b4c34c84a481bf042408781430801035e1088a3881a3011c51840bf8b8a129a04fc13d02a6029c162409d814202ac0a9409b834e24aa04cc4530a820a0204bc2f5077a0d7a04ac2e70631018635e875480bb00c40db81bd041e220a01dc2a104b9008e153817b14950086039839f1549003e1198171050e069c1ad811504a5002e07486b507b1002620589ba800f0dec002c0d10115000e10a8aa88003000401080d3115e07cc45981ef115a07d445f81f1115602744528003116e001426189e701e5001601088e510a2034c4578003116e0c8c4f04003800207cc45981ef115a07c445580210152264c13589b08003008400089d711c9000600088a5026e22f4005803b000622dc01088e510a208744e74003914a04dc54788bc8003002c00288ab0002229401080bf10a201344f6800300721724454825f00c100064528021017e029c4288007001e01a40358067012e000400488ad1172229c02c8165051a130c0ed85ef0222139c23883f913be09a45074005914a008c4548157000a130c2a68637030d008e0058023000a02542614005804202fc428805900ba000400240958a9a139c4528021000e053c458843d145e0252011c03b115e002c452802110a2008c0028137117a239402e84cd0a92026445b88f1139d026601088a511ca04dc45e812f114e002c05180a110a2001c52b8099013622d4243856a8137012416e81610065026601088a511ca04dc45e8851064a115445a405d804222944728137117a02fc42882290a2222d44848455116d001601d88af114a008405f80a910a201342af89ef13da18b4261850d000a14440c48309062a22da011c8a5004202fc428806900ce025c45688a70d2a03ba005c021017e214445288b3026a002c011885100ba00e4454806182ba0084053819480bb2294459813510a2013401080bf13da22cc45280010012017426184e70401017601080bf00b22142011c8a5116604d401080bf01462144003825f004622ac02e806900d6002445688b902ca018445a85f7037222a2030c05d0012229409a802111ca097c45284b110a2130c148405d914a04d4428825f007612e4457403b81a60082011c8a5116604d401080bf0afa2142010c03b116e008c01083a30e6d008601d88b7004222ac01188a5026a22cc0078057152e22b402e84c30a9a10f4458405d80ba22ec01d88b710a20a44096403b807622ec02ec023114a04dc4ca88bc8047008c01088ab10a222940e488b08077008c01088ab03e2214407888f106460e0c45f803b115a2294030809900b9018609a809b116500ee01088ab10a2008c47888bf007622cc03088a5013704dc4f24061804222ac034838310a20c8c01181f101e20176026806080770084455806907062144191802303e203c402683b900c10086011821710a2026c10988bf004222ec01d821d116d00ee010805d1175008604d820b115a08444598213117e008c01088b705ca027c45c40218136082c4568069042222cc10988bf03da008c0788851009a0e4401d8021117204e416f8361133a113417f81310092136c45485170355027e0788217089e066445882c90a2900ee04d82111166082c45681ed0046214445a803b064203c4428819900b622c445484cb0592070c2e6409b80aa003c04d88bb13f622e4010c09b117600844d188bc8043026c45d8023004222fc29381f501e221440268a5f098606644e1409b80ba22dc011821710a208741ab88be80bb)))) (q (q (q (ReplayFast.packedGroup 6 0x11442c889c505ce1cec25742e790261e94216881485b326fc2518aa309020e6c08380410842230c44942bd8e221c1c47f870282bb05742f882bd0542054412c89d304ba08bc0b782dd00820b5c16c42dd9346003425142d98f2e20d4427884d1046125c21282f7079210c216bc3b3105a206c42182c985ee266430742bd8ff212a440042b9951e0bba15bc6d101d908561d6813884270bcc10a41e984261292038c07100da07a2042c085017903ae38d80ea8567109c218411f8e2e1f2c3e3809b0f3101e603c811e8393102c0e4410d80ce0432025c49300950abe17b877a854f08e4518817f135503ae07587c084130824253429f82fe00ea14dc39912e50a66118876e85271eb420a87a8851f1c2c3968843106e231c420408181020962143c9c102fe07e2128c0e904a10a0e1198126850302a405c815282db05b423440d186e603441bc427f88460e9c47a426d84da281213cc3c901d21302139c17f14f1080e1e6820284e3107c05f410b856e0a6421188f5021612d208cc11907e509b607c852884c716442c68292844f098411384a484c3051448782c4844f128414b80b70ab9087e10f82270179094e05389a084970b3c027412b92ce04aa115c2a501c108a625189bf017e02e42404107820e03cc11442218456088200bc017131d030e00b80c281e7005c079404f802e013a120c017051d04b600b812c81ff005c07f4021802e0082001c0170005088600b8a1c8437005c1104219802e0af2103c0170be907e600b87cc83ef005c3de4147802e051a0f7c0170ee507ae00b85f283b3005c55341d1802e16aa0e1c01714b904ce00b89a8817b005c05e4033802e00ca084c133138d041e10381c303b2102c0f582290ad207bc0e887fd0dfa1c7c0848801084e07dc083874883ef005c20585690e3e20040d38671054217ec07f8779055a08d4140821b0fdd042623781090fde23740fc87ff07921d24178842509261eda0e8c1c303b208a40f781eb03a212a40fb41f988de0cf42058921078907de20585690e3a1bec0fc87f903ee109c15081070e8d07e623788dd0fee1d1c212810683df005c0e181d90452102c2b481eb054a08640fc86710ffa1c7c40080ff05721de43f782350792125c0f787190e91086e1e484970b9507e60e181d9081608a42b48219054a07ac0e884a903ef005c332871d0ff2109c0d380ff055a0ae43bb8235013211e43fb41ef884e0f2424b84bb138216440b78ac683b3081c0ec821b03de07dc3f741ef85f21afc2ba859703de03b43ff41f789521fb20f5c2410f3d07760df868b041a12920e1c207045207740e187f30f3e1ff41e581eb0e3e090c3f787fb0ef2105424b81f70e921c6440082190dfa03e410280e9097e098c0fc4219854a103c51441f7802e1e7c33887f3054203fc1568205029a1bf20f5c0170ce20a8c03d86fd0ff61fbc07f8415055a0ae41028778838708a40f582410386090c0fb821884870ae40a4855c83ef07440a681f7046a092c12180e90952272c38e857902e21b52125c4a90e8d070e11481eb04820a842fd807703a2053410c801701fe0ab41e581f70496090c1028413094611f40e1424b846a12a437d87ed0ff2125c07c84270b4214fc14141f789521dda0f5c22903ba090410b821900f60a8c12180f90952005c3a381eb0cca272c0fb80fe848712a437d424189521e720acc159158d08a610e87bb095a1fea0acc1590b35088e1e488fc81c3005c070421d895612a43dc410782e203a408341dd83ba086e3f384a90fc907760ee87f3043312a43f841dd83b20774103c7eb09521fa20eec2f9040e07743ff420790d615d42cb81ef81da12a43fb41dd84e603b20e1c017038507663fe81d189521fd20e5c29f0d95071e0b881a48267005c17440dd802e05e42f9842b01b9047e00b82ed14ee06c4061405586422532025c4290c21005e00b804b0826129c167811f0952005c34786270096104c251847711a201540cf86d902de1b4c24a8425150a16442b6844506121aba08bc1a70b1d02d61848479114102ce17b80a3884a04ca02bc0570ae9024e049805a80af109455f4025822e03e414d84f8802f071c00b869b004a12ac33740258166193a00bc1cb0c4a185431180b50146015c01280170c320c0430b83c306161b1a0e5c8d1070e12ac0e3c6510952047a007c5910b3614f42908531001d03ce14c82b7124e03ca0e2c499032d070e0a8898e83532a8c54784a2832f1194235820f0cb9057e20983e882b314840e5413b8faa1f7420a87d0824f04c407481d0821f238c4c58355130d0436032806b119103ae1e687c281bb1244061c3d1079e00ca058c29d036a170a040c1410516236a03ec0a501720f0a02cc03d0186071406e811514590106020805904ba05ec058405980fa257c020890100b2273415382a103ba049c4948a79003622442dd891f0102027c4b6408189aa130c50080c70ce6250c10c895502b2070c0d4407d808201b402c89cd03b2097453c82a70542049c00b896b009f129434c84a6808301644e688e911b20104494825d04b629e415382a1047a08ec2dd891f022a013c4af895b12aa071c36f86e10dc60abc4b5896c809f23a446c8059139a010412d823d0b76247c08a848f04ba0a9c480824900f901060bd88e912022734020895f1542065c4aa8943009e) (ReplayFast.packedGroup 6 0x1e255878703b61e92002c005046e008c01a89d314f2126c24e817f12a228c40038058800b001401a803b008207240d1805d02f205fc061842f03de124202ec03b000a0274020c2270451001601a80050046017411b846f04e60104518849d12d229e402cc199031607aa004c49301b9001601a803b020e001412b8009045e02dc02c80eb053e1f4409d83070fc1016605a8477095612b44248793103a0a3c21284950e7627d2002c035008200d42378005091e123412a8197067a07a2002c035007600140bf825a800b28c402c800503290166045812a800f0bac00380d0806b00d44e880350d8600d4546805880df26fc2404059806a0aa40378475093e05743658949007606a45458059047608f40f38163041101be01a86c3006a2a3401a8a8b0476123424782a900b200ec00f806f011e12642068197016a01cc49c847f028d023e11d848d0552248c04781f703f100d64e6803481bb0c2410740d981ce067a04fc4ad103900d604f80350076085c0d48107003e0eec06c816f033a052c05b80dd087216442cc858d0aee037c08f89b9053e1f4206fc4ab095a0b2c147896481b300d410b82a1020e00ec12d825d091e08f424e80df065602dc06c80dd81de12a40db40d98be2036414f87cb04461f4206cc4ab095a073c3d940b784e212ac2568844813b00ec04e821704b608ec07380b7033e02fc20d825303b102d62518261094900d601a809f94f208dc0cc826e806b06a41dd801f020e0a8410b803b04920274129809f045a052c05a8649026605fc0e28035022e037413b80d90a6a139c52642a180760a04104429f89521f143e780b30fb109c63eb84a90fbd07160bf848d04aa0712116c2170076096c12e848f091a08ec24d80e7032e02dc0cf8343017e119c0ec41e9842e00ec12d825d091a08ec24d80e7032a08b40cf4195814a02a413840e7832a039c0f4429389b227642524209934a0822047c923011d09ee23e846483ef030c0fb411f823e1f2211cc0bb032908b6233822c800b0f1c00283c4840b0a04314412b893a126c19b837c811f08f4095820512a6023c0528110841f109422283030865079e24782d880bb10ac02e81e6822f052c08b803483ef0d1417741c5891e08f40e2405982fe0972020c25d02fe05e402082cf08de290402c8464838b0714039834503ed07160e280de816f02dc052820e840b08e40f7805d0409083e11688fa80df0c54431806e840b12340f781e7867629020e7c81d10961cc40d382fa837b23b44a6890b11e622720dbc2f505ee200a0bdc321126104ce0bd813306420c944c2417b9306225c191898082eb23ac476832111dd058642e8860805f00bc180403b829a00ea0aec40f003d04ce44c831f113501be172806e8207040c43d411784ca02d63a180b50c7e2192020c073067607da01dc041007501be551846c80830104150829f033a0664336806f03ee10ac0bd815105a605e412c89cd091e06a44de8117003e0584520411785420104215806f05de0d0400b4103927e0c8c4a14081855e1df202cc20f036d00d601a813280830a8412e82c7049201040ae827b0a6a139c150819d02f606640bf816f037a0544169808b136e09640818081045e045c02c810705ae20d442688231096213c1e48421060d058616f8300829321dc43c831f10e904ce440887d063e21fa081c27b157a058202ac36f03cd00d601a83250646252a01ac055129d000601b8035000101060208106816b0c94190890c8123040c1694059911621c4443805910c1010604882c70082092413d85350a6e14e429d84e70a4a13241508217037a05d423a80b5033a097205ac29f0542054410b808b058e0924169814904d2273412c89d302c2104403b89d90102123c246823b03de039c08b818d039e0b941fa833f016a02f406281ed0265073e15c8408837b054416e4175853e0a840a8821701160dd403981f70666005a099c133111221bc442805910bd04ce18f83830e8617a444f411790a6215c5178854816b073c3df81bd10b502461638041049209ec29a853909ce132400f80b508160da414f8301054216f41538090816b0a8400f80b506d6127a05ac29f06020b7c15082e1005e16f415380df0123097414f83010056007c0488237042e0a840a8808b02de06741698149055a058416f802b0e7e0bc41508017016a11dc1d3811709520af410282e7052620f421085d0816b1cfc17884a3082608140998479016a21a40ba8872826712a440c81331081081615e820505d1058646a8a09146600020a5c161029614cc44842ed92fe25ec227895485b3123417742cf891a0962020c5fb00810a3e424882f06121fea0a5c3e1063e2232020c9cd0082052c37d870d0de21c04382870f0dee10a423c8493046a0f2418489f48297041c25482bc8083273415082d9008226fc25384a3010211dc5518481015e24e4083829f042e07dc08bc25904ba123c117848d02de102417782f1022e04cc14787ae826712bc21b814a822f1c8440b81170f4501064e682d905d20a84037815101fe268c0998041059e120c244896285d31e4c424882f0ff61ecc40e8497046a10a418483c90afe25844fa42d989520b645478413139a0a84083829f00de05440fb80ff002e0ab449c841b04b2123c24682ef05e20816173881f0f2a1ed4102883c85cf)) (q (ReplayFast.packedGroup 6 0x29cc2c186a8816f001415280a9839a1b2a053c7650eae1d4410a874a806f1d4c3ac80370e99001e05b8006814304440a4832502f5026e18c8315006208e2021c0430e19013e0e8804e813312ac42440978dde1bac37681390de5024e2548012811b0b84180407581c6028202ec14100b9017e07483cb01f209b4284816880b711dc22540538e8e1d743af8755009702cc009404381d2004a020c20b0f3500d63d3879d002601043d885750b2e00d43d740418f3a004c30787ae807b010408440378c1e19541084027834e08d424a842908f2026c22380988043012417f401380261c8434980050e9e26243e282a31032089430588170fd2038407882bb0f061db4013816f02fa19240d28021091a054404a8a3104320a6c08b402793121f1400987210d260a8c0708225004e206c0f181b30121009e002874f13121f140098721044a205c07887a30d260a8c070876d103210943f4881d0c160ab423c809903420784513807510060eb404b4021800a1d3c4c487c500261c8440b88190d260a8c0708783092a182c15d87e9103a05340a8881103521c0410c83090042009c40d804b08f2167c06e859309f60934108811d011e217a013c47104f5004e0048783000a1d3c1188819092a1fa440b8171034a109454285910af615b4408830901ba112423b826502be128a000c013128600043144013802624f400a887a8003004c49e887b00020e5c4a18015864a041a009c73f0001004614687d2800323dc49f80011282239c43d80370022004c01e81ba80270044473887b006e004c47b80db0002250449f82db0712014c0358103001a251c0138945026e216400a84e909e205542a88557065e0c4c22682fd08f6134c06380c1126e232c0ea89168023004443d801311ee24fc1ef8945008626540814043827e239c01b8001128224fc16d83890086250c064805b09861334287854b0a920c3c0dc832f011a0eda021c93f000225044d3804307d60db40dc80d511950046473887b006e004c47b80db0002250449f8389127a0c1400889450126250c4d383eb0372158c263805e812704fc000894107120a4406484c3099a23042a5854903560cb4300808d88f20fac4ae8946808702a41cc83c0807b154c2ab89ad099a024c413401391ee004c4a1834f0775004e1a78001128202a41a98351119624f40238187156e02340898129122a004c064887a802704bc47380db127e00044a0801309d227dc27a80a701fa07b41f68945027e070c1d3894703ea07ec49b81d51265004e09783a911ce036c0008941127e0e24029806b10b2251409f887b020600dc02d801301f6130a013c0a91345000605480011196055c1ca836307810006000802705ca0c12013c00111ce009c48a811510f624f402180cf069e04ca013c06511ce23dc06d81ad128a04dc01e820703da0b9449f802707be134c060887a807b23dc0d6894511ce036c000893d128600f4172893e807b0c7c1c1801190b20f7c278855714690006473816511960b9449f813d128600f40628115122a21ec0818001098623dc00881ad128904f61ca813c80ff030403f403d92860314473803d10f6055c4a085b71535055e1728103020d051e1d58106827b0d841df413391ce245408a887b015224f42b38943072a0f0207dc12f09ce13cc2af89e901f607b4158825f04fa0b1449d40cf831e03045224013858e21ec0648067002609a4168893b126e07cc2b84013808e02a40ef8371124a2adc06781d7126e004c49940a98152041a06ac563098e063a054c13d015204cc06a8943064a21ea09ec0d5020504ce18b893c823f0644073410f87960aca076c1a70b9e281205bc2bf09490006000805a814f014c035838913dd029605380a505890286145824680bb0a2c548401189ce143c1ef838f00222162017c13d027e129a00dc01b005d00ae1758346804f24fc1c789448013017405780a100e601b40158027003200a400486c10d9e19a432c86ad06021b5c1e183b306120dd4087868080df01bc251405d801202dc02e81990cf5017613f88f504860174110819f02a201040ab40eb85460382051c0f91369027e0ba816080bb1074211403585ee03b2007c171001d002604f86ab013e0014004803502660534075810705ee02cc3aa87250e0a01743d34035895200d40a680eb020e0bdc05187590e4e1eac383805d82e20a0a01ac73310661ffc09587668013001447a810708ee00d43a788190e4220440b88008806b001401a84a90ea6204c02e8723092605c4107409f823e027c10e84ab09520bdc3e2409f813e04ee17b810682671fdc3af882b0e5e04ae0b882c8823f041c08f84ab053d047e04f811f01da16642bb89b9105e12b43e8411f8fc212b4424409f813e1f2a088c92d125e0c8c0a4410b847e0afc4ea40f78cfe0442010c0211269032e06580c71121003e0078ac681df08cc14c40df84ce037a075c10b0569037e0fe8172818712a43b240b58dba0baa04ec2a50d95023e1d78a0880bb208440983090fd501661318ac6808311fc23e80bc807712a43c3403589522082003c16b03b900164e68005151a00ec01a8005081e0aa4514807b020e06a4491825d04b20a1c0b7848f00820ce40f38a5b05e203dc05b84390b22166429e858d0aee001c08f860f00471f3c25487d0800f001c30784ad12ed) (ReplayFast.packedGroup 6 0x25e15181e2800f004402e8006812711f402b84a281130ca40834087864e041a041c31f020d02061da810680f30c84083406b8646041a034c3b3020d019e1848106800f1014003405d867a001a02bc41b000d012e002861d0601010e0b380e6807b019c083403b847e124201bc2f3020d00462058007802212a400388368063034c0a9402d80ba014a014c029020e00b42548847009620b2016c84f016620d2014c0130952208a010c057137100360798005001a0eec5478107029a007c016814a801b129c2118a9f059a00140108423094e0b3454f84a3001a00a403783a50062041c002814d005b027c021806b075612a40168767006e1d92018c107000a052c010c69f0c3a00840484029820e06a41dd80f3000a01a4021806b075600a40a6801f013e00b405384a9006d00b60048005049a02840cc8117012e080401d80e90f0100a60218107077601ac1d5810703520eec034800902a2007c01e811f01ce00a4016803102ce04b41e9403d8012045c0de803d0f0901ae0d4806b0952203a035c107000a053400f809f00d61bfc3a580e9100901ae03584a90166202a035c4a9100d010e08381a90776010c035880d00962022021c00500a6041c0a6801f0086027a035c10700f20c2403583ad0096211203cc00500a620a417a8211029a166438280130aee04c2035c06b1052084c009406b85ea041410840698776041c0d48067803e052a032c0930f95000e0018a1a80c7000c4f7405d87621dc2020c0e90e8900f61798080807708cc13c803a805705c4565824e802320f4003c02b107612b401e80410126041c2548007002204ac3944041807a041c002875b0d7620543ea872b05ee05c40c285990aee04c4384822b0f1a08c441f873b114500f601587d5000a1d6c35d80eb0f1a08c4083881505ee20fc21284950e7616ca015c093020e12a400880b3107100462548824800f00142548052800700140038011013a001c00285f90006178c0328069005613fa003c4ab095a1b32001c005000e000c033806b00ca00f430485d300820f2c08c403d80120174003809d00c61a0c01e864704ea186a031c68d002603242c08a62807b019c0328a730d0613f430d852b0c090046001809d00ce01942ea80110bf1001e003809d000a17fc2fc4007813a019c032805d000e190453980e909fa15cc5418644800f12b4003805d013a019c032864b007a14bc2808a73002500f613a86050025001e01e8063006a187c14e89030b4e0afc08586c907fa06bc14b800680c700f404e80790492073404e829d0db6018c256861280c7240c1fb86c880bb000c2ed8003018900f6001803d00ba12b42ed405d80ba019c032800500a61a74009405d895a00f2020c0050c0500f6001809d00ce01942ea80050bf214642a18501002329cc3204003813a00f4008800301ea12b4033806b0d66004c33184570cf100f6002803d0005004600180110c8e001401ec1cd0395004600885e3000a019c035806500d217e432089ff0b0e00ae28e82848007018c01e89390056129c2518009014a000a015c02b007a0044020805d094a021c0048082810f063422c85be8107001405a818d02b616fa02ec02b002200f402084a1001201a4033891d01ae244c36282e508822462020c9390526118425281450cb60fec20f402b807a24e402083ff02862a4407b802b081e04845144041894e26fc0a08009058900f60028011007a010402e8011000a019c035806912360a4c1068083039a05b2041c06b00ce01a448d8011010600f202ec011007a019c0358069094a017448d8083863616fa02ec011007a0014020c123024a021a01ec06b00ca01a4469810d052600f425384a506ba0c6c1ac8196807b0194035806911a604340048a88802301ac0328069007a010400880830112234c08684a7094626fc488805d005a039432b81be811324e40418041007a02240c6807b094e0174015408981060044020864d0945020e0088041007a019c03280690106050c0a2810d118a19342524083808200f4041839f083d020e20f806500d601a446983a707461b1447088cd0012264a008c0f5007a0194035808300d2234c0d881b5021a004408080410ab9021e0e6849e8107010401e893900c60d2c05881b5031a040410f40418556030201ec2ab000a02a401e800500ce01ac04186b30082004c02989ff0b121462041c087010612b4323408380ce01ac04189fe810f12b43204083810612b42fc40838b16151428c8079895a18aa01ec063016e00f40418087055606240e5807903ae106c14a82c1017900f603182ab010e020c01e808900ce01ac03489491236075c2df403d936606d41228295058600f205bc125055602dc24f409d813a031c0028063019e1824352865f0d1a0f2412086350a3214fc2b987e30d71033e03180c90b16151406a85190482033a06ac0c90b0a15cc30385fd0c060f343f1860c819f03242c285730c6218bc1e587e30c710326033806b13fe0fbc34440c7813a1acc35483cd00c6019c035800507e6014c2c585450a32090401a40c18d9602de00281cc813b02dc04e800511f1027600281cd013a0304062c4a90bbd03060338065018a046c06084fc818b03a425486a0818315cc0338065023613e429e851901e618c45418632816f0014033806500a602dc2ed801301d2))) (q (q (ReplayFast.packedGroup 5 0x5401c80d3005e003c0a9401b809e067a00bc00112522244026819b12be032c26a84c3098a152c267801712ea005400d801f119e0d3c01f88d900da011c0b28033011a28c44bd82d505c60e241978043089a064c01d826b037e0a5c176401795460b9404d809512fe25ec13581f514be240409a896c801f2244089801f069e003c03f88d8801f0dc42df400d80060014032875304ea1e1a005c13b0041000e01480f30006002403b80050016233c0c080e70496067a005c0f30006002403b800b049605340018009019a022c00e804501b1002e00680f30006002403b8151014e0dd424e80168007000c1a7800c800700a4013800f01e6000c005806d00e602ac05680af0d461a1431e80a100e208cc04f400b801601e4006400b854603fc1568025004e000c07980eb01de002c00789cb008215bc2bc816f0a7a140c05187a108e6100c33a40258016009c00780f3004a1e92005c2a3004e000c007800b01e6053400281d301d21a8c409880701d603fc03c8787055a03e420a820280530a6c314400f829a003c01387110e060f242f08003027626e42ba856f0b2e061437380eb0dea1ac4389400f8016053400740278952002a007c4a90e0d002e00180f3006a08cc0a680130016002400780e9004a009c09d88410f1e125441483c900ce0f5c2ba856f0b3a15ec1f183e70826099402d84a2804f000c0098005001204c409385750ade16742bd8715004e2114420849510520f240524027800605c4040400f80261c34385813b00421c12005c00f000603cc01a8233029a002c2ee870d0e16071c04081a5054603ac112808502de0242005c0130006017c00582f1027600dc406846f013a01740088093012d003e00780291085003e00780f3006a004c001802701d2009630582ad000600340128078804f000c07980350466004c0a685dd01d61bc4386800d0e16125403c813b021d003e0798035029a003c00980030e162114396884301d2210423c842901da0024013878e801f000c0148081034e05c4007815900b2121438740818026000c37280e90e5e04ec15b40038006001406180528007001402984a9000a014c3a9813b0eb20f241ea85750b3a156c2cb87670926019c2128697010e02242228449086a105c20c8081007207fc00140a786fa0dd424d80179272005a04bc921077501ae05f806b03ca219a042c225036605dc04b4071854611cc038821b01090296041806709060f9c132844a810726e42ac8067010d01e6008856880d71654433401580f20054446806b12dd00560418015111d0286239801106f1027e0b78040813b004402e837280f325c4448807912e9) (ReplayFast.packedGroup 4 0x5c0a3877e800f129c0028015000e00fc03780f5006d001e008846f001e017400388cf00ea034200ac003001600141d4801c800706a400183bb0079000e00181a9003e019c447802f000a0d3c07a8039006a00dc01880150386233c46b80e7011e067c0e08180800700bc0d480330006265402b8015119e012c07380190092006a00fc00b095a0262005c023001600a4254801e8017009c005802109520092009c06900261e24005878e802f1e4c13a80168077008c01d878a807f00cc05c806e807709d43ac4003800601aa018c003006100e60018204806f000c14040358006094a019c003017d00a600187d88047000c011402780060192012c0030fbd008600187d6803f000c3f0401780061f72000c017000a000400ec4ad0012014c00982750f221e3c3c4813b0105005e00180650046005c25487d9010604ec3eb40178006019401183c9001200143a087750fc208c424b87df084a04ec2d9400f88de0272000c009002e0004007800511220c5400a801f0cfa233c3ed8181069e1b740e0814f011e0dbc46c4017833a003a000c00306fe02e405d800f000a257c000896d058a06a400a801f119e060433e814f05120152000c0cb002e00040f88051003a018c06f8900803b04d448040178332003e00181a91252005c0c18891033e)) (q (ReplayFast.packedGroup 2 0xc00f800b028e01a4003800500c21e2c4098831101608c4212802b02761c9c128807b0e0d001e002803b00d2004a001c01f00160014249806700060054000800f002601a400c800d000e104c0084013800a014c00b8275002500660028069082a0034008c69702761d9413a8794801f001401682750026) (ReplayFast.packedGroup 1 0x12000c000807d000a26540194005800600041dd80f50071000e001800b12ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16103 : (runProg 6 (evenMask 217) (s16103,get4 s16103 0) p16103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3946 := (m.poolC true [47] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h108 h120 h124 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u80 (R u76 Z579 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z585 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z590 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z591 76) 80) 108)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have good : Claims4 f s16103 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5702 u100 100) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u7 Z1149 7),(R Z2342 u125 125),(R Z4274 u106 106)⟩,⟨⟨Z270,(R Z6813 u68 68),Z270,Z270⟩,(R (R Z1469 u30 30) u61 61),(R (R Z2874 u115 115) u120 120),(R Z4532 u114 114)⟩,⟨⟨Z628,(R (R Z7252 u75 75) u92 92),Z628,Z628⟩,(R (R (R Z1762 u100 100) u106 106) u114 114),Z3456,(R (R Z5014 u106 106) u112 112)⟩,⟨⟨(R Z915 u114 114),Z7769,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u7 Z1981 7),Z3733,(R (R Z5464 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z5780 u106 106) u115 115) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1210,(R u64 Z2462 64),(R Z4344 u112 112)⟩,⟨⟨(R u71 Z318 71),(R Z6868 u68 68),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u126 Z1539 126),(R u127 Z3257 127),(R (R Z4579 u106 106) u120 120)⟩,⟨⟨(R u80 Z681 80),(R Z7359 u92 92),(R u80 Z681 80),(R u80 Z681 80)⟩,Z1822,Z3534,(R (R Z5270 u106 106) u112 112)⟩,⟨Z1023,(R u71 Z2019 71),Z3787,(R Z5539 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5838 u112 112) u114 114) u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1277 121),Z2632,(R Z4431 u106 106)⟩,⟨⟨(R u7 Z335 7),(R Z6909 u75 75),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u127 Z1594 127),Z3337,(R (R Z4652 u112 112) u114 114)⟩,⟨⟨(R u71 Z745 71),(R Z7591 u92 92),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1909,Z3594,(R Z5349 u120 120)⟩,⟨Z1076,(R (R Z2080 u112 112) u120 120),Z3861,(R (R Z5608 u106 106) u107 107)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z6743 u68 68) u74 74),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,Z1346,Z2761,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨Z410,Z7016,Z410,Z410⟩,(R u65 Z1694 65),Z3412,Z4923⟩,⟨⟨(R u65 Z845 65),(R Z7694 u92 92),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1951,Z3663,(R Z5399 u112 112)⟩,⟨Z1123,Z2209,(R Z4112 u120 120),(R (R Z5644 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5718 u107 107) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u71 Z1165 71),(R Z2347 u125 125),Z4283⟩,⟨⟨Z293,(R Z6832 u68 68),Z293,Z293⟩,Z1484,(R u64 Z2898 64),(R (R Z4555 u106 106) u107 107)⟩,⟨⟨Z646,(R Z7265 u75 75),Z646,Z646⟩,Z1773,Z3498,(R Z5033 u120 120)⟩,⟨⟨(R Z940 u20 20),Z7809,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1990 7),Z3739,(R (R Z5474 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5796 u107 107) u112 112) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1222,(R u57 Z2518 57),(R Z4360 u120 120)⟩,⟨⟨(R u71 Z322 71),(R Z6887 u74 74),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u126 Z1545 126),(R u64 (R u62 Z3278 62) 64),(R (R Z4595 u107 107) u112 112)⟩,⟨⟨(R u80 Z693 80),(R Z7526 u92 92),(R u80 Z693 80),(R u80 Z693 80)⟩,(R (R Z1842 u44 44) u52 52),Z3563,(R Z5285 u112 112)⟩,⟨Z1044,Z2030,Z3806,(R (R Z5553 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5844 u112 112) u115 115) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1288,(R Z2637 u52 52),(R Z4442 u112 112)⟩,⟨⟨(R u7 Z341 7),Z6926,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1611,Z3355,(R Z4659 u112 112)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z7600,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,Z1920,Z3613,(R (R Z5360 u100 100) u120 120)⟩,⟨Z1088,(R u57 Z2086 57),Z3881,(R Z5613 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6763 u68 68) u75 75),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1363,(R Z2769 u125 125),(R (R Z4492 u100 100) u114 114)⟩,⟨⟨Z459,(R (R Z7132 u74 74) u92 92),Z459,Z459⟩,(R u65 Z1701 65),Z3424,Z4952⟩,⟨⟨(R u65 Z853 65),Z7713,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1961,Z3689,(R Z5412 u120 120)⟩,⟨Z1127,(R Z2214 u44 44),Z4224,(R (R (R Z5665 u100 100) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1172 71),(R (R Z2396 u106 106) u112 112),(R Z4303 u120 120)⟩,⟨⟨(R u7 Z302 7),(R (R Z6843 u68 68) u92 92),(R u7 Z302 7),(R u7 Z302 7)⟩,(R Z1495 u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z651,(R Z7286 u75 75),Z651,Z651⟩,Z1790,Z3505,(R (R Z5044 u114 114) u120 120)⟩,⟨(R u84 Z944 84),(R u7 Z1996 7),Z3775,(R (R Z5489 u112 112) u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5804 u107 107) u114 114) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1239 57),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4383 u106 106)⟩,⟨⟨(R u71 Z327 71),(R (R Z6891 u74 74) u92 92),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1564,Z3317,(R (R Z4612 u107 107) u120 120)⟩,⟨⟨(R u7 Z719 7),Z7547,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1897,Z3570,(R (R Z5295 u112 112) u120 120)⟩,⟨Z1054,Z2044,Z3830,(R (R Z5567 u112 112) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z6713 u68 68) u74 74),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1311 u30 30) u58 58),(R (R Z2740 u54 54) u61 61),(R Z4458 u120 120)⟩,⟨⟨(R u71 Z364 71),Z6974,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u80 Z1646 80),Z3375,(R Z4679 u114 114)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z7624,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,Z1925,Z3645,(R (R Z5376 u106 106) u114 114)⟩,⟨Z1103,(R u121 Z2128 121),Z4056,(R (R Z5622 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6774 u68 68),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R Z1392 u75 75) u92 92) u123 123),(R u126 Z2807 126),(R (R Z4504 u100 100) u120 120)⟩,⟨⟨(R Z515 u12 12),(R Z7158 u74 74),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1712,Z3430,(R Z4959 u112 112)⟩,⟨⟨Z882,(R Z7743 u92 92),Z882,Z882⟩,Z1969,Z3708,Z5435⟩,⟨(R u7 Z1135 7),(R (R Z2318 u46 46) u61 61),(R Z4243 u120 120),(R (R Z5680 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5769 u106 106) u112 112) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1197,Z2408,(R Z4334 u107 107)⟩,⟨⟨(R u7 Z309 7),(R Z6849 u68 68),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u126 Z1530 126),(R u126 Z3207 126),(R (R Z4570 u106 106) u115 115)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z7336,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,(R (R (R Z1815 u100 100) u107 107) u115 115),Z3527,(R Z5240 u112 112)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u71 Z2012 71),Z3782,(R Z5511 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5818 u112 112) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1268 121),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4399 u114 114)⟩,⟨⟨(R u71 Z331 71),(R Z6895 u74 74),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u127 Z1586 127),Z3322,(R Z4627 u114 114)⟩,⟨⟨(R u7 Z725 7),Z7585,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1902,Z3585,(R Z5337 u120 120)⟩,⟨Z1072,Z2055,Z3839,(R (R Z5591 u100 100) u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z6721 u68 68) u92 92),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2748,(R (R Z4476 u100 100) u106 106)⟩,⟨⟨Z387,(R Z6996 u92 92),Z387,Z387⟩,(R u1 Z1666 1),Z3386,(R (R Z4698 u115 115) u120 120)⟩,⟨⟨(R u1 Z817 1),Z7662,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1945 u46 46) u54 54),Z3653,(R (R Z5387 u107 107) u120 120)⟩,⟨Z1114,(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z4084 u106 106),(R (R Z5633 u112 112) u115 115)⟩⟩,⟨⟨⟨Z266,(R Z6801 u68 68),Z266,Z266⟩,(R (R (R Z1419 u12 12) u20 20) u60 60),Z2826,(R Z4527 u112 112)⟩,⟨⟨Z609,(R Z7222 u75 75),Z609,Z609⟩,Z1729,Z3451,(R Z4976 u120 120)⟩,⟨⟨(R u84 Z892 84),(R Z7753 u92 92),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1974,Z3715,(R (R Z5451 u100 100) u120 120)⟩,⟨(R u7 Z1143 7),Z2330,Z4263,(R (R Z5689 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5710 u106 106) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1158 71),(R Z2344 u125 125),(R Z4275 u106 106)⟩,⟨⟨Z287,(R Z6815 u68 68),Z287,Z287⟩,(R (R Z1470 u30 30) u61 61),(R u64 Z2886 64),(R Z4543 u120 120)⟩,⟨⟨Z632,(R (R Z7254 u75 75) u92 92),Z632,Z632⟩,(R (R (R Z1764 u100 100) u106 106) u114 114),Z3458,(R (R Z5018 u106 106) u120 120)⟩,⟨⟨Z917,Z7771,Z917,Z917⟩,(R u7 Z1984 7),Z3735,(R (R Z5466 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5783 u106 106) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1213 84),Z2507,(R Z4346 u114 114)⟩,⟨⟨(R u71 Z319 71),(R Z6875 u68 68),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u126 Z1541 126),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z4580 u106 106) u120 120)⟩,⟨⟨Z686,Z7372,Z686,Z686⟩,Z1825,Z3545,(R (R Z5274 u106 106) u120 120)⟩,⟨Z1025,(R u71 Z2021 71),Z3789,(R (R Z5544 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5839 u112 112) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1279 121),Z2633,(R Z4434 u107 107)⟩,⟨⟨(R u7 Z337 7),(R Z6914 u75 75),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u127 Z1595 127),Z3351,(R (R Z4654 u112 112) u115 115)⟩,⟨⟨(R u71 Z746 71),(R Z7592 u92 92),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1911,Z3595,(R Z5352 u100 100)⟩,⟨Z1077,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3866,(R Z5609 u106 106)⟩⟩,⟨⟨⟨Z194,(R (R Z6756 u68 68) u75 75),Z194,Z194⟩,Z1347,Z2764,(R (R Z4487 u100 100) u112 112)⟩,⟨⟨(R u65 Z430 65),Z7017,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1695 65),Z3415,Z4924⟩,⟨⟨(R u65 Z847 65),(R Z7696 u92 92),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1954,Z3665,(R (R Z5400 u112 112) u120 120)⟩,⟨Z1124,(R Z2210 u44 44),Z4203,(R Z5647 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5722 u107 107) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u71 Z1167 71),(R u126 Z2382 126),(R Z4290 u114 114)⟩,⟨⟨Z294,(R Z6834 u68 68),Z294,Z294⟩,Z1485,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4558 u106 106)⟩,⟨⟨Z647,(R Z7267 u75 75),Z647,Z647⟩,Z1779,Z3500,(R (R Z5036 u112 112) u114 114)⟩,⟨⟨(R Z941 u20 20),Z7818,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u7 Z1992 7),Z3741,(R (R Z5478 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5797 u107 107) u112 112) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 Z1225 84),(R u121 Z2550 121),Z4371⟩,⟨⟨(R u71 Z324 71),(R Z6888 u74 74),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u126 Z1546 126),(R u64 (R u62 Z3279 62) 64),(R (R Z4596 u107 107) u112 112)⟩,⟨⟨(R Z703 u74 74),(R Z7528 u92 92),(R Z703 u74 74),(R Z703 u74 74)⟩,Z1871,Z3566,(R Z5289 u120 120)⟩,⟨Z1046,Z2041,Z3808,(R (R Z5556 u107 107) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5847 u112 112) u120 120),Z88,Z88⟩,Z1290,(R Z2638 u52 52),(R Z4443 u112 112)⟩,⟨⟨(R u7 Z344 7),(R Z6961 u92 92),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u64 Z1624 64),Z3357,(R Z4660 u112 112)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z7605,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,Z1921,Z3620,(R Z5367 u114 114)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u57 Z2089 57),Z3887,(R (R Z5614 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6766 u68 68),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1378,(R Z2770 u125 125),(R (R Z4494 u100 100) u115 115)⟩,⟨⟨(R Z461 u12 12),(R Z7145 u74 74),(R Z461 u12 12),(R Z461 u12 12)⟩,(R u65 Z1703 65),Z3425,Z4955⟩,⟨⟨(R u65 Z854 65),(R Z7734 u92 92),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1962,Z3691,(R Z5421 u106 106)⟩,⟨Z1128,Z2295,(R Z4227 u112 112),(R (R (R Z5669 u100 100) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5758 u106 106) u107 107) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1174 71),Z2401,Z4319⟩,⟨⟨(R u7 Z304 7),(R (R Z6845 u68 68) u92 92),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1496 u125 125),(R u57 Z3032 57),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨Z652,Z7320,Z652,Z652⟩,Z1791,Z3506,(R (R Z5048 u115 115) u120 120)⟩,⟨(R u84 Z948 84),(R u7 Z1997 7),Z3776,(R (R Z5491 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5808 u107 107) u115 115) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u57 Z1242 57),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4387 u107 107)⟩,⟨⟨(R u71 Z328 71),(R Z6892 u74 74),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1574,Z3318,(R Z4623 u112 112)⟩,⟨⟨(R u7 Z720 7),(R Z7568 u92 92),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1898,Z3574,(R (R Z5304 u115 115) u120 120)⟩,⟨Z1056,Z2047,Z3833,(R (R Z5569 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6714 u68 68) u75 75),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2741 u54 54) u61 61),(R Z4470 u100 100)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z6976,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R (R Z1654 u92 92) u128 128),Z3382,(R (R Z4682 u114 114) u120 120)⟩,⟨⟨(R (R u80 Z808 80) u112 112),Z7626,(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,Z1928,Z3647,(R (R Z5379 u106 106) u120 120)⟩,⟨Z1104,(R (R Z2131 u106 106) u107 107),Z4059,Z5628⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6778 u68 68),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1393 u75 75) u123 123),(R u126 Z2818 126),(R Z4514 u106 106)⟩,⟨⟨(R Z518 u12 12),(R Z7185 u75 75),(R Z518 u12 12),(R Z518 u12 12)⟩,Z1723,Z3441,(R Z4961 u115 115)⟩,⟨⟨(R Z885 u20 20),(R Z7747 u92 92),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1971,Z3710,(R Z5436 u112 112)⟩,⟨(R u7 Z1137 7),(R (R Z2320 u46 46) u61 61),(R Z4244 u120 120),(R (R Z5684 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5770 u106 106) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1203 u20 20),(R u127 Z2441 127),Z4339⟩,⟨⟨(R u7 Z312 7),(R Z6851 u68 68),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u126 Z1533 126),(R u126 Z3208 126),(R Z4574 u106 106)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7337,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R (R (R Z1816 u100 100) u107 107) u115 115),Z3530,Z5243⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u71 Z2013 71),Z3783,(R Z5514 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5820 u112 112) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1270 121),Z2625,(R Z4410 u120 120)⟩,⟨⟨(R u71 Z332 71),(R Z6896 u74 74),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u127 Z1588 127),Z3323,(R Z4640 u120 120)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z7588 u92 92),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1903,Z3586,Z5344⟩,⟨Z1073,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3840,(R (R Z5595 u100 100) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6726 u68 68),(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2749,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u1 Z389 1),(R Z6998 u92 92),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u1 Z1672 1),Z3388,(R (R Z4699 u115 115) u120 120)⟩,⟨⟨(R u1 Z823 1),Z7668,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1948 u46 46) u54 54),Z3656,(R Z5394 u120 120)⟩,⟨Z1118,Z2200,(R Z4095 u112 112),(R Z5634 u112 112)⟩⟩,⟨⟨⟨Z267,(R (R Z6808 u68 68) u92 92),Z267,Z267⟩,(R (R (R Z1420 u12 12) u20 20) u60 60),Z2838,(R Z4528 u112 112)⟩,⟨⟨Z620,(R Z7235 u75 75),Z620,Z620⟩,(R (R (R Z1759 u100 100) u106 106) u114 114),Z3452,(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R u84 Z901 84),(R Z7754 u92 92),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1975,Z3716,(R Z5454 u106 106)⟩,⟨(R u7 Z1145 7),Z2332,(R Z4266 u100 100),(R (R (R Z5690 u100 100) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5711 u106 106) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1161 71),(R Z2345 u125 125),(R Z4278 u107 107)⟩,⟨⟨Z289,(R Z6822 u68 68),Z289,Z289⟩,(R (R Z1471 u30 30) u61 61),(R u64 Z2887 64),(R Z4544 u120 120)⟩,⟨⟨Z635,(R (R Z7256 u75 75) u92 92),Z635,Z635⟩,Z1767,Z3489,(R (R Z5022 u107 107) u112 112)⟩,⟨⟨Z932,Z7777,Z932,Z932⟩,(R u7 Z1986 7),Z3737,(R (R Z5468 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5789 u107 107) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z1219 84),(R u57 Z2509 57),(R Z4350 u115 115)⟩,⟨⟨(R u71 Z320 71),(R (R Z6884 u74 74) u75 75),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u126 Z1542 126),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z4591 u107 107)⟩,⟨⟨Z687,(R Z7491 u92 92),Z687,Z687⟩,Z1831,Z3547,(R (R Z5278 u107 107) u112 112)⟩,⟨Z1028,(R u71 Z2022 71),Z3801,(R (R Z5548 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5840 u112 112) u114 114) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1280 121),(R Z2634 u52 52),(R Z4435 u107 107)⟩,⟨⟨(R u7 Z338 7),Z6920,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1600,Z3352,(R (R Z4655 u112 112) u115 115)⟩,⟨⟨(R u71 Z751 71),(R Z7594 u92 92),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1914,Z3596,(R (R Z5354 u100 100) u107 107)⟩,⟨Z1079,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3868,(R (R Z5610 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6757 u68 68) u75 75),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1349,(R Z2766 u125 125),(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R u65 Z431 65),Z7026,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1698 65),Z3417,(R Z4930 u112 112)⟩,⟨⟨(R u65 Z849 65),Z7705,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1957,Z3670,(R (R Z5405 u114 114) u120 120)⟩,⟨Z1125,(R Z2212 u44 44),(R Z4207 u100 100),(R (R Z5656 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5732 u112 112) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u71 Z1169 71),(R u126 Z2384 126),(R Z4291 u114 114)⟩,⟨⟨Z295,(R (R Z6840 u68 68) u92 92),Z295,Z295⟩,Z1487,(R u121 Z2962 121),(R Z4559 u106 106)⟩,⟨⟨Z649,(R Z7273 u75 75),Z649,Z649⟩,Z1787,Z3501,(R (R Z5037 u112 112) u115 115)⟩,⟨⟨(R Z942 u20 20),Z7824,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u7 Z1993 7),Z3756,(R Z5485 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5798 u107 107) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1232 u120 120),(R u121 Z2551 121),(R Z4374 u100 100)⟩,⟨⟨(R u71 Z325 71),(R Z6889 u74 74),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1553,(R u64 (R u62 Z3280 62) 64),(R (R Z4600 u107 107) u114 114)⟩,⟨⟨Z705,Z7539,Z705,Z705⟩,Z1893,Z3568,(R (R Z5292 u112 112) u114 114)⟩,⟨Z1049,Z2042,Z3809,(R Z5560 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5857 u114 114) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1302,Z2719,(R Z4447 u114 114)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z6965,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u80 Z1635 80),Z3359,(R (R Z4663 u112 112) u120 120)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z7607,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,Z1923,Z3642,(R Z5370 u120 120)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u57 Z2095 57),(R Z3927 u100 100),(R Z5617 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z6769 u68 68) u92 92),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R (R Z1390 u75 75) u92 92) u123 123),(R Z2771 u125 125),(R Z4498 u100 100)⟩,⟨⟨Z512,(R Z7147 u74 74),Z512,Z512⟩,(R u65 Z1704 65),Z3427,(R Z4956 u106 106)⟩,⟨⟨(R u65 Z856 65),(R Z7736 u92 92),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1963,Z3696,(R Z5424 u112 112)⟩,⟨Z1129,Z2310,(R Z4228 u112 112),(R (R (R Z5673 u100 100) u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5765 u106 106) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1175 71),Z2402,(R Z4322 u100 100)⟩,⟨⟨(R u7 Z305 7),(R (R Z6847 u68 68) u92 92),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1497 u125 125),(R u57 Z3033 57),(R (R Z4566 u106 106) u114 114)⟩,⟨⟨Z657,(R Z7322 u92 92),Z657,Z657⟩,(R (R Z1813 u100 100) u107 107),Z3517,(R Z5215 u112 112)⟩,⟨(R Z969 u115 115),(R u71 Z2007 71),Z3778,(R (R Z5496 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5811 u107 107) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1248 57),(R (R Z2584 u52 52) u58 58),Z4391⟩,⟨⟨(R u71 Z329 71),(R Z6893 u74 74),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1580,Z3319,(R Z4624 u112 112)⟩,⟨⟨(R u7 Z722 7),Z7575,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1899,Z3581,Z5313⟩,⟨Z1058,Z2048,Z3835,(R (R Z5574 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6715 u68 68),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1319,(R (R Z2743 u54 54) u61 61),(R Z4471 u100 100)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z6987,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1659,Z3384,(R (R Z4683 u114 114) u120 120)⟩,⟨⟨Z811,(R Z7647 u92 92),Z811,Z811⟩,Z1931,Z3649,(R (R Z5383 u107 107) u112 112)⟩,⟨Z1105,(R (R (R Z2157 u44 44) u46 46) u58 58),Z4071,(R Z5629 u120 120)⟩⟩,⟨⟨⟨Z247,(R Z6798 u68 68),Z247,Z247⟩,Z1395,(R (R Z2821 u114 114) u120 120),(R Z4515 u106 106)⟩,⟨⟨Z519,(R Z7212 u75 75),Z519,Z519⟩,Z1724,Z3443,(R Z4963 u120 120)⟩,⟨⟨(R Z887 u20 20),(R Z7749 u92 92),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1972,Z3712,(R Z5440 u120 120)⟩,⟨(R u7 Z1139 7),Z2323,Z4254,(R (R (R Z5687 u100 100) u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5771 u106 106) u112 112) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1207 u20 20),(R u127 Z2443 127),(R Z4342 u112 112)⟩,⟨⟨(R u7 Z314 7),(R Z6858 u68 68),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u126 Z1535 126),(R u126 Z3209 126),(R Z4575 u106 106)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z7342,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,(R (R Z1817 u107 107) u115 115),Z3531,(R (R Z5251 u100 100) u112 112)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u71 Z2016 71),Z3784,(R (R Z5525 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5825 u114 114) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1271 121),Z2626,(R Z4412 u120 120)⟩,⟨⟨(R u71 Z333 71),(R Z6898 u74 74),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u127 Z1589 127),Z3326,(R (R Z4650 u112 112) u114 114)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z7589 u92 92),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1905,Z3589,(R Z5345 u112 112)⟩,⟨Z1074,(R (R Z2078 u100 100) u112 112),Z3841,Z5600⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6740 u68 68) u74 74),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2757,(R Z4482 u100 100)⟩,⟨⟨(R u1 Z392 1),Z7010,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u65 Z1689 65),Z3390,(R Z4711 u120 120)⟩,⟨⟨(R u65 Z840 65),(R Z7690 u92 92),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1949 u46 46) u54 54),Z3658,(R (R Z5397 u112 112) u114 114)⟩,⟨Z1119,Z2202,(R Z4096 u112 112),(R (R Z5635 u112 112) u120 120)⟩⟩,⟨⟨⟨Z268,(R Z6810 u68 68),Z268,Z268⟩,Z1447,(R u127 Z2865 127),(R Z4530 u114 114)⟩,⟨⟨Z621,(R Z7245 u75 75),Z621,Z621⟩,(R (R Z1760 u100 100) u106 106),Z3454,(R (R Z4999 u100 100) u120 120)⟩,⟨⟨(R u84 Z902 84),(R Z7760 u92 92),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1976,Z3718,(R Z5458 u114 114)⟩,⟨(R u7 Z1146 7),Z2334,(R Z4267 u100 100),(R (R (R Z5695 u100 100) u114 114) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5714 u106 106) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1163 71),(R Z2346 u125 125),(R Z4279 u107 107)⟩,⟨⟨Z290,(R Z6824 u68 68),Z290,Z290⟩,(R (R Z1472 u30 30) u61 61),Z2888,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z644,(R Z7260 u75 75),Z644,Z644⟩,Z1770,Z3495,(R (R Z5026 u107 107) u120 120)⟩,⟨⟨(R Z938 u20 20),Z7798,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u7 Z1987 7),Z3738,(R (R Z5470 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5793 u107 107) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u84 Z1220 84),(R u57 Z2512 57),(R Z4358 u120 120)⟩,⟨⟨(R u71 Z321 71),(R Z6885 u74 74),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u126 Z1544 126),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R u80 Z692 80),Z7498,(R u80 Z692 80),(R u80 Z692 80)⟩,(R (R Z1839 u44 44) u52 52),Z3550,(R (R Z5282 u107 107) u120 120)⟩,⟨Z1032,(R u71 Z2023 71),Z3805,(R (R Z5552 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5843 u112 112) u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1282,(R Z2635 u52 52),Z4439⟩,⟨⟨(R u7 Z340 7),Z6924,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1606,Z3353,(R (R Z4656 u112 112) u115 115)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z7596 u92 92),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,Z1919,Z3606,(R (R Z5356 u100 100) u112 112)⟩,⟨Z1082,Z2083,Z3875,(R (R Z5612 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6759 u68 68) u75 75),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1358,(R Z2767 u125 125),(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R (R Z436 u74 74) u75 75),(R (R Z7097 u74 74) u92 92),(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,(R u65 Z1700 65),Z3422,(R Z4934 u120 120)⟩,⟨⟨(R u65 Z851 65),Z7707,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1960,Z3677,(R (R Z5409 u115 115) u120 120)⟩,⟨Z1126,(R Z2213 u44 44),(R Z4216 u106 106),(R (R Z5660 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5744 u115 115) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1171 71),(R u126 Z2394 126),Z4299⟩,⟨⟨Z296,(R (R Z6841 u68 68) u92 92),Z296,Z296⟩,Z1490,(R u121 Z2963 121),(R Z4560 u106 106)⟩,⟨⟨Z650,(R Z7284 u75 75),Z650,Z650⟩,Z1788,Z3503,(R (R Z5039 u112 112) u120 120)⟩,⟨⟨Z943,Z7826,Z943,Z943⟩,(R u7 Z1995 7),Z3763,(R (R Z5488 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5799 u107 107) u112 112) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1235,(R (R Z2556 u114 114) u115 115),(R Z4375 u100 100)⟩,⟨⟨(R u71 Z326 71),(R Z6890 u74 74),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1554,(R u64 (R (R Z3289 u60 60) u63 63) 64),(R (R Z4610 u107 107) u120 120)⟩,⟨⟨(R u7 Z716 7),Z7541,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1894,Z3569,(R (R Z5293 u112 112) u115 115)⟩,⟨Z1051,Z2043,Z3823,(R (R Z5566 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5863 u115 115) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1310 u30 30) u58 58),Z2735,(R Z4450 u115 115)⟩,⟨⟨(R u71 Z363 71),Z6968,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u80 Z1640 80),Z3373,(R (R Z4676 u114 114) u115 115)⟩,⟨⟨(R u80 Z798 80),Z7613,(R u80 Z798 80),(R u80 Z798 80)⟩,Z1924,Z3644,(R (R Z5375 u106 106) u112 112)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u121 Z2126 121),(R Z3946 u112 112),(R (R Z5618 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6772 u68 68),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R (R Z1391 u75 75) u92 92) u123 123),(R u126 Z2806 126),(R (R Z4502 u100 100) u120 120)⟩,⟨⟨(R Z514 u12 12),(R Z7153 u74 74),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1706,Z3428,(R Z4957 u107 107)⟩,⟨⟨Z864,(R Z7741 u92 92),Z864,Z864⟩,Z1968,Z3707,(R Z5428 u120 120)⟩,⟨(R u7 Z1132 7),(R (R Z2316 u46 46) u61 61),(R Z4231 u114 114),(R (R (R Z5677 u100 100) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5768 u106 106) u112 112) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,Z2406,(R Z4330 u106 106)⟩,⟨⟨(R u7 Z308 7),(R Z6848 u68 68),(R u7 Z308 7),(R u7 Z308 7)⟩,(R Z1498 u125 125),(R u57 Z3034 57),(R (R Z4568 u106 106) u114 114)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z7329,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,(R (R Z1814 u100 100) u115 115),Z3524,(R Z5237 u106 106)⟩,⟨(R u84 Z997 84),(R u71 Z2010 71),Z3780,(R Z5503 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5817 u112 112) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1265 121),(R (R Z2585 u54 54) u58 58),(R Z4396 u112 112)⟩,⟨⟨(R u71 Z330 71),(R Z6894 u74 74),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u127 Z1583 127),Z3321,(R Z4626 u114 114)⟩,⟨⟨(R u7 Z723 7),(R Z7578 u92 92),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1900,Z3583,(R Z5320 u112 112)⟩,⟨Z1070,Z2053,Z3837,(R Z5587 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6718 u68 68),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2744 u54 54) u61 61),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u71 Z370 71),(R Z6994 u92 92),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u1 Z1663 1),Z3385,(R (R Z4684 u114 114) u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z7649 u92 92),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1937,Z3651,(R (R Z5384 u107 107) u114 114)⟩,⟨Z1112,(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z4074 u100 100),(R (R Z5632 u112 112) u114 114)⟩⟩,⟨⟨⟨Z263,(R Z6799 u68 68),Z263,Z263⟩,(R (R (R Z1418 u12 12) u20 20) u60 60),Z2825,(R Z4516 u106 106)⟩,⟨⟨Z599,(R (R Z7217 u75 75) u92 92),Z599,Z599⟩,Z1726,Z3445,(R Z4972 u112 112)⟩,⟨⟨(R u84 Z891 84),(R Z7751 u92 92),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1973,Z3713,(R (R Z5447 u100 100) u112 112)⟩,⟨(R u7 Z1141 7),Z2325,Z4262,(R (R (R Z5688 u100 100) u112 112) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5776 u106 106) u114 114) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1209 84),(R (R Z2449 u107 107) u112 112),(R Z4343 u112 112)⟩,⟨⟨(R u7 Z317 7),(R Z6860 u68 68),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u126 Z1536 126),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R Z4578 u106 106) u120 120)⟩,⟨⟨(R u80 Z680 80),(R Z7357 u92 92),(R u80 Z680 80),(R u80 Z680 80)⟩,Z1819,Z3533,(R (R Z5255 u100 100) u120 120)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R u71 Z2018 71),Z3786,(R (R Z5529 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5829 u115 115) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1274 121),Z2629,(R Z4422 u100 100)⟩,⟨⟨Z334,(R Z6900 u74 74),Z334,Z334⟩,(R u127 Z1592 127),Z3331,(R (R Z4651 u112 112) u114 114)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z7590 u92 92),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,Z1908,Z3593,Z5348⟩,⟨Z1075,(R (R Z2079 u100 100) u120 120),Z3854,Z5604⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z6741 u68 68) u74 74),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1341,Z2758,(R Z4483 u100 100)⟩,⟨⟨(R u1 Z398 1),Z7011,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1692 65),Z3410,Z4922⟩,⟨⟨(R u65 Z843 65),(R Z7692 u92 92),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1950 u46 46) u54 54),Z3661,(R (R Z5398 u112 112) u115 115)⟩,⟨Z1121,Z2207,(R Z4111 u120 120),(R (R Z5640 u114 114) u120 120)⟩⟩,⟨⟨⟨Z269,(R Z6811 u68 68),Z269,Z269⟩,Z1461,(R u127 Z2866 127),(R Z4531 u114 114)⟩,⟨⟨Z625,(R (R Z7250 u75 75) u92 92),Z625,Z625⟩,(R (R Z1761 u100 100) u114 114),Z3455,(R Z5006 u114 114)⟩,⟨⟨(R u84 Z904 84),(R Z7762 u92 92),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1977,Z3722,(R Z5461 u120 120)⟩,⟨(R u7 Z1148 7),Z2336,Z4271,(R (R (R Z5699 u100 100) u115 115) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16103 ok16103)
