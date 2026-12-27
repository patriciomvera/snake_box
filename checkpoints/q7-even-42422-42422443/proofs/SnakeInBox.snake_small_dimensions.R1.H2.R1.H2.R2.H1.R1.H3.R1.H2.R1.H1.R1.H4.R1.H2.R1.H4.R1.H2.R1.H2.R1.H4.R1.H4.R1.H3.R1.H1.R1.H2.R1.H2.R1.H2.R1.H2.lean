import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s22565 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014318951071772) (lf 57349) (lf 57349)) (node (lf 15906349227) (lf 1008922872280514644) (lf 15906349227) (lf 15906349227)) (node (lf 9150562459341049888920) (lf 140752253354076) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 70926889492573)) (node (node (lf 1319055) (lf 139651063988270) (lf 1319055) (lf 1319055)) (node (lf 67623924883483) (lf 738665111048454152) (lf 67623924883483) (lf 67623924883483)) (lf 123710025212065) (lf 141304359002361)) (node (node (lf 7969714099905612644488) (lf 963880284506996808) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 57729796874311) (lf 8781713105571002810380) (lf 57729796874311) (lf 57729796874311)) (lf 66527500738601) (lf 3506485)) (node (node (lf 122606218076303) (lf 126456924340326) (lf 122606218076303) (lf 122606218076303)) (node (lf 134705007206549) (lf 130852219371546) (lf 134705007206549) (lf 134705007206549)) (lf 9224480056518695862450) (lf 3506553))) (node (node (node (lf 1335443) (lf 1035914785042776094) (lf 1335443) (lf 1335443)) (node (lf 1482931) (lf 806234503587856410) (lf 1482931) (lf 1482931)) (lf 68725718556701) (lf 141304224653533)) (node (node (lf 46732801187861) (lf 98965375549492) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311925) (lf 8560181037701221892104) (lf 68723839311925) (lf 68723839311925)) (lf 8634112179769926238370) (lf 3547567)) (node (node (lf 18143888236557) (lf 963886881576763476) (lf 18143888236557) (lf 18143888236557)) (node (lf 127556839325832) (lf 122055320911886) (lf 127556839325832) (lf 127556839325832)) (lf 15906726115) (lf 3547567)) (node (node (lf 10625612834976808796184) (lf 1144052853146370172) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 122609976631495) (lf 8560280130087163756576) (lf 122609976631495) (lf 122609976631495)) (lf 16980549861) (lf 107212584583192))) (node (node (node (lf 13355786375) (lf 116557561364520) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123072213014) (lf 14764703795) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1576329145255452758) (lf 141304358985951)) (node (node (lf 2080579607) (lf 1008913531397734458) (lf 2080579607) (lf 2080579607)) (node (lf 4362592315) (lf 8559955859918876213260) (lf 4362592315) (lf 4362592315)) (lf 61029942616163) (lf 3326223)) (node (node (lf 51129237020685) (lf 1026938372113596502) (lf 51129237020685) (lf 51129237020685)) (node (lf 663565) (lf 8117306064141126238228) (lf 663565) (lf 663565)) (lf 1648386740367253606) (lf 3473749)) (node (node (lf 1351717) (lf 810733699129049116) (lf 1351717) (lf 1351717)) (node (lf 66526426882073) (lf 999892582073499690) (lf 66526426882073) (lf 66526426882073)) (lf 113643749955258445950943320) (lf 1026927927625547800))) (node (node (node (lf 1155211) (lf 107214463729710) (lf 1155211) (lf 1155211)) (node (lf 3825639465) (lf 5460875831733246869512) (lf 3825639465) (lf 3825639465)) (lf 70925010329693) (lf 70927023808625)) (node (node (lf 84628054252200188107210772) (lf 123154631229504) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705568800) (lf 108861046964236) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9076843046387410583718) (lf 3195173)) (node (node (lf 121508719730837) (lf 123158389456992) (lf 121508719730837) (lf 121508719730837)) (node (lf 14698602707) (lf 999880487445594132) (lf 14698602707) (lf 14698602707)) (lf 70926084186193) (lf 3359079)) (node (node (lf 57727112224777) (lf 954862082686713908) (lf 57727112224777) (lf 57727112224777)) (node (lf 136903762043081) (lf 14496235600) (lf 136903762043081) (lf 136903762043081)) (lf 9445854497302006923448) (lf 837755301926486044)))) (node (node (node (node (lf 286739) (lf 810734803673841694) (lf 286739) (lf 286739)) (node (lf 1548429) (lf 1144037459111051360) (lf 1548429) (lf 1548429)) (node (lf 14832853203) (lf 129757942218856) (lf 14832853203) (lf 14832853203)) (lf 114852675792889672658419804)) (node (node (lf 87970460827784) (lf 900818890849321012) (lf 87970460827784) (lf 87970460827784)) (node (lf 7010609527555859234970) (lf 8560054936911655288840) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 123709890961569) (lf 1157564759124410592)) (node (node (lf 32437673631771) (lf 1026930679290298440) (lf 32437673631771) (lf 32437673631771)) (node (lf 57729259986953) (lf 666610815545278478) (lf 57729259986953) (lf 57729259986953)) (lf 62129453998121) (lf 3424567)) (node (node (lf 8191210140627843104910) (lf 1135033563021803622) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1098999269653364884) (lf 8117306070738196004896) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8121131093) (lf 3375485))) (node (node (node (lf 872488965) (lf 1116999920575774750) (lf 872488965) (lf 872488965)) (node (lf 33538661720085) (lf 16577232932) (lf 33538661720085) (lf 33538661720085)) (lf 139103322218653) (lf 139104127525053)) (node (node (lf 83418980840616371656237060) (lf 1135006071473012788) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11658900734477227950108) (lf 8707863076682223829000) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 13134604257418583777378) (lf 3227913)) (node (node (lf 33537051025429) (lf 1026937276360065108) (lf 33537051025429) (lf 33537051025429)) (node (lf 1695939) (lf 5903651739295679725588) (lf 1695939) (lf 1695939)) (lf 16846282987) (lf 3260743)) (node (node (lf 10625756967207516209176) (lf 810731499300438040) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9076798002144061472918) (lf 103365099356196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16443547829) (lf 878304192119652376))) (node (node (node (lf 13355901063) (lf 123154631229480) (lf 13355901063) (lf 13355901063)) (node (lf 1515671) (lf 16577708126) (lf 1515671) (lf 1515671)) (lf 123710025162911) (lf 140204578824415)) (node (node (lf 14429659287) (lf 1116994971498381370) (lf 14429659287) (lf 14429659287)) (node (lf 4228341807) (lf 8117261023746805940236) (lf 4228341807) (lf 4228341807)) (lf 57731273252903) (lf 3408153)) (node (node (lf 103914654638235) (lf 117657073221718) (lf 103914654638235) (lf 103914654638235)) (node (lf 14966972615) (lf 8117333085738890510356) (lf 14966972615) (lf 14966972615)) (lf 139654017663206) (lf 3408215)) (node (node (lf 10773348927598900822020) (lf 86868935311390) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 66526426865737) (lf 120958896275516) (lf 66526426865737) (lf 66526426865737)) (lf 113643749955258445145505848) (lf 107212585173016))) (node (node (node (lf 1155085) (lf 109964249595950) (lf 1155085) (lf 1155085)) (node (lf 4362543129) (lf 5682263782215928414216) (lf 4362543129) (lf 4362543129)) (lf 70925010329681) (lf 70927023743041)) (node (node (lf 84122774184073) (lf 126456924258368) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630279) (lf 122055186694156) (lf 1630279) (lf 1630279)) (lf 66527500755045) (lf 3457321)) (node (node (lf 8117414157133615939724) (lf 1135030264486920288) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 64327672078421) (lf 8781713109969049321492) (lf 64327672078421) (lf 64327672078421)) (lf 958563) (lf 3342703)) (node (node (lf 10920940896786378424328) (lf 123152819290176) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 136904298930389) (lf 15838576720) (lf 136904298930389) (lf 136904298930389)) (lf 8523833403) (lf 900805696709787676)))) (node (node (node (node (lf 1597573) (lf 900806796221415454) (lf 1597573) (lf 1597573)) (node (lf 15906349221) (lf 666607519627640840) (lf 15906349221) (lf 15906349221)) (node (lf 16846151899) (lf 8707854103567829532742) (lf 16846151899) (lf 16846151899)) (lf 141304224768237)) (node (node (lf 5570207763) (lf 963869285632622644) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 108860778528776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1153045214564941984) (lf 141304157634784)) (node (node (lf 1270046982634954770) (lf 109964249923656) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 57730333745161) (lf 8117288046444081840142) (lf 57730333745161) (lf 57730333745161)) (lf 136904835915977) (lf 3178813)) (node (node (lf 18144022470681) (lf 138547794247792) (lf 18144022470681) (lf 18144022470681)) (node (lf 52232641470535) (lf 108862389141536) (lf 52232641470535) (lf 52232641470535)) (lf 8389566517) (lf 3539325))) (node (node (node (lf 2483134469) (lf 13086605352) (lf 2483134469) (lf 2483134469)) (node (lf 93091568007182266614972436) (lf 16577511494) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1135030266232520860) (lf 9445872513899808129212)) (node (node (lf 117110136348821) (lf 102263910039610) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091067) (lf 639588118269378572) (lf 16980091067) (lf 16980091067)) (lf 130307766132901) (lf 3244301)) (node (node (lf 51131384569883) (lf 1117009265149542484) (lf 51131384569883) (lf 51131384569883)) (node (lf 1794243) (lf 8191048004439824875540) (lf 1794243) (lf 1794243)) (lf 8389501029) (lf 3490121)) (node (node (lf 123705863954585) (lf 9371756720948718764056) (lf 123705863954585) (lf 123705863954585)) (node (lf 48934106603593) (lf 120957285662756) (lf 48934106603593) (lf 48934106603593)) (lf 974951) (lf 900827138058944536))) (node (node (node (lf 9740061028098481635332) (lf 9329049640) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466519) (lf 15839158380) (lf 1466519) (lf 1466519)) (lf 140202699579551) (lf 9445881521099733975230)) (node (node (lf 14429708439) (lf 1144016569262653498) (lf 14429708439) (lf 14429708439)) (node (lf 12819325087) (lf 90169349013516) (lf 12819325087) (lf 12819325087)) (lf 131407277777123) (lf 3195163)) (node (node (lf 121506572230805) (lf 1135024763170685014) (lf 121506572230805) (lf 121506572230805)) (node (lf 14966972559) (lf 8117414150532183326740) (lf 14966972559) (lf 14966972559)) (lf 62129856946281) (lf 3244383)) (node (node (lf 1368103) (lf 1035937872303685672) (lf 1368103) (lf 1368103)) (node (lf 66526963769369) (lf 140750105870396) (lf 66526963769369) (lf 66526963769369)) (lf 136905641107641) (lf 1135014318682636312))) (node (node (node (lf 148436083138566) (lf 123154631229486) (lf 148436083138566) (lf 148436083138566)) (node (lf 8120639513) (lf 8191020976244990836744) (lf 8120639513) (lf 8120639513)) (lf 53332555735073) (lf 70926889590849)) (node (node (lf 119307817394325) (lf 136352529055808) (lf 119307817394325) (lf 119307817394325)) (node (lf 1468229559387742214) (lf 140746884644876) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 62129454243881) (lf 3244331)) (node (node (lf 18144022454287) (lf 125353654616164) (lf 18144022454287) (lf 18144022454287)) (node (lf 102762974726248130400632852) (lf 8117288053041151606810) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 811091) (lf 3359091)) (node (node (lf 12550758563) (lf 139646433361984) (lf 12550758563) (lf 12550758563)) (node (lf 136903762026649) (lf 122060286967896) (lf 136903762026649) (lf 136903762026649)) (lf 16980598971) (lf 963856091493089308)))) (node (node (node (node (lf 1597575) (lf 963857191004717086) (lf 1597575) (lf 1597575)) (node (lf 61026049810447) (lf 12013633548) (lf 61026049810447) (lf 61026049810447)) (lf 68725987057749) (lf 139105067049149)) (node (node (lf 46732801122323) (lf 1026919680415924276) (lf 46732801122323) (lf 46732801122323)) (node (lf 68723839311931) (lf 122054918258696) (lf 68723839311931) (lf 68723839311931)) (lf 6913040483) (lf 3416479)) (node (node (lf 8043618171440365453450) (lf 1135017070347386952) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128106595147913) (lf 108861181181966) (lf 128106595147913) (lf 128106595147913)) (lf 128108541542600) (lf 3375425)) (node (node (lf 35736342732825) (lf 1135043454868357240) (lf 35736342732825) (lf 35736342732825)) (node (lf 122610110882003) (lf 122056528871456) (lf 122610110882003) (lf 122610110882003)) (lf 16980582645) (lf 3473791))) (node (node (node (lf 11074183301) (lf 9328656424) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759956) (lf 14496235571) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 69825498701911) (lf 70927023726687)) (node (node (lf 7822230218758660702340) (lf 954865384912748602) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 139100905971869) (lf 81373255860236) (lf 139100905971869) (lf 139100905971869)) (lf 1099005867797004452) (lf 3211535)) (node (node (lf 33537319477261) (lf 1144030862913814612) (lf 33537319477261) (lf 33537319477261)) (node (lf 1925259) (lf 8117288049742616723476) (lf 1925259) (lf 1925259)) (lf 69826572574823) (lf 3293521)) (node (node (lf 15100813469) (lf 1008889886931681304) (lf 15100813469) (lf 15100813469)) (node (lf 66526963769431) (lf 999889283538616356) (lf 66526963769431) (lf 66526963769431)) (lf 2023655) (lf 963877532842246168))) (node (node (node (lf 9740205152083657170950) (lf 138547794247720) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 2023575) (lf 16577839214) (lf 2023575) (lf 2023575)) (lf 9371950412022486253726) (lf 70927023841401)) (node (node (lf 31338296188949) (lf 116557561364544) (lf 31338296188949) (lf 31338296188949)) (node (lf 70922862567457) (lf 765688907835981836) (lf 70922862567457) (lf 70922862567457)) (lf 128108608413863) (lf 3211553)) (node (node (lf 121506840682645) (lf 1026943869671735392) (lf 121506840682645) (lf 121506840682645)) (node (lf 1513271053890756680) (lf 120956211920916) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 62129856913489) (lf 3514795)) (node (node (lf 126455045701766) (lf 1117018059967332392) (lf 126455045701766) (lf 126455045701766)) (node (lf 119311441764505) (lf 122059079008326) (lf 119311441764505) (lf 119311441764505)) (lf 9445854497302812360920) (lf 107212853018652))) (node (node (node (lf 927828394254614662) (lf 13087146030) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 136351858458776) (lf 8559982879317617229832) (lf 136351858458776) (lf 136351858458776)) (lf 70925010280481) (lf 70926621089889)) (node (node (lf 119307817394313) (lf 139651063988288) (lf 119307817394313) (lf 119307817394313)) (node (lf 8486466154191170060422) (lf 1044912086343876620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66528037642341) (lf 3375413)) (node (node (lf 122606352326811) (lf 1135032459752079460) (lf 122606352326811) (lf 122606352326811)) (node (lf 121510330785941) (lf 120956614574106) (lf 121510330785941) (lf 121510330785941)) (lf 2007251) (lf 3408249)) (node (node (lf 1400973) (lf 9150620998433449492552) (lf 1400973) (lf 1400973)) (node (lf 136903761928345) (lf 122060555403356) (lf 136903761928345) (lf 136903761928345)) (lf 16846250171) (lf 107212853608476))))) (node (node (node (node (node (lf 155653) (lf 1144000076588236828) (lf 155653) (lf 155653)) (node (lf 1548453) (lf 1008923971792142422) (lf 1548453) (lf 1548453)) (node (lf 9150593986187843141784) (lf 127558247841886) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 70926889492541)) (node (node (lf 1155209) (lf 878304193998700596) (lf 1155209) (lf 1155209)) (node (lf 94905178124558541550665754) (lf 8560027915313891016712) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 141302345490649) (lf 141304359002337)) (node (node (lf 7969822190145161576584) (lf 1008916277022687304) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 44535120453641) (lf 9445795892225754628108) (lf 44535120453641) (lf 44535120453641)) (lf 57731139051561) (lf 3522869)) (node (node (lf 7010483411371519295630) (lf 1117019160754192486) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1098999269854716114) (lf 990876586591518746) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2007157) (lf 3539321))) (node (node (node (lf 1597587) (lf 86870747643934) (lf 1597587) (lf 1597587)) (node (lf 1532083) (lf 12013748250) (lf 1532083) (lf 1532083)) (lf 139103053766813) (lf 141304224653501)) (node (node (lf 83417800140907063963435012) (lf 107214464221236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723839311901) (lf 1071931485487497224) (lf 68723839311901) (lf 68723839311901)) (lf 1876069) (lf 3383707)) (node (node (lf 33537319477275) (lf 1008922874092453972) (lf 33537319477275) (lf 33537319477275)) (node (lf 1044953874296258696) (lf 127552879132686) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16846266603) (lf 3162439)) (node (node (lf 10625756950164884652056) (lf 1144052856904466556) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9076798002144061571270) (lf 8781641058972081029152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980549845) (lf 810731505138958360))) (node (node (node (lf 10134610055) (lf 116561319460904) (lf 10134610055) (lf 10134610055)) (node (lf 1515699) (lf 14765416540) (lf 1515699) (lf 1515699)) (lf 1576312652513853470) (lf 141304358985919)) (node (node (lf 5838675991) (lf 1035935129162006586) (lf 5838675991) (lf 5838675991)) (node (lf 4362592303) (lf 5903651734897633214476) (lf 4362592303) (lf 4362592303)) (lf 57731273482311) (lf 3227925)) (node (node (lf 51131384569877) (lf 1026938375871692886) (lf 51131384569877) (lf 51131384569877)) (node (lf 893021) (lf 8560027921910960783380) (lf 893021) (lf 893021)) (lf 1648379043718676526) (lf 3490133)) (node (node (lf 55528894308389) (lf 7379535384781250838556) (lf 55528894308389) (lf 55528894308389)) (node (lf 53332287332425) (lf 108864268189756) (lf 53332287332425) (lf 53332287332425)) (lf 113643749955258445950943288) (lf 1035911486507892760))) (node (node (node (lf 1171595) (lf 107214866432046) (lf 1171595) (lf 1171595)) (node (lf 3825639449) (lf 78074452492296) (lf 3825639449) (lf 3825639449)) (lf 53332690051105) (lf 70927023808609)) (node (node (lf 84628054252196339615170568) (lf 123158389325888) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1630403) (lf 9395896332) (lf 1630403) (lf 1630403)) (lf 9076870067985174806694) (lf 3309861)) (node (node (lf 121508719730829) (lf 1117015862219309152) (lf 121508719730829) (lf 121508719730829)) (node (lf 14430134419) (lf 8560280123490093989908) (lf 14430134419) (lf 14430134419)) (lf 70926084153425) (lf 3260783)) (node (node (lf 10920940896786378440740) (lf 900822187572265018) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 119311441666201) (lf 14764703824) (lf 119311441666201) (lf 119311441666201)) (lf 2056315) (lf 878304192388087836)))) (node (node (node (node (lf 1161947396767268868) (lf 878300893987373086) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 1941693) (lf 9298276029010826690656) (lf 1941693) (lf 1941693)) (node (lf 16846135515) (lf 130857453863016) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672658419772)) (node (node (lf 1204243) (lf 900827139937992756) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 8707628889501600137224) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 141302345474209) (lf 141304291885304)) (node (node (lf 10404224882845128286226) (lf 1035937874786959432) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 57730333810761) (lf 8559955861018387841038) (lf 57730333810761) (lf 57730333810761)) (lf 66527500509225) (lf 3522871)) (node (node (lf 8191210140627843072142) (lf 1144040762276560998) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1098999269854716052) (lf 8117333092335960277024) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 8121131061) (lf 3391869))) (node (node (node (lf 1409359877) (lf 1134993976845107230) (lf 1409359877) (lf 1409359877)) (node (lf 93089501971846011145191444) (lf 98417297195044) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 139103053717661) (lf 9445872513900345131228)) (node (node (lf 99516339658901) (lf 1135014320561684532) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107381) (lf 8781713103371979554824) (lf 12685107381) (lf 12685107381)) (lf 13134604257418583777316) (lf 3326217)) (node (node (lf 51129237069845) (lf 1035944475614822484) (lf 51129237069845) (lf 51129237069845)) (node (lf 1794255) (lf 6936669407425293664276) (lf 1794255) (lf 1794255)) (lf 16040943787) (lf 3293511)) (node (node (lf 88521357631641) (lf 810731500105793560) (lf 88521357631641) (lf 88521357631641)) (node (lf 9076798001593970114710) (lf 108862657576996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443416757) (lf 83572212367384))) (node (node (node (lf 13356032135) (lf 123158389325864) (lf 13356032135) (lf 13356032135)) (node (lf 2023609) (lf 15570108467) (lf 2023609) (lf 2023609)) (lf 123710025097375) (lf 140203773386943)) (node (node (lf 10671546515) (lf 1116999922454822970) (lf 10671546515) (lf 10671546515)) (node (lf 4228341791) (lf 87970325725196) (lf 4228341791) (lf 4228341791)) (lf 61029808365639) (lf 3473689)) (node (node (lf 121506840682651) (lf 117660831318102) (lf 121506840682651) (lf 121506840682651)) (node (lf 16040714439) (lf 8560054943508725055508) (lf 16040714439) (lf 16040714439)) (lf 131407344877774) (lf 3424599)) (node (node (lf 12148056227) (lf 1008893185466564638) (lf 12148056227) (lf 12148056227)) (node (lf 48933972287513) (lf 127555966140476) (lf 48933972287513) (lf 48933972287513)) (lf 141303956283625) (lf 1116976279800709144))) (node (node (node (lf 147336437276676) (lf 116557561364526) (lf 147336437276676) (lf 147336437276676)) (node (lf 8120705081) (lf 6051198663690790535176) (lf 8120705081) (lf 8120705081)) (lf 53332689952801) (lf 70927023611969)) (node (node (lf 119307280507029) (lf 9329049664) (lf 119307280507029) (lf 119307280507029)) (node (lf 56630687899719) (lf 127552744914956) (lf 56630687899719) (lf 56630687899719)) (lf 57731273498665) (lf 3522857)) (node (node (lf 8117414155484147122316) (lf 1144037459983581280) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 51133264076821) (lf 9445795896623801139220) (lf 51133264076821) (lf 51133264076821)) (lf 958547) (lf 3375473)) (node (node (lf 1400875) (lf 1117015860944044096) (lf 1400875) (lf 1400875)) (node (lf 123709622493337) (lf 15972810832) (lf 123709622493337) (lf 123709622493337)) (lf 17114833147) (lf 900827138327379996)))) (node (node (node (node (lf 1138823) (lf 900827138461597726) (lf 1138823) (lf 1138823)) (node (lf 15906152589) (lf 806234502379896840) (lf 15906152589) (lf 15906152589)) (node (lf 14967070875) (lf 999917870841004112) (lf 14967070875) (lf 14967070875)) (lf 141304224768221)) (node (node (lf 10403094675) (lf 963877534721294388) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 9127460872) (lf 1548349) (lf 1548349)) (lf 1153045214564909216) (lf 3195139)) (node (node (lf 102815008792731) (lf 1117002668079775816) (lf 102815008792731) (lf 102815008792731)) (node (lf 12101532535098593320968) (lf 90169483231246) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 136904835899593) (lf 3195197)) (node (node (lf 35736342749213) (lf 138551552344176) (lf 35736342749213) (lf 35736342749213)) (node (lf 52232641372183) (lf 10738073632) (lf 52232641372183) (lf 52232641372183)) (lf 7852564565) (lf 3359103))) (node (node (node (lf 2483200005) (lf 98965375057960) (lf 2483200005) (lf 2483200005)) (node (lf 103915996881045) (lf 1466448) (lf 103915996881045) (lf 103915996881045)) (lf 1135028616763703452) (lf 9335178535360133824700)) (node (node (lf 6641530511650192507012) (lf 107214866481210) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 139100906021021) (lf 5682263784414951669772) (lf 139100906021021) (lf 139100906021021)) (lf 134705812644005) (lf 3260685)) (node (node (lf 18143888187405) (lf 1117009268907638868) (lf 18143888187405) (lf 18143888187405)) (node (lf 1925315) (lf 8559982885914686996500) (lf 1925315) (lf 1925315)) (lf 16980484325) (lf 3178833)) (node (node (lf 15100813471) (lf 954846689523925016) (lf 15100813471) (lf 15100813471)) (node (lf 66526426882133) (lf 122056797306916) (lf 66526426882133) (lf 66526426882133)) (lf 974935) (lf 954846693215076376))) (node (node (node (lf 9740205143286557491204) (lf 13087146024) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1564839) (lf 16577822828) (lf 1564839) (lf 1564839)) (lf 9371954918371161194702) (lf 9445881518900173848766)) (node (node (lf 7895918115861830975622) (lf 1144021520219095098) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325179) (lf 738667310071709708) (lf 17114325179) (lf 17114325179)) (lf 128108608643271) (lf 3277083)) (node (node (lf 121506572230797) (lf 1135024766928781398) (lf 121506572230797) (lf 121506572230797)) (node (lf 16040714383) (lf 8560136008302017871892) (lf 16040714383) (lf 16040714383)) (lf 70926084202605) (lf 3277151)) (node (node (lf 3154452519) (lf 109958679560232) (lf 3154452519) (lf 3154452519)) (node (lf 66526426767385) (lf 13288210502) (lf 66526426767385) (lf 66526426767385)) (lf 141303956185305) (lf 1143997877564981272))) (node (node (node (lf 148437156880390) (lf 125357412614190) (lf 148437156880390) (lf 148437156880390)) (node (lf 12416622745) (lf 8559955857719852957704) (lf 12416622745) (lf 12416622745)) (lf 70925010313249) (lf 70926889525345)) (node (node (lf 101715094446217) (lf 138547794247744) (lf 101715094446217) (lf 101715094446217)) (node (lf 8486466157489772093634) (lf 972854491232206860) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 66527500755017) (lf 3309867)) (node (node (lf 52229017165851) (lf 125357412712548) (lf 52229017165851) (lf 52229017165851)) (node (lf 12544308436063486623764) (lf 765696604417376282) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 111830139851395718072385586) (lf 3391859)) (node (node (lf 1053944578863022218) (lf 1026930673720262728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 136904298930377) (lf 127557845188696) (lf 136904298930377) (lf 136904298930377)) (lf 17114816747) (lf 963877533110681628)))) (node (node (node (node (lf 1204363) (lf 1008893187278503966) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852390) (lf 16577036300) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 53332555767837) (lf 141304224719085)) (node (node (lf 29139004497941) (lf 1026927929504596020) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504349) (lf 127552476479496) (lf 33539064504349) (lf 33539064504349)) (lf 15504023779) (lf 3449251)) (node (node (lf 8043618172539877081226) (lf 1144024265844047944) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 128107668906121) (lf 9530114062) (lf 128107668906121) (lf 128107668906121)) (lf 136355080093896) (lf 3408193)) (node (node (lf 53328528777241) (lf 1135043458626453624) (lf 53328528777241) (lf 53328528777241)) (node (lf 119311441748167) (lf 127554087092256) (lf 119311441748167) (lf 119311441748167)) (lf 16712114405) (lf 702645114081869848))) (node (node (node (lf 1006706695) (lf 13086752808) (lf 1006706695) (lf 1006706695)) (node (lf 9002839869819446395028) (lf 14496981080) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332690001951) (lf 115457138711704186634747966)) (node (node (lf 7822230220957683957892) (lf 954870335869190202) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16980091037) (lf 666609716033650700) (lf 16980091037) (lf 16980091037)) (lf 1099008066820260004) (lf 3244303)) (node (node (lf 51129505521677) (lf 1144030866671910996) (lf 51129505521677) (lf 51129505521677)) (node (lf 1053962173398139018) (lf 8191075026037589147668) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 62129856897071) (lf 3342673)) (node (node (lf 15100813465) (lf 711654507326717980) (lf 15100813465) (lf 15100813465)) (node (lf 53332287348761) (lf 8560280132286187012132) (lf 53332287348761) (lf 53332287348761)) (lf 2023639) (lf 1008889888743620632))) (node (node (node (lf 9740205152083657170948) (lf 138551552344104) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 9076653869361316282518) (lf 76974940848136) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1843297) (lf 70927023841393)) (node (node (lf 48930482233365) (lf 116561319460928) (lf 48930482233365) (lf 48930482233365)) (node (lf 11806208975238779568160) (lf 8117333081340843999244) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 131407143526599) (lf 3244321)) (node (node (lf 121506840682637) (lf 1026943873429831776) (lf 121506840682637) (lf 121506840682637)) (node (lf 5839167571) (lf 127553281785876) (lf 5839167571) (lf 5839167571)) (lf 70926084202577) (lf 3424613)) (node (node (lf 22542605918217) (lf 126451354222632) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709622509769) (lf 127556637229126) (lf 123709622509769) (lf 123709622509769)) (lf 9445854497302812360888) (lf 107212853067804))) (node (node (node (lf 9597722761) (lf 136348770959406) (lf 9597722761) (lf 9597722761)) (node (lf 1531963) (lf 87970057289736) (lf 1531963) (lf 1531963)) (lf 70925010214945) (lf 70926621089857)) (node (node (lf 119309428072601) (lf 954873081494143048) (lf 119309428072601) (lf 119309428072601)) (node (lf 8486466157489704943750) (lf 8560280119092047478796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129454227529) (lf 3391797)) (node (node (lf 122608365609119) (lf 1135032463510175844) (lf 122608365609119) (lf 122608365609119)) (node (lf 134705007239381) (lf 122056126218266) (lf 134705007239381) (lf 134705007239381)) (lf 2007219) (lf 3424633)) (node (node (lf 1941675) (lf 1117002666804641864) (lf 1941675) (lf 1941675)) (node (lf 9150593986187843240136) (lf 127558113624156) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 9372081034554964132026) (lf 1116978478823964700))))) (node (node (node (node (node (lf 155655) (lf 1144021518205829148) (lf 155655) (lf 155655)) (node (lf 1351821) (lf 1117015860944175200) (lf 1351821) (lf 1351821)) (node (lf 9150593986187708924056) (lf 129757271130206) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 70926889361469)) (node (node (lf 1319053) (lf 98965375156276) (lf 1319053) (lf 1319053)) (node (lf 103916399583387) (lf 93467615510536) (lf 103916399583387) (lf 103916399583387)) (lf 123710025179297) (lf 141304358969569)) (node (node (lf 7969822190145161560200) (lf 1008916280780783688) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 57730333745223) (lf 5682263785514463297550) (lf 57730333745223) (lf 57730333745223)) (lf 66528037642313) (lf 3359031)) (node (node (lf 8191075032088930599054) (lf 1117019164512288870) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 990910679573217428) (lf 8560280126788628873242) (lf 990910679573217428) (lf 990910679573217428)) (lf 8389599349) (lf 3187075))) (node (node (node (lf 1597603) (lf 107212987826206) (lf 1597603) (lf 1597603)) (node (lf 1466531) (lf 16577151002) (lf 1466531) (lf 1466531)) (lf 139103322218709) (lf 139104664527069)) (node (node (lf 83418980732527781374738436) (lf 1116991672963498036) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723570810909) (lf 8191345235418162102280) (lf 68723570810909) (lf 68723570810909)) (lf 64328745951333) (lf 3178761)) (node (node (lf 51129505521691) (lf 1008922877850550356) (lf 51129505521691) (lf 51129505521691)) (node (lf 1044953874296258696) (lf 129751902421006) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 15906726059) (lf 3211591)) (node (node (lf 10625756967207516225564) (lf 6641530511643681980440) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9076798002144061571222) (lf 93469494558756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16980549813) (lf 878300893584719896))) (node (node (node (lf 11208351879) (lf 117657073008680) (lf 11208351879) (lf 11208351879)) (node (lf 1564857) (lf 16577691740) (lf 1564857) (lf 1564857)) (lf 1576329145255452702) (lf 141304358887647)) (node (node (lf 5838725143) (lf 102263910432826) (lf 5838725143) (lf 5838725143)) (node (lf 4362592287) (lf 84671790792716) (lf 4362592287) (lf 4362592287)) (lf 61029942616135) (lf 3277077)) (node (node (lf 51131384569869) (lf 1035945571368353878) (lf 51131384569869) (lf 51131384569869)) (node (lf 761869) (lf 8707601874500905631764) (lf 761869) (lf 761869)) (lf 1648386740367253550) (lf 3539285)) (node (node (lf 10773348921001831055364) (lf 954848888547180572) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 66526963769429) (lf 12617121852) (lf 66526963769429) (lf 66526963769429)) (lf 113643749955258445950812216) (lf 1035935126880305176))) (node (node (node (lf 1269899) (lf 9328656430) (lf 1269899) (lf 1269899)) (node (lf 8120639541) (lf 639585919246123016) (lf 8120639541) (lf 8120639541)) (lf 53332690018385) (lf 70927023808577)) (node (node (lf 84628054252200188107210760) (lf 125353654517824) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1728707) (lf 118756651761676) (lf 1728707) (lf 1728707)) (lf 1908841) (lf 3375401)) (node (node (lf 6936696433977169445004) (lf 1117015865977405536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8043744303020015894674) (lf 8560289130689348747284) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13577380161132323242088) (lf 3285391)) (node (node (lf 89464347826474012186542088) (lf 1008908578629353530) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 136903762043033) (lf 14898937936) (lf 136903762043033) (lf 136903762043033)) (lf 8523849851) (lf 85771235622940)))) (node (node (node (node (lf 1138821) (lf 86870747250718) (lf 1138821) (lf 1138821)) (node (lf 1941645) (lf 1117018059967430756) (lf 1941645) (lf 1941645)) (node (lf 14832853147) (lf 130857722298476) (lf 14832853147) (lf 14832853147)) (lf 114852675792889672658288700)) (node (node (lf 1543675923) (lf 954862086377865268) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 103363220307976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 141302345441441) (lf 141304291885280)) (node (node (lf 1270031589472165906) (lf 1035937878545055816) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 48933703852041) (lf 8707529813608332689422) (lf 48933703852041) (lf 48933703852041)) (lf 136904835916005) (lf 3359035)) (node (node (lf 8191210140077751713934) (lf 136348770959472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1761367) (lf 103364830920736) (lf 1761367) (lf 1761367)) (lf 8389566565) (lf 3416479))) (node (node (node (lf 2483101701) (lf 1144001176099864606) (lf 2483101701) (lf 2483101701)) (node (lf 93091568025198314593337380) (lf 13288128563) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1135030266232520916) (lf 9445872513900345131196)) (node (node (lf 117108525703317) (lf 1144013270727770164) (lf 117108525703317) (lf 117108525703317)) (node (lf 139100906021045) (lf 9445795890026731372552) (lf 139100906021045) (lf 139100906021045)) (lf 130307766132963) (lf 3178765)) (node (node (lf 33537051025421) (lf 116557561593940) (lf 33537051025421) (lf 33537051025421)) (node (lf 1925327) (lf 84672327663636) (lf 1925327) (lf 1925327)) (lf 1941613) (lf 3342663)) (node (node (lf 10805829789) (lf 810731503327019032) (lf 10805829789) (lf 10805829789)) (node (lf 1777753) (lf 11006509092) (lf 1777753) (lf 1777753)) (lf 991351) (lf 107212584779800))) (node (node (node (lf 1122313) (lf 125357412614184) (lf 1122313) (lf 1122313)) (node (lf 1564851) (lf 15570722920) (lf 1564851) (lf 1564851)) (lf 140202833862815) (lf 9445881521099734106334)) (node (node (lf 14429642899) (lf 1135009370007896122) (lf 14429642899) (lf 14429642899)) (node (lf 8523341883) (lf 720652911562194956) (lf 8523341883) (lf 8523341883)) (lf 61029808136231) (lf 3490073)) (node (node (lf 86322065875085) (lf 1117010364661170262) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893165199) (lf 8707628896098669903892) (lf 13893165199) (lf 13893165199)) (lf 139654017663182) (lf 3162463)) (node (node (lf 15369412773) (lf 98960341893160) (lf 15369412773) (lf 15369412773)) (node (lf 66526426865689) (lf 129754989428796) (lf 66526426865689) (lf 66526426865689)) (lf 141303956283609) (lf 1116999920173121560))) (node (node (node (lf 1286285) (lf 116561319460910) (lf 1286285) (lf 1286285)) (node (lf 3825541145) (lf 81372987424776) (lf 3825541145) (lf 3825541145)) (lf 70925010329633) (lf 70926889590897)) (node (node (lf 119307817394327) (lf 13087146048) (lf 119307817394327) (lf 119307817394327)) (node (lf 1468220762355195910) (lf 129751768203276) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 66528037642343) (lf 3162411)) (node (node (lf 8117414157133615890572) (lf 1144037463741677664) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12544308438262711230546) (lf 87971265249306) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1007715) (lf 3457393)) (node (node (lf 163830319898658) (lf 1135030259721961536) (lf 163830319898658) (lf 163830319898658)) (node (lf 136903762026697) (lf 17180917840) (lf 136903762026697) (lf 136903762026697)) (lf 16980599019) (lf 954848892238331932)))) (node (node (node (node (lf 1204359) (lf 954849991749959710) (lf 1204359) (lf 1204359)) (node (lf 15906349197) (lf 12013600776) (lf 15906349197) (lf 15906349197)) (node (lf 16846119067) (lf 1044956066809086032) (lf 16846119067) (lf 16846119067)) (lf 141304224768189)) (node (node (lf 14161240211) (lf 1008905281906409524) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026805) (lf 118756383326216) (lf 35738222026805) (lf 35738222026805)) (lf 1153045214430691488) (lf 3227907)) (node (node (lf 8043492070650799079562) (lf 1117002671837872200) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 128107668906183) (lf 738668409583337486) (lf 128107668906183) (lf 128107668906183)) (lf 1117020816129425608) (lf 3309885)) (node (node (lf 35736342749209) (lf 139647305891952) (lf 35736342749209) (lf 35736342749209)) (node (lf 103367511432038939215151126) (lf 118757993938976) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7852564533) (lf 3383707))) (node (node (node (lf 10000343173) (lf 107214463729704) (lf 10000343173) (lf 10000343173)) (node (lf 6936804533563976614036) (lf 974928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1135030266232471708) (lf 9445872510601273245884)) (node (node (lf 7822122132367603810436) (lf 900822189384204346) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685058205) (lf 5903624713299868942348) (lf 12685058205) (lf 12685058205)) (lf 1099008067021611234) (lf 3293453)) (node (node (lf 33537319477269) (lf 1135023663659057236) (lf 33537319477269) (lf 33537319477269)) (node (lf 1925339) (lf 6936696429023057936404) (lf 1925339) (lf 1925339)) (lf 138554371817700) (lf 3211601)) (node (node (lf 10805813401) (lf 8265042148516679974936) (lf 10805813401) (lf 10805813401)) (node (lf 48934106603545) (lf 127554355527716) (lf 48934106603545) (lf 48934106603545)) (lf 2040055) (lf 954870333587488792))) (node (node (node (lf 9740205152082650513412) (lf 136348770959400) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564823) (lf 15972810803) (lf 1564823) (lf 1564823)) (lf 8265145767599913156766) (lf 9408965512754617893054)) (node (node (lf 1253401) (lf 109960491499584) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 8117306059743079727116) (lf 17114325151) (lf 17114325151)) (lf 131407277777095) (lf 3293467)) (node (node (lf 121508719730843) (lf 1144031962425442390) (lf 121508719730843) (lf 121508719730843)) (node (lf 1071978770998018190) (lf 9932767252) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 62129856946257) (lf 3318163)) (node (node (lf 6912548903) (lf 1117002666804314152) (lf 6912548903) (lf 6912548903)) (node (lf 123709622509781) (lf 118760544075846) (lf 123709622509781) (lf 123709622509781)) (lf 141303956185273) (lf 878288799225069596))) (node (node (node (lf 148437157003279) (lf 126456924258350) (lf 148437157003279) (lf 148437157003279)) (node (lf 16711622837) (lf 8707529810309797806088) (lf 16711622837) (lf 16711622837)) (lf 70925010280529) (lf 70926889525313)) (node (node (lf 119307280490633) (lf 138551552344128) (lf 119307280490633) (lf 119307280490633)) (node (lf 7896134315035445444742) (lf 990868890010124300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66527500754985) (lf 3326251)) (node (node (lf 52229017165839) (lf 1117018061242564708) (lf 52229017165839) (lf 52229017165839)) (node (lf 12544308438262711230484) (lf 103364428267546) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 2023669) (lf 3252619)) (node (node (lf 1400997) (lf 9150611991234194735176) (lf 1400997) (lf 1400997)) (node (lf 123709622395033) (lf 129756868477016) (lf 123709622395033) (lf 123709622395033)) (lf 17114816731) (lf 1008913529384468508)))) (node (node (node (node (lf 1335435) (lf 1008913529518686238) (lf 1335435) (lf 1335435)) (node (lf 434227) (lf 12013699092) (lf 434227) (lf 434227)) (lf 68725987057693) (lf 141304224719069)) (node (node (lf 46731190542357) (lf 1035926879670681652) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860085) (lf 129751499767816) (lf 68723570860085) (lf 68723570860085)) (lf 15772475619) (lf 3482023)) (node (node (lf 1286173) (lf 1144024269602144328) (lf 1286173) (lf 1286173)) (node (lf 127557845983430) (lf 118756785979406) (lf 127557845983430) (lf 127557845983430)) (lf 136355080077512) (lf 3440961)) (node (node (lf 53330676293661) (lf 1144050654123114616) (lf 53330676293661) (lf 53330676293661)) (node (lf 122610110881991) (lf 129753110380576) (lf 122610110881991) (lf 122610110881991)) (lf 16712114389) (lf 878287699444989976))) (node (node (node (lf 4764803079) (lf 109960491499560) (lf 4764803079) (lf 4764803079)) (node (lf 9002857884217955877012) (lf 14496489560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 69825498701855) (lf 115457138711704186634616894)) (node (node (lf 7822230220957885309060) (lf 963872584167505978) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1135011022429913244) (lf 8117234002149041668108) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 1099008067021611172) (lf 3260687)) (node (node (lf 51131384602653) (lf 1008923973604081750) (lf 51131384602653) (lf 51131384602653)) (node (lf 761937) (lf 90169885884436) (lf 761937) (lf 761937)) (lf 69826572574767) (lf 3375445)) (node (node (lf 1008894837821505688) (lf 7822131141761518780444) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 66526426882121) (lf 11409162282) (lf 66526426882121) (lf 66526426882121)) (lf 2039929) (lf 1008913529116033048))) (node (node (node (lf 13490135177) (lf 139647305891880) (lf 13490135177) (lf 13490135177)) (node (lf 1515577) (lf 8117197971152999383048) (lf 1515577) (lf 1515577)) (lf 53332690051161) (lf 70927023841377)) (node (node (lf 48929945329673) (lf 117657073008704) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705601592) (lf 103363488743436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 9076870068535266394310) (lf 3277089)) (node (node (lf 121508719763613) (lf 1035951072684589152) (lf 121508719763613) (lf 121508719763613)) (node (lf 14430150867) (lf 129752305074196) (lf 14430150867) (lf 14430150867)) (lf 70926084186217) (lf 3457381)) (node (node (lf 57727112241161) (lf 1117019159478976552) (lf 57727112241161) (lf 57727112241161)) (node (lf 136904298930391) (lf 129755660517446) (lf 136904298930391) (lf 136904298930391)) (lf 9445854497302812229816) (lf 810733704162213916))) (node (node (node (lf 1171597) (lf 136352529055790) (lf 1171597) (lf 1171597)) (node (lf 33539064422427) (lf 8117288043145546956808) (lf 33539064422427) (lf 33539064422427)) (lf 123710025212121) (lf 70926620958785)) (node (node (lf 119309428007049) (lf 954873085252239432) (lf 119309428007049) (lf 119309428007049)) (node (lf 1646665) (lf 8707854071681992327180) (lf 1646665) (lf 1646665)) (lf 62129454227497) (lf 3424565)) (node (node (lf 87421577519247) (lf 1144039662764933220) (lf 87421577519247) (lf 87421577519247)) (node (lf 121510599237781) (lf 127553684439066) (lf 121510599237781) (lf 121510599237781)) (lf 2056419) (lf 3449251)) (node (node (lf 11476967565) (lf 1135017065582559304) (lf 11476967565) (lf 11476967565)) (node (lf 8265118743802991411352) (lf 129757136912476) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 2072701) (lf 1116999920441557020))))) (node (node (node (node (node (lf 286727) (lf 86870747054110) (lf 286727) (lf 286727)) (node (lf 1941669) (lf 1135030259722092640) (lf 1941669) (lf 1941669)) (node (lf 14967087323) (lf 130856782774366) (lf 14967087323) (lf 14967087323)) (lf 68727329366077)) (node (node (lf 1319049) (lf 107214463828020) (lf 1319049) (lf 1319049)) (node (lf 138001394393243) (lf 765686708812726280) (lf 138001394393243) (lf 138001394393243)) (lf 141302345474265) (lf 141304224751841)) (node (node (lf 1269787) (lf 1026930675532202056) (lf 1269787) (lf 1269787)) (node (lf 48933166964745) (lf 5903624714399380570126) (lf 48933166964745) (lf 48933166964745)) (lf 66528037642281) (lf 3408183)) (node (node (lf 8191210140627843104918) (lf 1135033559263707238) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1098997070630109332) (lf 90170691190816) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 8121131109) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 1116979578335592478) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482805) (lf 12013830180) (lf 1482805) (lf 1482805)) (lf 123709890928797) (lf 139104664395965)) (node (node (lf 83418980840616371656237074) (lf 1116999922052169780) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11658630518499585720348) (lf 8560280116893024223240) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 64328745918501) (lf 3211529)) (node (node (lf 15944730714125) (lf 1026937272601968724) (lf 15944730714125) (lf 15944730714125)) (node (lf 127557845983368) (lf 999877188910710798) (lf 127557845983368) (lf 127557845983368)) (lf 16040943843) (lf 3227975)) (node (node (lf 10625756967207516225560) (lf 702645109048705048) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9076770979996205891734) (lf 8707628904894762926116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16443547861) (lf 837753102903230488))) (node (node (node (lf 13355835527) (lf 117660831105064) (lf 13355835527) (lf 13355835527)) (node (lf 1515687) (lf 14899634270) (lf 1515687) (lf 1515687)) (lf 140202833862871) (lf 141304358887615)) (node (node (lf 10671562903) (lf 107214866874426) (lf 10671562903) (lf 10671562903)) (node (lf 8523358271) (lf 693631313797922828) (lf 8523358271) (lf 8523358271)) (lf 61029942616103) (lf 3375385)) (node (node (lf 88521223397525) (lf 1035945575126450262) (lf 88521223397525) (lf 88521223397525)) (node (lf 892941) (lf 765693305882492948) (lf 892941) (lf 892941)) (lf 1144045712696983758) (lf 3359063)) (node (node (lf 88255274414891845003001860) (lf 900805694897848348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 53332287332377) (lf 118759872987196) (lf 53332287332377) (lf 53332287332377)) (lf 113643491687329514818043960) (lf 83572212760600))) (node (node (node (lf 1400971) (lf 13086752814) (lf 1400971) (lf 1400971)) (node (lf 4362543145) (lf 8707502788712033533960) (lf 4362543145) (lf 4362543145)) (lf 53332690018337) (lf 70927023743073)) (node (node (lf 84628054252200188107194376) (lf 125357412614208) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1859779) (lf 120955675049996) (lf 1859779) (lf 1859779)) (lf 62129454243941) (lf 3424553)) (node (node (lf 8117288054694580748428) (lf 1135030260728823904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1744981) (lf 8707863083279293595668) (lf 1744981) (lf 1744981)) (lf 13577380161132323209296) (lf 3309935)) (node (node (lf 10920940896786378440712) (lf 109958679560256) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 123709622493385) (lf 15570108496) (lf 123709622493385) (lf 123709622493385)) (lf 8389615675) (lf 107212853215260)))) (node (node (node (node (lf 1204357) (lf 107212987432990) (lf 1204357) (lf 1204357)) (node (lf 12684927117) (lf 1117019159479058534) (lf 12684927117) (lf 12684927117)) (node (lf 14967070931) (lf 140753327095916) (lf 14967070931) (lf 14967070931)) (lf 114852675792886373586534460)) (node (node (lf 1812111379) (lf 954870335466537012) (lf 1812111379) (lf 1812111379)) (node (lf 9224218816401005428890) (lf 8560136001704948105224) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1013431976714764448) (lf 141304291852512)) (node (node (lf 1270046982769180699) (lf 109960491827272) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 57729796874249) (lf 720654011073822734) (lf 57729796874249) (lf 57729796874249)) (lf 128108608659657) (lf 3440955)) (node (node (lf 1318945) (lf 136352529055856) (lf 1318945) (lf 1318945)) (node (lf 52232775721031) (lf 8117414157129253093408) (lf 52232775721031) (lf 52232775721031)) (lf 8389566549) (lf 3441021))) (node (node (node (lf 1409392645) (lf 1144021518340046878) (lf 1409392645) (lf 1409392645)) (node (lf 93091568025198314593337364) (lf 13289021510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1008927827197329564) (lf 9445872513900345000124)) (node (node (lf 117110136316053) (lf 1144021519816441908) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107357) (lf 78074720927756) (lf 12685107357) (lf 12685107357)) (lf 134706081112293) (lf 3195149)) (node (node (lf 51129237069837) (lf 116561319690324) (lf 51129237069837) (lf 51129237069837)) (node (lf 1695883) (lf 8117261028144852451348) (lf 1695883) (lf 1695883)) (lf 68727060930661) (lf 3457353)) (node (node (lf 10805829785) (lf 9150395792063801491480) (lf 10805829785) (lf 10805829785)) (node (lf 53332287348821) (lf 118758262374436) (lf 53332287348821) (lf 53332287348821)) (lf 1040503) (lf 900803497686532120))) (node (node (node (lf 40134926082057) (lf 126456924258344) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466535) (lf 16577790056) (lf 1466535) (lf 1466535)) (lf 140202699612319) (lf 9445881521099734106302)) (node (node (lf 10671546503) (lf 1135014320964337722) (lf 10671546503) (lf 10671546503)) (node (lf 8523341871) (lf 8117288045344570212364) (lf 8523341871) (lf 8523341871)) (lf 108203214782563847118798886) (lf 3162395)) (node (node (lf 103914386186389) (lf 1117010368419266646) (lf 103914386186389) (lf 103914386186389)) (node (lf 16040845519) (lf 103364025614356) (lf 16040845519) (lf 16040845519)) (lf 139654017630414) (lf 3211615)) (node (node (lf 1026919682161262724) (lf 1026930672914726952) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 66526963769417) (lf 130854501072956) (lf 66526963769417) (lf 66526963769417)) (lf 136905641238745) (lf 1134990678310223896))) (node (node (node (lf 1171471) (lf 117657073008686) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 8117233999950018412552) (lf 8120639529) (lf 8120639529)) (lf 70925010313297) (lf 70926889590881)) (node (node (lf 119307280507017) (lf 136348770959424) (lf 119307280507017) (lf 119307280507017)) (node (lf 1468229558448218118) (lf 130851279847436) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 62129454243913) (lf 3195179)) (node (node (lf 1302559) (lf 1035953271707844708) (lf 1302559) (lf 1302559)) (node (lf 12544200349672429731860) (lf 720660608143589402) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1007699) (lf 3482023)) (node (node (lf 163831125205026) (lf 1144037459110920256) (lf 163831125205026) (lf 163831125205026)) (node (lf 119311307448473) (lf 120960775323736) (lf 119311307448473) (lf 119311307448473)) (lf 16980599003) (lf 954870333855924252)))) (node (node (node (node (lf 1335431) (lf 954870333990141982) (lf 1335431) (lf 1335431)) (node (lf 1062952877562298508) (lf 16577003528) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1810525) (lf 1044957166320730192) (lf 1810525) (lf 1810525)) (lf 139105067180253)) (node (node (lf 1220629) (lf 1008913530995081268) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 120955406614536) (lf 35738222026781) (lf 35738222026781)) (lf 1859683) (lf 3318163)) (node (node (lf 8043618172539944263818) (lf 1135017066589290568) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 119310502125705) (lf 765690007347609614) (lf 119310502125705) (lf 119310502125705)) (lf 136355080093924) (lf 3350935)) (node (node (lf 53328528793625) (lf 139651063988336) (lf 53328528793625) (lf 53328528793625)) (node (lf 103367511405016791359471638) (lf 120957017227296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7852433461) (lf 3441023))) (node (node (node (lf 10000375941) (lf 107214866432040) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759972) (lf 2023504) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1826911) (lf 2089087)) (node (node (lf 7822230220957885309074) (lf 900827140340645946) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16980091061) (lf 6936642381429482881036) (lf 16980091061) (lf 16980091061)) (lf 9003074085041039229092) (lf 3162383)) (node (node (lf 51129505521685) (lf 1135023667417153620) (lf 51129505521685) (lf 51129505521685)) (node (lf 1794187) (lf 87970862596116) (lf 1794187) (lf 1794187)) (lf 1957999) (lf 3244369)) (node (node (lf 123705863938201) (lf 900803495874592792) (lf 123705863938201) (lf 123705863938201)) (node (lf 53332287348809) (lf 129753378816036) (lf 53332287348809) (lf 53332287348809)) (lf 2089207) (lf 963853892469833752))) (node (node (node (lf 79791760605869319544422404) (lf 136352529055784) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1368215) (lf 15973376110) (lf 1368215) (lf 1368215)) (lf 9371954918371161129118) (lf 2105473)) (node (node (lf 18143619751945) (lf 109964249595968) (lf 18143619751945) (lf 18143619751945)) (node (lf 70922862583841) (lf 93467883945996) (lf 70922862583841) (lf 70922862583841)) (lf 131407277777063) (lf 3178785)) (node (node (lf 103914654638229) (lf 1144031966183538774) (lf 103914654638229) (lf 103914654638229)) (node (lf 62128917192777) (lf 118757188632596) (lf 62128917192777) (lf 62128917192777)) (lf 70926084202601) (lf 3342687)) (node (node (lf 15503515811) (lf 125351842578472) (lf 15503515811) (lf 15503515811)) (node (lf 136903762043093) (lf 120959567364166) (lf 136903762043093) (lf 136903762043093)) (lf 136904835801273) (lf 85771235426332))) (node (node (node (lf 13892837519) (lf 9329049646) (lf 13892837519) (lf 13892837519)) (node (lf 16711622809) (lf 84671522357256) (lf 16711622809) (lf 16711622809)) (lf 53332287299617) (lf 70926889394241)) (node (node (lf 119309428007061) (lf 139647305891904) (lf 119309428007061) (lf 119309428007061)) (node (lf 8486430125394151096454) (lf 999876089399083020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 57731273269289) (lf 3359023)) (node (node (lf 52228882915343) (lf 1117018065000661092) (lf 52228882915343) (lf 52228882915343)) (node (lf 121510599237843) (lf 10335420442) (lf 121510599237843) (lf 121510599237843)) (lf 2056437) (lf 3375481)) (node (node (lf 1548459) (lf 1035937872975020104) (lf 1548459) (lf 1548459)) (node (lf 136904298930329) (lf 130856380121176) (lf 136904298930329) (lf 136904298930329)) (lf 17114816699) (lf 85771236016156)))) (node (node (node (node (lf 1597579) (lf 1026927928028200990) (lf 1597579) (lf 1597579)) (node (lf 483379) (lf 16577101844) (lf 483379) (lf 483379)) (lf 8389369941) (lf 141304224719037)) (node (node (lf 46732801155093) (lf 1035935128759353396) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738221977629) (lf 130851011411976) (lf 35738221977629) (lf 35738221977629)) (lf 15504007331) (lf 3514795)) (node (node (lf 18143888236565) (lf 963886877818667092) (lf 18143888236565) (lf 18143888236565)) (node (lf 118760746303624) (lf 120955809267726) (lf 118760746303624) (lf 118760746303624)) (lf 16040960235) (lf 3522881)) (node (node (lf 53330676293657) (lf 1144050657881211000) (lf 53330676293657) (lf 53330676293657)) (node (lf 122610110881943) (lf 130852622024736) (lf 122610110881943) (lf 122610110881943)) (lf 16712114357) (lf 711652313336627224))) (node (node (node (lf 4764852231) (lf 109964249595944) (lf 4764852231) (lf 4764852231)) (node (lf 516135) (lf 16577658968) (lf 516135) (lf 516135)) (lf 69825364418591) (lf 141304358985967)) (node (node (lf 1237015) (lf 1008908580441292858) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8191020978444014092300) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 3293455)) (node (node (lf 33537050976269) (lf 1008923977362178134) (lf 33537050976269) (lf 33537050976269)) (node (lf 893009) (lf 738671708118220820) (lf 893009) (lf 893009)) (lf 69826438291503) (lf 3391829)) (node (node (lf 2885984291) (lf 711654510547943452) (lf 2885984291) (lf 2885984291)) (node (lf 48934106505241) (lf 129753781469226) (lf 48934106505241) (lf 48934106505241)) (lf 70926621024345) (lf 1026904287253135384))) (node (node (node (lf 900803497552822404) (lf 139651063988264) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362543157) (lf 8559919828922833928200) (lf 4362543157) (lf 4362543157)) (lf 53332690051153) (lf 70927023841345)) (node (node (lf 48930482233353) (lf 117660831105088) (lf 48930482233353) (lf 48930482233353)) (node (lf 96718788228421268288241696) (lf 8117414146134136815628) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9076870068535266394278) (lf 3326241)) (node (node (lf 121506572181645) (lf 123154631360608) (lf 121506572181645) (lf 121506572181645)) (node (lf 14698586323) (lf 990873288056635412) (lf 14698586323) (lf 14698586323)) (lf 62129722695761) (lf 3506533)) (node (node (lf 31338833158153) (lf 136347495825448) (lf 31338833158153) (lf 31338833158153)) (node (lf 123709622509721) (lf 130855172161606) (lf 123709622509721) (lf 123709622509721)) (lf 9187586568371679461560) (lf 878300893853155356))) (node (node (node (lf 1171593) (lf 138551552344110) (lf 1171593) (lf 1171593)) (node (lf 34638576050203) (lf 90169080578056) (lf 34638576050203) (lf 34638576050203)) (lf 141302345490653) (lf 70926084087873)) (node (node (lf 6789122479188201341064) (lf 963880280748900424) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 48933703852103) (lf 8707863078881247084556) (lf 48933703852103) (lf 48933703852103)) (lf 66527500738633) (lf 3473717)) (node (node (lf 105014032031887) (lf 126453166243942) (lf 105014032031887) (lf 105014032031887)) (node (lf 134704738771093) (lf 129752707727386) (lf 134704738771093) (lf 134704738771093)) (lf 2056371) (lf 3473785)) (node (node (lf 15906201765) (lf 1144024264971518024) (lf 15906201765) (lf 15906201765)) (node (lf 9150593986187843240088) (lf 130856648556636) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 68727732019293) (lf 1134992877333479452))))))
set_option maxRecDepth 524288 in
private def p22565 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x343e9884907ee0fcc02f824d107216d433a866910b221742cc85eb0bb60914328424d80c601842428088843716642ed41af843606bc42a869d04991bde3b7876c8d3b0fdc3ff424d849a173c03180610d3a022437b87ff90921f4e33f88388def122441c867515662162126c85d0cd220e20d7c21b035e09344ce866911dd09360318061003600343ff824d0cd223841fb83e907e61eac34e88d911aa02240278485036606e440686f70fc909360318061003600344b583f707d20fcc34e87d31272246c044804f090a06cc0dc882d016a093440147ff8cfe199c47b46f7816a0932365c26d03ce0394374876f0d951a76009800d18ad093604e8a70835f16dc10d8339066e0cbc00f801b0dee063c43881af090a06ec34e83f307b60f9c47787cb129a0d9433a82670b66030c4cc85eb0ca2193412682bf05a6152c268887b119216040e9821f0b4a09044528705052a1a8c38c82da8d3b086c37b8871035e06ec242848909ca0eb453f85cf07d20f7434e87ff009e235433a8ab3122d1ffe3d5867515661f3a34ec18f0ffe19d43d588dd04da030c07286cb0d3a1ba40f381d310c91ffe00d800d036606e405a8ab3126a20ac3ff8a71013a1f3a538c06500c62984538817714d129fe477851d0cea26642f58a2b8b42284e299862a90e3004c00684d7863603e402f41af84362ad42f58a210b9e175c37b85b706720cdc197801f00362acc0d786510c9a09342a584d10a2214342c0837706ca10bc1f282bb02b218b411c8207073e19fc3d588d506ae013c549439f8f76256444a8903038629fa0d7c337065e06bc1cf864b05aa11541f08a130cfe21c43dd84d71205284e43287ab11aa135e0278a86873f2ad42f585cf0bae16dc19c832f003a0034327854b09a2144428684d7073e0ddc2c08221039e284c33f88e5110a23540e183571455284e11087bb12b2225448181c3009e284a1cfc3fd073e096c5c5867f0f762e0c4814b8b8f5623545c1c04f142906be19b832f035e0f9422a4b1180c6018404446f78436018c0308013001a022418d805f18b61bdc51085cf07e22c445598ab5956a19fc33988f2956b238433a8966956717ac315820b0c5d2886477867f12c51bde10d83f70a361474477849b0cea26642f585a10a6618b410184ba81a7034c12d469b965204ec5594395872a2ad40928abc872b04bc0908b388437139419c832f00ca018c0308013001a21dc1ca853710a226342a581d30bae173c288850d12e223ac1338b830436022402f8c5b07e20fdc11d8b1112be22840b381c30fee06745c3421b92e2006c006818f0436070c4508221047608dc0788157056e02d44c883e90cee257a10dc2c304ce074c19c806700ca01840f186e50dce1a8c34d86f70e3a086c16d8293042e14d414788c5052a09f44508a21046d2e0e487885100c6018400e800d075a070410181cf03c6088437482390d3a025c62d86cb0112063c07887c7009e039a5afc69f0d990e561ca898c95eb266414788c8954711440c64a9f844616dc2fb8580950f019c0318a8514c6086454f4a65844208da1cac85103a60e5453283ed07e2243c02787c694cb0184031804d0112063c19b832f125a2994487804f0f8e0f941fb81af036a25244af882308aa1fdc217843b08362fe2532c5cf0bae16d427283ad07e614441fc83e112be25fc3e389490b62030c53286a30e8e309421b843b0872208c4ca82d50ca5299613686c70dca03840f18097013e0704450823b844208ea1cac85103a61394009800d075a0e5453283f707d21f1c02f892d04da079c374869d0d96317a532c06500c2257c54383e507e224b4532808718b62c440b387f708362a8c23d8b8316be049c57a4b11866e0194030842d085e2a9615d81649547019c0318b11171608645d14a6592be0cdc197806300c229942378469011206bc0da8455085e2a92543c85103a6004c00683ad0f8e017c13681e70dd21a743658a6508f6039462f80c3125a0f5c4a44a6580ce018c5518a6504322a1a62fc06300c202240c780e501ce030404e8823035a1fda1cac4e5075a0fcc28883f907da0f844af897f0f8e24b44a485b104da0d6c06181e70dca1ba4351869d0e8e1b2c1ca846d01c931763dd87cf0cee1eaa62dc013001a316607a805e98af0c6c02f4c558f2a1d1a53fc04f14fd1b163b286c48c6b103408a4235844208d2318c6350aee18c2147c2230be20a3a4e6c26b04ca2732629c5bb01920d741d244b78afa12da628c223051131362da8c4c820b16e40eb849f09bd040608282490201313e2d384b48af30e7417a42f785c60bda1c5c99d12c619ac4774385870a15e41c540af815e0e1a626c2770bbd312e2cd85d898770c2461d46ed8f0a1bb2624c11d0865311e0b88c45807e01c2379c02d03c2015234bc6970de5310e28f833a8dc71d5437146ef8f0e1bba620c03b00e530fe0398c27984e1bba61ec413067530ee01e8054987316642ee47738f1a1dca391c7850e4530de37087870d4d30d612086f90f2a1c12619c6ed0f0a1ab2618c03f00e5308e16a85eb184530be3568c2d8f0a1ada615c7850d9d30a63688c278f0e1ae2612c35b0729308e2db844d0d061942610c2d30bee0a3260fc3a3075603242024c1d80da06d40b64c1b84be0a5416e4c198932133a2e0c5ad0b8126be12f8269135d) (ReplayFast.packedGroup 6 0x15f43db84e106b6027c17480e1072e315436343398cd6007c00d833706ca098419c857d0f6e165c04f83fd153e1db23dbc8030bd624e21fec677033e098410e8597013e038436686c70bd61a8c4c388cd0e0a07544044339865e007c335801b066e0d94130833900ce019400e82910b0212843db84550ca20ff23dbc677044e019403181830f6e233440182c1052a165c04f81ad03ba0af45a947b7866e1edc31781ad085d1ede50983370f751ece1cf82db07da0fcc13b869d04c20eb43d987b70fa51eee0ae842e8f6f09141218261043a16cc033806501861f0c49187b70f76200c33580e512721b1c2f586a305221c1445c8809858209023e1c0c3043a16cc033806506b6165c04f80e30d8e1b2435186990e8e1bec39f8c25045e0dc4149829508c2314445f47b38b66236447087ab06b6165c04f80c301c61b1c36486a30d321d1c39f8c2508c20dc23cdc8210d910ff649c8597013e1b3216dc277073e0e342da869d035e0cbc00f8013001a017c17a82db07d20ff43e1804f08b2013c1978013003e0bd4123879a8f3f126c270479b8f36142454d479b844e0074006897f09c2126c0e789710386212222cc4f705d62a821fec7d30f550b6e1cf838d0026003413b805f0d3a098411385b5035e018c030801b01720ff422c87ab0f6620243cf82c50112165c10e818f03721e6c14f80a105b608bc38dc71b10431e3437d4809849209140328063030612140c64459848a098410e85b3075a030c22c88fb11b2013c3db87bb01ca1b1c351870504820b1c16082c5127222e440a844d0fff17dc32847bb849209140328063031e06540c188148f6f074c43544598186092412282610b66019403183ad0b2e027c3d388d508b209340c68811058a07745b28b0b02ee2cca0eec261043a07840ee8c35046111660618249048a16cc032806301c6298453486c70d461d1c612843702ee0634408439f8b6a1a740d7801b002600341cf85db04ee09d422c83e907ba0fcc05c891f11221edc47f805f1055116622c83e10ffd11660d785b5073e176c22c82770d3a004c006805f0f760f5c3ff47cf8e3a1b9e3be86e68f7716d42ed827504ee006c00680b90f9e225449187bb1056240a3e7c5b50bb609dc1fe82750492091403280630f9e208444287a30cd603044568aa310112086006801b0b6a176c13a82770172208446c87ab11aa20ae04f87a69043003400d85b50bb609d413b80b90492091403280630cfe19ac41080c11056205455189388ec31e543b0482b8182027c41587a7123520ae2f5865108a2208a3e7c01b001a02e419b806500c6317421680c10f9e200c04f882d11e620ac335818d08a22682416c677083220b446a4803926a19dc46c47cf915219dc442439f8d3a06bc19b8013001a166c2cc859d0b3e0e7c4468891113222a41f083dd07ca017c4448895085a1e8c027850308322a9a1cfc01d0b3e00342cd81cf0b3a166434e81af066e006c009880307c20f741f2805f085a02e41cf87cf10ab1ecc49388fb0386013c424c50315051f3e3e781c30f7e25e4483809f083220b60278a6e8f9f20b43df87cf0f5e10642818bba905b027c5a08a6b0832013c48b48038b321a744a88803127a19dc46e48038b3625040e1859d123e00742cf800d039e006c00983f707e602e43db805f11fe027c0278a6a88b311641eb83e90fff237449e867f129111663ff8459123e23641ee89230cfe24b23ffc275110a22441ee8895097b19fc45044598036003413a827701721a7400983ad0b2e1164410809f097a0f841ee805f1422013c3e1c8d5120619fc48744bd843a0974124824500ca018c46e8803052a08bc37d86990d9203840c781950306206222cc69d035e116446e8803097a074c4374459835e1a74410809f0036003413a82770172004c1f0805f08b223540278a730a1223aa22cc00d002609dc1f0805f07ba06bc34e84591042027c2cb801b04ea02e412e8249048e09142da832f00ca018c00f83ad105a15f42708579031a1f0c33f86770eda17ac4c847c392061ffc40d476d8cee19ac36685f1134111663b6801b001a09d413b80b904920914032806308b206343e1482d848a090c033806505220f74410809f0b2e09741d6882d0d9a25ac334895e8d9b0874335819f11a2038414a86cd045e1a7c380482d848a090c033806505220034009827707c2017c1ee82750ba216d434e81af003a19441cc85810936073c1cf867f118a21dc0e984bc904309dc3d587b707ba1f4e3dd867f0f8d1db600d800d04ea09dc05c82450486019c03281d50fa612f43b68803848a090c0338065117a0a442fb85f112aa197c4a847c3802600343e189451042027c1f0805f12161ffe0278a7088b3006c006827504ee02e400984590f86251404f83e100be242c3d3c04f14d9116600d800d04ea09dc05c82450486019c03281d50fa612f422c876d87ba1db43d38c5d0be20a423b6c09f0ed91166124824504860cdc197806700ca018c45e82910bee114c22c848503051db613b82450486019c0328013001a0f841ee805f0eda240c45a866b052217dc48d47d384ee004c00688dd0f560f8404f805f11aa1db602784f714e512f62cb821d04ee174412e82c1052a090438286a30df208bc116809f0382070c3db87bf07ba317429984bc8d3b06bc42a88510026)) (q (ReplayFast.packedGroup 6 0x24c41ca806100ca006c00680bb02d20ce415d8998872b019403081670ff6028422c8770867322944988597043a0194030801b001a0eb41ca816702d2025c05c829307ea0f8c1178963129a1c0420c835b0d3e1d0c1b841af83ba066c45280e70d3a09840d789130d960ce21cac931114a006c00687fb0176028421087708673003445289310b2e0874032806100360ce404b80b9017605a4149822f0e021a7c3a183ad17360dcc1ba835b08e625341ef896287170aec0b4433980ca01840b387fb01420e54599432f93320ae633b88ee84db070c24b40e783ba1a740cd81af01ce1b32115c38b05aa12f2073c18f114a098410e81b90ff606ec3e5809b04da0a4c07386c90d321bec115822f0382070c2c1859112ea266429984b70c55039e1d680e701c2013c061891307b62532136c7fb114a019c032826d054a0a6c57a426d8ff622940328061003600343e580b301362adc595812f16a1066e0ee806500c2066c3fd826d065e059c0b582b9133223bc33b81b912c50cbe13681dd03361fec19784890d990cbe03280610f6509b60ee819b0ff60ce4489832f12621a740318061075a025c05587cb04da1edc20b81590d9a0f6c214894d13320d6c061858f06e21cfc3dfc6990d92038c3ddc04d01111ede0ee819b0ff61edc0ab81b912c623bc1c58677133216942f5862e8f6f019403082b502d11ebe350871e8337077419c8913065e24c434e81af066e0194030801b001a04740cd80b501ea03c41fa8963085e106c3d78b71033b067447747af8f5e04840968ba114fa2e3c0f0823317111ebe5678afb14ba048c0f08adf04662b520cdc11d03ba0ce4489832f126206bc19b8061033610bc219848907ea1f2c04e87af0f6e2aec560856313191ede090812d056e2cd23d7c06516520664477419b83ba0ce4489832f12620194030819b08b20e7c3b887a38266047c564477180ca01843b8445980ca01843d7419b83ba0ce4489832f12621a741d6818f0336106c4b183f507b61f2c4a6826d013a030c07086c70d461d1c22c419b8336077419c8913065e24c434e81af0f461edc3e583f50d991ede0328061013a29bc5978abd03c204b45a0820316a1066e0ee833912260cbc4988087033511661d6841b0842258c4cc83db036616944a688270b66030c612843f133a17ac22c419b80ca01840cd87af8836258c1fa87cb013a1a6e1ca869a83370194030839f0336258c1fa87cb013a1dc61ca8b2e8337066c02e87ca873f01940308acf1672049c5b8433983ba06bc34e832f06721f2c3b882fd01f2316c139893100ca01841cf89990d961ebc3fd87b3856a05923d7c337023a108421987a2873f08841cf477183ba06bc34e832f06721f2c03180610ee203c4044477184e608843b887af073f16941cf47af8ff624c419b806500c22664219842116f22b9c0938b588f4701940308b63170a049c57d477180c601840da80888d9714244c64339801a0bf4033806500260354027805f080a1dc419c8a7915122a9c36587fb056a2a3c302827d15e90ce6027833912ea16a427b89830936073425c477180c6018424480888d9701940308a7914be04bc553432f83ba1db4477832f133a19a44c64459856e18ba197c3ad035e1a740ee83eb0f960f9c48983d5065e004c00f82f5129a030c006805f009e11644c188ef0d9616e44c68675133217ac12686508d97013c16a887b104e26340e981950a121b2a3b6c1dd0d9b28844c644bd80ca018c0688aa2873f0adc11c427f809a0c820eec1af03ba0e7c34e86cd04fe225425e88848d9b09fc1c6832f003e004c00683f707e6017c17a87a31112013c22c889d0cba0ce444c465d8b6a166c3cf82470bb50ce62818a9a84ff16d42cf82750bb507762da869d035e007400d8013001a089c13f85db0b3616740e781dd07ee0fcc05c805f10aa0ce43df882b120d0ce60e1849705021eba0eec01d044e00340d785b504fe176c2cd81cf0b3a16642c1869d03ba0e7a140c09f167907760068261044e08742d9801b075a0a0419c892312b2259c0e182a1045a1bec34c86c9092e240c1fc80b918ba030c04f8b4301c2038c16b81dc86730a0413083ad0cee200c4bc81c3067231741fc8917092f140c5da4339843a030c04f819f04621e6c07042db8f1a1b22140c337085a236447088e511e6070c20c8bb084ff1a741308227073e16cc1c685b5035e0cdc197806500c6006c00683ad0486091412485d104ee0b6c1f983ed01721ecc14088d911c21eac2cb809f01860ce4458849711ee09fc2f58651086e115461281830e8e063c35186c701c109fe46c859711c20cdc0338065085a23cc20c8b63165e2d2413f81dc892f16cc1c68337065e18dc21c82cd08a607745b2433980ce019414885f10bee23cc32e88f685030e3400f801b066e0d9400682270172092412282430b661f4c061833912460d6c2cb809f050215f424b88bf0be22a7c4b3865f12d5125e2cb8261043a16cc032806305820a540ee822f16162ccc37c86a30e8e309421b8177031a206a140c261043a019c03282910b0222fc24b82c1052a07741178b4b16661be414083fd8d461dc42b94339818609241238245048609842d9838d00ce01940cf867f0cd60ce41fe8291125a067c06185b30b2e027c07086cd0d8e194435184370e8e30921fec0c30b66) (q (ReplayFast.packedGroup 6 0x16ec2c346c38eea1b0a3a5c77d0e951b3e36787850dad1e4e2e986888d7f101c35f46df8e2e1b7a39fc5290a4e160216dc2db0e7d1dee04780a28ee30564217476d80460cea325c64b08ad1d26322854c8e8f17c4145471f85ce160238dc52b06751c4e3c387128e1b18fc2a646dd8eca1b72381c4070c8a1c0a382c4070e0711fc22b46fd8b4618b237dc065012618d2374c09308260452369c5bb0b6e114a366c7650da5187e565847715c9185630a861f0b0103ce079805e8a4b149419d465183aa30621d2c32d066a1152066c0cd07490a262db82d30ffd08de2db86508397088c1558239046e0a2401c81cb0126009a365c5e50b5e196c29e863a8d930884055827304711b1e03886b780a61adc3c286a4831b0924122818c8d7f120421846a98eea1aa22f0c5b50bc11a7634e87928d4716d461c46a18e360ae234fc27718710a0e10f82828307092412281828d371e543c9469982ee0432317cc2b0d59161e068835d074d151639387750d7512f610c85450ece1d5435f807488b31c7c3908790873f1df437e43978f2a1c32097c12f16590e562d18388857f2cdc55c812116590936175853917bd086e2568580836f03141ad8396835f039c15c41898b6a086a070c3770b01030634e8746801b062400680e100ca01840d781b70182059c21484bc845f0b4c1cf40c180ca06dc031824d030a0f7c1fa83eb075a025c05580f5018216242c5888c81830e542d680650182210441e88451066201c1ad80c5045e1a643a48779184a0e5c2e3830914ee05cc53d422f843a019403086fb0e7e08bc1b88293082e05a2060c3950b5a030444688891122142c1ad82be818316b410e84590b0e0a4c11780c10df5161e032806102d2105c21485ad0b0e0d6c1b8873f01831a643bc80c10b8d161e4a8866d1291116610e85ad00ca018447d850b0b8e1de434c86fb045e0a4c0b4842908b109360db806500c211f40b380f504990f8e3508702872b09bc13288328573087411741af875a06bc00683eb05721fb41ef87f106b603842c487d704de16b41fa87e90a160afe2e387790d321cfc1b942b9801a06ec0d7800d07be0fd41f580e1057e0ae219cc5b70bd6193215cc5ad00ca018c1d68339082e11f40c28395100e2054408881904de162415c439580ca01843648395157e0484598439580ca018c0ba817316090afe07a8b108573142c1ad85c706e21de4115c78d0e7d06be00680e1035e1f9433d87f6835f01840dd822b023e06ba115c06500c22b140dd806502662db20c8c12b16d9039611580e28183141c285890e801b003407080c111ee198447540c1801a038433d8665132900360c480e10036003431780c1091211f4214842507c602d436582b90fca23643d5819101c90ae600d800d016a19ec3e387f7125a0654072c09d0d91030607081890c5e0eb415f8485089a10dc22380c10d961eac1ca80e505710e56032806102ce1f940c883950671039607282b71109039600d800d044e0aec05940c18b5a018c0308013001a0eb433d826b0d961f1c4a4869b0182065407280890d8e017c35183e70e8e309449642bf8bd616dc32882bf05a60b54365869f0b0e1eac33d87c68d3f20e433d88508b0f03041388a2b0b5a1a7c33d850711622194472821f03a6161a34fc5ad118a21dc4b8821f03a614042c3c5870d3d1b2e406867b10451b260328063160e2cec0bb8b288d3f09042e387050d3b1e543bb469b80c601843dd462f81c212f625e86710cda23aa25ec9910cf623ca0cdc26f0b5a066a25bc19303cd125e3b786e888b324d4336892c87c70194031844d0309034e22680d2873f019c03282230bee0a421c5c71d065f1df43bd42b9803600342f5862f0b46169405c42558b4218ba11ec0e504572d7c3c0419d844208f20c4c0e1033a062407041dd8bd618b20cec8e10cf6257a0cdc1e70b8e064e374876f0efd062633c867d11d5039e410877881c31a740ee819b114a0984073818901c20674115896303260cdc03280610036003405c8aa5085908ae3e588a5043a01940318061003600341d6847d0852109c0c28999126202e44138591013e05940608293045e1efc37d419d83ba06744cc88ef0cea26320cec1890576077403281890d3a066c45280e701c201840b280f500c60222070c1b50912258c3e580e1013e24c40c9c42b065d03862448963065e1f2c0ae8489031e098410e806700c20eb4215893107fe165c11588270182038436486990df608c40e081c312ea14cc10b418981ce066c0c9818909121db20c9c01b001a0df405d418983ba1fec073819b114a1a7415c8189032606744b14193802600341f583e70f96017c489809b0f4d06263fd833700ca018c217847d030a209c0c988ee830b061412a8188857307743fd8b3700ca01845b681af824e2b2a073c1dd03362294032806101ce06bc15c81670ff60ce404d87cb07d6258c1c58395873e05040958ac28717019403084730f450ce603280610d361dc215cc1af01ce07740cd869d00ca018419c891305720e2c0ee819b035e006c00680b307d61b3215cc8a5003600344cc8591072a02cc1f582b912c50e5604b8261043a019403083ad02d202b414987cb045e013c37d86990d92038c06180c1129a209c1ea822a867306bc0ee83e70d9906be073869d03ba066c0d788a504c2) (ReplayFast.packedGroup 6 0x14044fd49f589fa141c4fa49cf93a6275427c89ce8e37019c38d4a5d8232266408a4a2b871e1f3e01f82ec8f3700f41764285850a04622f7c2310f36038a1ecc35d07b20e9a170c7cf05c117b62f685ef06752886167822c9427056c2174a118b16171a4e6c5e504590a36089828c935f19c413585ad07160b7a4d0c407069e0cea4cec3530a95195616a86548c9f121c4aa43a5865a0e9422982d50c9d1bfe24b86fe91ff23fc3ba499985a21c824c6c489131926560a58991881a10ba4c6c5d30c421a424c3c335085d260e2e1838b05b925fe23f88228c6b022c31a4971978a25c419f820d17992226015888890e30ddc1bd887092f305343ba497584f603ee206811881db03ec076825a90470d3c411481b90361a924b8cbc512d70d0456e49678c42122c21883350a69258e0df800a92b31b0439d4815811e20524aac6210859071635386a50dc21c8c0e284e705dd254635a86ad0dc61c8c17784f109ce07124a6c1bf038925263658736928b0d045e2494188fe10c2145c28b067524f628f854c8dd306043744077865601dc3ba49318b5224c23d9c5f10f6524e661b81c48bf30c1c2fc47a3880e057c3d149358d822272498c1cd14c924b628f86450a8d249e13d81ee9247010417183170af1247e13285c292371ae4368810c922f10c421785a30bda1602489c3150ca1242e17183150af1231604788c4920f17dc169864e91ff0b4408c48fb843230fc3be48f78e2a182a479c17508c622c2477c03d00560c243b38827111123ae015803b11121a9461688a491cb05c43ae4815807e05c4005881491c311f421643a981a20ea246ec0fd01de096a46cc273047123561c9857291a30de443848cd880e11f421748c982a21e2e04981188bf31c1c01e838f0f150a2e08c85f9051523160b9810c808b121c21640438086011412d417d82fe05f245fc0930eea10cc08c817f0e4122f616985f705151b3e36781a29173086403ac77d184e01d2362c2e30d8922c644e81a3115b1b7435e4035806a31623aac1510ea922a6025825a914b05c403848a1811e029244ec17500e12266049803506fa03d405a436587320d9244ac625070210ca406c51f00ca2032448c1e11875223606f803b00a5222606b80528ca30d2c32846c58a3e1ffa26cc6c50d650be626c82f8910b167c13a85dc90f702cc2d580b490ef122c21848718a4614842c0486f816602d42d58a6490d7023c093869890cb0bbc25f854a90bb0e3c176477d837e1df205ec7f70b02148c19d40b78a3e1dba007c0bd001e02da42cc5350fa7189430b87f70fa6160242ac4af095a1fdc218842f0c2e038240cc127103121460bb80709093188429a48458d5a01aa420c5d3091a1a4241ec029105a30bc03548398d221a3c2f5865490670b4c2fb8654843712bc10d482d84323102415c4430ea61ca2413c7230d49208e32284528197032c0678026903730b40384819811e043240ac6b900e107b60df81ec90231354179480d869e30f23c6c39d05e51e2e352872305d91e1e32a868a8f0b051c3ba477d843207b2178c4bf071a0bc23b3c4c505dd1cae17785430ece1caa3bac09302291dbe1a584d50a951d7601d80708eb70d2c17a445988b218323acc34d008e01e23aac09301691d360bb8699000a01c2328c4d505ed192e2dd8c1e8a4b019c292463d8a521c32079c03501e518ee1a7864a836f16cc0db45b18b6219422bcc3490af102be2d580ae899f16c426745c58b6630922d6c5ad0b8917262d685c88b8716b42e145c78b5a171a2d7c5af0c7908b62d7863a843b08741164231843a08c23a3c2c118351c8611187468e070d3c38146eb8e421baa120c77d04811c5e3be875a8deb1c5c37a46c18e2e1b02005c78700151b863c386e08e871d643a147318eb21cc2397c76f0eb91c9e3b7872e8e2b1e343c547098eaa1c5234ac7750d291b2e3ba87268d271e143a642418e120902005c69300151a5634a800a8d3f16d434f4363859e1b2a066c36301991976286865c8f3f16e43cf463580ca18d2404c26f1399201e2da8c4a822f019408b411980ca046208dc06502350bee17182fa85e70b8c179407980c601e2326c5b70c99200e13589ae8523088c14846558b6e1952327c5b70c9d0a2e111828a83e7019c0f9411580ca04521b2c2e506c9177e2da85de8bb716d42ed45d98b6a1762329c5b70ca517762da85dc8473088411c44e18b721382271c5b909c513762dc84dc89bf16e426f42f985c60be217ac2e305e9128617384a0874716ec1d143ab8b760eaa1d4c5bb0751003632b800c8ecb0f6462947538eca1d4a0f8c065004207c408c47ff86960cea3fbc40b0fed1d9e3aa87668ff70d3c203848108a91f2e01580dd00a51aae38b86aa8ee716843164707807a1f2a2b9c2410ae61dcc383417d82fa096a3fbc4090b01016e3fb813900b51fde566812d16dd1fc634b86d48e170904390870a8da31e1c36847ed8a3a146c24d84e28faf172c34846af8f0e1aba3e9c2e506751f2e06f830700a51f1e5e4860117a11ba603286e88f87088c61047bf91c623e433188f0851b088c168828c8f6f037c02947b384460a321d3c5bb074d1eae2c0873f05ce0cea3d3c35d0b011e8e23e837d085d1e5601b814d012602ea02dc123158d016623380df0345000602d800100b108de16a82368b0f)))) (q (q (ReplayFast.packedGroup 6 0xbc59e4443871e05cc22181230e9e1d4436886cb18c60432085c7f1021521be368874f08891e1e063886e8bab175413c819d0aee16943c349fb86fa193a4fbc6291871186630c8b0a93a713bc4fd89f709ea274a18bc041062d11e616c84790349319e01d888898cb0ad405c4c63800a21723b4c1bf0ed12e0e20381591705318619a843298bf05d46224c5d897e152262dc6130d1931662dc85b50a35096e18d825a850b0554142494d83c2253262bc6a30bba167421949998df623244cc8b8898a7123418f4c4b8b52236261fc3cd0b8d1b1e01d86c6983716dc2a440f181e205641be8c1b086930f62da85b70d1d297e2ce83f1189928ae35d86cb145519461ce834908a9191e59d85a10a39096e2e9851c80970d2c26a86510a36297c02585d504b6191c2a44b3b8a3a146c24d84ba8fff0d2c26a8b3a846f0b8c3ff854d1342102c11b40e186f6038261dc04705e930e62068155086122fe0a8840d117d2e260a88b888dd305443744c378296045a2b9c2c10ae510d6244837d086906f6078848902b206f260fc0f106fa307a61ac5a1097530be23d8358984b175c201463b8902101c31d4c21823622f422b4c1f82b202d260dcb39001d1dee09180d704521dea60cc16f0df52f462d38382970b036c5c24bbb87ae1a2255fc12304fa2afa1ffc5d3090e0ffa3cac795064d2e8e13e810e87330e644114b6386fa121c5b1842e9283101c4a04795873a0bea3c5c795034905360a6878a97430d6c2b94b8f8326170a112c221044a073a594c31b00691e560b78758819b033401347218f2a05342068b290e41058e23e840702c610ba5c5c153171310342194b85826a06a2221c1730885045e20681168fef121c5a14627968610bc31387f696c72d0c30e87f6968710c421a837b0fed267628f899c82ff10340bf48c9881a232257ac2d903490d761eb835d07052b0629a833508592afe0b9810e8c5f0d440c08078822318bc088417f80c61bec0a8817e933b13544ce4ab78c52057435f45ef84c617ba073c26501cd28463368b4293e700a457a481b95822afa35bc307156d0c4618886b689df13bc40d45af875e2d8a166c2cd0b5d1a7e2ce89f2881f09945084365881e0d922d8c4eb0b610f66343869e819303241ec40cd8b76033203ac21902ea01d244cc151113105e631481788af30b8c2bc4b83890210ba18bc31700691bee0a886fa96e30c0c4aa48e1880e23820bcc40d02aa10ca0a4c1790826052408a4b6f84ee17725b2c32f0e1d20461ce8315102125e601d889c9217011c485471f85ca1c7a390c15f006e024c20689790f2a046405a84330b4a0b44390827303fa2992462c11f1189228606b811f11412cee295854a8eaf05d4231875691630c043b3454f82ea22c22a4c54f065a1522073cb3b01ce247a5b1c43b01892d7e13785c296a709bc28385c896a30df411c4b4b8dee15925a4c2670a0e162c33d89829687161428385c29683164415c4b3b8b16087259cc5a514c922a62c588a8966b179c14149af8d3608b22f4c585135d16be2f485ae96670d045f04b2f8b3e2cba170c26705c2078a598c27504712cbe13a85de965709d42cf8a6496530adc2194b1185c60b9456147578eae110a142c40d05092c2e3138580960f10c4217833b0c4e18641bc871e912306fc0f7417f82fe024c1454105820a2ff220ac04708291e3660283490f191da613e81ee8d93167c3644105867a2fa200bc017020a0bda37ac02d1121150e2a186f50ed12c1624d84dc8eaf1d5c360807080af209c02b476d807a0c2461d88270ecd1c2e13e813102211a4e19e8bfc882b0d343998693088a05bc03c4073843201ca165c21f05961c2a143c065082a0a1c3b64865807e1c8c4324935945600fc49a872c85db0c1c01e838f10560bb257ac13900d5255601e82ee8b8b101c23f89548ad711244da4375880e14921b7c3750ad60dba062c0c50b892b5620c858f06e922a613285ac85f3012c17c4049809222a253ac2d5023526460a989909383064c2e349ab810629d24d3c9c1134e02744d549e195062fa24d9cbf5153a0c345f449ab813627824d3c9ab134d1ffe17187fe934b08a44d249ab935602844d94acf826a2d72563c047069a0bd2408c34b10212b0e06483a693bb00f442e476d8eda04624e2c0e70461066e283819a9383269c4e0809f13891d760bb875c93ab10942d1862a8d3f0fdc34f49d1889a0b54329481b93ba275427689d080ab00ec40d80548faf18743eb4ac1861a0c1c5e94abf97aa2ade1818be08d6f0c1c5ed407380761adc0394a79867e29424ebc9d714f22a4a3a6cc2b185a1d3255ac4ad0fed2ace357806a903305dc0178818954f0d045f24aa5868e2a8e1a08be8903320640938aa18d9a1acc0354a8f86822b82544ca7f150f0cfc541c34115d929fe5f48a7d868e2b8a53cc30917a5275e180830f1521273e5348bd30616275a27dc4fb139d247e2c5891e94e70f8c3c849f9872e1e224eec50709e227e2277c4ef0a0a14244ee4a7197ce29be1a08aea94db0d045bb4a6b8b7216dc2a34a6986020c145f04a618076015252fc04905ed28365ae833f16a927d617f8a2e93e714441f685de8d3330a434c49d98a1e1e7a4ebc30117a913ee4eb89f30a1213ec4ec49f393ae277c2818a0c93af141428584ff13ad273e4e789f513e6) (q (ReplayFast.packedGroup 6 0xc2e185835886e30a940508370818b0f040cc85e8818316241d980c5018216b2646c35b013e0dca645c59d04ee0fc42ee4c89856a31ce0dc8b3180da05b23d9c27718e51e462cf8b308e03167c13a823a87c716741f485dc81c7030c1da80e285670acc3d943718b1e0ae438083e30e861e441b88c878ade1832642c535040e12e2641c427070532061f683e70d2131e63be8c27105922c601f88b098e70fdc2ee4b5f8dd61e0c5af446f88de11cc5c949d785ca10c41c447398b5212ea0c8cc5b15961ce455c412b958a2b9c0958ab8824b04940c88b36824b049409b8b2c89e7275c2794c5b98b62d640998b9698b704ec0a08b3698872fcc5f382ff17b530ee3f487eb004d288629e8a208d3b0f14331869c9787141c5af4b6d978a2a341818bc2941f0cfc5f1469d8b821a7416649df941e277c5cb812316f1283e5e48b75024a2e324efc13d02622db20e9c7db03a61f624edc139025a2db24e9c331085d27060e98c7f04de16244e040c5887e0312301c5b50b6e1a2227bc4f70f8e2f3227bc6050c062ff2279ca9b17b60c0c5f344ef89ee274c27784f30a16276a27bc9d309de283c27b89de984b02ac07f4c158946305428084f910a5305642b898f09fa25da57dc421083a24920bdc17b0af30d142bc465186822f8a2bcc33d15f105ee60a834115f503b61ce85790ca205ec076480780761d5a2ecc37d17050be62ec88070b3214d2076c2f9009203b46124c338be61932614c06306a6310a47bc58b123e1b5647b877888932afc36a86970ed10ea622483a8929b00b44a6457d8aee15f2350c0c7089a061a2bec57d0975159e135858b0d410c465f98311153508b629e822d0ace1bdc3cc4c2182ee0152435c86b18521d724a4c94906b12cf61508b3c91c30dec47049f98bce182c4fc828296a3221413a8b50835f162c0d7891e967b0b741c5891e8d9f05cc3674051831e0142509c481142523fe04988fe811b0d04046463b82f618ea21ac15908690d762ce835c942309bc5084b0782c22c1a145c0650515245e19a891693bb0c1c4ee4ac18c7e151a415c17708ca20aa509c40714251b3e462846b023e035c3674749869e1d223dbc4ad0f6d298626d84a080970c540254939805a24e4530432d865a14d255ac5450f9d23ce09b88f2904f05d436347cb860e00f44ee88270f9521de310887695670bfc49a449f805201aa0ebc1d7093e1382415c38f10561f3a543c507123d1bfe1fb8884843b087437f81e4894314842504a7f87ae0fb417a4587880e208c2c3870292b325641ac4a7990e228ca51ac047069a0bda007c37d001d146e18a84d50a35286628f89a0942b0c3c37949f586062222438c87114f11d46019875090e3083443849b593ea28ea4ccca15060628ba45fc3530a3e152a438c341143121be12f86a1852a1a843a3439f8b22179c38e8719073e0e5c15c8283012e041c0b347b7895e02f2066c30d0f6d005e023834d05c6018c00b400183c2000200bcc3b002e03322b5c3a109a615aa3ebc27d177915ae23f87d70b02190462d44df869a15ac61d449d893a137a3bdc5a90b011ce609b8ae68de305f403c41a182de0a540d0405780fa015a23bc33f1739015e02b80510e11015e5c9805180fa015c1a0807f00a2296a1ffc4af1569015e028807f1525014603e8051150e015c1a08aeb014607ae1038ad080af014402b8a870682082c0f582cb867a2b9a0f5c1eb03db07ec56b41eb8606081c568802d03d62b9423b87070d4e1a9435486ef0e461cdc0f68b710a760d620f5cadd005a07ac181803d06fa22fc562827d11221bc434b86a90d961ce4029879b059603541c683ff15e11db619f8aec80a329fc10380508ecf0cf454b4745867a2d62048c1bf012101460288bac80af01f43a2805715c51d3e1a8862f0302005461040578e8a015c1038c728e8b0d0402b82070fe22bb2384c34115951b8e2438621158221c429a430982e621bc46241df8e2a12a42b6860880af2cf43a7807f1512077c01e805106060d0455c8acb01ae015c0298aeb0d521cdc19e8ae705962bc43108309090e1a562e9869086132b2c55c80d706060ba4080831f15ca11dc2fc89b508fe2ba2165c47b0ab60d620efc07f1526076e1a08a5a83931d4c2204091811e09f434a86f11121014603e8b9318f22fa4571805103922f84046837d041601fc54981fb0121072603f8a93005a1c1c2fc86a717ca1abc1a28be30dd22ddc090806a80a331e45f4807f15262e4c571803d16aa0724046805104162f120e4cb9316aa04cc549802d17c21c1c55986a6814700b41844091978a024461989f281232f145de8999112209f45bb408d868a2f8a028c417075a04cc06b802d146a27cc11486b50d621acc37187090d521b0c36e80510ef6028c05481db03be2ddc0048091011a0d9c20681c90c9e164c5f6836d05b21d140d082cb054d0c260f0876c80af0c2401e81e100ae1d9a63fc26f03c531f61a18bee98f30d1c63c4c7b86862d6263cc07d15c51ade35b8a9298ef020c1a08aee98eb0d1c5774c73868e2fa2608c33f067a3042638c33d17a531be19f869298db0d0c5f44c6b86822d52634c34115a1318e19f8bd298730cfc5f34b3d95a22c2e1a08bac8a87150c0f647f1867e29f2051c033026a08a40514751845207223a7c74f157200cc568474f8062) (ReplayFast.packedGroup 6 0x17464c284f912dd062665f8189131d15e6278883a89d7139c27544e18b6e12e62f5871e84c7226c49487c11286098c12ac09f01c505f620c87f482f7166c25c40f381e605f453c82e305ce13745f68333003e0ca4270825510b208342bc817b198225cc275c4eb10a515e619980f302fa29e412a820d17da138400f832905ce216417184dd130233040bd425597da03cc12a44e185c60b9c26e8a31149e29642628557130109561738c3f0a66166c237418989ea214a0bec20b01e62fb4199832914d6062412a8a4d09c205f42a644e181e6062412a8a4d06520ccc53582e7003e21645fd820d0af10be619982e70bb61c7a0c4c329066629ac17382e305f21c440c482470ba2138438f85470bb717ac6424189866606242ed859b0a691c46121857b0bb518be48a8507107d09565f6820b14f209542b18605065229e4173833314d6007c3e9820d194118162378bec84ab0ca41998a6b17da30542a6897302fb11bc19982e7003e0ca43e985eb04a903ce1058bed06660ca407985b50b6e28dc5358a590ab6265c4c7866511d903ce079817d051f0834571417d81e60ccc1038bed041a2b740be8535051e264c23788ed1656325a147c3330652156c577846f0a1a152a0bec0f3041a0ccc53c82e7003e0ca43e982ca828b214c0e188a281e725141038b0b14f20ccc173801f065233340a2806914f20ccc1038bed06620b9400c853503f612bc14780f30c0a11bc286871102fa0e1c249843302ca18bc044417d8662175c1f4843302fa0592388c33105ca10c42168165070e175c0bec02500320ca4044807903b205f224ac331092918165f6833100220064237851300be125664587b3085903ce5f68019092a2ca4079846e892b2fb4008802305c611bc2898b2b092212542ee824504ee3194059842702a21c44628881b19862a1413e8a76892b0cc4008802306fa31941fb842c8923264c45182a111d911be40e8993131e19c4476428f80d22fb400c828f152a11bc3378491011218bc4ed816914d911be24a8bed0022008c289846f07d21ecc632446f8e222d0c302846f12d12d0e1538a96892b2fb400882e5004612541c1866f16de319254acbed00322ca424a866f01e7144c07985dc8cdf19bc4b289690cda2582147c06918b605b40ce88010fbe18141148b58828b29e4199820717da333c29a81fb095e0514043828e94db20043fc866d0ff90a3e147834115250a3e147808d05c6206c17380110046122460f8b4302960d045de8b7716aa09f4114819d11050a9e1718be306062f5a147c28f054e29b42898b2b116e246414e888a94db1944302881d13250a9e1538159033a06e43888513194619be33789930cf2266a337c6730cde263a388c905123219cc48842a786620094008801900460b8c61d843109120c7a147c33100460474096811914d905160fd8bed117a0a3c08e81450ca20cc417184310912021c18f82a70ddb206c5488a9505fe2a4a153c91d1232196c488428f84f607ec14787110dda0d044488bbc851f2fb40fd88bd199209ec1538229011a31ac5f688bd199205641474ccf865229e41738333003e33363e9808c9997225c33588ae8cc31984334867b133d332666486690cea268a664c9970cbe264a330c8f90cc223c2663c04f0fa1331633d896499872fb446786751165207640e866d0cea23c240ec99b0cf623d21e7c81d079e0edc4a7481d922a0ee4480480f8022006402f4141866205020cbc197103a067c4074cc189ca0b9c660884f09fa141c4b78cb71309330617384ed09e2139c42b8cb7109932fe27684f110ad32de2cd8c3e97db2fb41a08cb715e132f64988534851f0cc401187e7054a0a3c47a4cbb910e0a744594cb992e621342838976996f2fb41068cb6832f065c0ca88e2996f0cfc60741e984de07a265ac5ab070d32ce45b8295111532c647a88ab052a233a657c905075e0f1c656c90116221ec2655c5890b8132a6492893307a30b9417183d107721ed45618920994f168425a4ca5994a253c1da87cc994b0ecc1e687b881cb030c13883c101ca16b2362c065081a1b12651c969112e0a74460414180460454157811a825f10b40588430825704ac0a0812f16b113be2dc85b509dd32860468ae286cb03841b24c9f8b6a0fea632c0b918ca2caa61fc4b9040e12d222cc26708b21d0a5c7c5eb0b321a0431649e3813e278a1c5c38b13cd18ce2f8863283d32e3c0f44b058a1e2c1216dc589187d038e1ad80e305b60dca4fec10705051d0e33a82dc85a31d0c1b642b382260b4415949e785860b722e3c407086108f61e8823d0b8d010e021807893c7098c5a047ab814202743d242bf857e326c565811f1589171e1e885c683af279c4fe829913c5009e0eb84e105ce009a1bcc37907021eaa64ec6110a690cde19b8c28940b2814503867113d1259e43b83ff12cd189e5a1862706ee1862179c5bb0b720bca64dc341024e2dda0a0c12702822de2076c489080e03b264cc249048a062a15cc0a1057130961398c2498cb319405a433788120cdc19587b6992f0a84451428f94ba0a3a0d7c265035d3256308861b0e3d08e62d2823880030c3c00046fd8bda1bf2643c22b0e2a321c1b64c938826045248dc151081a1bec47f818a82ef1d740bb808f123532461a08b92991f1ae444ac6d1021d17a619a889511a1))) (q (ReplayFast.packedGroup 6 0x118213bc93b014222ba093c2e705ca287c5c0409d97da038c47881dd084a24cc08e80f306620b9c172802304420ab408c88cb052e09dc09387cd013a287c11dc619169d049e2d2822105ce0b9413988d9047618641078a25143e049c50d4277823a0044011827701690ab62d285f1055a18b213bc2730b4a077408e8331004604644658297056e29945ba8109105208c60d88b8d040a048456e4125926604740088023114e02ec0508124843b24cc079863117da038c47881dd023a0044011862b0b4a229c05d80a1056204965ac811d0662008c08c88cb165a049408481b31051077608e83310022008c1b589650b6e17ac53c871f0b46169421780bb1266229c20d81ab81422d62071cbed0e2206ac11880e308de10a40ee847312c907765f68711035608c4071846f085219f433d896081c7077411881ab0e2203cc5f680e308522e3c0b0c5310cfe19a44b640e382c2070411881ab0e2203cc5f682e7004a004417180e3039e0f742cd865d0cea12d424a898111461f2442984e514ee075412f82a10b22013c10e40e397da08c466481dd02c206ac38883310b3e22143c886c916a20eb404b812f04ee0fcc0e683dd0cea25cc3e4892f10a6252c488858d04d2013c07141dd840605860d5871105a2077459581610e010776168823103561c440798bed056a181421485a503ba0daa168cbed05a211bc168823103561c445f684290aa711cc662896088e719fc33e898e86d70dac4b6866512c90dae33e866b133d0b461b582d10e2206ac214823108e62fb2298c9970cd62582239c8530cfe212a230ca790c310b461b585990e2206ac21482d1046203cc5f684610afe0aec31644618b3216d417382e50c321c7c5c785f11996070c5d48295118219ac469436b85a203cc5f6836b1156216c0e18bb710b6070c4c9856117590dae168823101e62fb41b586751146070c2988bb686d708c45f6867510a50b4611881ab0e2203cc5f682d105ce10a41b58c3512b619f44bb436b85ce0b942da8a8d12b619ac60a897c85a308c45f682d112f619d44b942d181e62fb4546846e846303cc5f682e705a208c425d8a8d0b4211ba118c23111cd0d7633188f884630b440d5871101e62fb4476835d11ea11bc2978bb71076070c118888686bb10a447186670cf223e447882bb171d0b46388835d05760b421aec46105a30d7447388f50b1a07040d584170e2203cc5f682e311da11bc339865b0a5e238c47c8bdd04ee109c46f88db06b611cc272836b095622143af83ad05a111ce079855d17d911860d5871101e62fb421488e311da199c33c88f9171e23c21aec1ab0e2203cc5f6820306ba10a42d0862d11c617ac22ac8f90cce23b21aec0f317da0b9c008801905c611bc2cd849510762a4425a41ab8e2203cc0d5835d0fea23d21aecbed01e611841ae84f708aa2a34473883b03860ad4443446197da03cc10184f686d72fb4012801106d62a140e7436b804a004454a81ce83571c440798bed035613dc15a845504060daa22acbed0bfa11ba1b5cbed01e60d7433a8a8d028b05144b9435d976e18045d8428185d6260213bc2e505c6176a0d5c71101e61fd40d5426d80fa2c920d5c6050e222e7c1ee81ab04630ad459541ab87ba22ac12f88ab01e62a344bd859517da0b94171885b03862edc5d8828104ee322c49b81ab04da17845618baf12a60ec41b589190462144437c899313121d842a985b084db173c1fc826c835709dc5f6833106521ecc2ee896907ca11842398bb3170e06ac22a428185ca1f44140835d0b3a0e244a98383012e030c1d683ed14da17ba140c7d10022008c49b8c6505012a361738c1e87bb03cc5f682e700220b9400c83dd039a166c455885b096a144c6648993153e19fc4678969052a1ecc536805f04062a321eec025002225ec0e78bed056a22143c886c910b6025c0588267126e164c1ee8c5b92d219fc4c943dd8fa20eb41f983dd14da038c4a94c1f8b3612ea5cfc71101e61fd615d86308e2303cc5f687e70e222e7c3fe87f50cee19ac40088050b3217ac31547f58fce2fb462d8c1f0fbe2e7c3fe87f50dfe008c008827507c602d415b8790983f1fd45cf87fd0e2203cc00882e50046089c642879d0166307c400859907121fbc04f8c7b16b9307e3f38c1f17d932165cf87fd0fce2fb41ec8c5b9002307e33a87f8973f1f9c5cf8bec8e231f9c5f687110ffa2e7e33d87f88e231f9c5cf80f317da0b9c17285b50e221fd43358805182b29e430c8b8e8e231f9c5cf85990b6a0b9c00882e5004610941ec80b50fde1e7453c86190e3e1e442f887df0e221f8a5cfcbed0662004417280230862200421986710ffa0fa464588850b3a02cc1c34b81943a18623b9c7730a2d110e1718bf717be2e7c6038bcf08862e02226c44d05110afe0958489057d2ca6008802301660fac05d455d965215742b08be696532ca4604426d90b624644bd826d11552dbe60a8cb89653158c5f44a91950a144c3d68a9500be013c54847d7978a1f5c5bb4b0b82122dd254ac8f517da0b94171846f11da1974339865b11d2238c47c82eb0bb6237a542c8d70a2611ba53bc46f0a262442536ccc71231276e19982e70a6a08440bd44d78022006426b49458b460e0a40ec3b3127d1c4614a809f169d197e4cf865f1335140e281850b12ed176e1ee84470745) (q (ReplayFast.packedGroup 6 0x109e19882e506520b8c1d183a701a2115a072c09f01c9104e13289c511510eae17282e301a20eaa1fac2710b590f8e2c88585114d0f761da83af0f790f661718c4287a3302c5ef830117d50ee6171888b11060a645b643a5813a195c4768879131e231c161826b0532260a1cfc2c304d62cf21cac09d0cae245445b888b053a06ba0c9c26f03250dae29d898a86bb14e443a42db85420a64441410384ae091c081423f84ce0b6c38e82d1047e232c0c9c1e703262842168c26705a108fe133823f03aa1d0c175c29911850b7647888e904de28440ea84b685b70cbc3738a1103ce07544c242d185820a643a142bf85820a6416e42b9906a0a8441d42b592e613c44b7417b85ce05ea116c2cf04590ac619a83a4855b0eb465742a3875a32a214dc3c507a10a462918c9c850f165c15c427784e20b6a11dc2450ba908de14e839e84630d2c11b421d88261d3a0fbcc590fd9077623f858683630b8c1fa81ab80ba0c7a0c1c2e3063903ce17280b1084e03ca0b0c3310022008c05c842d02d5052617282e3088e0f6c1d1412b85ca109c2ce83e90705049e15788bc82130b540d886a081e716ac1c440e38f56223c04d87b4813b2fb4084812702122fb404e821d02c2115204ec1ab013a16d417382e508c207dc0d58425013a0f642cc81490256038c08e80f30662008c31685f1023204a411881dd03061a8c03e847d030908c65a78b2d02462cda0c1c11d00460cc408c81dd00fa060a094c23119362b740948ac484632d3c596812d157108760d58149025602742da80e3023a0cc417382e5085e238c44b8c8b053e1ef453c809b047507de0d5809d0b32052409585b501c60474079833105ce0b941ec8425091206cc62b82430e3e18642f88a0d03bb04740118331022a269c16883dd1106026c3d441ab813a16640a480e3023a03cc19983290c6218ac14382b4829304ac04e80e3023a004401181aa825703cc09583b9025602742cf82210b6a038c08e833105ce004417280230c321e445a880b50dfe10ba095cbed0212049e664810917da23e447a865b11d9042604e80e3023a2fb419882e705ca008c095812711ea05242cf8a9f02320424471867311d9052604e80e3023a00440118149035702ec64580b2829304ac093888711ea0274071811d01e62fb417382e503ba13dc15e8a9f0b3a236c21081aa825702742cc84b8824f0274071811d01e62fb419880110046049c0958c8b086602ec0fb867502922ff4210892e83ef038c08e8011024e008c04e812b191602ec1988433115624dc14f80a1169e2d6420d8969089a0ad2095c12b01c6047404e81270022008c05981dd01e62fb433a814916ba228c04d87c883bb0cc41728431086616741f483868293038c15187c7092a08240c8412b81c604740938011004602cc3e888ab0332026c14f8b4f166e0af414481490d7e0ad2093c09d01c604745f6833105ce0b94011859f153e04640848c5b0cea19dc4b0412585d62572084c09d04ea038c08e801100461bfc1f180b50e021e44107812a813b2fb4237829101c6049c11888cb052e0874011811d066204645f681dd03ee308c41481091446138404e85a5024908c6148821d0c0a08c413b82210b4a1382148cbed08de23c410e8a7909c216842d288e7072a140441d4231843a038c08e8bed0022008c118835d072a02ec2df85a306fa28ec270421d97da19844768bed0cc214c45f682bf0562038c09388cb052e29e40fb809d056e049608e82e5024a168c1c48b2907050276071811d05ce00441728023013a109430c88a7017624cc0508a1e83ef038c08e80f30022008c318809d084a229c05d893301422d3a093c0e3023a03cc5f68011004607dc1588291057e17c415689d5017609dc49988a701420a7c10e8127169d0a465f681f70562038c08e80f30022008c47888f90cb223d42f882ad13aa221c05d829b05210ac61b587be83ef2fb417382e5153e07dc33780e3023a03cc19885a3085e0a46158863083ef038c08e844d05a617dc3e181f70521113619880230232113408a42bf8cbe19c433289a28257047419882e502560afc65a84328a6319944cb423181e60ab40718bed04620ee615b8630846308842d284e10cc223b411085a509c2008c08e833102320044332836b11a6109414b80b504e60adc5ba83dd14ca08c4417439581c604745f6801100460b8c1ca80bb0166168c064835d06fa10941dc836b097316dc2f5847394f21c7a1dcc8df11c60ee43318a3b147e12e447c435d81c6047400880230176168c0798bed05ca0e0c3158b290bd60dac1ae88e2872b038c07982e504ee221c132858b053618c4149840f0ef2208415c839511b5103e132840f075a0e1446d82db07661eb458888de85372fb40718a7905361984476429b8bd616dc08e833105ce0b9401186190e3e168c46d842f0142308c5a7811505361f0c459427797da0b9c172866504ee168c1c38389084a0dac2db85eb14f2038213bc27708e51256071811d0662008c15a811902920a22239c0f30c62038c15a80f30c62038c08e833100460ac408c42b5841204aa13bc0e3023a2fb4198842f056a09dc5a782d9053e0a5c59b88af110612041444277823a0cc40118277184604543e182d107ba220c05088ba87bb0a5c58542d19016028440b42b585ce0b9409382770b6e) (ReplayFast.packedGroup 6 0x1c7c28a894b076e0e3c4b0847f17c90efe012801105ca0b8c5188a2f0e3e14544a583bf0f9202bc0e78145175503a6188809d066621241b181df06520b8c53c80e914622f4c38f85550c7a2f7a074c31114f2158404e833310920d8c0ef8a6905fe0f6451b871f060e077c04e83110c26006417283870a3a145419882e7004a004419482e3010e01fc02f85190c7a02bc05680e909c6073c218894104a62eb43428be5031613b421f456186220274199884906c6077c1948a3f14762f8438f85610aaa18f45fb4561860e006417280250022017c05781cf028a2eba28ac09d05ca0ca417183a3074e0344320870483bf0c442d3859d03be13fc28e83d8877318ac3e8436385c62fd45ee82ff17d1077e2ce85ab0b4e168c2c18575082e027432b89111232242427b888b122a13e448f877f0ef21cbc0ef430786c6169c2ce830686c70c441ca842514f2027419982e505c61c7c1b18641074624041dc884909ee2f745fa84fd871e30121dcc311072a0b9c1728363153e22dc04e842514f21c7c3098919070e025c32b83330662007c19481af0d0a235c583812f077216444374363872a109453c871f123a13f427a83630a1a06ba1b1c311072a027430989190bc6109448884170cae242427b858d0c120d8c3c444fd86220e5448e8425122202741998329121a151c29c84fd109213dc60644fd922214e404e8311084a29e438f86131232195c0d7883f09e20f3c2b2876b06c71a6c1b18868879f14b45468203039a235c5e782a1111506be212831114f21c7c0d783ce884b244419983290b7216dc535890d123a14e452c43cf922a244420b809d0cae178c30989190b0a18243c7832f142220fa1cac2e30dd906be2d38311013a29e40d78613084a14fc38f8905084e0f3c51f41af922a0b9c2968c4f09ca0b942d38387012e0c4404e865712320e542f087eb092a222c15281ae872b025c04e833105ce0b9448c8689025e2a7c1ca430786220b8c18384fd16de13cc52784f689fb0c1c18882e30a2a16e437684f7813a2424488852f1232168c3098472860f0c4404e833310920b8c183431185ca15842f783830aba167427b8310860f2f7454e8bf5060e2454484891109f213ee28e8c0886230ccc29a802500220b8c0e784fb0a3a2ed41888c0909da242227bc2e50706167419985610bde14d42ae802500220064171805f039e13ec28e8ac3176a2fcc60484ed12ee250c1de890889d7262429d887e84a319041d382510e3d0a8e17382e5058e0b044cb8a9f118d088e15184eb130213f442741d990a613dc4c040d385a6088c199802500320ca4011854b03b2034c419465d807e1d5a0b0c16102da06b408d45b18b6202ca228c2e505c611441d1465b81361ff2209c1c3082518c631887ee8cb3190410d463181c61e7404f87de8c5b14c4494462b8f9214bc3e0417d82fa24dc400841b12d105f657d817d0fdd0ad619989db0a2614d2151c2b51099039e3fe87e70fbe0a5c073429b85ca0b8c1e282a3053625941d78ac3129d18661738ca68ba30b9c28984b488530f9c2e842bb88520aec63945538b420b9c2a9460585c6145c18e460185c6021c62945db8b6a166438f429f85ce30d214bc29f0fbe0a5c441429f853e0a543f145bf8bb623c22d8c2e300ba0fbc18f458786620ca4320845286e323d444382a50fcd0b3e42b885b106a210c3ec880908420dc20f1c657075a078c42f8831106e20ec41a8853059e161a0f1c1e311e2236c4e0886683c7099c0f186e50dce1a6c38e85bf0e8e16c212cc2e705ca094412c86148aa714cc25a45038aa61a3c5f644ff8a06213427f8856887f25f44a1843f103d1756274884c8a170b9c17285d48a0b142c282885288df0a4c2378993133614141e48cab035e1e0c05087af100223d43a382af119d17be1728bd088570cc421545c3914e027432b838b10c116f62c2826b0daa170a1c5c58504d60e2c2e1442b8b4e275a168c1d911b90b1640983ab12010ace159849511150ace14985a1052a22dc2998632851b00940088019004610942b083eb0f6206640ca8c3b102610ac1598cb2850f09bc2de891105ce009400882e50032008c2fe8a11089a1a2c3bc878310421ebc16888b70bee2a7c23085a7111623f41508b49050e0b1461d8813055e0a322f0c2e50b4e320a1d9c3b3079a32b22edc7fd053e229a2eac2210b4a16022e8c4250ac116fe46388d31442218a2d8c8a3115e28844304587852a1d1c5e28bcd0e3215544d740c184d60302215c0b10855154e2a988e311e219e447643c5875a0a6c1518b11078a20722b0c2e5128914fe2d184e088570b94215838889eb0b9c17184b909b90dae27a836b132d13d629e853f1301079e13781d509ea2d7c0f3455d85ca16ac1c14531926e14bc4974495839a1252280c333197913de0ea8c7e8827162c20942b98572216a093c68b024e115465844ed89d2070c451852f115513a642d852f10a512e619983290a9912de289817a892b0b9c39c446185ce0b94110877a88af0b044fc40e58f5a221c47888df01ca236a22ac2db197511362da85b70d1510be4c7894b0f92228c072892e878f0f1c4c783c7130213a44b943c78ba2139c276897685370a8c14d83cd078e259214dc3ad0f7a0a6c3e643dd885e1ee41ee87b4885f10bc1ee83bb124910be49f83c71241))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd2079c09d0cae24542c185ad019224443178bf30ef208ac01a88fd00220b9401182e3012e0dcc1ad8901158602e42d4851c81931de4115877f0e5e24443178583084a00d447e80110046032404b83730ae20d6c48080f312322b5448283df017216a4484852f095103ce04b89150aee027432b85a10a1624244458413107d0326488862f084a00d447e80c90b4203a428e8b5a81932444317803511fa02741988919008a032420f8b5881d315dc2bd809d05ce0b9430e86150a1603ca064c03511fa0274198804501920a4c07480f39116028404f87eb183a1ec2074c91912220ccc2d48535121214bc27d40c9813a00d4198804512321de42c188fd0cae321c20c8421120a1fac241848d1912246401a88fd08421fac3bf86f70eee0e5c488809d0cae222c04f87b1018a179c2f285ff116e247441985370ac9031660e806d055e235c0b388b7058227f201ac09d0cae0ccc07483ad006a244406285830b4617342d385ab06fe246448a85351212222c13285ad0a5e13e43bf877916ba1cbc38a84ab095208a42b6860a818b00d40748a79035e0eb4172871f0192105c1c48097028e0fa41ea83eb122a24043d8821f04e2027432b82e705ca17ac54f891911ae22dc2c282c1053216b406287790fd620840798b411115087e01a80e9028e0fa448a809d035e244453c871f0bc60eb432b891d107e2d4c3bb869b02af28844344147835e00d448880e914f21c7c48281470a7e17c448e88b702ae087c5f28439087a0b1210fc3ad013a195c21b8587059a0f5c3cb8915065e087a0abc035035e24440748a790e3e051c2f888b70a7e247404e8c95120a03241d6865708be0b343cb832f02ae161c1eb8915043f2d4c41f4157813a30142af8c030ba6140a0a3c035120a06bc48880e914f21c7c064809d054a087c0a3847108be2e6460385591082300a0a3c0e9035e00d453c871f043e0b9406484170712241448c841d0fd602c404e8be508c62e4c0a3815711ae1a343e182db1789087e04e85870c822eea064c035035e03a41d6809d0cae15fc2f180c907d2123424383eb122a2e5c5f187b1043e24642c283f50ef21c5419f8608843f027417382e50c2a235c1468bc8819315fc01a8911035e03a404e832901922f8c0cf8c9517fa155431e8bfe833f02741528bff0ab21a545fd40c9806a2414064891101d2027432b82e705ca0b8c3098919054a0c1c2e983f107ae13743d889010b0e24342d980c30622247454f88d7116e09a40cf821f05820a6416f871d048213342648c0a862310e429c8c06860f1a4404e40c9806a24440d780e9013a0b8c517871f01922f5c243861317a60a945ef85590d2a2f6a064c2e318e100d6074809d05c600d45e980c9090e0cf45eb40c981d202741df85d306220b8c01a80e9013a0efc5e985d3145e06bc38f83070192100c22a86410d1232543098c1088ab0b8c5c883ab17b211ac0cb87bc819300d41718a2f01920efa183c2e3006a28bc074809d077e174c22a83070a7e140a22ac0e909ae0efe1df82e301d2004400c83eb087f017c27943bf85c600d45ed8505002200645e984f3057a297c02f42bd931e0d5c4b24035835e03a404e82e3006a0fc41f582bd09e603d453c81370d210af601a8a79019303a41f8851d0b4e0fac17180c9035e027438f8587054a07dc1298838806b03a404e82e3006a203c27985d3057a0c462d18690857b00d440782bd013a06bc38f8307192a184c5a18c6d006a203c04e81af057a1c7c1838613067a2d0a183c0e9013a0b8c34a84f2857b0b8c4cc8a32854b027431f84b8826f027417285a307120366309871e806b03a41d6809d0cae0ccc17283e9091a121c01a83890b46169c29a84ff054a013415e8b5517c62e4c5f48313026e0ee4398834501b21e0457185c900da1ff215ec2e50712168c2d383330a6a31ba152c3330a6a0a94181833f15390a96199853516aa2e4c5f48a9301ae0ee201ac0e9013a29e40d7833306520dfc38f870d01d2006401a80e9013a0a945f5848717c6123402b8089068608345f442a581d2027424383030ece03a400c8034835f03a4172801905c615d45188425035e0e2451b8303006a285a140c2811295098650b8303146d06be074809d090e30f2074c2e3035e077c0748a31146e0bfc51f41df85c626d451940e981d20b940ef8387012e0c1c1888417013a195c00880190e3e178c30982bd0bc20a943fc899300be214c05788a30b22098215ec09d0622077c38f861305ca0e1c18383310022006421880ad00bd0a9607485e10622077c38f8515013a184c2f181af05ca0e1c04b8307082e004400c805f015e138c15e426184c20a9421f42bd813a0b9c172868b153e0af427b83bf08aa229c44983bd178d13de04e8657133622ac47a8567119d138e04e833306520b8c3428a5f0a1a151c22c83bf12a6268c1268988877f16441df445985c6227c449824d115d0efe04e8657077e10fc1508370887f18345398b40877f097c130883a835f03a417281df070e0c1c1888417013a195c19880110032244421281af14f21c7c2f1861300be20fc48c80af015a222c21887eb0b221a1415288d7123a0b1c22c40e983be0c4404e833305c62124074842509ee29e438f8bdd17ea1454480838f180a11fc2c340e983be0c4404e856101d20efc17f8a33146e) (ReplayFast.packedGroup 6 0x325430a8239018213fc28e81cf17b62d6c27a84b917962ed4140822908b1030611c809d0cae0cc401185a10aa60a7c31984e503820aec08c89df01cd02ae07980bf019200d42008a790142011404e82e705ca030407c81470c2a16840a3871f0bc6027464a829f01ee0b8c27984e5090e123431980ab12622ca2055c1c101ee027400c8329015601b404481690de207440f1414785c6098451840f985c6011427980c90a39030617180bf008a028404e80f3019200d42008a79090e123407c8b6d028e092406382390576027432b8331004616fc08a89df0fce1f543f987ef018220120a3c04505c602fc04e80a1091a032401a840109e60ccc19480ff048e15340fb40f9813a0b9c172861504b2092c07f40f381921a2c04e40c9817e0284022809d0022006417185d307ee10fa05fc0bf013a0284064868701f2011401a839516662b9403d8be1163a055c23f833d17dd032607c8be101f2028405f80f305c62f540228035013a195c18083d90a3a0324497898f12961624655835b0ef208ac19e836c81930b8c5ea830107b20e5451d8a3f013a0b9403f8b1d028e03242aa8363192a086c0ab86410d15051e51d8a3f013a051c5fa81970b421c7c0cfc61318f9065e04e83330e92055e1718bd5007e06ec5ca80d508b60cc45f8848f1892153a0a3c09d05ca325410d863f0d1502fe0228011003202fa092c5050a12215a07cc045006a0b9417180f9024a2b0c0a3893307a61ed20a3c3c907961f32092c12507920ec44a7412592660ef449040f98142011401a809d06660b8c342868701e6049407c8937127624842f2814709ea14342728535125214c45ee82ff013a195c116886c828f24ec199832905c6151c126892a81f30ec44a9833301f20f640a3850d0a6a250c2978362828f255c19983290a8e251c29c80c8824b24bc1d8894a81e7011400882e500320b8c56180bf80be0e52050c045006a027405080f3017e0a6c0a38681084d02fe0798329014201140ef809d066228fc5f08c9506c602fc2ed86810c26109c2298bef17e2117c4b085550c7a032205fc0a117c2011407c82e3103600d404e865705ca0af4092892f12c2162465587770ef23154115815712960e9c561842708a202fc3e48271032e08f20abc35b0b5e0db4412847108362e540d687f8824b01140508be1057a03cc0ef809d147e325407c83d905c6206c01a865706ae24942c48647109607040f440f3813a1a44050804501f20f6404e85cb01e503e617189ce81e716d401a8045014203e4198842d03be0e5404e833300220b9400c82e30e3e03a4320863f0746032407983630a6a017c626850d024a051e0a383c3076e24820a3c93f07622492092c2e317c22f541ab8125127d03e6198842d125e25844c983c3028d03ce1718555010e01fc5f08bd317c62f945c98b1b071e1972074c68d013903261718bdf17ee0bfc5f540a1806a02740648a79014203cc2e6871f01d2190c34640e981d20b9c1718035019229e404e80f30b9a1c7c15284dd008a13cc008801900be009400c82d081e7027401a80c914f2028434840e9813a00d40648a7901421a52064c5bb193d02860228035013a0b941718c9501421c7c2ed861d0b420fec20284ff0c96140c322851d019213cc5f38bfb181203e42aa8b9b08e22582050c09d05ce3254022801100320b8c2bb85eb0a06174c27984b5097213d4050805e818b0dac062887881930b8c1e840c586d60d7444040a185c602742e983e504462f9c5ed8c09181615541404045806a0b9417188fd1222109405080c5122a18bc2c480c9120a0f1453c871f01d20fec022864b09c217c421b891d0d3a22da074c90511fa0cc407940c9806a23f406289150b12244431780a1084a027432b82e705ca03241d98a3b0b821c7c3bb87830bc61a6c3d78157033e22dc54f80e8833f246404e865711ae09ac15f41578142109406480c5122a00d447e83b314761c7c488862f17e6027417382e5192a18543098bc711ae0acc28e40c9806a23f406289150b12244431780a1084a027432b83ad0b8229e43bb871f0d36178c06484e101d3055c48e40c99222027424383331232032429a89090a5e0412064c919018a245404e883f050e235a062c0a1013a0b9c07485d3018a011461f80c8818b24440748a79013a174c0508425192a138430c891d097213d4484890d018a14e46054045920a0284212891114f21c7c01a88fd013a0cc448c80450832067c5f140e98142109401a88fd066203a448282ad14f21c7c079c0f30bd62464216814788322fba079c905013a247421389010b0e10e45f840e99222027432b833306521a1434388d7123a246416380c9107e03a448685470a7213c44e68799079e2d2a074c50d09e9032604e868712321a1448e891106660ca429a89090a5e21a42a6853d1819031648884e501890286488803511fa0274199857b0aee02842e585cd0bb6166c48c85351212051c29782ad18121a14062c4e709ea2432050c03511fa245405083ad07650286488862f122a160c04e86570142170413280c9111616942d481468143244431789150aee160c212803511fa027432b85ad0eee1de41cb80c917e603cc5ab80e91232051c23084af0966222c5fa8baf0142027c11487eb0f62321c0da84170bfe03120a3c91912220ccc29a89090a5e)) (q (ReplayFast.packedGroup 6 0x110a073c09f0142027432b898f132616f447640e38a76027c25f883109d608fc43340c1813e028404e86570ffa1f9c2de88008157113404e409f808a088425f809d013e06243118c950496293c59c84b10a2d027e02280a1097e026e0c48c09092a145a022c0450136027c05580c1013a29e461e8c94818300d40088023085206c405c40ab808a01b4055809f006a027400880230182039c05c40c1866614d404e869101c600d2055c0a115da0284551409f808a027c0368c6b1571027e0558189008a028404e8333018214d43488035013e038e1f385e0813f06e401a81b1013a195c04f88ab114e1e9444783e304ee0f343bc822b0e2a038c20b86090ade0db2071c06d013a195c598816705260abc443810708ae220a04fc1b900da027432b809f126624dc2c5891f0ef21c540718b3102ce0a4c15788db020e115c45d40e3813a195c20b860f0542236a04fc0350362027432b833105ca0b8c2cb809f0fa21f3448f877904561c5407184170c9e171430483a30ade32941b640e3837200d40d8806d013a195c598816705260abc3d6810708ae1ea2060c04505760114055809d0c46186c310806d06620b9c172802302da05ac0d68503153e046a055c0450137028403689e0808b02640c48044813300d400880230b6202ea022c0a1097e027419982e50136011450e8a1f16ba325429a84af16aa026407183888133027450e8a1f192a0cc42198744808b028401a82fd013a0cc417382e500460b8c0608a5114a62f7407780d5036201740228a9d17fa00ac01e80530d4e1b441a28aed01e605f430a8bcd028602ac3ef87ef176e02640fe80f5977e29743858b7e81e700d41f7838481df02840608a5314a212fc069810501c704dc01a809d05ce0b943fb83870b4e1812060c09d06660b9406080d301c60e241c388490c42121c21540e38666168c2d3853481a7038c31840c1813a034c30d8035036229e406040d3806a06c4183409b814200d404e82e3181229345278b5b192a026c0d8805d008a0c8c5fd83ef02f9026e0508c0901de293404e8a4f192a0b8c01a865705ce0c8418e8be7009a0eb43fb8bfb0136075413785c90efe125c06940ef914e196c3e6409b906a1e8404d87d881a707940558bcb042a29ba055c22902861f7a050c0a10a5a00d404e865705ce02ac4c784951146062448f87791042034c14f84bb1326169c497849113c61f24073c1b10d21034e25f852d014202ac4c784950312228c04e8657123e1dfc24b81c103b102ae050852d01a60a7c0e085a1031212fc19983290a96125410182050156039c418853b18e902ae19984bf0652152c47888a710fa14ec0558bcf14ae1c7c14a85f11195039e0ea809d0cae31fc37286eb0ec21e0c5438bc310c215a429d84ce81a7027434880a1097e034c026852d06660ca42a5803505c60c7c1f3809d090e120c30081b10022008c24a80b90d1620cc073897118e603ba073c0190652080c104857d0112195403c40d3806a06c40c480a10a5a12fc04e8657092a1a2c22682790292034c073885710b60ae441d838b1061039e25f809d0cae039c4cd88ab0b16079a073c23f05b903661a18a0e81931694060c4e10a0502fe04e82e50b4603641c140ab86660ca45358a588143028425f85171871028625f83c680bf0cc4194842708a5013e0da8430808b0cc4218813713a500d602280bf013a0284241848d090e032406080ab071a0ca41d5801900f20eb401a83df009e017c3bf872701ce03cc07a880f152d03d602280bf075a02740508483091a121c06480c101560e3401a83df009e017c3bf872706520eac00c8079067a039a079c2e3054e0c0c5ec8b91100e2c62073cbe317262f9418988071635017e04e86571956172413887b4809f02fc050804501920304055809d09060eac00c832900f202fc05080450192030405583df0f9a027424183ab10521234008801900be215c0278a7b153205d453140c18a0a04944c740ab814202740558683017e032401a8401090e12340228333004a006419482e30182039c28e80f300da022403c80c702123094083811303e6049c5b6814f0406082c07f8b3b04ba160c07b80f5110e23c4459840f10ce0b245b28b3481ef0274341893708de22aa07ac0a1013a032405f8487091a0e942e180f510fa20c443182c1169103d604e86570586279c1c58237119503ce04e8683090e123432b833105ce0b9400c8329004603cc04480790212046454f85a9165206443ef88010fce1ff41cf87da81e70b8c106820903f212545b688bd01df0a5c1b840e781e602ac06480bf006a100407a804d014202743418487091a03bc0a080830322059c07387d881df02ac06480bf006a100407780a1013a123424182d500fe062a079c0ab0192030405f80350802027412d80f501de01340508683090e123424183ad0cae0cc40118c4b18e60b3c073819113be01ec08c811505a6062a073c8010ffa1fe40e981928183027405080ab0c6e02fc06480350802121c246848308b60114198802305c613cc5cd8c0301ea2d6c1848b7d018204540a08c1c818302fc064803508020b8c02284f301de0274050848d17ce02ac24182d503160d0403d8aea815702ac62c84ef149d02ae05f80c9006a100405580f501fa03cc53c80a1013a121c246804505ce009400882e505c6) (q (ReplayFast.packedGroup 6 0x9a412f80b90176011401a809d0666144c2e98535109a13a45fa40bb808a00d43d0883507f22cba05cc045006a166405585df07f21e82013c0270156011404e8681097213d404f80b58446031460540ab813a01142da85d3147632542ed819f17e9027e0228599006a14cc2e84027804e088402285b50b3e1c7c01a809d06660b8c04f85130ba6144429a8bd5147228f45fa805317ee02640558bf10c820312055c2e505c610dc1d180aa8133026427540ab844201142da859f0e3e178c4c082a312961334265839111a90266297809912dd02864b089690a5e256a04fc221008a16d42cf871f0bc600d404e833105ce0b941718b2f07da0fcc1f0842d0d1a161c1528a9f09ba026c2d9809f17b6292c6058bfb18060e441c980a112ba230426684cb0ae5028622f8be6813f00d402283ed07e60f8404d85b305ce0b8c26e8331085a027c5ff8bdf14aa301c1c883930142117c5f540a192ba230426484c30ae5027e01a804507da0fcc1f0809b0b660b9c17184dd066210b41fc809f098a13042638a2d17b22f5c05088c10f7a249416080c317410286171845f17a5027e198842d008a26244c0895d1256230c2a8841905322ff44ed8bc881370b9c17184dd066210b44a98921127e251c20c8bd717f613145ff4027813e009c04f804505ce32dc19985350032011401a809b0446250c1f08bf2813f01142da8035013a0ccc01280110a26174c2e585110a6a073c51d8bf5175e1c7c0a284ed00a625bc5fb80998a7621ca013c03505c609fc013406d85ce0b9404e868d153e0264011801101720cc4216806d02c10266011801101720cc42168098804f0e340228333004e14d4103817a804f00640228035004e15dc2e8809f04462fca04fc019004e00d402285770ba20fb41fc82630137009400881cf044630242768bb480a7027419983291581009e02285b5006a027401385cd0ba21c7c1118a4c804f01142da8bf31476088c2cd871e803301142da8035013a0b9c008801f0032008c17184f5004e1374127863f0e3e173418e4045806a027432b833305c6014c04f8a79008a16e404d81b10a6a1a2c582850f029218fc190831d0e3e118402683ad07ce160c0728803014202ac3e688a704aa24ca055c0450b720ccc029809f0a6a027434582e3006a2c1431f8461013606c432b850f063a0f9c190804d029229e438f858301ca200c21783ad0b5a1e0c3d780ab0a0e20c415c89e681571dfc37b80450b720ccc029809f0a6a027434582e3006a2c1431f8461013606c432b850f063a0f9c190804d029229e438f8583085e14dc2968564814300d404d809f013a1a2c0a482e3008a0ccc02985350a1e0c741f38a790b722c1431f871f0b0606c4190804d0cae118421783ad13b20744423819b129d026e04f8306808b027c04e8691008a00d40d887c5130a23a4135809f13121614029852d013a195c1998535089a1a2c0a48947078216b43bc8715013611842f185f705d6182a04dc045130a23a4135809d0cae027c4c48585006a06c43e2868b0292251c1e085ad0ef208ac19980530a6a0b8c44f809b191a0c741f3892a813f014c04e862114f2325451b833d1489026e029852d008a00d404e865705ce0b9427284af0a1e2a7c4c28989113e230c2f3829d11ed0266069817d16b1014e022803505fa0b8c029809b013e02845ee8a9d16e200f439686ab06822bb4036809916ba22240428b9c813f026c04f80a1867e026e5f48a7d00a60114041806d17d2026c5c982e317a600d417e801100460c7c549803d01421cb4355888916aa02ec1f780b281430b8c5e9803505fa255204dc347010a2b8a029c0a105c600d424a805301360c7c04187f081370b8c5e98045006a0bf404e8011004602ac549803d068e2b8c03689550e5a1aac04d81b1091a0f9c5c980b511122d52055c03506362dbc5f340a1867e014a04dc221013a03243484053892a00d41718be90136014c18f809f81062a0a04dcb6f1811014e1718bdd0442011401a82fd0022008c18d8a9d16e200f439686ab06822bb403680a100a6035404f8bb70136169415b84e1033a140c21480b4813f01b4392871314a6089c110809d0662008c04f820f03fa17f42858a5d179a2efc3098b7f17fa04c413e82a881431c941a08aed00da1b445298221013a0cc41738023000600ac0168b5d176e08cc5b1809f03fa2f3407a8bfc813f294c04e82e700da1fdc349409b85c62f7401a831b153a00f417e809d0022008c016834100a6210457680d5173a32040368889016a2d72022c4bf0142011404d8189013e011404e833305ce0b9429a85a9015611842f1868b153e03044c988ed118e0a6407340c1813e011410583330a6a02ac23085e3031203bc0718bc5018201b44b540e381de0114199809f0a6a07340558461013a082c345863f05ce16a41728a9f033a03cc03680e3119203dc5ff834515dd03de25f853b09d6218c14c886681c7027c04e804504161a4417383330a6a16a4172868b153e03bc07981b900da073405584610c8218fc01a845b033a062417e833105c605a44fd80e3063d03ce3f387e305322002077c0450666027c29a81cd0156118404e820b0a021a2c320863f05ce16a41728a9f006a1a4422d8273033a062417e83310022008c171811d023202d41f3855d063e21dc071c04d01c6) (ReplayFast.packedGroup 6 0x2c600880bc815f00441ba40ad80221c6a055c0110bd902a600889a0814f004429240a180220cea04fc2190e55027634c885081370bfc232894910b9026628f874880ef042c0f740438a3e0d4c02184d10a9501c601e84070e0611fc411816f071a01c42a2879a80db16e460d405f8a3e0d4c45f8a6b09a2010a02ec43b0f35014e3918c5d16e1013e384820d08ed0116203897e8087004428f835300c60cdc42c4035880a00d420140378ac630ba01ac5a70f4d009e0af8061081a00440498037029a045447f818b1932031c06580cf10f602cc0f881ca804b02a400180a6804700440a8840d0126297447f86fb006e0a2c2188077089606cc64c87870315007e008890714320a2200cc187008500460088583008a00d400c852d0ba2009400f8027015613d425c80b4803f00940088583006a011400c852d0ba2027432b82e500460fb42ea8387009e25ec4d1801f094e129413a80af01621a7c1dc8801131223d40ea82c703320b82027c0110b0600d402280190a5a174401180250b6a0ccc19883290b1a1644303897312fa226c11082750e3e1a7c2fd854712de0aac29c8bce804b00442c18035008a006429685d1013a0cc417286850d02008c6408387070604bc00f858d0b22226a011c011004625ec2c98936804700442c78052803f00444bd8595115500660088583008a16d401a809d0032007c012868500460fb41fc83e1009e161c38f822114a20ad4036404f808a027401185d3004a006400885830b6a291c17c8c048047027402280250d0a006400f80110b0600d419982e7009e008c602404f8022160c04c40258032007c0088583008a16d401a809d05ca0b8c012804f14f20c7438f851305222fd4602847f07062ff41b4893700a71634494404f8032007c07440258032007c0228035013a0fcc346401f808a16d401a809d06620ca43408687003e0f842298a47192a301200fc027013a0114343868100be2fc200cc045013a006400f86810971007e00c80110b0601142da8333003e14d452882a50e3d007e0088583008a00d425b82070ba100660088583008a16d401a809d06660b9c00c8c0d14ae325401140198022160c02285b5006a02741718a790e3e006400f89730a26174418e861107da264c2c7892e803f004402285b5006a16342c98993125e0fb405f40198022160c02285b514f21c7c21b8035013a0b8c00c801f075a0e3c18e8bdd0a260a4200fc035008a00442c1833305ce013c00f80238a6a144c61f401f808a02745fa8be90ba6009200cc045006a0b8c00c804f0046144c18e83ed07e6007a027ca79008a16d404e8c9501562fa4012c5591811008e0228035013a0ccc29a8bf507da0fcc2e9801f87c2026a00cc011008a00d417282e3075a009c1d1831d12a6144c2c689428023011401a809d06660b9419482e300320eb401380110d0a0c7428985110a6a151c01184370746007c5ee8c0d071e252c4a3853912ad007e01182e30032007c1c78c6280470274022801106661a14194803505c600641d6831d0a22151c2e585130362009c172802307720094095838308fe122c6038be51732155447681990ff100960128019008a004401a82e3075a0c7428980270362008c1dc83b50c59008e04e804500220ccc01a82e300320eb418e80270a2614d40114025813a01140088333006a0b8c00c83ad063a009c2898535003e008e6028be908fe31ba00fc09d008a00441998685065200d41718019075a0c74288854705ca007c1d483a30e0a03145f5833d17fd007e022803505c600641d6831d0a26009c011401180320eb40138045006a027419980250a26172c29a8053015a004400f804f180a008c01380a1075a0b941dd83af077202bc298805c809f0ccc0228035004a006401385130a6a0cc4171809f071e2f7405083bb08ba119c1dc8bd7009e2e4204fc09d008a00942e585b5003200d428983ad00a602b4008871f0bc6144427280270cae252c4a9893f1286251c22e852f0932182425487170f1d004600882e3044228bc1128a47144e0e3c04f40ad875a026602980450b6a02742c3847280a701142da809d05ca0b8c1d18251084d009600c83ad030600d200fc027008a16d401a809d0666009400882e30a26172c29a81cf0e3e161c00f8bb717562ecc1c780239296254c2978942803f027402285b50b961c7c2c38025002200d428981cf0666009c29a83ad06620b9c172801f0652008c04f8099070e0e0c02980b302be2c1c10b868d153e07ca04fc8931286070c42340998666009c29a82e300ba13b427e8bdc80bb256c1d7892880a7009c1d6833105ca0e0c0568430804f011401a809d06660ca434080270a22151c02980c514ad014e0228035075a02743438681084e16d417180bf03560f72013c3ad013a01143438681084e16642da805d0bbe0f7412180be8033011404e802700321a0404f88f911da239c05584f5097223a429c84e71815006601380450b6a00d404e83330032144c2e985cb0a2214d451d8bf50e3e014c5fb809911d9006601388ed01722fcc00c857911d102e601388f5008a16d401a809d06620b9c17282e307da0fcc2e683e1085a236c471868d11be0d6c20c8a9f0b660db45eb8a4314822fec459873d0e3e179c1fe82a509861374474405d808a00d41fc805d064d009e013825d04ce)))) (q (q (ReplayFast.packedGroup 6 0x134174800b09ca0eb401f83410602010c04d831d15d2243c05c404d8682002c021804d0ab22bba026c341009a002a04fc34100862b9c07c800d013e021c027800b0ac615641a0804315de082c43881fb0682010c50d8ae515e22b5c56e86e3013206fc2518ae918be1ae436886e10dde07bc55f875104f62b144648ab8813f003407c83410086027c043804f15ce00fc0058301017e0d040218ae515d211f405c80990182257a033cae900ce2b5a04fc00b001a03e41a0804d8602010c57784c5013e07b2006c3410086003201ec703008a05bc1c68ab51889003603f8aae8017002c0218a708017010c63480c901ea0d04005803d01f2031c181804d00860ba4240800d019e2b9418f8aef15e202e423a8902819f0264577400d94f2033c5778af1001a02e201ec34101fa03d401e804300f603e2064c0c90682010c57480ff01fa03d41a0800b008603e4072830300862b943e5846510560bb455c8c19158903960378a7915de286c28f80e500422b140748ab9025205da010ca790a3e0394244814b081a265442a843106ee0dec0fd802080bb30b4391805d188903fe07e80f50682002c02180f915d201bc174853706aa00f402180ff15ca277404d838f08ca1ca439687530d82110429e8c3081ff14dc244898d15e211a431c855b12be28243268c330816028207ec34100862abc1a08081001503e61a080430ed903d61a0804314b60d04043800a81cf08a409f802480cf019c05c40e5891218a40ae88550a69038e1a7803f185a1c8c622816f0a960bc43fd40c98682031e1658043840a039c021833f05d20214027806900160c0404184e50642032403e820d018d032601f820903f2020c1068a9d176e2d745df80c90056271c37a81e101c9010e071806902b6054c0058301008503265678bcc817f227423589588043185c52e8581004202fa05dc46906b1010e19f8043041a2dfa021c33f008501c629386268087020c038820d01f203d40c7804301fa02ec06488ef181902ee02180f501f2083403880fd01ce03fc01e89f50d4a1aa439187370f3600dc1c68c0f008a02ea07fc07d14cd03f608f808f188e23ac04e86bb185a2aa4365873311621f3c01b8aab071a01145564071841a03e407a804301ce26ac073807100fa2c32038c0e7188e1ae435d8c2d0da21aa436587330dea22c401b8b4516d22dac10781f500e22f345a68abf16cd03e607a818f00d2081400540f5810a013a019c033007e0242021c33d01ce2d645bc8085009e01a402180f501062a5a07ac03d0d9e23ac47789f517f22c7c5ff86a50d520d44391873716e20cfc01b84bf17fa24b460040ef8066258a04ec03f0139039e07180e7041207e4102802281cf0cfc077820d00d20214027820900fa07e41028bcd00162dfc592804d11ca1ae435d86d10d5203c407340ef867e083407740f384fa323a078c17104fa048c08740e98bb206f40c680f081cf2e9c37a8a8a81cb06fc0e240e3841a31ba02ac1e100a9025e1a780968197104405040c7867e2c9205dca9d16ba2dfc3678c04812f104429480a08087002c165821318dd002e02780c70016010c065833f15d621c404b80bb018b2ba45598aae81770bfc5768aaf0a3e026405d80c515e22b1436b817104162b7409184788197013c063800b00860cfc43880cb15d62bb44388aaf01c62b9407a8af115d211ec0ba8c5f0d7a1b740728a5b012a0b640d28123026a2b1444c8ab881cb317c35e87530d761b2c0ba847b16e212fc22286370a91038e57280b910e203d40068af081972bac04bc05f15d9010e19f800b15da002c5778043012e2b42060c47b15e1025e01f807a812b082c56e407b91f607b2021c00b155e002c0214053890e039a021c05715dd002e06380e5067e002c04b804f008601ec43880c11566300c60280f90a3e2acc52482ff00c200b406f87070d8e1a940b7817100a621945bd832b02a6045c08a801f0bee025410d8848818308345fa407b975e2acc5d940438016025c027887101d221c407980431646300c060807a808721c407980430182032c02f80e2808729245908043180903ce5fa8b1d00be2fca005c33f00c202e4077804f012e03f40798061015214ac05c8303005a00fc5fa8bbf01be1c1c0df86c70d4e002c0b7817101162dfc0a98c9281fb0cfc07e40cb81962a7207ec061017209b2079c06101722eda04bc33f009e21c40798097041a2d745db803f01fa301462f86bb0d5227d407740fd94a600cc030840701520d3c23e80ad0a4e14a45df80e1037e264440a8b7e81eb1884243860301e903e60418a9881ef1b8c1ff864e81eb1b8c3c984ad07fe18fc070864e812f03cc027806f0f460df4390818502be025c1d68537082e08341048bcd16fe05c409189bf137a26ec1b782d916961d02079c07d041a2c92074cbb5176e2c4c514804281cb0cfc072820d181a03a45db40ef81062a72074c03f03f223ec5df40e78c42180c37140e5841a2c9402b8c0c81c7020c531407b80f62a6a06ac0330121034e31288e0819f11f431085c50ba6180c34483770cb21b8a063c0c718dd032e03f8b248193299c02b8aaa818f0cf41068ae6818b24d443280c3869e2ba2060c02d0bf102fe26884a0813f00fc04f401180221bf205ec011185102ee008880c8173004450c40b580221eda059c01102fd) (q (ReplayFast.packedGroup 6 0x194c419864d06720b6416b824505aa27942bb85e3005e177405389ca816f01f457740b1841a2b2a053c3ad02e60654141800b13721c3c1f28c8b0e96280c0db8a008147146428e84d30b9e02c42c086170659027e19084f313fe20cc19c81d6813b11a431c841480f7020403d409986822ba203dc0850132000c04e808715de2abc52d803b00f5027604c81ea813713640734099810e081c1a08b1b00062eb45f58a9318f207ec5de409197ce155c5f5408f811a0084571406789060e6200cc34d0031016e18a80ec80930a242a4403d8b6e17d42c0836106be1002017ca05005e282c33d89ec805f19d4339866d13d5000e10380028037035c01d88f28033011c51a83db05f5004e02387951469000e106801b00062f4c05b801b15c6082c53c802f007a006c5e286c500322ddc58d812d00ba1ab43a6801317c900f600d802f003228cc024402f9942006e00d8c68803b05d409c801e8037006c00c81da803700bc05b8341003a00f400d802106821b140168aeb03c22abc6108ac4807b006401088710091006e1a0801b003b0c3c575401b80360d04010801910e22abc5758ae900ce078400e81bf094624e200dc341007a0082009c01d0172004c00d84070696147c535893d0a96192426d805b0c4a034c2d38327085a111c3ad401d81720074009801b0696147c53585350c4a185c530805b8b020d941d083270eb501261a5851f14d61b1403188bf133a012405e808109b61d6449e840901621f4c42c823105aa166c0c380d10d222b1c243832680930d2c3ac893d089e02f2019c9130092175c28d401980fe020c00c809100660264362808f16ee048457140198032023c58d4019841600cc1a58099003202bc04886c5011e2f145bb8ae3177a016c02e4019811e2c6c01980990d8a023c5bb8ae317ca1d3400c40998106023c6504091811e021c5c9408f81060d045578341006600840488923011e1b1421b8ac515ca019c04a8171024609f444a86d908f20264578409180660084047820b15a21b145628ae915ba07ec2248ad6811f0d040438aca80bf0d04557405b8d5a30ac07840338106000c5e9802f80062a3a010c3410595000e10682070416027c046800b00062b8a00fc46d15e9000e001801f081a02f404d401f803e002c5e2802102722e4a010c03f003e000c28f80650152002c02e86ad185a030200fc003081a02f40058bc50042026c0fd801f027e00ba00fc00b003200fc206814b10ee01946168723188a05bc61b801f0a9212fc17782e9010e13ca010c003081a02f40058bc503f60084356805d027e2c6c017c00b16aa2ef45d686fb119206fc0b7827b188a309c0f74021881a02f40058b1b007e10340a5887700ca002c6168723188a05bc61b801f0a9212fc2dc82ef0042021c35b400380162ddc00180ba80331ab402e40038032147c00180a900c6101c1a780a700162f140178ad9156209f4019805b159a05c46478c4680670ba404385d90c760c7c35b8c51116900be28f80a900c6002c5e2812d005e01743568033163501760358031175900ce0058c2d188e2e4a017c2e9010e17640ac831f0d6e1fa200cc51f000602a40318407069e029c0058bc5005e04b400c8165018e1f7449e87e5045e0a543f0402f95a62aec56c803315610066054806300162f14096801900d61ab4071809a803300c40178b3e8007002c5e2800300b6017c04f82e914f207ec0058bc50a3e024404e8353117e01fc05e8a6b127a1f0c04784230a6a01743cf8257048e006204ecb0f162a2c9c58b803115422afa02fc00b178a000c02d8a7903f6017c04e8af715622b6456680a3157d02760058b1b0123002c04e408f864213cc3eb89c28007002c06581fb01022ddc047815901d2026c005800315ee2be405f8af2800700fc0058bc505d204b40018bb9182e2f046098031037e0c140358951138e021c192408f80162f140488ab1162a2c2458b812d0062023c13e811100d502460058bc5007e032401f800b178a04b400180c317722d840188090819729e4005805f16362ddc0058bc5013e002c096809d97ca000e04e874d00062112064cad31576035456c40c7833a16ac3128432818b022c4ba40bf860a02fa061cbc116e620645a340bf807e02fa060cb93113a2f9205dc00b01762f8a05fca2b10a10156016805481770d14005828e81471b3435e8c46813f002c571409b80162c6a02ec2530f3e152a021c16f02e21bec5bf400b86820cfc0058043040e2bb2026c38111a100f603180b915d1003629180ca8017010c1a08ad10682002c1808043001a0cfc05186f50d4a1aa461687230e6e1e6c1c680bb188a05bc02e833d009a2c0457f8afd007a1fec04d404d80ba002c00686f50d4a0c043918955097e0d04021804d0a3e030c2a5405d8016003437a86a5185a02ec622816f0d4e0c043918955097e1aa439b86e1067e00b40f080a30682010c19e875d18be027c02e804f06b2139c5778aed0a3e152c1958af1041602fc43b814b158902fe5648adf0f0a2af411481c7037e07ec56d40bb809a002c00686f506021a943918955097e0cfc1a0804315da22fc557409f8ac602ea04dc04f006e2c0a026c00b001a028c1a0804315dd003619e83410086296c07c83410086003404f8ae7009a002c04d856300de0d040218af101320314043804e8137) (ReplayFast.packedGroup 6 0x19c1038aa280eb07ec026407380d21fc2016c02d011a0012016c073000a00b4018c033002a00c445c877d02de05c434b80350d6a1bec0358133008501ce0fd806d954a0012016c005005a3242033c347000b00141068010800b0014026406383f2005447d8205006500161a18011075a0064102800480ab020c00e402d80aa063c034802c80ab063c02a82071511017e0968ba280b707fc5524055805a01540198c79005e2a9202ac02d1922014e043801c805f07ec00a4023805e20f45d24005805a0044041800500a608240fc802280a708240c7810102a625c4019805500a6010a02ac19d0b4a16ac5c54005841207e44b88035000a0052029c0db00f500160918004809f082c4b8400180021f5a026c00117d1012e0008be4808b000458d404380022d52020c00117c100f60008a36806f00045f5403580022dda019c001175900be0008a80805b005c010c085002100760008a92803300045f1401780022e4a00ac001177900460008ae2800f2f4c000c00100fe001c041805e800f001c10383410002001c041809f00220064000401186820004041801d002e156c2ac801515d60044578401d8002020c5684017802e001c0018c770001005e1a08007002a00040418ad1005a00f418c804100420044578801d0692024417b8ad7097e086400b40118002001c041803d0632010450d8871002207ec574807515ad00b6000808315d600040038083007a063c0fd8ad7005a00bc491807515d100be30f830b15c900b60008007010607ec56b87350dde1df200cc083011d005600a804e802f001c0018ad115ae150c5774015810e0002003c33f000e2a0a008c34905ee15ac17a400781060002002c27d02e2225435c88a5000e001403b400d82b61afc50985a30902101c030834f01521b4c008873f001a019c0ee400d80c202a4293834b02b6284c24086bf122e00441d0804480030004006833f041a2a72006c1db000300340018001067e0262000c00d0006000419e8a7900fa0cfc5928bfd002a3024187801716ba00ac0428b9d01ae319c36388270d5205bc60287370e0600dc6074017810a08145ce8bb70086015200ac00300fa2c9401d87ff09aa005c5df8b5d005602145ce80d700322dfc00a815317ea26cc102888d0d8e2edc353816f0c6a03ba00cc8eb0d9e0bf43c689b2802f13541a5806102be08243b7806d0a920cd4294837918c2261c5c786830ee5004e091817101e62292006c00100fa000419f820d03f208146068b2500172efc63c8bb680030d0400080030ed9000619e8a7900160d045738aef01022b2c02b87f115c22bb400c8aeb061e15640068ae908d60d6439a809d0dc22bc40fd8ad70002014c10384a3129a2b42000caeb061e2b2c577855915d211ac1ac87370d522b9419380df002e26dc000810100722b42006c34d1436018c2038013001a0284290849d0eb200b423e839d01c21714158402d95d60c3c5658ae50c3e0c9c08180df09bd006657780810fe22bb402b8ae11436018c017801915e200b418a80f700a60dec01a402d8fe22bb4105808115962b9406f8aef0fe22bb4017801915e2081c568802d15d2015c57081fb069a011c0318add00662b1420680b301422ae408085230452012a019c46b02e6048c019402f95961fc4576805715c207ec1a68a1b00c6101c48580a115ca0c3406f802f0ab62bc4310847f0b8a2504026820b043a0592017c05715c2242c30f8acb0fe22bb40fd8ad706b21cd439d86ef0dbe02544858ae5080e00bc57882d90352069c5c2811d024605bc55c8775158900be310847f040e171c5038ad1023a029a005c33d14f20d04573808900162b845578aef0eda00bc572805b15d607ac577830f007601cc379405b9436263402d80a2805f002c570802f15d600ec0398a1503d501ce3528c2d105a07b2017c30d005e2ae406e81fb005601cc56b402f943605644b38af1003211d42ad840709020d245c1895f005d012e11d8079046a19544d689b10a7a26a2024c0d7013500ce06f81a30db21b6c36886a9021a0014066401590220d2c00a831505e5005626a834b122600cc02580150092152c2a4833514e9029e44882990f15028e00e8af0813f000c577409980162f72048c349015d00f60058ae0806b0d340238ac7146a29fc1ea8765093600f401a407b826a269202ec6ef037e03bc06281ee807b02ac1ea86890be600f4050401d841a006600c8be50132006610680b10032195c03d80b500062fac31c820b178a0b6402e8493003a0244051806300fe027c1a680a713e1028e58d81750171007651b800317d629e400e806300ae028c5e9405d803202c432b807b08da000c5f5863904162f1416c801d00c6015c5e9834d014e27ba00ecae302722c6c00e86d90d5e081c02e40b58162006405a8bc517c604f40478083152602dc03e8b1a816f05d44bc88ad003d02d610a808e816301ec00c8b928147011c1a6831505ea0e6c05a80a2814f30cc32685f5014100be2f480a08033000c03d8341014e02c432b80b7005e015c249807d0c7211a4570809d00320d6425f82fd0a822b1c3b1838d039102de001807b0682029c058820d0c7211a432b8aaf159605d405b8add05b227a405cc9f113a2272205bc201097a2b5a058c3410006156c053c20d15dd00be2348657016202dc31c8a0913d2))) (q (ReplayFast.packedGroup 5 0x1ab43598c2b0dba01e40b7805f006a0234002837d0df61ba4020816f00b2012a001c01f00050006000800500fa00441a3820b00990006002800100fa0042000c08d000a01fc00e897100320d9c00b801f002227cc35a86970042010c0098015112209ec4648000804301244f9401f80fa001200cc00500fa0064008401b80661fc4108804c8033003400e802900d2006401a801b002e1fc40268207006600bc03487f1009a048403586b50d2e1da4027401b8102001200cc0050032020400b4019801a007400d8073009a00640028051000e011c1a68021009600a403586b30dba01e40b78059008202340bc840d12e2193c00f8bec803304ec09c801902f225c2010c01b000a060404080570eb2001a00dc069006e000e3f88002801f016c008400d80fe00160028044801700ac0054005800a015401d800500c6006a005c0d701490016008800b003a0d143288aa5004e01ec005800500360df4466811d040e07ec0118c790029002e0068037011a009c005807b062e021c44c8007006a005c62381710d721b4455281ff001d004e3f880748017021c6488aa503f600c2002caa7003a002c3ae86b90d5e0d1c0098971000a0132009c12d093d0016046807b000a18a401684350085002e0058034801f08444b8805f0029002e00e807b003601bc0468021004e024c1be86fb123605440098c9901d600e4007803d050a05e4005403d96722e22005c3470015009e0028042804301ec0028043091210341be8770800b003401b8021000a3242010caa5040e00cc0108007007e23ec0174021840e00cc010801d00f6248c0258175117200ba010c00500d201bc3dd4005800a2a9400d8219005d00161a380051545006e0068036800b0d1400c80050082014c62086b90d5e008400d897080432adc029848913ee00d4435804a803704fc24f400d801a01ea001c0030099004e3aa80eb123500360018aa50042000c006804d0022004c3d180d88027003400b804d00de012c1028033002600d4104897103f2112400a4013804e0362006c003009a0d1c00280410026004400d8a79007a003406c4013800a0104008806d003600ec00b80d914f200f4030834f080e11f40328077015a025c01a85270026005200dc043003602143f8401b80da00ec025801712f2006c35c80190da2231401a87f102a607e4102801500ba00ca009c0e10025019603289910a52149c070400d890a056c006807100ed004e0b1801280db2a94036801c80f70014020406d81060042002c005000601b203bc06101510196032840d0141001600280368027004c4b840678342046a016c06f00d20222002c02d000a) (q (ReplayFast.packedGroup 2 0x4cc24f86b101ae00641b386c30016009445080350012022c35986dd0d6a1a5c0348001006610340038971002607bc0078014802709ec0334007850a055400a892701f5000e021800312e201a4000801a800700040198017001a00740348003006e0064002813900ae1fc4003804d069a011c0ff801513e6) (ReplayFast.packedGroup 0 0xa0204000801f00210006034808f001a007401480170006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22565 : (runProg 6 (evenMask 217) (s22565,get4 s22565 0) p22565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h86 h88 h98 h104
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u86 (R u72 Z1230 72) 86) 88)
  have u84 := (R u88 (R u86 (R u72 Z1239 72) 86) 88)
  have u96 := (R u88 (R u86 (R u72 Z1241 72) 86) 88)
  have u120 := (R u88 (R u86 (R u72 Z1243 72) 86) 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22565 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4184,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1130 86),(R Z5798 u120 120),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z2273,(R (R Z7758 u34 34) u98 98),Z2273,Z2273⟩,Z3172⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R Z4420 u87 87),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1467,(R Z6798 u104 104),Z1467,Z1467⟩,Z2465,Z3291⟩,⟨⟨Z613,Z4560,Z613,Z613⟩,⟨Z1824,Z7034,Z1824,Z1824⟩,Z2662,Z3569⟩,⟨⟨Z765,(R Z4696 u120 120),Z765,Z765⟩,⟨Z2162,(R (R Z7360 u34 34) u98 98),Z2162,Z2162⟩,(R u121 Z2945 121),Z3863⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4234,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6238,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2348,Z3198⟩,⟨⟨Z478,(R Z4454 u120 120),Z478,Z478⟩,⟨Z1513,Z6852,Z1513,Z1513⟩,Z2537,Z3339⟩,⟨⟨Z673,Z4592,Z673,Z673⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z7132 u34 34) u98 98),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u101 Z2732 101),Z3620⟩,⟨⟨(R Z798 u8 8),Z4730,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z2207,Z7475,Z2207,Z2207⟩,(R u121 Z2977 121),(R Z4060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4278 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1377 27),(R (R Z6545 u34 34) u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2403 u39 39) u45 45),Z3240⟩,⟨⟨(R u27 Z518 27),Z4488,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1554 27),Z6913,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2595,Z3390⟩,⟨⟨Z689,Z4626,Z689,Z689⟩,⟨(R u38 (R u37 Z1909 37) 38),Z7209,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,(R (R Z2827 u39 39) u53 53),Z3712⟩,⟨⟨Z883,(R Z5116 u96 96),Z883,Z883⟩,⟨Z2233,(R Z7607 u104 104),Z2233,Z2233⟩,Z3073,Z4100⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4372 u87 87),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1396 27),Z6731,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2438,Z3269⟩,⟨⟨Z588,(R Z4526 u96 96),Z588,Z588⟩,⟨(R Z1631 u24 24),(R (R Z6992 u34 34) u98 98),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2644,Z3489⟩,⟨⟨Z716,(R Z4660 u120 120),Z716,Z716⟩,⟨(R u121 Z2102 121),(R Z7267 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2873,Z3784⟩,⟨⟨Z1005,(R Z5599 u96 96),Z1005,Z1005⟩,⟨Z2257,(R (R (R Z7741 u34 34) u98 98) u104 104),Z2257,Z2257⟩,Z3103,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4202,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u86 Z1135 86) 88),(R Z5849 u120 120),(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨(R u101 Z2307 101),(R (R Z7763 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3179⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z4430,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z1494,Z6814,Z1494,Z1494⟩,Z2474,(R Z3311 u120 120)⟩,⟨⟨Z621,Z4568,Z621,Z621⟩,⟨Z1828,(R Z7045 u104 104),Z1828,Z1828⟩,Z2666,Z3575⟩,⟨⟨Z774,Z4704,Z774,Z774⟩,⟨(R Z2168 u98 98),Z7405,(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u57 Z2949 57),Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4244,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1324,(R (R Z6364 u34 34) u98 98),Z1324,Z1324⟩,Z2371,Z3204⟩,⟨⟨Z485,Z4462,Z485,Z485⟩,⟨(R Z1525 u22 22),Z6875,(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R Z2562 u34 34),Z3353⟩,⟨⟨Z677,Z4600,Z677,Z677⟩,⟨(R u101 Z1894 101),Z7173,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u101 Z2740 101),Z3647⟩,⟨⟨(R Z803 u8 8),(R Z4966 u87 87),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z2221,(R (R Z7512 u34 34) u98 98),Z2221,Z2221⟩,(R u121 Z2981 121),Z4076⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4286 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1381 91),(R (R Z6552 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2415,Z3251⟩,⟨⟨(R u91 Z548 91),Z4502,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1564 27),Z6926,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2604,Z3433⟩,⟨⟨Z700,(R Z4634 u120 120),Z700,Z700⟩,⟨(R u101 Z1995 101),Z7221,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R (R Z2854 u87 87) u120 120),Z3718⟩,⟨⟨(R Z908 u22 22),(R (R Z5264 u96 96) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z2237,(R (R Z7691 u34 34) u98 98),Z2237,Z2237⟩,Z3077,(R Z4108 u120 120)⟩⟩,⟨⟨⟨Z247,(R Z4384 u87 87),Z247,Z247⟩,⟨(R u27 Z1400 27),Z6748,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2443,Z3273⟩,⟨⟨Z593,(R Z4536 u96 96),Z593,Z593⟩,⟨Z1765,(R (R Z6996 u34 34) u98 98),Z1765,Z1765⟩,Z2649,Z3512⟩,⟨⟨Z721,Z4668,Z721,Z721⟩,⟨Z2129,Z7290,Z2129,Z2129⟩,(R u57 Z2916 57),Z3825⟩,⟨⟨(R Z1015 u24 24),(R (R Z5734 u96 96) u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2261,(R (R (R Z7745 u34 34) u98 98) u104 104),Z2261,Z2261⟩,(R u57 Z3118 57),Z4150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4214,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1139 86),Z5963,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u101 Z2316 101),Z7784,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3186⟩,⟨⟨(R u1 Z415 1),Z4438,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1499,(R (R Z6839 u34 34) u98 98),Z1499,Z1499⟩,(R Z2485 u104 104),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z4576 u120 120),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1838,Z7076,Z1838,Z1838⟩,Z2681,Z3598⟩,⟨⟨Z778,(R Z4714 u120 120),Z778,Z778⟩,⟨Z2181,(R (R Z7444 u34 34) u98 98),Z2181,Z2181⟩,(R u57 Z2953 57),Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4260 u84 84) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1331,(R (R Z6536 u34 34) u98 98),Z1331,Z1331⟩,(R Z2379 u102 102),Z3208⟩,⟨⟨Z504,(R Z4470 u96 96),Z504,Z504⟩,⟨(R u86 Z1535 86),(R Z6893 u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2580,Z3375⟩,⟨⟨Z681,Z4610,Z681,Z681⟩,⟨(R u101 Z1898 101),Z7183,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u38 Z2770 38),Z3658⟩,⟨⟨Z810,Z4990,Z810,Z810⟩,⟨Z2225,(R (R Z7525 u34 34) u98 98),Z2225,Z2225⟩,(R u57 (R u27 Z3014 27) 57),Z4084⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4298 u84 84) u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1385 91),(R (R Z6558 u34 34) u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2427,Z3260⟩,⟨⟨(R u91 Z557 91),Z4510,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1591 91),(R (R Z6949 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2621,Z3443⟩,⟨⟨Z704,Z4642,Z704,Z704⟩,⟨(R u101 Z1999 101),Z7242,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2860,Z3753⟩,⟨⟨Z936,(R Z5377 u84 84),Z936,Z936⟩,⟨Z2242,(R (R Z7696 u34 34) u98 98),Z2242,Z2242⟩,Z3094,Z4116⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z4394 u87 87),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u27 Z1404 27),Z6759,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2450,Z3277⟩,⟨⟨Z604,(R Z4544 u96 96),Z604,Z604⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7000 u34 34) u98 98),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2654,Z3521⟩,⟨⟨Z726,(R Z4678 u120 120),Z726,Z726⟩,⟨Z2140,Z7301,Z2140,Z2140⟩,(R u57 Z2926 57),Z3833⟩,⟨⟨(R u86 Z1073 86),(R (R Z5749 u96 96) u120 120),(R u86 Z1073 86),(R u86 Z1073 86)⟩,⟨Z2265,(R (R Z7749 u34 34) u98 98),Z2265,Z2265⟩,(R u121 Z3138 121),Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4222,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1164,(R (R Z6062 u34 34) u98 98),Z1164,Z1164⟩,Z2341,Z3194⟩,⟨⟨Z469,Z4446,Z469,Z469⟩,⟨Z1504,(R (R Z6843 u34 34) u98 98),Z1504,Z1504⟩,(R u57 Z2490 57),Z3331⟩,⟨⟨Z669,Z4584,Z669,Z669⟩,⟨Z1854,(R (R Z7128 u34 34) u98 98),Z1854,Z1854⟩,(R (R Z2696 u84 84) u120 120),Z3614⟩,⟨⟨Z789,Z4722,Z789,Z789⟩,⟨Z2197,(R (R Z7448 u34 34) u98 98),Z2197,Z2197⟩,(R u121 Z2973 121),Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4270 u84 84) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1356,(R (R Z6541 u34 34) u98 98),Z1356,Z1356⟩,Z2388,Z3219⟩,⟨⟨Z509,Z4478,Z509,Z509⟩,⟨Z1545,(R (R Z6907 u34 34) u98 98),Z1545,Z1545⟩,(R Z2591 u98 98),Z3384⟩,⟨⟨Z685,Z4618,Z685,Z685⟩,⟨(R u101 Z1903 101),Z7196,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2811,Z3694⟩,⟨⟨(R u72 Z818 72),(R Z5038 u120 120),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z2229,(R Z7541 u104 104),Z2229,Z2229⟩,(R u121 (R u91 Z3040 91) 121),Z4092⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4306 u84 84),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1392 91),(R (R Z6564 u34 34) u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2434,Z3265⟩,⟨⟨Z577,(R Z4518 u96 96),Z577,Z577⟩,⟨Z1622,(R Z6963 u104 104),Z1622,Z1622⟩,Z2630,Z3470⟩,⟨⟨Z710,Z4650,Z710,Z710⟩,⟨(R (R Z2036 u8 8) u39 39),(R (R Z7251 u34 34) u98 98),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,Z2865,Z3763⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5405 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2253,(R (R Z7736 u34 34) u98 98),Z2253,Z2253⟩,Z3099,(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R Z352 u87 87),(R (R Z4408 u87 87) u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1446 u84 84) u96 96),Z6775,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,Z2454,Z3281⟩,⟨⟨Z609,(R Z4552 u96 96),Z609,Z609⟩,⟨Z1815,(R Z7012 u104 104),Z1815,Z1815⟩,Z2658,Z3563⟩,⟨⟨Z754,Z4686,Z754,Z754⟩,⟨Z2150,(R (R Z7356 u34 34) u98 98),Z2150,Z2150⟩,(R u121 Z2933 121),Z3859⟩,⟨⟨(R u88 (R u86 Z1124 86) 88),Z5780,(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,⟨Z2269,(R (R Z7754 u34 34) u98 98),Z2269,Z2269⟩,(R u121 Z3149 121),(R Z4176 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4186,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1132 86) 88),(R Z5819 u120 120),(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨Z2274,(R (R Z7759 u34 34) u98 98),Z2274,Z2274⟩,Z3173⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4424,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1470,Z6802,Z1470,Z1470⟩,Z2467,Z3293⟩,⟨⟨Z616,Z4562,Z616,Z616⟩,⟨Z1825,Z7035,Z1825,Z1825⟩,Z2663,Z3570⟩,⟨⟨Z771,Z4698,Z771,Z771⟩,⟨(R Z2164 u98 98),(R Z7371 u104 104),(R Z2164 u98 98),(R Z2164 u98 98)⟩,Z2946,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4238 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6254 u34 34) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2365,Z3199⟩,⟨⟨Z480,(R Z4456 u120 120),Z480,Z480⟩,⟨Z1516,(R Z6861 u104 104),Z1516,Z1516⟩,Z2541,Z3341⟩,⟨⟨Z674,Z4594,Z674,Z674⟩,⟨(R Z1868 u98 98),(R (R Z7133 u34 34) u98 98),(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u101 Z2734 101),Z3642⟩,⟨⟨(R Z799 u8 8),Z4732,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z2217,Z7477,Z2217,Z2217⟩,(R u121 Z2978 121),Z4070⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4280 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1378 91),(R (R Z6546 u34 34) u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2404 u39 39) u45 45),Z3241⟩,⟨⟨(R u27 Z522 27),Z4496,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1558 27),Z6917,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2597,Z3415⟩,⟨⟨Z690,Z4628,Z690,Z690⟩,⟨(R u38 (R u37 Z1913 37) 38),Z7211,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,(R (R Z2829 u39 39) u53 53),Z3713⟩,⟨⟨Z898,Z5128,Z898,Z898⟩,⟨Z2234,(R (R Z7688 u34 34) u98 98),Z2234,Z2234⟩,Z3074,Z4102⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4376 u87 87),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1397 27),(R (R Z6738 u34 34) u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2439,Z3270⟩,⟨⟨Z589,(R Z4528 u96 96),Z589,Z589⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2646,Z3495⟩,⟨⟨Z717,Z4662,Z717,Z717⟩,⟨(R u121 Z2106 121),Z7279,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2876,Z3822⟩,⟨⟨(R Z1011 u24 24),(R Z5668 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2258,(R (R (R Z7742 u34 34) u98 98) u104 104),Z2258,Z2258⟩,Z3105,Z4144⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4204,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u88 (R u86 Z1136 86) 88),Z5850,(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨(R u101 Z2310 101),(R (R Z7764 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3180⟩,⟨⟨Z406,Z4432,Z406,Z406⟩,⟨Z1495,Z6815,Z1495,Z1495⟩,Z2477,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R Z639 u5 5),Z4570,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1835,Z7049,Z1835,Z1835⟩,Z2667,Z3579⟩,⟨⟨Z775,Z4708,Z775,Z775⟩,⟨(R Z2169 u98 98),Z7417,(R Z2169 u98 98),(R Z2169 u98 98)⟩,(R u57 Z2950 57),Z3874⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4246,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1328,(R Z6370 u104 104),Z1328,Z1328⟩,Z2374,Z3205⟩,⟨⟨Z497,Z4464,Z497,Z497⟩,⟨(R u86 Z1531 86),Z6881,(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R Z2567 u34 34),Z3359⟩,⟨⟨Z678,Z4604,Z678,Z678⟩,⟨(R u101 Z1895 101),Z7177,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u101 Z2742 101),Z3649⟩,⟨⟨Z804,(R Z4980 u96 96),Z804,Z804⟩,⟨Z2222,(R (R Z7522 u34 34) u98 98),Z2222,Z2222⟩,(R u121 Z2982 121),(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4288 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1382 91),(R (R Z6553 u34 34) u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2417,Z3257⟩,⟨⟨(R u91 Z550 91),Z4504,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1565 27),(R (R Z6936 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2606,Z3436⟩,⟨⟨Z701,(R Z4636 u120 120),Z701,Z701⟩,⟨(R u101 Z1996 101),Z7223,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z2855 u87 87) u120 120),Z3719⟩,⟨⟨(R u86 Z914 86),(R Z5294 u120 120),(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z2238,(R (R Z7693 u34 34) u98 98),Z2238,Z2238⟩,Z3089,Z4110⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u8 8) u22 22),(R Z4386 u87 87),(R (R (R Z268 u5 5) u8 8) u22 22),(R (R (R Z268 u5 5) u8 8) u22 22)⟩,⟨(R u27 Z1401 27),Z6750,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2444,Z3274⟩,⟨⟨Z595,(R (R Z4538 u96 96) u120 120),Z595,Z595⟩,⟨Z1773,(R (R Z6997 u34 34) u98 98),Z1773,Z1773⟩,Z2651,Z3515⟩,⟨⟨Z722,Z4670,Z722,Z722⟩,⟨Z2130,Z7291,Z2130,Z2130⟩,(R u57 Z2917 57),Z3826⟩,⟨⟨Z1042,(R Z5735 u96 96),Z1042,Z1042⟩,⟨Z2262,(R (R (R Z7746 u34 34) u98 98) u104 104),Z2262,Z2262⟩,(R u121 Z3132 121),Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4216,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1140 86),Z5974,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u101 Z2317 101),(R Z7798 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3187⟩,⟨⟨(R u65 Z437 65),Z4440,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,(R (R (R Z6840 u34 34) u98 98) u104 104),Z1500,Z1500⟩,(R Z2486 u104 104),Z3319⟩,⟨⟨Z647,Z4578,Z647,Z647⟩,⟨(R Z1844 u34 34),(R (R Z7085 u34 34) u98 98),(R Z1844 u34 34),(R Z1844 u34 34)⟩,Z2687,Z3599⟩,⟨⟨Z780,(R Z4716 u120 120),Z780,Z780⟩,⟨Z2188,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2188,Z2188⟩,(R u57 Z2954 57),Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4262 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1350,(R (R (R Z6538 u34 34) u98 98) u104 104),Z1350,Z1350⟩,(R Z2380 u102 102),Z3209⟩,⟨⟨Z506,(R Z4472 u96 96),Z506,Z506⟩,⟨Z1536,Z6901,Z1536,Z1536⟩,Z2582,Z3376⟩,⟨⟨Z682,Z4612,Z682,Z682⟩,⟨(R u101 Z1899 101),Z7184,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u86 Z2797 86),Z3689⟩,⟨⟨(R u72 Z812 72),(R Z5003 u96 96),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z2226,(R (R Z7526 u34 34) u98 98),Z2226,Z2226⟩,(R u57 (R u27 Z3015 27) 57),Z4086⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4300 u84 84) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1387 91),(R (R Z6560 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2429,Z3262⟩,⟨⟨Z560,Z4512,Z560,Z560⟩,⟨(R u91 Z1592 91),(R Z6951 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2623,Z3446⟩,⟨⟨Z706,Z4644,Z706,Z706⟩,⟨(R u101 Z2000 101),Z7244,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2861,Z3754⟩,⟨⟨(R u27 Z941 27),(R (R Z5378 u84 84) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2243,(R (R (R Z7733 u34 34) u98 98) u104 104),Z2243,Z2243⟩,Z3095,Z4118⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z4400 u87 87),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1423 91),Z6760,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2451,Z3278⟩,⟨⟨Z605,(R Z4546 u96 96),Z605,Z605⟩,⟨Z1812,(R Z7009 u104 104),Z1812,Z1812⟩,Z2655,Z3524⟩,⟨⟨Z728,(R Z4680 u120 120),Z728,Z728⟩,⟨(R Z2141 u34 34),(R Z7324 u104 104),(R Z2141 u34 34),(R Z2141 u34 34)⟩,(R u57 Z2929 57),Z3835⟩,⟨⟨(R Z1094 u87 87),(R Z5775 u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2266,(R (R Z7750 u34 34) u98 98),Z2266,Z2266⟩,(R u121 Z3142 121),Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4226,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1170 u24 24),(R (R Z6064 u34 34) u98 98),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2342,Z3195⟩,⟨⟨Z471,Z4448,Z471,Z471⟩,⟨Z1506,(R (R Z6844 u34 34) u98 98),Z1506,Z1506⟩,(R u121 Z2516 121),Z3333⟩,⟨⟨Z670,Z4586,Z670,Z670⟩,⟨Z1864,(R (R (R Z7129 u34 34) u98 98) u104 104),Z1864,Z1864⟩,(R (R Z2698 u84 84) u120 120),Z3615⟩,⟨⟨Z790,Z4724,Z790,Z790⟩,⟨Z2198,(R (R Z7449 u34 34) u98 98),Z2198,Z2198⟩,(R u121 Z2974 121),Z4050⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4272 u84 84) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1357,(R (R Z6542 u34 34) u98 98),Z1357,Z1357⟩,Z2389,Z3233⟩,⟨⟨Z510,Z4480,Z510,Z510⟩,⟨(R u86 Z1546 86),(R Z6909 u104 104),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R Z2592 u98 98),Z3385⟩,⟨⟨Z686,Z4620,Z686,Z686⟩,⟨(R (R u101 Z1904 101) u102 102),Z7197,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z2813,Z3696⟩,⟨⟨(R u72 Z821 72),(R Z5062 u96 96),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z2230,Z7553,Z2230,Z2230⟩,(R u121 (R u91 Z3041 91) 121),Z4094⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4308 u84 84),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1393 91),(R (R Z6721 u34 34) u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2435,Z3266⟩,⟨⟨Z578,(R Z4520 u96 96),Z578,Z578⟩,⟨(R Z1627 u24 24),Z6965,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2632,Z3471⟩,⟨⟨Z712,Z4652,Z712,Z712⟩,⟨(R u57 Z2067 57),(R (R Z7253 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2867,Z3778⟩,⟨⟨Z992,(R (R Z5408 u84 84) u120 120),Z992,Z992⟩,⟨Z2254,(R (R Z7737 u34 34) u98 98),Z2254,Z2254⟩,Z3100,(R Z4136 u87 87)⟩⟩,⟨⟨⟨(R u72 Z380 72),(R Z4410 u87 87),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1447,(R (R Z6783 u34 34) u98 98),Z1447,Z1447⟩,Z2455,Z3282⟩,⟨⟨Z610,Z4554,Z610,Z610⟩,⟨Z1817,Z7023,Z1817,Z1817⟩,Z2659,Z3564⟩,⟨⟨Z760,Z4688,Z760,Z760⟩,⟨Z2155,(R (R Z7357 u34 34) u98 98),Z2155,Z2155⟩,(R u121 Z2934 121),Z3860⟩,⟨⟨(R u88 (R u86 Z1125 86) 88),(R Z5783 u120 120),(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,⟨Z2270,(R (R Z7755 u34 34) u98 98),Z2270,Z2270⟩,Z3155,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4188,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1133 86) 88),(R Z5847 u120 120),(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨Z2275,(R (R Z7760 u34 34) u98 98),Z2275,Z2275⟩,Z3174⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R Z4426 u96 96),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1481,(R (R Z6808 u34 34) u98 98),Z1481,Z1481⟩,Z2468,Z3296⟩,⟨⟨Z617,Z4564,Z617,Z617⟩,⟨Z1826,Z7037,Z1826,Z1826⟩,Z2664,Z3572⟩,⟨⟨Z772,Z4700,Z772,Z772⟩,⟨(R Z2165 u98 98),Z7384,(R Z2165 u98 98),(R Z2165 u98 98)⟩,(R u57 Z2947 57),Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4240 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6256 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2367,Z3201⟩,⟨⟨Z481,Z4458,Z481,Z481⟩,⟨Z1519,Z6869,Z1519,Z1519⟩,Z2552,Z3351⟩,⟨⟨Z675,Z4596,Z675,Z675⟩,⟨(R Z1869 u104 104),(R (R Z7134 u34 34) u98 98),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u101 Z2736 101),Z3644⟩,⟨⟨(R Z801 u8 8),Z4908,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z2219,(R (R Z7491 u34 34) u98 98),Z2219,Z2219⟩,(R u121 Z2979 121),Z4072⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4282 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1379 91),(R (R Z6548 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2406 u39 39) u45 45),Z3245⟩,⟨⟨(R u27 Z531 27),(R Z4498 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1559 27),(R (R Z6922 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2600,Z3417⟩,⟨⟨Z691,Z4630,Z691,Z691⟩,⟨(R u38 (R u37 Z1914 37) 38),Z7212,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,(R (R Z2830 u39 39) u53 53),Z3715⟩,⟨⟨(R Z906 u22 22),(R Z5139 u96 96),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2235,(R (R (R Z7689 u34 34) u98 98) u104 104),Z2235,Z2235⟩,Z3075,Z4104⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4378 u87 87) u96 96),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1398 27),(R Z6740 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2440,Z3271⟩,⟨⟨Z590,(R Z4530 u96 96),Z590,Z590⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6994 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2647,Z3508⟩,⟨⟨Z718,Z4664,Z718,Z718⟩,⟨Z2112,Z7283,Z2112,Z2112⟩,(R Z2881 u24 24),Z3823⟩,⟨⟨Z1013,(R Z5689 u120 120),Z1013,Z1013⟩,⟨Z2259,(R (R (R Z7743 u34 34) u98 98) u104 104),Z2259,Z2259⟩,(R u57 Z3106 57),(R Z4146 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4210 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1137 86) 88),(R Z5857 u120 120),(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨(R u101 Z2311 101),(R (R Z7766 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3181⟩,⟨⟨(R u1 Z408 1),Z4434,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1496,(R (R Z6829 u34 34) u98 98),Z1496,Z1496⟩,Z2480,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4572,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1836,Z7050,Z1836,Z1836⟩,Z2675,Z3589⟩,⟨⟨Z776,(R Z4710 u120 120),Z776,Z776⟩,⟨Z2170,(R (R Z7434 u34 34) u98 98),Z2170,Z2170⟩,(R u57 Z2951 57),Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4250,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1329,(R (R Z6533 u34 34) u98 98),Z1329,Z1329⟩,(R Z2376 u102 102),Z3206⟩,⟨⟨Z498,Z4466,Z498,Z498⟩,⟨Z1533,Z6882,Z1533,Z1533⟩,Z2568,Z3372⟩,⟨⟨Z679,(R Z4606 u120 120),Z679,Z679⟩,⟨(R u101 Z1896 101),(R (R Z7178 u34 34) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2753,Z3651⟩,⟨⟨(R u72 Z805 72),(R Z4987 u120 120),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z2223,(R (R (R Z7523 u34 34) u98 98) u104 104),Z2223,Z2223⟩,(R u57 (R u27 Z3003 27) 57),(R Z4080 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4292 u84 84),Z141,Z141⟩,⟨(R u91 Z1383 91),(R (R Z6554 u34 34) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2418,Z3258⟩,⟨⟨(R u91 Z554 91),Z4506,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1566 27),(R Z6938 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2613,Z3437⟩,⟨⟨Z702,Z4638,Z702,Z702⟩,⟨(R u101 Z1997 101),Z7224,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z2856 u87 87) u120 120),Z3750⟩,⟨⟨(R u86 Z927 86),(R (R Z5341 u84 84) u96 96),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z2239,(R (R Z7694 u34 34) u98 98),Z2239,Z2239⟩,Z3090,Z4112⟩⟩,⟨⟨⟨(R u86 (R u72 Z287 72) 86),(R Z4388 u87 87),(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨(R u27 Z1402 27),(R (R Z6754 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2445,Z3275⟩,⟨⟨Z598,(R (R Z4540 u96 96) u120 120),Z598,Z598⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6998 u34 34) u98 98),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,Z2652,Z3517⟩,⟨⟨Z723,Z4672,Z723,Z723⟩,⟨(R Z2138 u34 34),(R (R Z7297 u34 34) u98 98),(R Z2138 u34 34),(R Z2138 u34 34)⟩,(R u57 Z2923 57),Z3829⟩,⟨⟨(R (R (R Z1065 u5 5) u22 22) u53 53),(R Z5736 u96 96),(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨Z2263,(R (R (R Z7747 u34 34) u98 98) u104 104),Z2263,Z2263⟩,(R u121 Z3136 121),Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4218,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1141 86),(R (R Z5990 u34 34) u98 98),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u101 Z2322 101),(R Z7804 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3188⟩,⟨⟨(R u65 Z450 65),Z4442,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1501,(R (R Z6841 u34 34) u98 98),Z1501,Z1501⟩,(R Z2487 u104 104),Z3321⟩,⟨⟨Z666,Z4580,Z666,Z666⟩,⟨Z1852,(R Z7087 u104 104),Z1852,Z1852⟩,(R Z2694 u120 120),Z3603⟩,⟨⟨Z783,(R Z4718 u120 120),Z783,Z783⟩,⟨Z2193,(R (R Z7446 u34 34) u98 98),Z2193,Z2193⟩,(R u57 Z2955 57),Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4264 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1354,(R (R (R Z6539 u34 34) u98 98) u104 104),Z1354,Z1354⟩,(R Z2381 u102 102),Z3210⟩,⟨⟨Z507,Z4474,Z507,Z507⟩,⟨(R u86 Z1543 86),Z6902,(R u86 Z1543 86),(R u86 Z1543 86)⟩,(R Z2588 u98 98),Z3378⟩,⟨⟨Z683,Z4614,Z683,Z683⟩,⟨(R u101 Z1901 101),Z7191,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2800 u102 102) u120 120),Z3690⟩,⟨⟨(R u72 Z814 72),Z5014,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z2227,(R (R Z7527 u34 34) u98 98),Z2227,Z2227⟩,(R u121 (R u91 Z3029 91) 121),Z4088⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4302 u84 84),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1388 91),(R (R Z6561 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2430,Z3263⟩,⟨⟨Z565,(R Z4514 u96 96),Z565,Z565⟩,⟨(R u91 Z1598 91),Z6953,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2626,Z3447⟩,⟨⟨Z707,Z4646,Z707,Z707⟩,⟨(R Z2009 u104 104),(R (R (R Z7249 u34 34) u98 98) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2862,Z3756⟩,⟨⟨(R u27 Z945 27),(R Z5379 u84 84),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2250,(R (R Z7734 u34 34) u98 98),Z2250,Z2250⟩,Z3096,Z4124⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z4404 u87 87),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1424 91),Z6761,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2452,Z3279⟩,⟨⟨Z606,(R Z4548 u96 96),Z606,Z606⟩,⟨Z1813,(R Z7010 u104 104),Z1813,Z1813⟩,Z2656,Z3525⟩,⟨⟨Z733,Z4682,Z733,Z733⟩,⟨(R Z2143 u34 34),(R (R Z7343 u34 34) u98 98),(R Z2143 u34 34),(R Z2143 u34 34)⟩,(R u121 Z2930 121),Z3854⟩,⟨⟨(R u88 (R u86 Z1122 86) 88),Z5776,(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,⟨Z2267,(R (R Z7751 u34 34) u98 98),Z2267,Z2267⟩,(R u121 Z3143 121),Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4228,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6194 u34 34) u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2345,Z3196⟩,⟨⟨Z472,Z4450,Z472,Z472⟩,⟨Z1507,(R (R Z6845 u34 34) u98 98),Z1507,Z1507⟩,(R u121 Z2525 121),Z3335⟩,⟨⟨Z671,Z4588,Z671,Z671⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z7130 u34 34) u98 98),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,(R (R Z2699 u84 84) u120 120),Z3616⟩,⟨⟨Z793,Z4726,Z793,Z793⟩,⟨Z2201,(R (R Z7450 u34 34) u98 98),Z2201,Z2201⟩,(R u121 Z2975 121),Z4052⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4274 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1358,(R (R Z6543 u34 34) u98 98),Z1358,Z1358⟩,Z2392,Z3234⟩,⟨⟨Z511,Z4482,Z511,Z511⟩,⟨(R Z1549 u96 96),Z6911,(R Z1549 u96 96),(R Z1549 u96 96)⟩,(R Z2593 u98 98),Z3386⟩,⟨⟨Z687,Z4622,Z687,Z687⟩,⟨(R u38 (R u37 Z1907 37) 38),(R (R Z7205 u34 34) u98 98),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,Z2815,Z3707⟩,⟨⟨(R Z826 u96 96),Z5064,(R Z826 u96 96),(R Z826 u96 96)⟩,⟨Z2231,(R (R (R Z7589 u34 34) u98 98) u104 104),Z2231,Z2231⟩,Z3052,Z4096⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4310 u84 84),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1394,Z6725,Z1394,Z1394⟩,Z2436,Z3267⟩,⟨⟨Z580,(R Z4522 u96 96),Z580,Z580⟩,⟨(R Z1628 u24 24),(R (R Z6982 u34 34) u98 98),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2641,Z3472⟩,⟨⟨Z713,Z4656,Z713,Z713⟩,⟨(R u121 Z2093 121),(R (R Z7254 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2870,Z3780⟩,⟨⟨Z999,(R Z5409 u84 84),Z999,Z999⟩,⟨Z2255,(R (R Z7738 u34 34) u98 98),Z2255,Z2255⟩,Z3101,Z4138⟩⟩,⟨⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4412 u87 87),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1455,Z6787,Z1455,Z1455⟩,Z2462,Z3283⟩,⟨⟨Z611,Z4556,Z611,Z611⟩,⟨Z1818,Z7024,Z1818,Z1818⟩,Z2660,Z3566⟩,⟨⟨Z761,Z4692,Z761,Z761⟩,⟨Z2156,(R (R Z7358 u34 34) u98 98),Z2156,Z2156⟩,(R u121 Z2939 121),Z3861⟩,⟨⟨(R u86 Z1127 86),(R Z5784 u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2271,(R (R Z7756 u34 34) u98 98),Z2271,Z2271⟩,Z3158,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4190 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 (R u86 Z1134 86) 88),(R Z5848 u120 120),(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨(R u101 Z2304 101),(R (R Z7761 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3176⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R Z4428 u96 96),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1483,(R Z6810 u104 104),Z1483,Z1483⟩,Z2473,Z3302⟩,⟨⟨Z618,Z4566,Z618,Z618⟩,⟨Z1827,Z7038,Z1827,Z1827⟩,Z2665,Z3574⟩,⟨⟨Z773,Z4702,Z773,Z773⟩,⟨(R Z2167 u98 98),(R (R Z7401 u34 34) u98 98),(R Z2167 u98 98),(R Z2167 u98 98)⟩,(R u57 Z2948 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4242,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1307,(R (R Z6362 u34 34) u98 98),Z1307,Z1307⟩,Z2368,Z3203⟩,⟨⟨Z482,Z4460,Z482,Z482⟩,⟨(R Z1521 u22 22),Z6870,(R Z1521 u22 22),(R Z1521 u22 22)⟩,Z2559,Z3352⟩,⟨⟨Z676,Z4598,Z676,Z676⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z7147 u104 104),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,(R u101 Z2738 101),Z3645⟩,⟨⟨(R Z802 u8 8),(R Z4910 u96 96),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z2220,Z7498,Z2220,Z2220⟩,(R u121 Z2980 121),Z4074⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4284 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1380 91),(R (R Z6550 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2414,Z3246⟩,⟨⟨(R u91 Z544 91),(R Z4500 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1560 27),(R Z6924 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2601,Z3432⟩,⟨⟨Z698,Z4632,Z698,Z698⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z7219 u104 104),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,(R Z2853 u120 120),Z3716⟩,⟨⟨Z907,(R Z5153 u120 120),Z907,Z907⟩,⟨Z2236,(R (R Z7690 u34 34) u98 98),Z2236,Z2236⟩,Z3076,(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),(R (R Z4380 u87 87) u96 96),(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨(R u27 Z1399 27),Z6745,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2442,Z3272⟩,⟨⟨Z591,(R Z4532 u96 96),Z591,Z591⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6995 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2648,Z3510⟩,⟨⟨Z719,Z4666,Z719,Z719⟩,⟨Z2117,Z7284,Z2117,Z2117⟩,(R Z2884 u24 24),Z3824⟩,⟨⟨(R Z1014 u24 24),(R (R Z5713 u96 96) u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2260,(R (R (R Z7744 u34 34) u98 98) u104 104),Z2260,Z2260⟩,(R u57 Z3112 57),(R Z4148 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4212 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1138 86),(R Z5863 u120 120),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u101 Z2313 101),(R (R Z7767 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3184⟩,⟨⟨(R u1 Z411 1),Z4436,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1498,Z6835,Z1498,Z1498⟩,(R Z2483 u104 104),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z4574 u120 120),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1837,(R Z7074 u104 104),Z1837,Z1837⟩,Z2676,Z3593⟩,⟨⟨Z777,(R Z4712 u120 120),Z777,Z777⟩,⟨Z2175,Z7438,Z2175,Z2175⟩,(R u57 Z2952 57),Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4252,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1330,(R (R Z6534 u34 34) u98 98),Z1330,Z1330⟩,(R Z2377 u102 102),Z3207⟩,⟨⟨Z501,Z4468,Z501,Z501⟩,⟨(R u86 Z1534 86),(R (R Z6891 u34 34) u98 98),(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2578,Z3373⟩,⟨⟨Z680,(R Z4608 u120 120),Z680,Z680⟩,⟨(R u101 Z1897 101),Z7182,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2764,Z3656⟩,⟨⟨(R u72 Z808 72),Z4988,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z2224,(R (R Z7524 u34 34) u98 98),Z2224,Z2224⟩,(R u57 (R u27 Z3012 27) 57),Z4082⟩⟩,⟨⟨⟨Z161,(R Z4296 u84 84),Z161,Z161⟩,⟨(R u91 Z1384 91),(R (R Z6556 u34 34) u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2424,Z3259⟩,⟨⟨(R u91 Z555 91),Z4508,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1571 27),Z6940,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2616,Z3441⟩,⟨⟨Z703,Z4640,Z703,Z703⟩,⟨(R u101 Z1998 101),(R (R Z7238 u34 34) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R (R Z2857 u87 87) u120 120),Z3752⟩,⟨⟨(R Z933 u84 84),(R Z5376 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2240,(R (R Z7695 u34 34) u98 98),Z2240,Z2240⟩,Z3092,Z4114⟩⟩,⟨⟨⟨Z300,(R Z4390 u87 87),Z300,Z300⟩,⟨(R u27 Z1403 27),Z6758,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2449,Z3276⟩,⟨⟨Z600,(R Z4542 u96 96),Z600,Z600⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6999 u34 34) u98 98),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2653,Z3519⟩,⟨⟨Z724,Z4676,Z724,Z724⟩,⟨(R Z2139 u34 34),(R Z7299 u104 104),(R Z2139 u34 34),(R Z2139 u34 34)⟩,(R u57 Z2924 57),Z3830⟩,⟨⟨(R (R (R Z1067 u5 5) u22 22) u53 53),(R Z5737 u96 96),(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,⟨Z2264,(R (R Z7748 u34 34) u98 98),Z2264,Z2264⟩,(R u121 Z3137 121),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4220,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1146 86),(R (R Z5992 u34 34) u98 98),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2329,(R Z7808 u104 104),Z2329,Z2329⟩,Z3192⟩,⟨⟨Z459,Z4444,Z459,Z459⟩,⟨Z1503,(R (R Z6842 u34 34) u98 98),Z1503,Z1503⟩,Z2488,Z3326⟩,⟨⟨Z668,Z4582,Z668,Z668⟩,⟨Z1853,(R Z7099 u104 104),Z1853,Z1853⟩,(R (R Z2695 u84 84) u120 120),Z3613⟩,⟨⟨Z784,(R Z4720 u120 120),Z784,Z784⟩,⟨Z2194,(R (R Z7447 u34 34) u98 98),Z2194,Z2194⟩,(R u57 Z2956 57),Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4268 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1355,(R (R (R Z6540 u34 34) u98 98) u104 104),Z1355,Z1355⟩,Z2382,Z3211⟩,⟨⟨Z508,Z4476,Z508,Z508⟩,⟨(R u86 Z1544 86),Z6906,(R u86 Z1544 86),(R u86 Z1544 86)⟩,Z2589,Z3382⟩,⟨⟨Z684,Z4616,Z684,Z684⟩,⟨(R u101 Z1902 101),(R (R Z7192 u34 34) u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2806,Z3691⟩,⟨⟨Z816,(R Z5017 u120 120),Z816,Z816⟩,⟨Z2228,(R (R Z7528 u34 34) u98 98),Z2228,Z2228⟩,(R u121 (R u91 Z3038 91) 121),Z4090⟩⟩,⟨⟨⟨Z165,(R Z4304 u84 84),Z165,Z165⟩,⟨(R u91 Z1390 91),(R (R Z6562 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2432,Z3264⟩,⟨⟨Z576,(R Z4516 u96 96),Z576,Z576⟩,⟨Z1616,(R (R Z6961 u34 34) u98 98),Z1616,Z1616⟩,Z2627,Z3469⟩,⟨⟨Z709,Z4648,Z709,Z709⟩,⟨Z2028,(R (R Z7250 u34 34) u98 98),Z2028,Z2028⟩,Z2864,Z3757⟩,⟨⟨(R u91 Z977 91),(R (R Z5404 u84 84) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2252,(R (R Z7735 u34 34) u98 98),Z2252,Z2252⟩,Z3098,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u72 Z335 72),(R (R Z4406 u87 87) u120 120),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1430 91),(R (R Z6769 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2453,Z3280⟩,⟨⟨Z607,(R Z4550 u96 96),Z607,Z607⟩,⟨Z1814,(R Z7011 u104 104),Z1814,Z1814⟩,Z2657,Z3536⟩,⟨⟨Z739,Z4684,Z739,Z739⟩,⟨Z2144,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2144,Z2144⟩,(R u121 Z2931 121),Z3858⟩,⟨⟨(R u88 (R u86 Z1123 86) 88),(R Z5779 u120 120),(R u88 (R u86 Z1123 86) 88),(R u88 (R u86 Z1123 86) 88)⟩,⟨Z2268,(R (R Z7752 u34 34) u98 98),Z2268,Z2268⟩,(R u121 Z3144 121),(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4232,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6196 u34 34) u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u38 Z2346 38),Z3197⟩,⟨⟨Z475,Z4452,Z475,Z475⟩,⟨Z1512,(R (R Z6846 u34 34) u98 98),Z1512,Z1512⟩,(R u121 Z2529 121),Z3337⟩,⟨⟨Z672,Z4590,Z672,Z672⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z7131 u34 34) u98 98),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,(R u101 Z2729 101),Z3619⟩,⟨⟨Z796,Z4728,Z796,Z796⟩,⟨Z2203,(R (R Z7451 u34 34) u98 98),Z2203,Z2203⟩,(R u121 Z2976 121),Z4054⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4276 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1371 27),(R (R Z6544 u34 34) u98 98),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2401,Z3239⟩,⟨⟨Z512,Z4486,Z512,Z512⟩,⟨Z1553,Z6912,Z1553,Z1553⟩,Z2594,Z3388⟩,⟨⟨Z688,Z4624,Z688,Z688⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z7207 u104 104),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,Z2824,Z3708⟩,⟨⟨(R u1 Z836 1),(R Z5069 u120 120),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z2232,(R (R Z7594 u34 34) u98 98),Z2232,Z2232⟩,Z3069,Z4098⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4312 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u27 Z1395 27),Z6727,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2437,Z3268⟩,⟨⟨Z583,(R Z4524 u96 96),Z583,Z583⟩,⟨Z1629,Z6986,Z1629,Z1629⟩,Z2642,Z3475⟩,⟨⟨Z715,(R Z4658 u120 120),Z715,Z715⟩,⟨(R u121 Z2096 121),(R Z7266 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2871,Z3782⟩,⟨⟨Z1003,(R (R Z5412 u84 84) u120 120),Z1003,Z1003⟩,⟨Z2256,(R (R Z7739 u34 34) u98 98),Z2256,Z2256⟩,Z3102,Z4140⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4416 u87 87),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1461,(R (R Z6796 u34 34) u98 98),Z1461,Z1461⟩,Z2464,Z3284⟩,⟨⟨Z612,Z4558,Z612,Z612⟩,⟨Z1823,Z7028,Z1823,Z1823⟩,Z2661,Z3568⟩,⟨⟨Z764,(R Z4694 u120 120),Z764,Z764⟩,⟨Z2159,(R (R Z7359 u34 34) u98 98),Z2159,Z2159⟩,(R u121 Z2941 121),Z3862⟩,⟨⟨(R u86 Z1128 86),(R Z5785 u120 120),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2272,(R (R Z7757 u34 34) u98 98),Z2272,Z2272⟩,Z3166,Z4182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22565 ok22565)
