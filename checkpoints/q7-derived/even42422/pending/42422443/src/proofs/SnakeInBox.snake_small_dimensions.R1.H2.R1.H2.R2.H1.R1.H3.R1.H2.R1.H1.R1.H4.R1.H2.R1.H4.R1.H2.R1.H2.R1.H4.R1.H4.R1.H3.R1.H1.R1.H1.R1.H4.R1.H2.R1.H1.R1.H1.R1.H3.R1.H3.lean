import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s33220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 57349) (lf 57349)) (node (lf 125355869667460) (lf 1135039062794535012) (lf 125355869667460) (lf 125355869667460)) (node (lf 5436416069) (lf 8191345235418162102280) (lf 5436416069) (lf 5436416069)) (node (lf 13429788191944845590572) (lf 1071986461069115452) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95117487743109) (lf 139654083887171) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226767) (lf 882803942785318926) (lf 12819226767) (lf 12819226767)) (node (lf 16443482325) (lf 9445615748240659480588) (lf 16443482325) (lf 16443482325)) (lf 8389566549)) (node (node (lf 1261038683667218440) (lf 131956831551590) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9076653869361316282518) (lf 999887084515123232) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555767837) (lf 9445732842930482954254) (lf 53332555767837) (lf 53332555767837)) (lf 2089087)) (node (node (lf 88521357582479) (lf 1080962878158569516) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 630578718649188360) (lf 12953575583) (lf 12953575583)) (node (lf 15101321377) (lf 8781442897289941483546) (lf 15101321377) (lf 15101321377)) (lf 3293453))) (node (node (node (lf 4630618117) (lf 3277151) (lf 4630618117) (lf 4630618117)) (node (lf 11342766217) (lf 806241099449761800) (lf 11342766217) (lf 11342766217)) (node (lf 1925325) (lf 8117206980551277395980) (lf 1925325) (lf 1925325)) (node (lf 9298240007368015970476) (lf 1153042459476590672) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96217938927759) (lf 1116978479159509020) (lf 96217938927759) (lf 96217938927759)) (node (lf 1369129474381414440) (lf 12013928496) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101255893) (lf 84671925010446) (lf 15101255893) (lf 15101255893)) (lf 991351)) (node (node (lf 87421711769747) (lf 7084324429206577840156) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526425) (lf 1112510066051481648) (lf 12953526425) (lf 12953526425)) (node (lf 139103053652125) (lf 122056528871456) (lf 139103053652125) (lf 139103053652125)) (lf 9408965512754617893054)) (node (node (lf 1318945) (lf 1080973873409228846) (lf 1318945) (lf 1318945)) (node (lf 70922862567457) (lf 8190993954647226564616) (lf 70922862567457) (lf 70922862567457)) (node (lf 7852564549) (lf 8191147090228696973344) (lf 7852564549) (lf 7852564549)) (lf 3490077))) (node (node (node (lf 1122439) (lf 3309935) (lf 1122439) (lf 1122439)) (node (lf 59927477755949) (lf 12013633548) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449862223) (lf 5903651734897633214476) (lf 7449862223) (lf 7449862223)) (lf 140203773452463)) (node (node (lf 97316510998665) (lf 810742500590780460) (lf 97316510998665) (lf 97316510998665)) (node (lf 8855301943827363070096) (lf 14899634270) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711950537) (lf 6493974567954688507918) (lf 16711950537) (lf 16711950537)) (lf 8523833435)) (node (node (lf 33537319477275) (lf 9150593952646429409308) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311931) (lf 999906877402497092) (lf 68723839311931) (lf 68723839311931)) (node (lf 105784551419033653416149022) (lf 15972810812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002305)) (node (node (lf 123705863954589) (lf 9298023806540972556346) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231053472) (lf 8117261021547782684680) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8121016393) (lf 8191345248612301635616) (lf 8121016393) (lf 8121016393)) (lf 3375413))) (node (node (node (lf 110512261177481) (lf 3441023) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637904994319) (lf 999897532962947084) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 8781370831999322030092) (lf 14430150867) (lf 14430150867)) (lf 2023669)) (node (node (lf 5838675991) (lf 1135012668878323776) (lf 5838675991) (lf 5838675991)) (node (lf 974871) (lf 999897533902471194) (lf 974871) (lf 974871)) (node (lf 8255135771) (lf 999877188910546958) (lf 8255135771) (lf 8255135771)) (lf 68726792364093)) (node (node (lf 120957017759898) (lf 8265006128515753967656) (lf 120957017759898) (lf 120957017759898)) (node (lf 68723570745373) (lf 1071977669606621276) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 140752253354076) (lf 1843297) (lf 1843297)) (lf 9482761497348356702400)) (node (node (lf 8264866511433774596240) (lf 1080980472223924296) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1026937276964864197) (lf 8117360100739585015816) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16040960235) (lf 8781532981377116962864) (lf 16040960235) (lf 16040960235)) (lf 3547567)))) (node (node (node (node (lf 90119) (lf 3490133) (lf 90119) (lf 90119)) (node (lf 11745435815) (lf 1135043461646352504) (lf 11745435815) (lf 11745435815)) (node (lf 1477224663142137864) (lf 8707863076682223829000) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 139104396091621) (lf 1071964470836330564) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 774704907479523460) (lf 711654512695427100) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131404458745999) (lf 135799216144398) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 1071933684510752780) (lf 1761367) (lf 1761367)) (lf 7852433461)) (node (node (lf 10805780631) (lf 1135043455203901560) (lf 10805780631) (lf 10805780631)) (node (lf 3825639449) (lf 1071944679626792992) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406669852) (lf 10335256602) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358985967)) (node (node (lf 122608365609119) (lf 8265006130714777223212) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325179) (lf 8190984947447971807240) (lf 17114325179) (lf 17114325179)) (node (lf 141302345474209) (lf 1071941381091983386) (lf 141302345474209) (lf 141302345474209)) (lf 3244303))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 12416524425) (lf 882803942382665736) (lf 12416524425) (lf 12416524425)) (node (lf 128657491869900) (lf 9445372553860781031436) (lf 128657491869900) (lf 128657491869900)) (node (lf 69826438324271) (lf 1153051255569743952) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 783713206245908614) (lf 810734804009386014) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751783057) (lf 1466428) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101255881) (lf 107761669537806) (lf 15101255881) (lf 15101255881)) (lf 2040055)) (node (node (lf 120407060603027) (lf 6862999529118679597084) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622809) (lf 1062946277069520944) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811278492) (lf 107763951239216) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023841345)) (node (node (lf 53328528793625) (lf 9297996781644673400884) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268288241712) (lf 84671522357256) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 134706081079493) (lf 990879885126238240) (lf 134706081079493) (lf 134706081079493)) (lf 3211553))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 1450157) (lf 98415686418444) (lf 1450157) (lf 1450157)) (node (lf 1958095) (lf 693631313797922828) (lf 1958095) (lf 1958095)) (lf 9372022478413690945710)) (node (node (lf 792713258540826760) (lf 131952939237420) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 417827) (lf 16577822828) (lf 417827) (lf 417827)) (node (lf 1008923978503880856) (lf 8191075022739054264334) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16980598971)) (node (node (lf 51131384569883) (lf 1135039057962696732) (lf 51131384569883) (lf 51131384569883)) (node (lf 33539064438813) (lf 1153029268759904324) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862871) (lf 122058944790596) (lf 140202833862871) (lf 140202833862871)) (lf 141304224751841)) (node (node (lf 123705863954577) (lf 1080989267377553466) (lf 123705863954577) (lf 123705863954577)) (node (lf 680003) (lf 9445426594857286320136) (lf 680003) (lf 680003)) (node (lf 8120999977) (lf 8707863089876363362336) (lf 8120999977) (lf 8120999977)) (lf 3359031))) (node (node (node (lf 7379454313395251101828) (lf 16107307019) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11142328850567662002214) (lf 1071955127001006092) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430134419) (lf 8117360102938608271372) (lf 14430134419) (lf 14430134419)) (lf 2056439)) (node (node (lf 10268893319) (lf 1135017066924834888) (lf 10268893319) (lf 10268893319)) (node (lf 1515687) (lf 1153006175592538138) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 8191237152325639897102) (lf 14832853147) (lf 14832853147)) (lf 141304224768237)) (node (node (lf 1302559) (lf 1080973873006575656) (lf 1302559) (lf 1302559)) (node (lf 95509714816837451367415836) (lf 1112518865231642718) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010329681) (lf 130857722298476) (lf 70925010329681) (lf 70925010329681)) (lf 3318163)) (node (node (lf 8265006124671490523280) (lf 1080990367828721736) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1026937276964839556) (lf 999873890375663624) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040943843) (lf 1071953475720052784) (lf 16040943843) (lf 16040943843)) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 806221308240166920) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 9445795890026731372552) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091565) (lf 8781641078763290329156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828892453707908) (lf 810733704497758236) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416622125) (lf 1071955127135223822) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761491) (lf 8781641047976964751372) (lf 1761491) (lf 1761491)) (lf 16712114357)) (node (node (lf 12416458905) (lf 1080973871932833816) (lf 12416458905) (lf 12416458905)) (node (lf 8120705081) (lf 882803945067020336) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 122056126218266) (lf 139103322218715) (lf 139103322218715)) (lf 141304358756543)) (node (node (lf 122606218043535) (lf 8265105209906579554348) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581121) (lf 78074452492296) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 990876586591518746) (lf 15772459235) (lf 15772459235)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 15772115117) (lf 999873890375589896) (lf 15772115117) (lf 15772115117)) (node (lf 15906611405) (lf 9395732492) (lf 15906611405) (lf 15906611405)) (node (lf 13503584176538181550126) (lf 8781713149551467921500) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 927837191354310790) (lf 1008893187614048286) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 106114751733905) (lf 655411) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430052505) (lf 129751902421006) (lf 14430052505) (lf 14430052505)) (lf 2039929)) (node (node (lf 120409073868947) (lf 7084387479601361141788) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325083) (lf 120952453562419) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701915) (lf 129754184122416) (lf 69825498701915) (lf 69825498701915)) (lf 70926889590881)) (node (node (lf 53330676293657) (lf 1080973873811882036) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744801) (lf 107761266884616) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099008066820260036) (lf 8707745996286051516448) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3440941))) (node (node (node (lf 9740061028098481635332) (lf 3506553) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1941677) (lf 882782500765073420) (lf 1941677) (lf 1941677)) (node (lf 16040714383) (lf 8781343810401557757964) (lf 16040714383) (lf 16040714383)) (lf 141303419347121)) (node (node (lf 1204243) (lf 900818891184865332) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 1112485875318915098) (lf 1466515) (lf 1466515)) (node (lf 1117015867118911640) (lf 7231916388498450808846) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16846119099)) (node (node (lf 51131384569869) (lf 1080962877219045406) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977629) (lf 122057803939920) (lf 35738221977629) (lf 35738221977629)) (node (lf 122610245099679) (lf 14764703824) (lf 122610245099679) (lf 122610245099679)) (lf 141304224555201)) (node (node (lf 123705863938201) (lf 1080980471687053376) (lf 123705863938201) (lf 123705863938201)) (node (lf 11953940565910847266882) (lf 720650712538939400) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1621351947657871400) (lf 9445795903220870905888) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3440955))) (node (node (node (lf 106507) (lf 131952938606636) (lf 106507) (lf 106507)) (node (lf 11879702671) (lf 9529876494) (lf 11879702671) (lf 11879702671)) (node (lf 51132995625029) (lf 882782497342455820) (lf 51132995625029) (lf 51132995625029)) (lf 2056403)) (node (node (lf 10671546503) (lf 1008923973939626070) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 882803943993278496) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 990869989521752078) (lf 14698569883) (lf 14698569883)) (lf 141304224719069)) (node (node (lf 52229017165847) (lf 1080989266169593896) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362592287) (lf 1071986465699643500) (lf 4362592287) (lf 4362592287)) (node (lf 53332555735073) (lf 720660608143589402) (lf 53332555735073) (lf 53332555735073)) (lf 3178761)) (node (node (lf 12148088965) (lf 1080987070099095636) (lf 12148088965) (lf 12148088965)) (node (lf 15503909065) (lf 8191237149027105013768) (lf 15503909065) (lf 15503909065)) (node (lf 2056427) (lf 8707863098672456384560) (lf 2056427) (lf 2056427)) (lf 3162443)))) (node (node (node (node (lf 9798992004) (lf 3293533) (lf 9798992004) (lf 9798992004)) (node (lf 2751782921) (lf 12013600776) (lf 2751782921) (lf 2751782921)) (node (lf 745483) (lf 6493893502061884063756) (lf 745483) (lf 745483)) (node (lf 139104127393965) (lf 9445732872617296904260) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961593105863866925062) (lf 954848892573876252) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11215908654132681343016) (lf 16577151002) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967038163) (lf 9445732841830971326476) (lf 14967038163) (lf 14967038163)) (lf 16443547861)) (node (node (lf 85232590831888008332066826) (lf 9371657643955939688476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622761) (lf 98418102501424) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218709) (lf 10737909792) (lf 139103322218709) (lf 139103322218709)) (lf 9445881521099734106334)) (node (node (lf 8191210140627843104918) (lf 1117024660526923820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222010417) (lf 639585917903945736) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693667) (lf 8781650062872800903194) (lf 7315693667) (lf 7315693667)) (lf 3162395))) (node (node (node (lf 2617368583) (lf 3309933) (lf 2617368583) (lf 2617368583)) (node (lf 15704998060) (lf 1153019920025387016) (lf 15704998060) (lf 15704998060)) (node (lf 1695823) (lf 122055186694156) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 9445804952201567518828) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88520417992841) (lf 774711504548495400) (lf 88520417992841) (lf 88520417992841)) (node (lf 8855301943827497320616) (lf 14764703795) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101239449) (lf 693632411967373326) (lf 15101239449) (lf 15101239449)) (lf 1153058410315284664)) (node (node (lf 981886983818403986) (lf 9298023790048298139676) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1126004372998078618) (lf 135802840023108) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 655420) (lf 69825498701855) (lf 69825498701855)) (lf 14167680482238421270592)) (node (node (lf 10625756967207516209176) (lf 1117024661063794740) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197630113) (lf 129751499767816) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040911015) (lf 999887084515360800) (lf 16040911015) (lf 16040911015)) (lf 3178801))) (node (node (node (lf 9740205152083657170948) (lf 3416479) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304007577741) (lf 990868890009886732) (lf 130304007577741) (lf 130304007577741)) (node (lf 184723389923400) (lf 720652911562194956) (lf 184723389923400) (lf 184723389923400)) (lf 1153054011731837104)) (node (node (lf 14161240211) (lf 1135009370343440442) (lf 14161240211) (lf 14161240211)) (node (lf 466967) (lf 84667764465690) (lf 466967) (lf 466967)) (node (lf 6376087635) (lf 8707655914397899292686) (lf 6376087635) (lf 6376087635)) (lf 70926889492573)) (node (node (lf 121506572230797) (lf 1080987066475216926) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311901) (lf 140754065293392) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194654) (lf 17180917840) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9482770506747171700960)) (node (node (lf 106113677861009) (lf 1080989267780206656) (lf 106113677861009) (lf 106113677861009)) (node (lf 11953940565910645915652) (lf 8781370829800298774536) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 882802289357127728) (lf 7449976939) (lf 7449976939)) (lf 3375425))) (node (node (node (lf 1206980094170578948) (lf 131954817695811) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131404458762415) (lf 806232303759261710) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832804051) (lf 8117450174931155845132) (lf 14832804051) (lf 14832804051)) (lf 2007157)) (node (node (lf 1253401) (lf 1117015862554853472) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 87968916832288) (lf 2023615) (lf 2023615)) (node (lf 68725718605909) (lf 8781641049076476379150) (lf 68725718605909) (lf 68725718605909)) (lf 1153060609606975708)) (node (node (lf 88521357615255) (lf 1144046258022760488) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341871) (lf 76974940848136) (lf 8523341871) (lf 8523341871)) (node (lf 15101321437) (lf 792718202181648410) (lf 15101321437) (lf 15101321437)) (lf 3178765)) (node (node (lf 15369347205) (lf 1117024664016584800) (lf 15369347205) (lf 15369347205)) (node (lf 126457663258758) (lf 999873890375827464) (lf 126457663258758) (lf 126457663258758)) (node (lf 68726792478765) (lf 1062957271447273532) (lf 68726792478765) (lf 68726792478765)) (lf 3342667))))) (node (node (node (node (node (lf 90117) (lf 3293521) (lf 90117) (lf 90117)) (node (lf 125356406538372) (lf 1117024664419237990) (lf 125356406538372) (lf 125356406538372)) (node (lf 44535120437257) (lf 8707854069482969071624) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399468076) (lf 990899676335702084) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 95118293082253) (lf 702645114417414168) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 882783600276701198) (lf 16040583343) (lf 16040583343)) (node (lf 16443416773) (lf 990868890010124300) (lf 16443416773) (lf 16443416773)) (lf 8389566517)) (node (node (lf 10330428900450345598984) (lf 136355549151352) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515577) (lf 999897534305124384) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 9445804900524521013262) (lf 68725987057693) (lf 68725987057693)) (lf 70927023726687)) (node (node (lf 122606352326807) (lf 9297969755648862617644) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114341567) (lf 7231754255613330292744) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490593) (lf 882790193923850266) (lf 141302345490593) (lf 141302345490593)) (lf 3326221))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824393) (lf 1112485874110955528) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794255) (lf 8190993956846249820172) (lf 1794255) (lf 1794255)) (node (lf 9298226494919463764140) (lf 1062971565098647632) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113810124972175) (lf 1134992877669023772) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751783081) (lf 11812134960) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150857) (lf 87970459942926) (lf 14430150857) (lf 14430150857)) (lf 1040503)) (node (node (lf 102815008792731) (lf 1080958479038251036) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 999895882286219312) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344076) (lf 129753110380576) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2105473)) (node (node (lf 18144022470681) (lf 7084387492795500675124) (lf 18144022470681) (lf 18144022470681)) (node (lf 35737953509409) (lf 8707502788712033533960) (lf 35737953509409) (lf 35737953509409)) (node (lf 130307497681093) (lf 8707655924293503942688) (lf 130307497681093) (lf 130307497681093)) (lf 3359007))) (node (node (node (lf 10134610055) (lf 3359091) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 806229005090111500) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989263) (lf 6493947545257412608012) (lf 6375989263) (lf 6375989263)) (lf 9372026984762366017742)) (node (node (lf 97317584773261) (lf 837764098355052588) (lf 97317584773261) (lf 97317584773261)) (node (lf 1466419) (lf 15838576691) (lf 1466419) (lf 1466419)) (node (lf 15101141145) (lf 720654009731645454) (lf 15101141145) (lf 15101141145)) (lf 17114833147)) (node (node (lf 51129505521691) (lf 9371954881531346681884) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504365) (lf 1112511166905303108) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664121374) (lf 17180917820) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358969537)) (node (node (lf 88521357598865) (lf 9298059835337991585850) (lf 88521357598865) (lf 88521357598865)) (node (lf 9445602264933327044768) (lf 8191047997842755108872) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121016361) (lf 8707854082677108604960) (lf 8121016361) (lf 8121016361)) (lf 3391797))) (node (node (node (lf 110512261243017) (lf 3211649) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060943) (lf 1112511163147206668) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698586323) (lf 9445453618654073847820) (lf 14698586323) (lf 14698586323)) (lf 2056437)) (node (node (lf 5838725143) (lf 1144019868133081152) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 1062947928685772826) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 1071934784022216718) (lf 14967087323) (lf 14967087323)) (lf 114852675792889672658419772)) (node (node (lf 990879889489084556) (lf 1080969474959999016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 95507501207548606221221916) (lf 1153057309057876060) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332690051153) (lf 129757271130206) (lf 53332690051153) (lf 53332690051153)) (lf 3162371)) (node (node (lf 8265006124671624773784) (lf 1080981571735568456) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 954875284611965060) (lf 8781442887394336833544) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906726115) (lf 990888681219424304) (lf 15906726115) (lf 15906726115)) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 11342766215) (lf 1144050660901109880) (lf 11342766215) (lf 11342766215)) (node (lf 1646789) (lf 8781650052977196253192) (lf 1646789) (lf 1646789)) (node (lf 132507057823949) (lf 1153029265336959044) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918820095555379332) (lf 756690508969213980) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8781505959783715618958) (lf 990890333842407438) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1540295949585891350) (lf 1152998479011381260) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 16980582645)) (node (node (lf 10268893321) (lf 1144050654458658936) (lf 10268893321) (lf 10268893321)) (node (lf 8120639541) (lf 1071955128343183392) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 107762474844186) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358985951)) (node (node (lf 122606218076311) (lf 9298023798844391161900) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819226783) (lf 8707493781512778776584) (lf 12819226783) (lf 12819226783)) (node (lf 17248821409) (lf 8191237158922709663770) (lf 17248821409) (lf 17248821409)) (lf 3260687))) (node (node (node (lf 13221601413) (lf 3424615) (lf 13221601413) (lf 13221601413)) (node (lf 101716705222793) (lf 98415418146824) (lf 101716705222793) (lf 101716705222793)) (node (lf 14832738501) (lf 84671790792716) (lf 14832738501) (lf 14832738501)) (node (lf 13503584176538450182222) (lf 8707863122861712195676) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 927828394321764486) (lf 837756401773658142) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132504104607919) (lf 2023484) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950551) (lf 9530114062) (lf 16711950551) (lf 16711950551)) (lf 2089207)) (node (node (lf 120409073885339) (lf 7084360458003596869660) (lf 120409073885339) (lf 120409073885339)) (node (lf 9150449853405299277976) (lf 1112519961656279088) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298154428528259072156) (lf 11811815472) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023808609)) (node (node (lf 53330676293663) (lf 8265006135112823734324) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288241696) (lf 87970057289736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443613413) (lf 1071944679626866720) (lf 16443613413) (lf 16443613413)) (lf 3277089))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 11879686285) (lf 135799081762828) (lf 11879686285) (lf 11879686285)) (node (lf 1695887) (lf 8117261023746805940236) (lf 1695887) (lf 1695887)) (lf 141303419363565)) (node (node (lf 792721505079378060) (lf 1135001673762045996) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 417811) (lf 15972810803) (lf 417811) (lf 417811)) (node (lf 1117015867253227672) (lf 8707583856803861233678) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17114816747)) (node (node (lf 33537319477261) (lf 1144046257217454108) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860077) (lf 1153057307447263300) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025097375) (lf 129755526299716) (lf 123710025097375) (lf 123710025097375)) (lf 141304224751809)) (node (node (lf 123708011454623) (lf 1117024661466447930) (lf 123708011454623) (lf 123708011454623)) (node (lf 811075) (lf 6493974564656153624584) (lf 811075) (lf 811075)) (node (lf 6778593321) (lf 8781650066171335786528) (lf 6778593321) (lf 6778593321)) (lf 3424567))) (node (node (node (lf 7379454317793297612932) (lf 16107307075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142328850567594819598) (lf 1112519959240359948) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698569875) (lf 8191147079233580695564) (lf 14698569875) (lf 14698569875)) (lf 2023635)) (node (node (lf 14429659287) (lf 1008922874427998292) (lf 14429659287) (lf 14429659287)) (node (lf 1515671) (lf 792721498770374688) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 8707745986390446866446) (lf 14967070931) (lf 14967070931)) (lf 141304224768221)) (node (node (lf 18144022454287) (lf 1080987067146305576) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899516968988) (lf 1071978765091717214) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332689952801) (lf 140753327095916) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 12148121769) (lf 1117024662405972040) (lf 12148121769) (lf 12148121769)) (node (lf 14430101705) (lf 1071931485487333384) (lf 14430101705) (lf 14430101705)) (node (lf 16846282987) (lf 8191345257408394657840) (lf 16846282987) (lf 16846282987)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 1112466082901360648) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 9445804897225986129928) (lf 745551) (lf 745551)) (node (lf 132507057627309) (lf 9445723865418042146884) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 837755302262030364) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 1153019920428040206) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827031) (lf 9445723834631716569100) (lf 1827031) (lf 1827031)) (lf 16980549861)) (node (node (lf 12416393353) (lf 1080987066072563736) (lf 12416393353) (lf 12416393353)) (node (lf 3825541145) (lf 882802291974373424) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766869) (lf 129752707727386) (lf 139103053766869) (lf 139103053766869)) (lf 140204578824415)) (node (node (lf 122608365592719) (lf 1080987067414741036) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738356260913) (lf 5682236760618164142088) (lf 35738356260913) (lf 35738356260913)) (node (lf 15772475619) (lf 999883785980477466) (lf 15772475619) (lf 15772475619)) (lf 3408153))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1543577607) (lf 1543577607)) (node (lf 12483674284) (lf 999897532694511624) (lf 12483674284) (lf 12483674284)) (node (lf 14832738445) (lf 107761535320076) (lf 14832738445) (lf 14832738445)) (node (lf 132507192090799) (lf 8781713150650979549278) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79724190736521) (lf 131951999713310) (lf 79724190736521) (lf 79724190736521)) (node (lf 132503030800529) (lf 1466448) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711868569) (lf 130851414065166) (lf 16711868569) (lf 16711868569)) (lf 13872528070710259515448)) (node (node (lf 837756402579759250) (lf 1080966175619760156) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845889723) (lf 130849266171955) (lf 16845889723) (lf 16845889723)) (node (lf 53332690034719) (lf 130853695766576) (lf 53332690034719) (lf 53332690034719)) (lf 70926889590849)) (node (node (lf 10625756950164884652056) (lf 1080987067951611956) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115288670369) (lf 9127460872) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 8781532972581023940640) (lf 1892455) (lf 1892455)) (lf 3359023))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15906218125) (lf 1112496869495832588) (lf 15906218125) (lf 15906218125)) (node (lf 53331750412361) (lf 6493974566855176880140) (lf 53331750412361) (lf 53331750412361)) (lf 140753663541484)) (node (node (lf 1812127763) (lf 131953476108340) (lf 1812127763) (lf 1812127763)) (node (lf 11363716799950966136882) (lf 84666422288410) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 792711605111881742) (lf 1794139) (lf 1794139)) (lf 9372081034554964132026)) (node (node (lf 10478164998020239958042) (lf 8265006123018195828766) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311925) (lf 135805524607056) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 14898937936) (lf 140202699579551) (lf 140202699579551)) (lf 141303956250817)) (node (node (lf 106113677893777) (lf 1080987068756918336) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953868501719538221060) (lf 8117288043145546956808) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1621361843396739112) (lf 9445804910420125663264) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3277117))) (node (node (node (lf 122891) (lf 131954280783936) (lf 122891) (lf 122891)) (node (lf 16040468655) (lf 12013649934) (lf 16040468655) (lf 16040468655)) (node (lf 64327672045637) (lf 990868890009960460) (lf 64327672045637) (lf 64327672045637)) (lf 2056371)) (node (node (lf 14429708439) (lf 131955757809750) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 1112496870838009888) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 1071934784022380558) (lf 16846119067) (lf 16846119067)) (lf 141304224653533)) (node (node (lf 52229017165839) (lf 1080990365681238056) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523358271) (lf 1071986461673111660) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313249) (lf 8117288053041151606810) (lf 70925010313249) (lf 70925010313249)) (lf 3211529)) (node (node (lf 15369412777) (lf 1080987070233313366) (lf 15369412777) (lf 15369412777)) (node (lf 15503909071) (lf 8781532959386884407304) (lf 15503909071) (lf 15503909071)) (node (lf 1941613) (lf 8781650074967428808752) (lf 1941613) (lf 1941613)) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (node (lf 3825606697) (lf 16577003528) (lf 3825606697) (lf 3825606697)) (node (lf 12175328519692063621130) (lf 639588116927201292) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9298240007368016167116) (lf 999920069864292432) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961593105864873598986) (lf 1008892088102420508) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1369121227842879528) (lf 10737836064) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 122609976631447) (lf 8781713105571002810380) (lf 122609976631447) (lf 122609976631447)) (lf 16443547829)) (node (node (lf 85232590957989897477251082) (lf 1080956280014962716) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622745) (lf 135801497845808) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218701) (lf 107762877497376) (lf 139103322218701) (lf 139103322218701)) (lf 9445881521099734106302)) (node (node (lf 8191210140627843104910) (lf 1135039059036438572) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222010401) (lf 7231763262812585050120) (lf 35738222010401) (lf 35738222010401)) (node (lf 6778806341) (lf 7231916398394055458848) (lf 6778806341) (lf 6778806341)) (lf 3195163))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 15704998062) (lf 1153057303420731400) (lf 15704998062) (lf 15704998062)) (node (lf 6376005711) (lf 129751768203276) (lf 6376005711) (lf 6376005711)) (lf 132507191861423)) (node (node (lf 97316511015049) (lf 900812294115098664) (lf 97316511015049) (lf 97316511015049)) (node (lf 8855234388183685070992) (lf 14765416540) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711852233) (lf 7231817309306648477710) (lf 16711852233) (lf 16711852233)) (lf 2056315)) (node (node (lf 981886983952621714) (lf 1080973872201269276) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026805) (lf 1112510067393658948) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364451359) (lf 14764703804) (lf 69825364451359) (lf 69825364451359)) (lf 14167680482238152835136)) (node (node (lf 88521357631641) (lf 1135039059573309492) (lf 88521357631641) (lf 88521357631641)) (node (lf 869299194036617376) (lf 130851011411976) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108016365720846502) (lf 1062937480238071840) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211569))) (node (node (node (lf 84122371432583) (lf 3539325) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906218125) (lf 990890333708189708) (lf 15906218125) (lf 15906218125)) (node (lf 184724396580942) (lf 8117288045344570212364) (lf 184724396580942) (lf 184724396580942)) (lf 140753663541424)) (node (node (lf 945853788618670227) (lf 1008911879311720512) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 516119) (lf 98416626106394) (lf 516119) (lf 516119)) (node (lf 8255168603) (lf 8781442890692871716878) (lf 8255168603) (lf 8255168603)) (lf 70926889492541)) (node (node (lf 121506840682637) (lf 9371954882630858309662) (lf 121506840682637) (lf 121506840682637)) (node (lf 33538661785629) (lf 999920069864292403) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161129118) (lf 122060555403356) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9482770506747171569856)) (node (node (lf 123705863905425) (lf 1117024661869101120) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377215173) (lf 9445453616455050592264) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742819) (lf 8117450194722365145136) (lf 7315742819) (lf 7315742819)) (lf 3408193))) (node (node (node (lf 1206988890263601156) (lf 131956428505099) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131403519221903) (lf 806241099852414990) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916741) (lf 8191237151226128269324) (lf 14295916741) (lf 14295916741)) (lf 8389599349)) (node (node (lf 31338296188937) (lf 1135030261064368224) (lf 31338296188937) (lf 31338296188937)) (node (lf 1368215) (lf 135800424103968) (lf 1368215) (lf 1368215)) (node (lf 51133398294557) (lf 9445723835731228196878) (lf 51133398294557) (lf 51133398294557)) (lf 1153060609606910172)) (node (node (lf 88521357615247) (lf 9372080988917983051816) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341855) (lf 5682227753418909384712) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490653) (lf 8117360110635189665818) (lf 141302345490653) (lf 141302345490653)) (lf 3195149)) (node (node (lf 15369412741) (lf 1135039062526099552) (lf 15369412741) (lf 15369412741)) (node (lf 126458200129670) (lf 1062924286098538504) (lf 126458200129670) (lf 126458200129670)) (node (lf 1639378441399517284) (lf 1071964470836232252) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 125356406571140) (lf 1135039062928752742) (lf 125356406571140) (lf 125356406571140)) (node (lf 4899512329) (lf 8781641045777941495816) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091627) (lf 999906875724660804) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112710479126669) (lf 131951597060120) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452239) (lf 1112496869630050318) (lf 16040452239) (lf 16040452239)) (node (lf 134705007206597) (lf 999876089399083020) (lf 134705007206597) (lf 134705007206597)) (lf 7852564565)) (node (node (lf 1261038684137005064) (lf 138554572406908) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 4362543157) (lf 1112511164489383968) (lf 4362543157) (lf 4362543157)) (node (lf 68725718556701) (lf 87971265249306) (lf 68725718556701) (lf 68725718556701)) (lf 115457138711704186634747966)) (node (node (lf 105014166282383) (lf 7084387488397454164012) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 630578719991365640) (lf 12819325103) (lf 12819325103)) (node (lf 17248821469) (lf 990876586591354906) (lf 17248821469) (lf 17248821469)) (lf 3162383))) (node (node (node (lf 1122437) (lf 3342687) (lf 1122437) (lf 1122437)) (node (lf 12416589993) (lf 74770817638408) (lf 12416589993) (lf 12416589993)) (node (lf 1925327) (lf 8707502790911056789516) (lf 1925327) (lf 1925327)) (node (lf 9298240007367613317292) (lf 1071978764487606352) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113811198713999) (lf 1144000076923781148) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524493969) (lf 16577331248) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711868629) (lf 96766553096206) (lf 16711868629) (lf 16711868629)) (lf 974951)) (node (node (lf 120407194837147) (lf 9297933718055750565916) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524441) (lf 1112511165563125808) (lf 12416524441) (lf 12416524441)) (node (lf 8265136760400524181660) (lf 130852622024736) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023841401)) (node (node (lf 53328528793629) (lf 8264979113515059462196) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862534689) (lf 8781289765007005958152) (lf 70922862534689) (lf 70922862534689)) (node (lf 15906676963) (lf 8781442900588476366880) (lf 15906676963) (lf 15906676963)) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3424627) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 806232303625043980) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731087) (lf 693631312455745548) (lf 7449731087) (lf 7449731087)) (lf 8855513644349823500462)) (node (node (lf 97317584773257) (lf 864785696119324716) (lf 97317584773257) (lf 97317584773257)) (node (lf 434227) (lf 15839158380) (lf 434227) (lf 434227)) (node (lf 16711753881) (lf 7231844330904412749838) (lf 16711753881) (lf 16711753881)) (lf 16980599019)) (node (node (lf 33537051025421) (lf 1080990364875931676) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 1062957276212330564) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424395685918) (lf 13153992772) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358904001)) (node (node (lf 123705863954585) (lf 1080987068354265146) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027619828400288) (lf 8707556831907562078216) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6912811049) (lf 8781641058972081029152) (lf 6912811049) (lf 6912811049)) (lf 3506485))) (node (node (node (lf 6198790635083801870468) (lf 3309953) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61027123585039) (lf 1062947927746248716) (lf 61027123585039) (lf 61027123585039)) (node (lf 14295916691) (lf 7231916387398939181068) (lf 14295916691) (lf 14295916691)) (lf 2007267)) (node (node (lf 10268893331) (lf 131954818285640) (lf 10268893331) (lf 10268893331)) (node (lf 1515699) (lf 1071941381091909658) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 882783597659455502) (lf 14832853203) (lf 14832853203)) (lf 114852675792889672658288700)) (node (node (lf 120956816408716) (lf 9298023796645367906344) (lf 120956816408716) (lf 120956816408716)) (node (lf 95509714830349899919687724) (lf 1062971565098647603) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 70925010329693) (lf 130856782774366) (lf 70925010329693) (lf 70925010329693)) (lf 3227907)) (node (node (lf 8265006124671624773776) (lf 1080987069293789256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026932878649892996) (lf 882780298319200264) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16846266603) (lf 999895880608383024) (lf 16846266603) (lf 16846266603)) (lf 3195205)))) (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 1144052859924365436) (lf 15503532199) (lf 15503532199)) (node (lf 13490495625) (lf 9445732839631948070920) (lf 13490495625) (lf 13490495625)) (node (lf 132507057823917) (lf 8191345268403510935620) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891648401540) (lf 774704907478728732) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 999897533097164814) (lf 1450033) (lf 1450033)) (node (lf 1540295950055694358) (lf 8191345237617185357836) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 16712114405)) (node (node (lf 101715631349897) (lf 1144052853481914492) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 1071944680231256096) (lf 4362543145) (lf 4362543145)) (node (lf 12839492372788973043740) (lf 10335420442) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358887647)) (node (node (lf 105014032031887) (lf 1080973873275011116) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 8781280757807751200776) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564941984) (lf 8781532969282489057306) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293455))) (node (node (node (lf 1613957) (lf 3211625) (lf 1613957) (lf 1613957)) (node (lf 828759099802173576) (lf 990866690986631176) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15906480325) (lf 87970325725196) (lf 15906480325) (lf 15906480325)) (node (lf 13503516619794991923246) (lf 8781650099156684619868) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 927837190414786694) (lf 900806796556959774) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030849681) (lf 13154803780) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101255833) (lf 120955809267726) (lf 15101255833) (lf 15101255833)) (lf 2023655)) (node (node (lf 102815008776339) (lf 1080962877084827676) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 107764152565820) (lf 1531963) (lf 1531963)) (node (lf 9298167940976408625308) (lf 120958090969136) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023808577)) (node (node (lf 35736342732825) (lf 1080969475765305396) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 96766150443016) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676933) (lf 8117450185926272122912) (lf 15906676933) (lf 15906676933)) (lf 3326241))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 15906250925) (lf 882782497342382092) (lf 15906250925) (lf 15906250925)) (node (lf 16040845519) (lf 8191048000041778364428) (lf 16040845519) (lf 16040845519)) (lf 132507192107185)) (node (node (lf 792721505079378056) (lf 900815592649981998) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1482931) (lf 15972884590) (lf 1482931) (lf 1482931)) (node (lf 1117010369560772760) (lf 8781370833098833657870) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 17114816731)) (node (node (lf 51129505521677) (lf 9372062967922403770396) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860061) (lf 120958292295760) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862815) (lf 130855037943876) (lf 140202833862815) (lf 140202833862815)) (lf 141304224686305)) (node (node (lf 88521223381137) (lf 1135039059975962682) (lf 88521223381137) (lf 88521223381137)) (node (lf 1613893) (lf 720650711196762120) (lf 1613893) (lf 1613893)) (node (lf 8120770601) (lf 9445732852826087604256) (lf 8120770601) (lf 8120770601)) (lf 3506487))) (node (node (node (lf 7379454317793767399558) (lf 131951864864796) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702695) (lf 1153019920293822476) (lf 11879702695) (lf 11879702695)) (node (lf 981902380739747986) (lf 8707655913298387664908) (lf 981902380739747986) (lf 981902380739747986)) (lf 2023603)) (node (node (lf 10671546515) (lf 131955623592020) (lf 10671546515) (lf 10671546515)) (node (lf 2023609) (lf 792721503333777440) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 8781532962685419290638) (lf 16846151899) (lf 16846151899)) (lf 139105067180253)) (node (node (lf 52229017165851) (lf 9298167911833444024360) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592315) (lf 1153043562411065438) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329633) (lf 140753461313646) (lf 70925010329633) (lf 70925010329633)) (lf 3547567)) (node (node (lf 11611218053) (lf 1135039060915486792) (lf 11611218053) (lf 11611218053)) (node (lf 15503843529) (lf 882780299124572168) (lf 15503843529) (lf 15503843529)) (node (lf 1958123) (lf 8707854091473201627184) (lf 1958123) (lf 1958123)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3195229) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 806222407751811080) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 78074720927756) (lf 876623) (lf 876623)) (node (lf 139104127590605) (lf 8707863109667572662340) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961448981879698046982) (lf 864776900026302492) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737416605737) (lf 1153057303823384590) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967038103) (lf 8707863078881247084556) (lf 14967038103) (lf 14967038103)) (lf 16980549845)) (node (node (lf 828750302635278472) (lf 1144046256949018648) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639513) (lf 1112496871911751728) (lf 8120639513) (lf 8120639513)) (node (lf 121510733455517) (lf 130852219371546) (lf 121510733455517) (lf 121510733455517)) (lf 140204578824383)) (node (node (lf 7010483411371519295630) (lf 9150593961442522431532) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738356162593) (lf 5903597689503081414664) (lf 35738356162593) (lf 35738356162593)) (node (lf 128658297356515) (lf 8191345245313766752282) (lf 128658297356515) (lf 128658297356515)) (lf 3424537))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (node (lf 15704899756) (lf 1071955126732570632) (lf 15704899756) (lf 15704899756)) (node (lf 15906480269) (lf 9395896332) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735783) (lf 9445795937305731367006) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520417992845) (lf 1134993977180651550) (lf 88520417992845) (lf 88520417992845)) (node (lf 132504104607889) (lf 974928) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101239497) (lf 140747018862606) (lf 15101239497) (lf 15101239497)) (lf 17249018101)) (node (node (lf 981871590655615122) (lf 9297996768450533867548) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001528610971) (lf 135805658841148) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825498701911) (lf 140749300564016) (lf 69825498701911) (lf 69825498701911)) (lf 70926889394241)) (node (node (lf 10625756967207516225564) (lf 9298167918430513791028) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197695665) (lf 120955406614536) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400242012121219110) (lf 9445615759235775758368) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440943))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879686285) (lf 98415686582284) (lf 11879686285) (lf 11879686285)) (node (lf 1513262256791076936) (lf 720652910220017676) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1153054011731837104)) (node (node (lf 10403111059) (lf 1135006071808557108) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460663054386) (lf 98416625942554) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 6376104027) (lf 8117360104038119899150) (lf 6376104027) (lf 6376104027)) (lf 2072701)) (node (node (lf 88521223397517) (lf 1080969474288910366) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221912093) (lf 130853897093200) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161194702) (lf 15838576720) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141303956119745)) (node (node (lf 123705863938193) (lf 9298167925027583557696) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940559313576148996) (lf 8191075019440519381000) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1621361843262521384) (lf 882802288551755824) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3309885))) (node (node (node (lf 221195) (lf 1008916274136809539) (lf 221195) (lf 221195)) (node (lf 131403519221927) (lf 16577052686) (lf 131403519221927) (lf 131403519221927)) (node (lf 1531287651155091538) (lf 1071933684510588940) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 1859763)) (node (node (lf 14429642887) (lf 1144031962760986710) (lf 14429642887) (lf 14429642887)) (node (lf 1564839) (lf 87966299349024) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 8191345238716696985614) (lf 1810525) (lf 1810525)) (lf 139104664527069)) (node (node (lf 52228882915343) (lf 1117024660258488360) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 1153057310265835630) (lf 4228341791) (lf 4228341791)) (node (lf 70925010214945) (lf 8707583863400931000346) (lf 70925010214945) (lf 70925010214945)) (lf 3227913)) (node (node (lf 15369314437) (lf 1080989269927690336) (lf 15369314437) (lf 15369314437)) (node (lf 126458200178888) (lf 9445615746041636225032) (lf 126458200178888) (lf 126458200178888)) (node (lf 68726792478821) (lf 9445732861622180626480) (lf 68726792478821) (lf 68726792478821)) (lf 3244363)))) (node (node (node (node (lf 872488965) (lf 3162463) (lf 872488965) (lf 872488965)) (node (lf 3288670217) (lf 806229004821676040) (lf 3288670217) (lf 3288670217)) (node (lf 1695949) (lf 7231763265011608305676) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167084) (lf 1062970465587003472) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87420906365063) (lf 1026906486611935260) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369129474381430828) (lf 12013797408) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134423) (lf 9445795892225754628108) (lf 14430134423) (lf 14430134423)) (lf 16443416757)) (node (node (lf 85232590957988797898440714) (lf 6641602571436743295004) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622837) (lf 990888681219186736) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218653) (lf 10738073632) (lf 139103322218653) (lf 139103322218653)) (lf 9445881521099733975230)) (node (node (lf 8191210140627843072142) (lf 1144046258291195948) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738221944865) (lf 639585919246123016) (lf 35738221944865) (lf 35738221944865)) (node (lf 7852630117) (lf 792721500716531744) (lf 7852630117) (lf 7852630117)) (lf 3277083))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 806222408020246540) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 130851279847436) (lf 7449747535) (lf 7449747535)) (lf 140203773485287)) (node (node (lf 97317584773263) (lf 1008898685172187176) (lf 97317584773263) (lf 97317584773263)) (node (lf 8855301943827497320592) (lf 16577691740) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295834777) (lf 693632413309550606) (lf 14295834777) (lf 14295834777)) (lf 8523849851)) (node (node (lf 1286173) (lf 1080981568782778396) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 999906875724562483) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364418591) (lf 14898937916) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002361)) (node (node (lf 88521357631633) (lf 8265006138411358617658) (lf 88521357631633) (lf 88521357631633)) (node (lf 1153027620231119024) (lf 140746616209416) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121016421) (lf 1071944679627030560) (lf 8121016421) (lf 8121016421)) (lf 3309873))) (node (node (node (lf 92918464454791) (lf 3359103) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 990868891822161932) (lf 1433647) (lf 1433647)) (node (lf 184724396580936) (lf 8191075021639542636556) (lf 184724396580936) (lf 184724396580936)) (lf 140753663525040)) (node (node (lf 2080579607) (lf 131954281414720) (lf 2080579607) (lf 2080579607)) (node (lf 974911) (lf 990890334647713818) (lf 974911) (lf 974911)) (node (lf 6376087579) (lf 882783596854083598) (lf 6376087579) (lf 6376087579)) (lf 70926889361469)) (node (node (lf 87971467575436) (lf 1144046257351671838) (lf 87971467575436) (lf 87971467575436)) (node (lf 68723570810925) (lf 999920075568562268) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918370892693662) (lf 129757136912476) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9482770506746634698944)) (node (node (lf 123708011454609) (lf 1135039060378615872) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 7231916385199915925512) (lf 125908377247941) (lf 125908377247941)) (node (lf 8255283307) (lf 8191237171017337569328) (lf 8255283307) (lf 8255283307)) (lf 3440961))) (node (node (node (lf 1206988891270258698) (lf 131956428505155) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11745419407) (lf 1112485874513608718) (lf 11745419407) (lf 11745419407)) (node (lf 121510330785989) (lf 8707745985290935238668) (lf 121510330785989) (lf 121510330785989)) (lf 8121131061)) (node (node (lf 1261025489527685128) (lf 1144037460319125600) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 2023591) (lf 990879885126164512) (lf 2023591) (lf 2023591)) (node (lf 68725718605853) (lf 8707863079980758712334) (lf 68725718605853) (lf 68725718605853)) (lf 1139548161054703836)) (node (node (lf 105014166282395) (lf 6862999537914772619308) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575611) (lf 5903588682303826657288) (lf 12953575611) (lf 12953575611)) (node (lf 123710025212065) (lf 8191147086930162090010) (lf 123710025212065) (lf 123710025212065)) (lf 3244301)) (node (node (lf 98967590600836) (lf 1144046261780856928) (lf 98967590600836) (lf 98967590600836)) (node (lf 126458200178822) (lf 1071931485487497224) (lf 126458200178822) (lf 126458200178822)) (node (lf 1639370194860933164) (lf 1062970465587003452) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3211601))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 548869) (lf 548869)) (node (lf 3154452519) (lf 1144046262183510118) (lf 3154452519) (lf 3154452519)) (node (lf 5436416009) (lf 9445723832432693313544) (lf 5436416009) (lf 5436416009)) (node (lf 139104127639781) (lf 1062957271447371844) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 112711552966797) (lf 1134990678645768216) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384938639) (lf 98415820800014) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364932) (lf 1062926485121794060) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7852564533)) (node (node (lf 88520954929289) (lf 139654084034686) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639465) (lf 1112518861070893088) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861204) (lf 96767358402586) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 115457138711704186634616894)) (node (node (lf 122606352326799) (lf 9297996777246626889772) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325087) (lf 8117197971152999383048) (lf 12819325087) (lf 12819325087)) (node (lf 15101304993) (lf 1062934181703024666) (lf 15101304993) (lf 15101304993)) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 11879653513) (lf 135798813327368) (lf 11879653513) (lf 11879653513)) (node (lf 1925339) (lf 8781289767206029213708) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 1071986461069115472) (lf 1957999) (lf 1957999))) (node (node (lf 113811198828687) (lf 774706006990356510) (lf 113811198828687) (lf 113811198828687)) (node (lf 132503030849705) (lf 491571) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430150809) (lf 9529950222) (lf 14430150809) (lf 14430150809)) (lf 974935)) (node (node (lf 102814874558611) (lf 1080959578549895196) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622825) (lf 1062946276330856496) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344028) (lf 11811651632) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023841377)) (node (node (lf 35736342749209) (lf 1080966177230372916) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862469153) (lf 9445372551661757775880) (lf 70922862469153) (lf 70922862469153)) (node (lf 15369789637) (lf 882793492458733600) (lf 15369789637) (lf 15369789637)) (lf 3178785))) (node (node (node (lf 1171591) (lf 3506547) (lf 1171591) (lf 1171591)) (node (lf 1351139265865973805) (lf 806241099718197260) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 1827023) (lf 7231817308207136849932) (lf 1827023) (lf 1827023)) (lf 9372026984762365821102)) (node (node (lf 720655664502898824) (lf 1008900884195442732) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 483379) (lf 15838666860) (lf 483379) (lf 483379)) (node (lf 1117015867253227720) (lf 720654011073822734) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16980599003)) (node (node (lf 51129237069837) (lf 1117024659453181980) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860085) (lf 1071964475467087940) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195679) (lf 120959433146436) (lf 123710025195679) (lf 123710025195679)) (lf 141304224751857)) (node (node (lf 106113677910161) (lf 9298167921729048674362) (lf 106113677910161) (lf 106113677910161)) (node (lf 565315) (lf 8781343808202534502408) (lf 565315) (lf 565315)) (node (lf 8121000009) (lf 9445723845626832846880) (lf 8121000009) (lf 8121000009)) (lf 3522869))) (node (node (node (lf 7379382255801213173892) (lf 116557896908867) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142112670088899641358) (lf 1112518859728715788) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14698602707) (lf 792710505600253964) (lf 14698602707) (lf 14698602707)) (lf 2007219)) (node (node (lf 10671562903) (lf 1117002668415320136) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 1071955127940530202) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 8117450176030667472910) (lf 16846135515) (lf 16846135515)) (lf 114852675792886373586534460)) (node (node (lf 120957017759884) (lf 9371810772940340330536) (lf 120957017759884) (lf 120957017759884)) (node (lf 95509714830349899919622172) (lf 1062971565836959838) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690051105) (lf 140752387571806) (lf 53332690051105) (lf 53332690051105)) (lf 3252619)) (node (node (lf 8265006124671624741008) (lf 1080989268317077576) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1026937276696404100) (lf 990866690986704904) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941739) (lf 1062946276331094064) (lf 1941739) (lf 1941739)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 11745419399) (lf 2023475) (lf 11745419399) (lf 11745419399)) (node (lf 1646729) (lf 8781713103371979554824) (lf 1646729) (lf 1646729)) (node (lf 139104396091597) (lf 8707854102468317904964) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828892453732493) (lf 783712106733486108) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941189365801) (lf 1062947927880466446) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967038163) (lf 8707854071681992327180) (lf 14967038163) (lf 14967038163)) (lf 16712114389)) (node (node (lf 10805780617) (lf 1080956279746527256) (lf 10805780617) (lf 10805780617)) (node (lf 4362543129) (lf 882802288551682096) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 120956614574106) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358887615)) (node (node (lf 122606218076303) (lf 1080980470344876076) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 9445363544462503018504) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 9445615755937240875034) (lf 15504023779) (lf 15504023779)) (lf 3326223))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 12550791341) (lf 990890333439754248) (lf 12550791341) (lf 12550791341)) (node (lf 13758931085) (lf 96766418878476) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538449985582) (lf 9445732885811436437596) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 927837191354318991) (lf 963857191340261406) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 132503030833321) (lf 16577495108) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711868617) (lf 122055320911886) (lf 16711868617) (lf 16711868617)) (lf 2023639)) (node (node (lf 120409073901723) (lf 9297969746852769595420) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550665754) (lf 135802839924796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 122057602613296) (lf 1826911) (lf 1826911)) (lf 70927023611969)) (node (node (lf 53330676293661) (lf 9298023803242437673012) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744817) (lf 9127297032) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547845) (lf 8191237162221244547104) (lf 16443547845) (lf 16443547845)) (lf 3375405))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417357) (lf 882803942651101196) (lf 1417357) (lf 1417357)) (node (lf 14966972559) (lf 8707556834106585333772) (lf 14966972559) (lf 14966972559)) (lf 141303419363505)) (node (node (lf 792721505079361672) (lf 131953073455150) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1532083) (lf 17181892736) (lf 1532083) (lf 1532083)) (node (lf 1117015867253129368) (lf 9445453619753585475598) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17114816699)) (node (node (lf 51131384602653) (lf 1080958479172468766) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977645) (lf 135804450734160) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699612375) (lf 140750642741316) (lf 140202699612375) (lf 140202699612375)) (lf 141304224686273)) (node (node (lf 106113677893785) (lf 1080973874617188416) (lf 106113677893785) (lf 106113677893785)) (node (lf 55531042054213) (lf 7231844327605877866504) (lf 55531042054213) (lf 55531042054213)) (node (lf 1621361843396968488) (lf 8781713116566119088160) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3522871))) (node (node (node (lf 7379454317793767399556) (lf 131952670171176) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819243183) (lf 1153057303689166860) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 8781442889593360089100) (lf 1744981) (lf 1744981)) (lf 2056419)) (node (node (lf 14429642899) (lf 1135023663994601556) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 1112485875721568288) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 9445615749340171108366) (lf 14967070875) (lf 14967070875)) (lf 141304224719085)) (node (node (lf 18144022421519) (lf 9371954888128416448552) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592303) (lf 1153057309192093790) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313297) (lf 720660606801412122) (lf 70925010313297) (lf 70925010313297)) (lf 3383707)) (node (node (lf 15369347241) (lf 1144046260170244168) (lf 15369347241) (lf 15369347241)) (node (lf 13893181575) (lf 8117450172732132589576) (lf 13893181575) (lf 13893181575)) (node (lf 1925347) (lf 8781641067768174051376) (lf 1925347) (lf 1925347)) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 9127223304) (lf 26940786663433) (lf 26940786663433)) (node (lf 876635) (lf 5903597691702104670220) (lf 876635) (lf 876635)) (node (lf 139104127590573) (lf 8781650085962545086532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593097067773902854) (lf 900805697045331996) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11215908654132681343016) (lf 12013748250) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761431) (lf 8781650055176219508748) (lf 1761431) (lf 1761431)) (lf 16980549813)) (node (node (lf 1269787) (lf 1080950782456741916) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 96762392371248) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766813) (lf 96767761055776) (lf 139103053766813) (lf 139103053766813)) (lf 140203773386943)) (node (node (lf 8191075032088930599054) (lf 9298167914032467279916) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862583841) (lf 6493893499862860808200) (lf 70922862583841) (lf 70922862583841)) (node (lf 1876069) (lf 8707854079378573721626) (lf 1876069) (lf 1876069)) (lf 3490073))) (node (node (node (lf 1543626759) (lf 3260781) (lf 1543626759) (lf 1543626759)) (node (lf 128655344124076) (lf 1112519958971924488) (lf 128655344124076) (lf 128655344124076)) (node (lf 1062970472097415308) (lf 120955675049996) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192058031) (lf 9445804944504986124382) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 97316511015053) (lf 1144001176435408926) (lf 97316511015053) (lf 97316511015053)) (node (lf 7084346957107568115856) (lf 2023504) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711950549) (lf 6493947546356924235790) (lf 16711950549) (lf 16711950549)) (lf 17249018041)) (node (node (lf 981886983952629915) (lf 1080969474154692636) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845856923) (lf 107764152664132) (lf 16845856923) (lf 16845856923)) (node (lf 53332690001951) (lf 13153894460) (lf 53332690001951) (lf 53332690001951)) (lf 70926620958785)) (node (node (lf 10625756967207516225560) (lf 1080989266974900276) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197695649) (lf 122054918258696) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040911075) (lf 990879885126402080) (lf 16040911075) (lf 16040911075)) (lf 3506479))) (node (node (node (lf 9740205152083657170950) (lf 3375485) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15906250925) (lf 135799081926668) (lf 15906250925) (lf 15906250925)) (node (lf 1513262256791076936) (lf 7231844329804901122060) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 132507124990128)) (node (node (lf 14161207443) (lf 131953878761530) (lf 14161207443) (lf 14161207443)) (node (lf 134152768102578) (lf 882803943590625306) (lf 134152768102578) (lf 134152768102578)) (node (lf 6241869851) (lf 8191147080333092323342) (lf 6241869851) (lf 6241869851)) (lf 68727732019293)) (node (node (lf 121506840682651) (lf 1080973872335487006) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311917) (lf 135805658841168) (lf 68723839311917) (lf 68723839311917)) (node (lf 8265145767599913156766) (lf 15972810832) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141303419248833)) (node (node (lf 123708011454621) (lf 9371954901322555981888) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681115941660810297348) (lf 8707583853505326350344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 1071953475719888944) (lf 1925227) (lf 1925227)) (lf 3350935))) (node (node (node (lf 1155085) (lf 131954817695755) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 806229005224329230) (lf 105015240155279) (lf 105015240155279)) (node (lf 1531287650685304900) (lf 882782498147827724) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 9224480056518695862450)) (node (node (lf 7895918115861830975622) (lf 131956428898400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564823) (lf 98417028759584) (lf 1564823) (lf 1564823)) (node (lf 68725987057755) (lf 8707854072781503954958) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609606975724)) (node (node (lf 86441664369572614550798358) (lf 1135039058768003112) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 5239505895649074839560) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976316379168) (lf 7231916395095520575514) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3326217)) (node (node (lf 15369412781) (lf 1080990369439334496) (lf 15369412781) (lf 15369412781)) (node (lf 117661570236550) (lf 990866690986868744) (lf 117661570236550) (lf 117661570236550)) (node (lf 59930565189677) (lf 990899676335603772) (lf 59930565189677) (lf 59930565189677)) (lf 3293515)))) (node (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (node (lf 11879653543) (lf 1112477078017802248) (lf 11879653543) (lf 11879653543)) (node (lf 1794253) (lf 639588118269378572) (lf 1794253) (lf 1794253)) (node (lf 8855504637150434525356) (lf 1071977664975962192) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96216999387271) (lf 131951865495580) (lf 96216999387271) (lf 96216999387271)) (node (lf 1369129474381430824) (lf 11811577904) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967038103) (lf 9445804899425009385484) (lf 14967038103) (lf 14967038103)) (lf 9298276040562678857908)) (node (node (lf 85232590957989897410068490) (lf 6862963500321660567580) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526441) (lf 990888683031461936) (lf 12953526441) (lf 12953526441)) (node (lf 139103053717661) (lf 120957017227296) (lf 139103053717661) (lf 139103053717661)) (lf 9445881518900173848766)) (node (node (lf 8191210140077751713934) (lf 1080969475362652206) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862567473) (lf 8117206978352254140424) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315693637) (lf 8117360113933724549152) (lf 7315693637) (lf 7315693637)) (lf 3326235))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350157) (lf 1112467182681440268) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465167) (lf 140746884644876) (lf 5436465167) (lf 5436465167)) (lf 131407411994799)) (node (node (lf 88520417976457) (lf 131952670801960) (lf 88520417976457) (lf 88520417976457)) (node (lf 8855301943827497287824) (lf 14898937907) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711852185) (lf 9445426598155821203470) (lf 16711852185) (lf 16711852185)) (lf 8389615675)) (node (node (lf 18143888236557) (lf 1080987066340999196) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026781) (lf 999906881429028932) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664186958) (lf 15838576700) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304359002337)) (node (node (lf 106113677910173) (lf 1080969476167958586) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231119008) (lf 693629113432489992) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6913040425) (lf 1153009474127659040) (lf 6913040425) (lf 6913040425)) (lf 3326257))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189316623) (lf 999876089398845452) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 8707583855704349605900) (lf 5839167571) (lf 5839167571)) (lf 111830139851395718072385586)) (node (node (lf 1677910023) (lf 1116998270368809024) (lf 1677910023) (lf 1677910023)) (node (lf 974887) (lf 1112510064575086618) (lf 974887) (lf 974887)) (node (lf 6107586587) (lf 990869989521588238) (lf 6107586587) (lf 6107586587)) (lf 68727329366109)) (node (node (lf 990879889489084556) (lf 1080958479843557416) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570810909) (lf 1112511168515915868) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371950412022486253726) (lf 130856648556636) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770504547611443392)) (node (node (lf 7084274890716363292816) (lf 1144046259633373248) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 117111747289221) (lf 792708306576998408) (lf 117111747289221) (lf 117111747289221)) (node (lf 8255299691) (lf 8707746005082144538672) (lf 8255299691) (lf 8255299691)) (lf 3522881))) (node (node (node (lf 9887652997285959254020) (lf 138554572243011) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16040452263) (lf 882783596854009870) (lf 16040452263) (lf 16040452263)) (node (lf 14832804037) (lf 8781532961585907662860) (lf 14832804037) (lf 14832804037)) (lf 8389566565)) (node (node (lf 1261038684137005078) (lf 131956697333860) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 2023575) (lf 1112510064977739808) (lf 2023575) (lf 2023575)) (node (lf 68725987057749) (lf 8781650056275731136526) (lf 68725987057749) (lf 68725987057749)) (lf 1153060609204256988)) (node (node (lf 122606352326811) (lf 7084360466799689891884) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575599) (lf 6493884492663606050824) (lf 12953575599) (lf 12953575599)) (node (lf 17248821471) (lf 8707655920994969059354) (lf 17248821471) (lf 17248821471)) (lf 3260685)) (node (node (lf 125356406571176) (lf 1117024664285020260) (lf 125356406571176) (lf 125356406571176)) (node (lf 1646665) (lf 1152996279988125704) (lf 1646665) (lf 1646665)) (node (lf 1639378441399517228) (lf 1071977664975962172) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p33220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102c7494b6d808e158420e8d031c6e2db471a840b07ee0fe424884971e4602f405c8df50cba3034121821d131a39ec788c96904ba390c0f6817b01b5340e20f841d1e2132fe217841f083a30a46818d01199e124c20585570aaa0fd40bf8635197e23940a381bd12751e7600e80548e2320fc3ce43df8e220f7a789c64f0c8d0f7e1ef843d0ac2107c20e8f13085610cc63f870d1e6f124c2aa4f1387be124c1ef843d087e158420f841d0aae15543868f13085e309c2058f19808e0fda789c43d087e3c4a388c3df168610f421f85610e223c6279ac02700d53c96020840d07f11f663ec83aa9e33107c20e84930aaa1c3478c80471d26102c6a64f1999da10ac67c471180ee10f421f8561083e107427a8571086e124c205855507ea0fdc355870d0e22084c0238049199a2a4418081111d3b1adc2674ce184e608d241ccf2900f50f7e5a1843b08a610f421f841508263c6479283df008e32ba369c6e1048a05442ff8e4d00f90f7e215842f0ac2107420583f707f21abc24884970da611bc1ef84a5090635942db85b91e5619dc3848f2f0eb61d7c36a88390c9e338474e8cfd19ea335c120850d1e6717fc798cf05103120e620e8f23017202f441c4f2f87620edc1804f2b85a2006241cc6d5107234ba794ce4d0bfd20e66b18c39048617fc41c88230f0201ec00e8bb68da715846b2841d08160fdc24b84910d5e0fe421785b70b722b04210841d1e523cac35b86b5060219dc3698f2d8506191a369c421083e1d1c19986d29e571344088810f06020ec43af864f0c6e3a5479580c91742335c10e88ba9e573c247214f298e121c3c33b83010d6a04442684f2588763c94793c5711a413c962158d5a9e4702b431b88e49cf7007410e8e7a9e430a140584f1f8ec218e43ad4f15850a02b25a1c43b08a610f421f842d086a10c478f8b431e2a33a470b8e0d18f6011c325857111ca36bc1428e4302f606f46c5814712753c5678a8f1f886210b421d843f0ac2107c20e8f171e3a384c67385751e2236b278ec43f0ac2107c20e856f0ae233bc7888db49e2f38642b78e0c968710c4216843b087a10fc2b08421083a3c5c78a8ce91c2e38345a18b3f008e192c2b88daf050a390c05686450c8e0e3c0c081c307e216e418086b709953c6e41187bc9e2b124c78a4f179e2e10b478cc43b1a913c5e2518f15886210b421e843f0ac2107c20e85570aaa1c34789ce1119da15c40c38db29e23124c787c1870aad3b760108edc9e1b0054785c435012139a62188e689e1306040c283009e0f15c422e4f05904620e2781c42f0121157601683e68ab3157421185589e03109421385569d631aac1c48eb08e3b1aac38e4eff804e10441f34efd864e08b277dc2cd06360b5a3c2c0530ee31e1442987709df3314c0a38d9e9def15f429447f98ff2106a77ac7e50ff93bce0108ef180f63bbe22b8eed8f061f5c402477590921dd2775c85510653ba60a68d7a865f0b1c197485d85d60b9c0ca47d98fb2216642f885c875321641d446b98d520c9c35c4ee789ba05d408c4ee583ae0f02771c1d307813b8676d807a8fcb21543f24edf9ca21de276ec07907a63b6e3c187d70fd93b6640e88530ff51f7e3ef87e110b53b5e0a38d0a9dab0c641164ed385ee0452768cd1b186604fc685445f81c6117c2454ecf8d521ae2766c10f00cd3ab63548eac9d97124c2ab4ec9821e078a763c4790ced1f1e35483271d591db63b687c685a70b141694ec58d561b0c38c4ec39d7a0402760c2cd062e1a5c16b47dd8fba2136427884c9d7f1a4c37c410382063af63b588509d770b3418b82d690971f0c425419b871e06520cbc19705ee066a75cc77b1d6f21543d44eb59a12051c69d4eb38d2e1be23cac7950205210e3548691063a1ae23c8c79101fd1dbe3b788430cbd202e40587908f271f0c3c948598fb61f0e42c87c29d631b3c38e47c98ede1f241714eaf81fe396e1718e5b0f211e563ca884f0fb93ab634586b89d5719cc1804ea98d8619da753c6ab071a1c7438f867304ea0c023cbc10f00d51dae3b587969017217c4054ea58d861c6a751c5e704691bfe27481348df71bfc33186fa9d431a5437e43c585c6396c3ec43c1878a0b9c1e04e9f93b628243948a0a9d3b308c67a815119c13a6e0ad8e998056022a74bc6990b613a56192822c9d27124c1fb4e919ce2167c417c7eb0ba21da63b4882e9d1f096c21a802901193a3641a87e790921f9a745c31f045a3a2617a83bc891b1a9c2464e3f805638fa3dac7b5109e1f2a743c02b085e0232742c31f064a079a741c25501193a0616880ed1c8d39fe21385549cfb08442c785ba9cf701ec73cc29b1cef1dec42a87ba9ceb02ac056806900ce03cc1c583251c8d39ce10e829a9ce30f1c2cf801f07a91d9e03d877d0ece1f9c1ea4e6f8b3e17f2736c77f1cd720fc40b4e698bce10a2733c5e108513996129861e9cc713ac33b4e6184c6026272fc4ef08511806370860080f701c403d409980e6026272ec2710159396e42f87c89cb3089c0344e49871e1b0c7244e578ef2395642987849ca7041c1804e5190a61e62727c79b10aa1e1a726c83910461e02725c2d905b60eaa724c6ab0a9a1cfc38e4e478d5a08341804e4587121b3c19c4e4388a202c2720c1f5003138fe21783e49c7b08342dd4e3b80920ff20f6c1ed0031) (ReplayFast.packedGroup 6 0x1e6242fc4511e45215601d8e7490a701c476e476780421d9a427c3c71f5121262028e90908f092480b4845889a3e0a22fc6a708bd20f603a8ee68d67111c74945b58d4a16d21e9c3c707a50f5e1e383d687b30f1c1ec43d1878e0f421eac3c707a91a8635086b289171a9c24547078d461c1a382c6a30e09047e03a811e823b01d408e411b80ea046a08cc0750231026e039809a85ab0b1416a409580e6025204bc073012d01e6038807880fb01c403e407f80e201fa414c4511f2d208e2278d6e8fe711347a847d7909e1fca3b2c84f0ec91e7e3eb879e8f1f1f5c3c747f190aa1fc2407c829101d202641488088fdf20a43f747a190521e823d9c85f0f651e8e42f87a2903b208c43247d590461f52008c84900211f2e42987ca8ec7214c3b147f790a620f23fac8531039197e423865e8fe7211432f441b8fea106a3f8c7f308351f363fb841a8f971fc420d42e38f9a0b8a3b2c7cb05c500463b280108ec71d8c0084fed878e10142cf801f1fd93a9601383e49cfb1aac7524e718d5a39f271ec4051ce11c6635587188e431aac390471b8d561c6a38fc6ab0e3d036e16880da85af0b3416b482f8d5a38f22ddc6ad0b7519b6336882ea03309447515017817a09c40bd80af202b109411a501388de149272ec0bd107f011c2258e5c904320fc4105011849208d2807c40f00cd40363f28772a01709241004485805a10ac24290098b5e0fa27b3c5871ecd401e22484289fc7139c7f15005804a0062801c22b044605f40bc83009ecf10ac7b35001888e3b2a420c82310813ffe12481fe9ffb10ac23f83e89ff71c0c3174f0f889e138c2be8f0e9e3b114478e4ff9804e10ac23f8ff788220f8a7fac3b300793fbe3648238857f01cc3b9878700a6025c07c816903c100f601e8fee84f30eb413c82be9fe7030c219815b0496023a7f8c025044e08027f5c0bf1fd53fbe01f83009e7710cc79d4fed87aa3a342fe4feb8866056c011808a8eef1f5c3bb4e9b88563a6a037c1570dfd01b6036801300dd3fa6215847f005a0f8a670c5ed19c13f9e2098fe58dc2142a7f1c4e50ced1f86194875e8f9f0b8c3f087ce9eff1d747bf875e8f3721543cd4fe1849e3d3a6b8cfe10292053c6b84fe19b6e05046c84fdb8bde08ea75bc301008a09f405848159d6e20526b7c4ef031e3f6a622cd6f18aa31140a18c729adf35bc09f814d1b0935be6d481471add3f7e10e80569fbb1dcc3bdc8550ef5391601683e4902f0b3c72247e9902e20fc3f44fdb826a005c0554d959b2a32340a48c4c9b2b05140a88d949fb31b3438e4fd78dc217fa7eaceb10c8d3f4e00e821d00f63f4673b82a088a700742294fcf9cee0a727e2c28106013e861c08fc50339312e1908fa102290ce6167838706713106620814b0282053c6254d73850a390a620cd7302a205246204d7398b605146b94f5b882a104c3708f5a9f9b05640ca4fcb91c6236c39588de9f9315cc2854fc7859e0ce27e2c2eb077533ee36d86e119f53f0e1ce829c9f8317c433b4fbf821e079a7dec24f1d0d3eee12782389057213c4154fb9986a05446a847bf8fae1efa7dbc1e503c20c841de4fb5802607f27d9c4610ced3d6e7ad85fe9f631adc3ad4faf810622ca14cc25d042a0a623d2c8290f491ed611e8f4e84d70b8c3da826a9f5b3e7433b4fab828234327d4c0210b3e1d9a7d3c50910673d843fe4059906621543fe405780b2000402b4fa581f2079a7d1c25d1cf53e8617b83ba9f3f0e3c38e480d909e20327cec5ef08513e6e2f885ef0ced3d1e19483008f7b208c3de8f469f3300ec05980ac9f2f0a147af4ef789c63bda7cac5850a513e4e40287ad8fae1eb27c8c4291f1f17ac2f486769ebb101c7ae4f8d873a06d210bc21700a93e2e013841107c93e2614e81b504ba05a40584f8782fe3cfa7c2c4ef026d3e0e38b855a9f03199433786fc9eff1a2c37e4f6380523d8a7bec5ed1ef7093c11a4f7182aa3dc40454f7986420eea7bbc5650a153dd618f83bc9ee73cbc0f34f71883e04d27b7c427047539ce12e8e729edb11bc2864f5780523d5a7b5c4ef02753da612782328fa720fc3e947838fae1e0a7b3c47f0a493d961428f409ec7093c04847ab907e1eaa7b0c85510293d7e2f686469ebb087402a4f5b906e39ac2854f598bda10a27abc24f03f93d56271855a9ea702bc058803b019d3d46271870d0af6156a7a7c2850bda08d237bc6950ded3d3601d80b301553d2e0a7850a9e93101c22e4f47843a0a827a2c03b017202aa7a1c32d1e8317b411d4f3f89de04d279ec433016a3cee0ad808a9e73007403d4f2188ba3c5e1508f119e36200a6fac4151071340e35786ab0abd2db635786ab0aa92d0e0c9838d016120be17886750b751e6641783d488a701e43bc877b10a621543cc87730232002c02a43df9bea10ac5b6843f195a0f7c6fa8047083a340a1efcdf5085610bc5b683df168610ec229843d087e10747178cf51c5632347168b5d0aea011c2058dc11e4219741fb8deb11ca124424b8243017226346008e7b043a3c426fac43b087e37d42ba8f171a913c8620e80bd1e3b09ec0564f178ac2346c20f841d0926155c0c38ca89beb0f7c6a74cbf830e3c825b6c3df168610ec229843d087e13d42b7857116da3c7478b4b6d8ac210742178cbf008e37d45b68d03193137d620e8dcd1a07)) (q (ReplayFast.packedGroup 6 0x1b247e383852031471e1b883aaa38b048c19c51c38876115476c853e8fbb1ccc18886a10fba0eaa8e0ce3d1fda1f9c20a91bf8ffe11628dec43f08b245ec04c51bb8bc218828dcc6c30e393dde26a8f76a2af01cc0ba84dd22ae025a8dbc4e3089a10a28dac00100f146ce20a85fca36310f422c51af8ac611528d6d0631e8146ae2c381570a46205c2118648a353092421384e909ce08d411c826f1f8d469e0a6916f22ed46961c78720a2e716148b951a38bae1b5431051a18f9620c42ff4e8380523a0a8cfc4251e0215541c7871aa33b02f40c381e6a337138c8b65199884e187a8cbc157232b13a42925193884e14928c8c57b20c9463e23c848121a146368c58eed22ed462e00e9189829a01e28c3d17508ad04460888109060141962269064a30b00443be5183889e061c055518182fe07928bfc3b9058145f682f87faa2f71e3c402517982d6025a8bbc57108ad45d63bb8804a2e71bcc291517188b245be7768078a2db113c2ab516b9e0a200c22c5169803a17f4726807aa2cf3bb403d516589ae1fc283fc18720fd458e14d809b22c339543dc515f888605cc04d515d802e01aa8adc4ef033945660609068a2af1e3c3fc5155827a3d8a898ce552261454e36a8622a13f10d484f51518eee01528a7c421046944862769120a29b13b427591248f9b3c143e6514b892e0fda8a4cf4d07163e628a3c54109120fda7c8c4491f214516131809aa287103c42a47e98fd20f4a42ac44b00820fe442a83f6a283010420786b2a22b008c88a4e61888a39823f4c7e91ca544fe36c85730a1d44f62718493227210a489dc59307f944e624985bb07f944de29485250d2a1b1433b513589c6124c2bc83fd0c7a1552899c271016e02b21c4c6cf07121c6a898c169203d44be227818f1e9944b60608259011944ae2f88278a25316ec1fa50fd82e6159c87e512789e613c4892c5a30b5219da891ce5321ea1e3c40d51218be210a288fc8410f1944760b5901ea23711fc20583e2a23310bc7b151178496024288ac0c11d05444e2bc8522a22310c430f510f8bb217f2886c11302160c02885c4e31cd1442622087ca850f0a1c1448300a20f15e42924fc584fa3f12729c5671ca5441612e80aca2071dcc3bd90208937126c236480982da137408c465f8b0a148a270c043008a0c0226fc44b1cd111d626f84e108ea202432f505d89ae05ac82e8118a20305a404b50ff82e606ca87ed0f5036643ee3d5878aa1f30094033806b044e032a87bc04b060143d62218173012d43ce04b8e5700f143c60188052a1df00842cf90eda1a601e2875c5ed209d43a611a823904120e1414550e78aca141a870c43521c1439601180bf0115438e21a825b00520242870c2530121437e21a80c304b2023a86ec44302ea026a86dc6c9067143660c3844f1e893c562288f14a1af162429450d58b660ff2869cedb07a943462f285e30ced431621890c4a19f07f410085ab05ad433632886f30c41432e3c187f8a1933f8c33b85e50851431e2168428a18b187c31190c38de6196a860c49108d942fe2218fa8a17b085402a50bb849a187a722c42d1c8942e62f09006a16f111485ad075013139162d68e44a167094410050b189ce13a47e350af9e723f743ce50ad8bce093411a50ab822207a2854c17b0161429e2788676a14b0a1480c50a38dea3f8c21450a184a2187a7fec02d0b5a3ff284fc2530119425e1f283e3212e10a2837c25120dd42763bd807ea0cf009c833509b8dde19da84cc42d081a16b4752427584ae09d284bc4ed0b4609e284ac3e921270c6434e82d6a123030c12c8e86a11f00b42d683e8a11b3e8c843508b8ec21d7c844c6c30e41421e05681bd016142161c486cf0e41420e2c785baa10302ac0218300a073111481c507f889e156a83ec271203141be01685ad0bce41bc1028201203b0c6416b427988f6120c33b411d89ae047213ac0250c9a031411382bb04f20b0413a810d2039394e26a8508821b0434729449f893e03da83dc78300f141e636483ad07723f1c0ab86f8a0ef009c206804120ce0f941f180690b4620bc25383faa0eb097480c5073870a3f1a838c12b047141be21685a90c461a541f4506d8d2a1be2835c7bf053541a6014903ca0cf10340208066a0cb1c342aa50638da20ce2830c0ed01e2006282fce55012d4176388878b012d416e2c38528a0b31a6424350578db2180a82ac7e51c79414e00b8066a0a3092c670504f889a397a826c09920971e3478d829aa093010400c50478db217fa822c4a707ed410e24983f49f4b0e447d2500da01a0f52820c10f00d902260148088a07f030c81d4089849e022281ec24b01113a662178e98a077092c74350398062398281bc14700f940d62c08556a067112c023825d016140c626b811aa05f17fc20b850aa05b169c2d78676878b0f141d5502b8e1a1d72814c0270082103403450259ca2135c8128118a04f1d944305025801e1f2a811c025044e01927dfc0c51f7d3fd61d68ff4a043007403c501f8062025a80ecff500c9406e1218f38a02f11241fb4fa9806202627cbc44b008e3c527c1c44b008e02c27a8c07b1e47000404c4ee782ea20f476ec00b012d3b2e2ec82630c5d3a4e111822b06013a462258047015539d601887791caa0262432c44710c935be020900490cb138c7654799878e) (ReplayFast.packedGroup 6 0xfd2324c4e9084e108c074cf41102e1922072c0e901ca00624e1c1090102139c2748527213a073c4e14005800a46ae2058fe8800b199c1678427047219d40fc80049e3f0f545a8cef508ad2b6e201801f00a51e16010807a800b0b3c7a0827305e20204002810f1d291d1e21f8098800b109c1678239047a3d04142825d059a020407c84e909c63eec91b82030036001428a8a2b080a2cda002ca190e8e34e45438b5115b629540a280048e8f1d1c51e8a8d00f610ec8764747887e00c43c280988a2b10042038a2882131aa435a8081065213a42138423021212fc28a8fe30cc23f6c40b86470e8e3f6c213841f0a4e16dc8d5466184fe0a0c18045158d6a19d421382cf0472020408784c509663fa40fc8f4105e209cc74a82cd0846080c00983f683f309442d8408183f213a427380810a2e145433386610d6a132c84e8f4104fe3c7c24b8f2ea39f1fec22c51ad8ff6116a773ce511caa110c77350ed8ef61ff422c509d902e473c3ad50618b3e10041ea49c39e3e3d020fcc4270102145491189c303f2393e1288238800b43747278787000a42724e1c6af0d52132a0fcd2231e8209cc040815b084646b40fc89c301911d9e01090ec83f3108c2138081235a488c11c8f410ece07e483081e704fe48d420f911aa46b108c2d886750b1e3cbc02483fd244f03bc00c4767a4463d041398081084e08e411e8517246a0a0c21191ad138648e4101801b005a1d9c552c5b70b291d9e12e815b0a2e04f427484e31fc60bcc0cf87671e3e0e44520807f0f023c6c14e8aa08ecf03240f3875309c613a4520807f0ef239543b39227154a110c86e8fa914392a96543840115011d9e27484e30192079c1c88767154a2b8a91cc27304fe109c91c8fe305ca08b291cc27304fe165477e89fea46f009410152359d760b5c18e8f1e9387009427284e9084601046b78f2b01b603bc4e152238846109c27484e7059e205c7e382f905063f8c2db8648a35b0a140239086810346b4040521d884e108c35686ab0c91418627484e3246641840cf4e3b81da00621f8cfe30de21204293409580620252078c4811fc5020627184e907e2109c71d85270de2418c90e9233033e03c40768f4104e6006411c84cb0e9607a40409222a4670e2c7a04e3b87e213a42718e3b033e48c61c583871e8138ee1f88e3b03d203c40768019245600940648ce184923382916c43f013548ae20f8f62a44700940644e3b89020fc490e842309c613a41d8819f05fe0bcc4e1cfe30b6e38ea3a1c35f068a270a1f8c3f10a4e12043a151bb887e116274bcef508b125c64b892228e870fc420f87430c9609448dd46e785a61b9c3b6885a928b170c4a24a99881e0fe251fc0211dc20f4a4e4c42708461d1635686ab0c851d0e0f183b907620edc213842313921d0c3a2864904ba078c27484e7239e0e440f0841f1d2e2a6451f8f63019143960188054947f107c8728a3e954b358c65890dd0f1a3c6c14e8d30947f138c213922d147e3f8c01e8595245608e251fcaa5053a1eec3dc877b1caa28fc9178aaa947f28fc86e8a62a45f051403e522d884e08f411c4a9989d2109c20f8a991fc6165411c8f63019200f4915c02503de103c0355229880e00c48de4e9783c2107c7b18e96a44f2d442038a329d2f0b446b780c88e87078c4e4874307e213a427391cf07720edc0f08427083e108c3ac86450d5609fc9138239047a3eec74b85951fc62b141669229005a080c1f28061045948a626783ff0ecf2ab416683c70b3e1d9c4db8a489d2f078c3a18423076e0ec43ac86ab0a4e3a5c71d83009d2f133c33a83db1d2d489e21384230c8a09fc3a187590d56149c1dc83b7092e11fc2518f2f05ae0fe433a8013008216c41168202a383100c8e04743884e108c3a187530c8527261f8852703c613a427391cf1e8227fc25281e3077213a427391cf07e23d042db852713fe12ec13f852708fe16c43568fe3059a108c1fb801300823bf410149b7940227241a389b69c9f437441ece4f107927fe32086370eb10fc60f184270846144c3a587410e9e190c1f884ca92e325c44ba85cb13fd25c62e685c712e1489601e806aa44725a44f385c913d5488600a801301ed487e2db8fe287e30fc4268521d8d5e13a427180f3033e418c177838b1fb63f8a8d6c4e709d20a148d681e3239e3d9290dc5d9087a1f2a90cc03120bf417c3bc521788ba17f41ff859707cd3c4e3868f12a42b05a42448544a427090c2ff521182d2155a907c0470d65483676e8118a417051c26b8118a413008c05f8066a40f39b4284520589aa10ec3f8520389264192900c4a507ed14b621f901e8a4f149c20f852ca3ff10d410885bb0bce094c7ce808f047241c483151fd827e090c03e51e78ef639548f38078a3f703c40738066a3f300848c451f780ce01a4104910ca25b008c89651f58e06150a8f9c01501153ca6794807ea3e313bc0bf8556a3df094c8f6c5e7047147ae776845aa3d31e043c6807b23cf000404b51e59dea0f4a8f1c14723c3008403c51df8026005c2748159085204e41188090a25b10d48964625908607f230ec61d084218928eec63723b708442dd51d98d8a1b1c21451d786f21c128eac0130409474e2158428a3a310cc0ad8524a39f0df47e351cd808e112c05651cb80820fdc25680669d7b03fc75e86a0a393))) (q (q (ReplayFast.packedGroup 6 0x11c8ff512b88523e748954f6789d2055c7b352e18ad6117296fc4d50a194b7605e9250a32b110c8a3508f885a423a7fbc0271fed446e215911aa0c710cc8ca412f825e418a94cc1730886159c26a9298a5b7124c26452d9887e45da96bc443012d49360ac8f0d0dfd45468a887eca213135488451c781863a3a622c4950aad1afe35f86e49883310462247df8d3a3bea3cac0dd061e1e548e346e381c203fa1d5cd07028e30ba188c3110cf60d0435f83ab0fbe1b8a90cc67d249921661c6871e8edb10fc383d21920411af635e83730f821f0c3b688590fb6216c38383ab0ace1b92317c4450c5d1f7633d87dca5ab15f40f1528b89ae4a2c76f807ca2070074018910300a94b4e2cb87668ecb00dc01c8764a5a30e041df40df863a0b5a069c0df01a54b3e03f83690fa71f4c3bf40d381ba034c2098096a59b1a7475d4f7182f605547b8808b002e107405551f7871647da965c2a11cee01f2964c68d0d714a6694c8540904b1e3c41251618136458414e52c79e220a72962c39f0dba1ce2961c58103cd37e60a6807c9533010454c430d85360c3414e4c7d9bf208fc63e409182b20242960c23f02a201f295fc7b500f54af621f8031043a4a5295dc6f12555034e06980dd023148f6019923ca573011c00c52b7892e16e418052b584ba3df2825d03904c6412a8e7ce55239d40162219004a56710fc95752b19f1e46da957c40708b14ab62b8845aa5571bac33b52a98896011c74883f702d212242a05283808e200c9418841082e18aa821c447208518be3178098a54f124c7ba52a5818a4102951c331046520ce419850aa02b092c80a416f806e05bc04b40538062007422c87fd0ff61ffc3bd8e550eea408404b8053027a05a4950c0f903c54a7e00982008c5f1e34420862ea53b0094805529b80820fe294cc8250f1e025a94bc40722eb10fc018845922ea015294ac407252711648ba879ca523098c73c807c82f303540bc8134a51f053c7c6528d844207f2945c14702314a26736807ca50f089c06282c0a50b16ac2d28676a507112c40187fb10821fd42a1853f02d2122405883fd04ba16cc318528183aa0704748527f81620724056527d830e124c05883fd0ab209742d9927b8e0218c293cc56324ef10ec22d527588b20f7c22e5273887a10ec70b5199883e4662938c02707cd3ca637085d91e5149be22880470b6e0fe2936c43d08b521864308706a4d7100474b9060a02b02dc138926b011a004c80a80aca4d709c48a75269873a0a82933c4d702860462932c023085e3fda931c14f0ace13547f25261803e100c1e9525f9f3245248fb525d80420f4a8a3c4d50fea39542b390f502e600bc8a3452b8862109c302852a85b30b646ab525b848601ea809c13d202549661218df4808702ac0f38043008a3cba929ce7107c141ee285907b103544ce27784991adb036423642d9a26634cc6b682d9187a493e11f8d4085b310fc659804708760b6492c92531ada08f421f8cb3008e10ec16c84390926493a6b6c43f1966011c21d82d91ada49668ff8d4ca4ab02d4928c1871d2147fe20586b29adb10ec16c849324a210fc6598d6d187a47fc05980470872493e1fe85b3249e100c00f91331a6608743cc859700523b561008205041a3b52928cd6d187a47fc041925121c635a2928c43b24a20b628ffc43908760b6421f8cb3008e44cc6b68c3d1d2202b412788c909260ff48ff8656a26710fc6598047087249546b69132a4ab10fc6598439008e4954899d1331879495611e843f1966011c21d82d90872104c72e82711a4a02b40588233017605a40c7832d249e345400e813f00f23b7c08d4d6d9ada494c5dd5207a40e01f26b6c43f1966011c21d82d9003a01ec3bd87fd0d660ffc2058d4d24a228fc6b4846f24aa349422e8f070aea357c6b6925789c645ce2189172a4ab10fc659804708760b6421c81871d2202c405e825d1cf634ca929c43b22820b62928c4151fda4504927cbb3087a2eea16ccd53087a3592082c30901fd03f608282d901f9493618586a0a30f00748c350f7809243da925c42f07c546560ac9194a4930bec116524780be0c9408a5245831e04ea8dfc031087e014c3ba91bea48710cc7b14f7589c6111c2aa42b185623dd2920c403006210fc3bc877d1caa1dd404c809700aa2b6c06e8377040e0c4c757523f828a3b9a1f4c02b07d1461e018843f230e014a91ec0350f9148ee018843f203e1dc456d5239827e478291bc04708960fda91ac8a1113a172444552338806115a915c01304053b4e1908ed3077d212e42582d4a44710fc90e521f8ef61ff490ec40108b1427621f8456a00b05d480f49ff8052270e127808c930f1bd43788d6a930b10cc0ad808e92fb1534324c38f0e3d13968168345805a0fa2084c35506b60d244d140818102041c48e833b1241041e040833f068a25fa040c91f12fa0d444c2405b80b6262c4c1833b130d016e02d8985068e25fa02dc34106a625f2002c1090de20014213842300b61d043a789c9243e190a02dc08102121bc4083909d13fe145c00284e509d2079402d80c9050a487490f8648820f13a4271906324663d0414289c280b7041c02d80db200942762748427084609cc3278f41102e191a4ffc1090a2e48aa4e1c0e7033d042608484e909ce42747a089ff0102108c4e184a7097a) (ReplayFast.packedGroup 6 0xa247c153538ff60d8a7a9c44b1ade0a147c180ed1ea51d0e92f91410e86200c22c843b18711d0e782925f26aa0094207844b00760fe41fb8491092e0f3432b80190b3e279c738935303ee163c7c1823d03f226c406d812d0242443c63a86930e8624ea9aac025081e112c01d83f7092e45049aa525fa4be4ce622593389faf09047eb536f9e86047a9b3c4d726cd4db612e91cca4bf497c2008ab2a34317648d0536b88664da60ac8f62a6cf050c284409188660242622c4e3086615e42278029049e3d8c04693652336156c622848f102e036c119809f00314d9612780a11ef608cc2f891c4a6c7486c3fd408589de063c2278285016202bc00b8135010a3d629b0c16d09ba15029afd35d05413cce93186e11e654d7677587baa6b705649acc4e9026d03c62c280f095b301d456c525f8896497a9a5c0b30046270a92fc3ff079a011c1fc840124be4d2c76ac24f00523d3c76a858f26124d5e2d8869b03f9497e20083ff24be30d29aac0191ea70a147a08f53025a48c40cc53538b1e420c2d8869b25194d467c18233269f0e1c0968198a4bf00ec059802324bd263e4c984a1131d4d361d382a0902b053c2b39263102a3e32987c433261d4d2e2028b8481e314a40788526a6930e840da5347829634729a2c03b26870094795534183f6006299fc01504014cf61668204a17b00bc85e929e9cdb39b403f533b883e109c31053398d5a1abc02383fca66305ec09b531b886218742958622a62b052c69d53059a3e054468c52cf9b5605446e25277828a2ea276dc07f1db60f4a8e4c4d709aa2f0a8b3c43d087638b2864c5630ade3032861c0212177459c22c50a797b615bc5e950738bce42ea2a9c54d0aa6132a729c5630ade37326c9c6ad07f92cc621890c8962f05347294afd8862186c213852295d3107498a4ae5a60a4b8256cc4dd0f952b4e26b84d51b252ae626e816d02352a9e2f38271046d29c616882cf02711f4e21e82d886d315ac2ba8e2e80230944008411d82d21c042a140118022047453842c584ba0a7a08ecab1023a165c98d82c5153d0d9634d8efa858f13cc85342c5880200841ea87ed0fce1e0c3ff807b236208fc7a78b32823b4c6c08e8a9f086200843e98aa7047e01ec3c087d5266208fc16382c50daa1bcc1b48365028a0e7c5744a9b847241cc11a4a17a392188a3e9d31b023a4b3c27484310bce39a4311845121850d8e2b59276823b0d8c967931b00422a7c55c811d0fa62b4c11f8b3100f61b743bd8ae90ffa192c56c8ae48fa70f1c038817b154e08fc0a88b31230a1b54017932101623d1412e8e7b142d0d8e98d8afd15362c5c69c8af523f21f4c1b14a9ba6362a6c57e53378ae24a3a99ac3d326673bd422e53318bce188a997c41f157f109c3114a9b878e01c454d91f9029a1dec8c287fd005e49e47838abf265b0ffc359532b8ffa49e2994c56b087647aa967d31b0c3a1b548888ab9153e2a9c598c2c7058a008411f8151259d2bf60108b31163a2bf411f83630fa601ea993d1eb00f14c962278187015d4c8e22780b0a64310742128622a1033c248405105805e441298fc6af01e60c027fdc4411ff54c762cb8ff0a637004483e8a70a6330f5477a91ae95b34c3456c528b9dda4ab276cc4151db11af639386bc9e53091479451578886455a82ec14320b941c62139070a04b01d48124f51887e3d423cac1a70f29477e0a3928a86231ccc18841098866477a083c109020d472e20791caa273111c89c5135888e44d2369c0710da548be122922e800b1624002449f8092127a946c02525193dc605a8f709687113c5a14e4f8bce393a925c02b24950fa621783e8a62f1a5c77d5315884a1882486c5970595242e48588e30e662432989d30508b14c4616b81fea61f13a480353059dea0f5285bc2ed219d3b7e223910a941f13a40ab85288f1313a423785870a490b0e1d3829c80230044558427586fe0a2a008c40104ea2a6c0088a1705861ff49709141157d0b0e3bd91e102962a9a13ac011142e1e240128a0f00420b0c55884011dbe2a7c113825704ea2b2c8d887fd0fca0f542cb82009dbf2ac4010840123761ff43bd807b047e2a9a3c4cac300422ac43b1c43f24d50b2e20083d51dea46c2164c5e70c41004676f8a9f078e008403982cb059200c43b187791e7200443c490b71586091455350b7a16e338456550b7806242da76fc3c7004201cc16582c900621d8c3bc8f39047a00443c48edf260a2b2c56185e1046a09747d4843f15614c3620091b0a61713542a046298c52150a76cc4d50ac618a493c8ed90a853b7e03982cb059200c481c80110f110d8e11f8362823b051c8f18edf05960b1c08e518585960b24010918523c14c262c7882ea5ff15bc22d525d8ef64bfa809d25d20264782429c3c710a54c1e20184589e0700ac7814363858e0b140a58362a60b0b2c164918524b50d8e1ce8362a227138c8894e59804a3962981d10d00d54c069568eed1bf13b3601d80b91d994bfe3fe91baa5fb010480752fb888e10a297cc65911ed4bde09a842301554bd622192f384ba3ea215fc031057d4bc62888428a35f10ec8d751118bce4442787c4931e1d4bbe01890f490af135428546e58ede215c37252ed880a4bae121884ea5d310148a8c21d22a238f28a9c50b0bae454a973c25b0c454b9620388e4a5c7)) (q (ReplayFast.packedGroup 6 0x11726c0c2cf1e812b6e90f807a908b112c7a2482d804a3b32367cf731ee1085e2be84e3108903ee41680290d9e03ec41682171ee23432367c82d0052360403a80fb105a2b6c10b83c71a7238ec26b86e1049e1b3c7984e3b9a723cf470f8de3169e17641208e3b1fda2fda798cd2b1aa6355c1208441234136067f0882c95b7085c6aa4ad9889e061c058482d986a085e20082169033176431643039e62180a10bc0fb042e20b40148adb0606206400f80b5078e3dc479e8fa50a5e10ec56c8d810bb246bc9d687fa9b0313542b18d811bae1b840a4850b25ef39ac40091ae95b30f1c6f78d7b0bb22b643f183d50b2e093c9c9808d040a0c6421082d70cc62a6a7d2cadb25ee34ba56dc0290606206400f8e0127423e943fe8adb1dd634f49cd8d649f4b4e3c9ce4adb8ffe1dd44018f1b016a061c2c09183264a1b3c017825d047a2b6c7d2829ca73b3cf471692f7849e1b3a8a8c48902d24c2a181c02906053dce0098015016a05ec0aa92f68607206405a8f73087611643fe87fb0fca1fd493091510ac611c499c8e91239a05a40c281812616195c181938b808e3caa181c27d03423f140888303110a038407f925f9016122a8a8cf3d1ab93dce92a8d629033011c40c4f0f8b163dca5f4c05908a920b607d821717d22eb407d882d042d2fa67f08f0f105a2fa421e843b24aa302a82ac43d18153c3e4168bb897d300a41e38f711e7a093c3678be9176a4e748d74be997d2302c5e18c0104823c3a367c0b5011a10747b881870b021b3a787c07509ae4eaa367c08d083e10842ad82390d9e2a6a75ec6af0d561562416c0b500463dc441641b9848206e2416c0231c76093c334808d08422a6a40cc0b51e291fae32b88e4842f100410b8c2e8ee715bc22e40e9850a03a236fc1870d0b0a147c14217842e007c61d8685005e4542342c0fb042e3c3c61d801f24be10e421e843b0dbe325c24986848dbf10ec20a81a120aa1dcc3fe882d08ba20642b7801f1c7a167c10e87eb0baa015402b8f05062a00cc2fd86df1d794d963b580fe90332064646525f842e3d3461d523d8dc205242854f0f842e03ec61d8f4d087a10ec76a8f0f192d3b563da91c0997f205c7a04819889e32fa3f4c3fd0c8215623efc17b00dd085e10b8b788f831f7c16b86970a4d0dd602c860286d70dfc1de42c58d52133a10bc0fb024300942078ecc81f7497c09082c501f64e2a0dcc6e10c0503ee69580fb1a3905c61cf8dbe81f72ecc76a8d391aaa4d949d78d53073a3554120801f15622ad46a8856724c6053c370881910361fa43ea87ad08e60dac1b3928f03720dd40b880fb05aa1f0491e82170f914ebe82a8772a6cb35546a98433275e00a469c824102da3f841278f63011a4d949d8c657129d4ebe9b48d0c9dab0f342278ed4a7571b848d0538b858a30d23a1c3830e3d0b16090925f0e863f843e9938b058a4eaa9d6cd2f15b2341a9d5cf4d17594e5e3fe8f06a5631bc4958538b858a34c29bbc5b907f9380621d926a858b3804162939726ee46c47f08dab048247029bbd397271638061628d229587165c9ca411d88a20a14414811d01611e662108f7a8e77090493442c59fc24e84162938b272d1a162cf821d0b7b0ff42d9879888eb12249b042c5a72e3f8423a82c523623c1c71842c5803e1ff43f283d50b2e20143d688031e3634fc6ae839d0ae24a3c9c98169042a0b147c1447588664e5c23a91b125c23804719839d089e011c89e84930cae0ba417a83fd043a0eec106896288eb4e5c00f87fd0fca0f54930868508de20143d687ff0eea200c40e83c7043a166c02a800908ea4ddc6b487d31a7e358c561839d0e061cec2de9282958734fc6b18d6b225e16148318d1288eb11bc21984f5089e138c2bc842920c61f4c5618ac70bae344c23a87f0a753123c8325397a72e2eaa9c4c07527114e9e2b18bd4a74b0e9c3818738a747011c9cf539797723f849cb93a1a3620b6422c4ed5808e3b549cfc49307f94e763fe8eeb175e2eec5da939b84821b849ccc5d90bfd4e5e4018f1b0ffa3bac5d7824124d23f0c10a825d226a17f42cb9392a72b08549c9c029049e080289ac5d71ef540be12086e116ff053c8174849a26a46da3a1c12110922dfc00f8c3b0e864e346375391819e3e5a424c743109231840908b7d271e30ea7a6c01f24d5212692f8f4d18761d0c424938f803e4e3621e926a9093011c225938b25c2325c24983fd043a16cc424538ba0aa1ff27a6c12116f11d0e1428121019e4732335c7e524c104869c587430cd60bfc01180b30076093c044808d083a3d3400c812101b54e2e71d8742a6df03449b747438e8630d29c4c4d724353e6678286029c7738ec7cc803b0046044c085828127114e1e2cf88fe9c7700ec059802300ca08a41108f9905024e1c127808d083a38ec7a64f999f3210947bd538984fa4e1e7958300a70b035400c5383859a080a9c0c1ef13cd4dfe2b88deaa6fb46c49708e32a6f71164788829aa6f310cc4e153778ad6358a9bac2cd0cce19d42d88202a6e700ec6b95371845208841804fc384823f0a9a7c18f18b945260568425089e006411d80a901db03b49a7512f82da4dc23a1c743229244bc0598025049e0224046843302c145262258f4d229202cc6b7808901da04840cc47438e8630ea819c16920654dc60a08f8ca6ab) (q (ReplayFast.packedGroup 6 0x1074866542ba21a019aa14c059221d13e627c83d095932b245628300a84f00949f65425882e150aa11c7e707b150862b8856318b9507e21e843b192d3ad61dc858903d1343e75a814502a2343a98dc0210ef61f9403c83d507a604f498d541d82be2232a0dc5850de61d72a0cc14d26290da62b88368a82f15cc70d5415829a3542755c6691d55503e8f5807aa7cf4f9c5d549e993d627a42e189689bfb49dc5d74d879b0e05140a88d969b0f361c0a38dfca81b4c346074ac7958e503c840802127423552811c26f25452b1e56390232819504e6919411829634faa06d081047a348c6aa908100423fc42cb8ae527b745046b1518588f211b2811cac7047a031481187670b2e043ca065023a81e2b1c8408d55044e0094062823d21024ffca09802f20464a74881c36503f92b1e8408d552102503c5638bb927b6348a563d08128222b1c92e8bfa958f0084a0880790efa1dd43bc8e55078e01c40189103230a008487881a121022b1c6708d69088a081aa08d08117725044018908127fe504e21f813d047a00845648ac51a7e05146898ce12352499c6b4817925460b2c98685970ff64cfc72a91010dfd50468408d54a81f420465852a3844a087c180526784de4a8a76ec16b1dba499a8b8c02122e14f6e01093daa81b089c94f9022a8170f541e9931b8b2e11bc98d420f8032083c18045498a920ff29ffcd3f02a235727f7c041081e01ac35c84d086273fbc54d4207862600c47d48097040e4ffaa04c2b903ba0aea864d0c9180215a46035407849a18829fac59727e939b601081511cda501636e8f76a80746bc5d052db8b024b6a65ec16d1979500621e8cfea7ff03741bb8eae91c71c0c47153fd8dba143a9fdc59720e54fe60b59266a6674ccc1ea53f78aea301a9fac43120e54fce72a8fa8a3eb111426e817523e94fc61c18646a7df052c6535347a68e34e29f6c2cd03f94fae227818f01554976010925d00f14fa696c8eed23f14f9e0a58baea7cb052c0a68be6a7c709cc7a05081a7ba420442753e18afe41927afc70d1ebd4f7e03d877b0ffa1de472a843f1fba407c0d4909c9ebf09cc7af53dd99c200842cf926b05960b629edd3d723754f661388f82a7af10fc3fe87fb0ffe1dec72a87752042407c0d190f0822b13bc2bf900081cf039c08a4fcb8e023f2c396872f11f12ffe2028bfea7ab03e478753bd859e08ea992c151028a36428cece5d277942061228d3884ef1b6c9cc4045817a4c9413b8581030e3af48c18045089e044484083b323394f4e3f5884127a3200c8d853cf84e24c929e6c56908a94f2e0bf9000a793110c3e553c78db24e629ded3bd07fe41049e493c717654f2620093bc9f333e643c053c7880a4ef29e2ce6b0a194f0e02083faa783031472c53bda77a213a94ec22725394ef69e0824527794f061228d39004209142cf8ce10596338a9dfc9370e66251a9dec0210b3e0f543f387ff237634e29ddc5d90bf5141e26a8506a6c74d8c8d853b98ac242729dbc1511ac14ed620b8506a7671b6c48253af849208e29d6cce119653f7679c8fdd21e14106062822720814eae35486ab0ebd4e8621f90baa56f11243b0875d0d6e1c3c87b83f7256e0fe29c6d38d03d14e7687b86b2a71b039c0f2537d8bb23fb29acc0210ec54d461a988c0a57f0b1c09d52ab805e1aca910c46f23cb479422c4f2982a23ca290fc16903c5404e3bd87e520253e7e8038647236e139c7cf4ec789023b1a7e4c14d1f8b1b647e44fc18d461a943154fa584763f6c7e04e799dda40825b3c13f22dd215e21e90ba8fd3159c42b47d9861a1f6414e40fb8fd234ac5b380fb0042496c3be87e70fd239e47d1ce3d17653dce797908a9ee3055c9ac4f538bb239ba798cfa3239939e60908e789dab443c41d878324b539e607d87e91ee63554010925b0f023c14121859f221e355a6ebc4e90275125624a922096cf1fa46aa4855831e0ce23f4c4010fd114c62ec807100f61e043bc877b1082486c3fe862b0a62116a40cce7924b51fae21e88188fd303ec3f48d310fd63b548e0824510aa10f46eb47eb81f61fac3f48d311ee22f8c5b2c43d1e89215607d87e91e8a34c23f4c0fb25d621543f580fb0fd23cf45b245f18be208d25b2c04700423d4c861825d087a10ec56c8e328fd300843f487b5004201ec861877d08761dd402381a1043a3f4c73d879d00ae0dbc187825d006600d456c8b6716ca3aba3f4cf310896011c22c845d08761584604818709261fa456c485581f61fac42a8077019e473432b8bb91f4a1dec3fe93a09f4b008403c8d692362200c3ff8f1b0eea3e9407c8fde9f4b0974442821d053e06b46914f5380f61dec3fe91b11cf6303a4c3c987255521563f580fb00ee4e423f5c8550172103c8e682850fd5215607d8fc5228234c47a9844b081e00ec1fb8497267200949a288550042195c7d2938d1b493e967d287fd08b24b8421e8df29f8b03ec97591411ee6112c207803b07ee125c7e251a1887638ca7e2d345004a215407d93390076008432b80192342373c16591b10b2e1ff43bd807b047a4d4410082291f8946867d287fd26f93e9601280210ef61f9403d807907aa08f42cb820126e2017c48881ad0346273c1c089569ee703ec7a9d14100ee3d4a7b8c7b5109d3d16010926a9e7b08fc69f4f318ffa1dec95f4e3b8aea) (ReplayFast.packedGroup 6 0x3f3c03e4b45859e47b2596c43b24392bc6a2a80291e562bc41278dd695e3046414682ef05ca0eec5ae8e8f20ca2bc45a28b2d073a090494550659d1e046414680fb2077093c71d4f6b845a07f27b4c08d08423eea6ebc119051a0b3c6eb4e3b85e20bbc1678233047217b41454b5d82320a341778a3905e20b3c5ae85ed1c7600ec1458f689c770464146824f14720b3c7438dd78466027c0664b5d859e3eea5a4c2cf23dd2b8e0668fbc934f0d4c1a089a695c3105c28644778cea199c1668255005240ec2d8820482332a8423b8a9d22b63bbc08c4add88022b1a51cc02b1e55046608c8a8f147228f450a82ef05e6101c56e8a81003e38f42cf87e715ca0b2c3ff8a8d152238ec7838a9315161fcca23819495bb28e451e82cf059a00ac217824b0466023415281fc94732b7421e8a3895bb28544548ad495af15c49364ad5803a101c85d4a39a7c62a42454c80715020b3411e93e3005a07f45488f2b042a10f40179294823322a451c816b027e1db408c8ae1143122b63fe91e70ff504664548a39027e01f408c843f02d61de472a8097005e4d0a08cca3902d622a409f87791ca210fc72a809700160464269802f0ef61ff4773876d05de0bcc08b819500ee031c519932d087e115c56388ad08162d2254bc43f026604f403e87790ef639543fe809721ea05a46eb92ad16b928e6454843f152e28e45718a1d100e2b5c2058fe907962b7251cca97115210fc33a82f105de0bcc0998ad50ef21dec72a87fd284e4f7c7b5802f28a606740929451145e124c35991390af241941ff8e3b1471514e6eb92ad145d3dae16782d11ed54f7e00e840727bd509e11e8a19087e0b3c7d4825d04652b5609e902114312a5e4548a970ef22b54099813d00fa2b8611e8a6495ab299411e8ad5029601f254bc43f1caa2a5ca13809721ea05a46eb914115c1509e00094271bae4f7456b876315c5375e16782d11bad509e17782f32282067254bc8a900ee2a5c0b38132915329044548f6f84aa2992454d453087e22a47b7803114313dbe72a82cf05a2025c04c816904ba3dbc09d48a99152509c0b08133152d514ea299427948222a4a238a9694e310cc88a48a9887e22a4a138a5b14e210fc455545580464122a13c16b087e0b44a138023003200bc04b8e5528a71fec55d9451887e4ab2a13cabb1432254621f816b203e3954455c7fb255922a617782f3022e0654a13816b11520b3c166824b04660aa41568aa9129e25541a7895091530b3c16688ab11522aa41a1824b114d509e17782f3022e065421f82d127c629a4a13911d1ade2842a13ce55284e51363fd926ca7c70b3c9f154278ac215ac4328a60a2b7506c5504a719caa394476e4a4382d20b3c1688a3d148605cc09d84ef14c104ce17782f3059e0b44099915b14e1505612b8a649ed743d404b941514652d7616782d115ba3dac5ae541b859e09348f64eef84922992560c25d1e812996113942688ef2a7423b8a65008e47fc5604a6594ca2a847778aad20fa2b148408a409ddf02ec28a4b498cea0bc42b085751692124c832913894db10c485c4a65a02a2a8223bcaa105de0bcc2978eef0332513ca2682ef05e614bc0cc80bb05a22a5c23b9451008e006c00c447782da4ca452d852f0ce60bbc74884771f0609ec154872114d20f245329453283629b2a29c70312b94ca609f9329204151465b38a10a89b0bcc177852f03325134a27c0b71d21513605d856b0876513c3fe881f25c20ffca26816d152d513e3bd945114813bbe55080bb1dde2aeca2791af0ffa1deca289015148151468c58a18a89f02eca25544da616122491b4eef8176409c09e81591dde512e2038a18a893101c5084eef8ad610ec50c8a411dde4082824c2d12091511e0ac9026a86700eca19541582d23daa9eec04128654c560178018a517093c462502789d229c278cc40117e10026004800d2435201e20190808fd3165c23783e68edf053c8134681831e4f6223bc4771d2109de122827687974a2c8c543c9a7ba011c8ff83cb07924f7405d840b176e15ac1b1868109aa1b5e8d58bb48d03011c22583f90b663c64244843d10061fec42087f50fd640cc2a043cb808e4f748ff83ca88ef0ab47c143cb87924f74023844b087a102c78c83f9091216cc1e58c390ad60d8c40187fb10821fd43f5825d1f0605a49858fe9186d0f2e8d583cb24da1ff43bd918b262a40821e5c5710ad6356a1e4d3dd186a011c8ff807115622ad405d8bb3079a17646a9844123563544a0a918b09aa1de43bf87cb1cd60f2c1e48b170fd21a0436b876f100e11da2c9c5930b754f7605d944728922ec405d93dd16f15126a23843d289230cc00e84072176091469b5449a71e511e05d8bb3186a3514a22c405210146162489184a887007442b5389a7121feaa20c6c90df150fe90287fd235d4f468878f0527a1461606c91848f830c6c3e0543d84f20f8aa11d4230ef945b6277818f22d9463e328943c95fb19442c286f308622bf48c7861aa87b1bcc30e514fa29e0f82a1dc5e7218d442e227910aa873241c4be88b2a2931b649dd50278dc2143a05dce5d01750e6e1cd90268177009401d80bb04e24522a1bc02708223b32a1ad01518c150ce0138f2a954f09345534b6796ce0d8aa18c57508b550be3fe91b0a85b3bb48d8542b804e1044a1550cd884a))))) (q (q (q (ReplayFast.packedGroup 6 0xc4974c01f25d14b6621f8edd25b150a62f0844d218d4f2e2b88f48955317b45545201827a3c0a729c0b31ca5450e2168ff69c8704fc7215113800249aa5b3c02116cd422690d944c9c873b9c3bc92389353160427793ca931750a493644818902444a4c1c5e7153501b60368069007e4432144c2891c8525fe4c1897f06c20d6c4d7497f9306262c1af897e93070d541ac8351130524d6166831906010e361c69088925f1cf4762492992520d0c1ae835b126924a6497892906c226a2497c34b069224ba4d1c35d0696268a7d2c3371f490cf619e8357069e26a274fd1431d3e48044ef546580821034013906700d2129c98493c2a8c74b848bd90f4a8c33a1c0ad80cca8bf43d48bd8362a8bb011c8e68ad9019d516e013840d008201aa901c14d1a7542ae2c590aaa2871c0490150d78862435a729d38b22850db62b88e5286230db41884ecb888a3b2aa2cc57d28b116562d285948ea70c8c3a944779d1e11da16ac68905a946162789184842f062410b4af782322bda93ec44724f944f6223913c88a701d4229528388824a0a89bc427226d4a662028ac6a36b1b447dd4eb99d7247828a3d14725321de48da545989c64742a2bc16b22fb10fc018917d2465514e22180731caa1f2c00690f4a1570edc85554518bb211043164f13889a3c4a90bd2070f021dec2378f050ffa485aa25c285031e1e8285ac43f216913f603e84fd242541167c59271083a4112a23c0b31f79509e0598e8e9dbb1ff476e87fa8b2b16dc2ca53978ef64e5aa11c6510de64cec86b53df88664ef60ad8f62a70b10fc7a6534384ba3dea991c77b0ffa4c3295cc45125711f362ec87cd221d143e09e850ea62b0e9c6a152138bb2484a97dc4250c354b5e23d83e2a57317b41428429015e04bc7a05145888a45127efc4051fbd4a56013841100cd13e62cf85d9078e3bac3f287f109f24eea945c43f24d600048de52758db21b846a15053802a414a901ce9f2402480a92cc38b051548063969200a4071c944ee52018e6628328f7c2a3063e0daa8f6c021284601fa158c37d056143c60188055040e43c28f3c04b0b2518fe31f82110b252c5e58b814d2246206c000878323113a6e05a8e9aa1af1bcc86b4f958de63e528b0c56309aa1424735880124f10fa62cb83e8a2b7162c79792b6a20f138c23f9106a273163c13c509784c60a72832c0fb0191411e0099096a057059c7c24fc989de4bea76ec79b1caa3b727b5c17f00dd3d7e8ff801322353d460c7855a9b0311347af4b718b0640aa5b0c571255a1ff47b08eeb205d2c2e1218df90f021dfc7828e6b208e105c7e44b039c9a37e2578c147204124c600e807e8f4300ec991415385a6054c3d087c48ea71d4c76742d586120b52495c1451941041e4a589470e5624fa040c081020e24c4494833d125524c61a7834312612b9e39288e08b2b178c2ca4ac989764802562c03121692aa621591b6953b02b41c580aa807b0094100831926e200f49c24a97828e01e2234c46901de036a549c029222d2a4601892d6951f046459b4a6591522994a254a7388de1572532c3ff20820462454c4b127c629945488eef142a22a4a214a65a3761fec72a843f023212c48ce8a73049229e4532825d1f5228a2539ca731517097453cc2cf14ef09241194a73805a46ec3fd8e55087e0b4498a80989493011c22583f894330bc4172822d1105240621f8fa891070b34014825b03f9217e20191b122f640e235ec157204d18ce03d877b0ffa488a2a8c0bb01f512c66eb82f385e20bbc17282f3159106be17882e5059a3daa099c25d1b0104962e593a08233375c5628133268a04645248243024a1ff43bd8f39143104965788119051a033c5248dd7026603ec53b91b108ba116493a843b0872105412182ef05e6011c8e68e911e56097400d807b24b21e047828f1b0bfa0c3414e829b0cfe29cc42f86bd07fa240431984290aa22c0c0cc84b1036206bc0928882920316fc48046bd859e0b3431b864111ae234c483833b0d79217e023885f07f129de5788119051a033c52482431bae04cc07d83ff008e473422583f91e5609742d9801b00f61e0442087eb035629ce0168b4694932bc408c828d1bae04cc07d8a4f05a200b495c41ab859e3d92099caf102320b3c0d5825d026628f41318f4114d104ce6eb811914e629e4547824314921ff43bd807d23fa04f40998a76949329245398a7906c62a3454b845d1e0e2a4c2718a8a952f45042038a14952715842ba92031525292608c8dd714e62a3c1218a79035609741688a91277a10f4210842714921e043bd8f050ffa4e64956845908b61b5454585610a4611fc54084031ade2852524c1191bae29cc547824314f2292403e4a73835609746eb8119059e098c53982431e824ef458585d70842109c54e807b23fa000454b8ae6953b10fc16887810ef63c143fe85ff23764ab422d86d516c21584291847f168e100c6b78a3494e70b3c7a08b709493052c5544a458ffa1fec3bd8e551ea1290e8de8001274106ae54e8119051a38ec11e8a4314e610fc5228f5101361e043bd8f1b0ffa0a740d5845a948b1e1c3c68e550ef63c6c3fd807d053a06bc22d4a4382320a3471d823d15e2291451e843f148645841ce8a48948728f40b58a428d7b1af416942c39e220b0a7e7cf930369375e1678e4e96bb) (ReplayFast.packedGroup 6 0x250e396873712853fb610283190d2f1a5c16b4fc1a03a08127d3cf611eed285e2f3842d1c9e16b450b4f6f843a412a7b4ca9d03313d5600f900d21c93cde2348d6e9e3b0bd40cc8f829ddf0b9c1454ee1931a07bc4b44ed5809616e41fc4e799f4e115273ac2531d45396620092ea8ee300c487287711cc12d56131883110763c1418687f70f7e200c765829d0e5e49b25a8c5971da92c66020840f1cb12c4620191ce955b47dc0554a8b96a238f2405c07327911e4e014808a8a37146c97842d586463b3a082c2d50f260412348c4ed0aa9037e34880de81eb03d4913410190160402540d46f1d8a188253dc4072361281e21e92fe92f302dc74143e988de0fa22e2c6270e461c0c76289ef140e17042e28a0b0d7225e251ec43f087a309a23bc861155a11dc53d8aa08ff346543bc46678bb211143fc447795662a843338aa1023246745408477147a28440188403151646f223bc11908ee2a82560d45514a92a064308aa1282a089c012937494f7506c1794a6988de3bfa514ca2908224102167c2cf05a213bc9224a65883e0f92515c1d313b921865508a2b10c1291e2bf8f3690c321845328ab2948312ec25a8760946739e49574a2b954228a405e804708163c743368a489453046455948619566046481f8a408ccf09c453c42af85e20b941169374835706ac11e8b45055e06ac11e8f690cad0abea0d81ab047a19d433382cf059a0abc2d88a7b03fd0abe0d5823d059e21820d5ca3303560abc83e82f29153007441c4515889e15f40c38f54835717cc51982af017622a40d586531456291c80a85150bb228a48408fed142128a652794431451291e51982af0176291c59b4a2b855e06ac336840b149121860168a80855f29a415742b39cea3ce2157c2af056629545158a33059e0b341248a7928364ebc15382f30bae21840ff4a81a7da29ee153823285670acc519824b14660b3c74382ad04650ace1578b37148e28cc1598a7b05e50ace74782b3110529ee0d585f30ca5291e4548a330ca228ac9be82f2855f28cc08c8477148e29a445484b11466299453d82af0b2e4f42157c02d26ee0abc99e4a7b823211dca244a699dde28ca523c4b1023228cc5238a65149d291e8ce8a40915306ac4548a47146922a60d58b55023228cc53d8a691cba101c4544a7b835628cc5aa811908ef030c23b4a4783562d5425885f314660a347708a651ede29a2430c59722d11d96131844520991b062019174861b10f42ec88310fee3f0441d87bf1caa098c7658e6101360a741868373001214ec3b286c110c128ce0d58dd70cad06ae9f181ab14660b94178822d059a3d5a521c7331a8528cea2a81ab835628861688d6e835706ac1678a2114aa284451e8ac1245128862588a21146604cc73d8a2a946706ac51082e505e20a3411682cf148e28540998a43148a0ffc28a8f410c6e3fa48218a2f24f228ca523c4072036007495e878121762a0478291b2944306ac58893e3163229ec5238a21087e2b52588cdd705e606ac9f18b1914f6291c21f8f4527ba2c42540c5970b3e2a049bbc02d27053da60d58e3a9dc302ec2a89433162123f602c845a91f7100c8df454f8a9e3f6247cc8f911f61c9447e49479b423da46cf43d980423b841ec488f911e4ddc44648d9927e23644a3471d928e246c2e6893a87070e0c38e548ba90e30ca731c6cd1cc552262019332a90f351c0a68d1aa90b033c2a880caa64303ec6ef4f0b80463c2a55fc46901b6119426348998a0622622add321115e2afc2ad50c38806430a9bbc28f11153da62b385631b39365627485229aeb36b42b58e02985730ac69f814f029235d2615cd3f1b8605046cb48ef80523da2281c13d0a0623ba4f4cd390292343245bcbc1170e05145f348af883a107c2ad453793d214dc45b8535115d23d66ca8d3c8a73350c69e85691a7114de29b853911e9280e025844926ed236639889489187343c6158c30869b2234449834b11450d261a688d90692232a1a6c361069a230a4f4c8fd11e214f445849758d521aac3ac497392ea27a42e085cd12e525164a38945123525d64f48a030b8a25d27eed0811a7d30ae6878c2b029230da475d3b7187d141600e8fdc8a07141428188eaa9071b2480c86fc913323bc44d84ff113123be45188ef0a0223eaa40c5d90da531f663e8241048631c2a3fd47f047e09146f8547f98d6090464a420b8416006292cc20901424962a3ec041021e403aa3dc3f7278611249845209821e01042079208a7af00749eb45eb8002518a109c3f507ee163c1098677210613cc2f59006a8f3444ca2f51478886451a908c0731caa1f2c04b84d324214e5e9cb91f8a8ef15ac69e54758bce0944727861f0c4216ac2d283130d9219dc2788428a1a7007c8698f38a8e7008c059808ca8e305cc8a2479d9caa1dd4103879c9ed3093c7b4546f8d961c62823c44723fe102c823804b0b26410aa36c13d21c151ae104828a9feb093c71f85f120593a4e0169011049217c421085ef1ccf40b427286770d3b1a74102449588a2399a115c6f30a4d088e2bc84e309261acc8008f750092066a033c10f254a08ac11180670312060c98f82c51d25019e952810f018a3af40f38ff5075a019c24a8e92a8d32b1c2189012a32710848c954678bce08da9e2c6d1153526d64da833b13a920de9e28836a89b)) (q (ReplayFast.packedGroup 6 0x38a082c6090c2e07d416985970b5a006c0148025098e0ca420388e50be612c43a8874912e6041415c858b019d04162d2837323b5038e2c681a1039207740ed8d4f136227bc4ab89cf1222038c39689ea81c712dc25589e113c6038c08243299762100419444c785a615840838025003616b42cb84c718022fbc21d84011e3d131e08385ad1a8e0b4c2b0801b0b2e5222169c5f309620dcc169432987aa1f9c3ff91af176d0c1e36186070c120b9418342d386520b4c00d80130b5a18242cb84c7080e144c6a683d50fce1ffc20391af0d663592289c407059627942b186b31a91131e1948025003616b42cb8bbb05962ec2169c329020e1b0c0fd802503ea006c00985a50b5a185c34986090b2e131c35982d317de0b2c60242d3880e0b4c8ed89e5080e459c4b4821d262638346ed85131aea0ae41dc8e1285a725cc1fd89e5292a129416989e10d1226c2263c5f309620dce36186070c12146435684c686531b0c303860906520dcc28cc4490c850dce1948373020e1ab45a684c78c0e18547a890070d8e4a12194c373020e169470f8329020e004c3598e1b169e2d34349860907f617142488e210dd24a121b9c5ad1a8a0dcc1d4c0250052006c2d286070c2e165c5d98c35080a0f543f187ed1caa1e0c3bb918b0752355c220823504ba476c7d48a4919550ea60128bb31566006c00986070c2a0ea4214894d07ed0ea655a8ab1087211448788caa86e7004c3598d52860f113432142d3936226344b489ef139e0c1c14a872f069e0dcc1d482d287e711b4211947485cb1ab43038615088e10a48ec84eb250906762769284820f182430a8107033a07d417289730d5a1bb42d286070c2e1a4c5a28fe308523b1c1f984c68a2715a44f24511968a3f8a194d1db20310b960ce81070dda1bcc2d286a91d5a0b9419492851d8e124426443bf88da4a120cec51d0c0e146c00a8617033a152c37f8312833b181c30b8313077e00542c386170c0e144428e823502720e1409a85190a260674079846c8a27147428886ed0c0e185c8138139026a4a1411a838505fe06721dfc1070c0e185430b844b0852146c5a285130b4a1a4c4a68fe30d52131a160cd43047e34d2083c5a50c0e185430b8693168a041c225842926723f8a083c0150b2e185c30a86070b5a00a40128b450e7a006c2d28107058213a418942c185820ffc3768429200e10e406480c707d60efc7638e6314ea289c5628a1a944f1e1c72a94690ff646ec59c43bf8a4a073426542c18b0e031a083c6090c2e18543038b450dda1bcc0fa8015229a108c80c9007020e14642c384a908da4a1417682f905fa0efc160828a820f185430385ad004a453421190070b4a406400a85970c121a4c30b81fb168a1cf437686f30d8607d400d8107250a3b1c860410785da0be417e828b062608e416083bf20f23dac0838d431a7a289c5978d390ad25222083c107159d398e52b8a53059629aa083ce63020e0d6c469514d8d26185c30a8607168a004c2d28429129a364c7f14e639332267439589928e7b1bb42d286930d5212ec9428fe3095e11b2361c617168a07d42d286070c2a1a4c3048e630d86401c21186ab28e91b0e36186ab0052005439e8ec5234a1c8484286f3257e0bd40b288c31289398e3558e628e7b1cf475682e71cf9398e2238e6308513d46009844907ee119c85c494d8d5e1b1c4a64e4ba29a10b41f24dbfa52e1bf240cd08304050bd617a870f0b7502a613880a88607492c71f846f0b2e0c0c28647dd84861d94131800110311f6e6df815519151f161bf82a90f8707647bc430d861a4e6233dd30518590b6e36486fc820719ec3ee86a105b6040a3b5c76b240650a4639476ba60a31521a8c4ef089e3d4207fc35105a61f143e1876b0fb6392c07f47c987020dfc057437181ba0dc43e454978cf61cc435054958e960b52a49c0e10209073e0e78f788ea71a343a94f3588223cd2876d0ed00f9524687b83fca91f1a3c16a480f8d4e0b8c407848c89c313840584317862e0ef20a9c68306be054aa46c6430422191aa24c42d0b5a187aa14c14f18613eb68908fac9dbb10fc76e845aa7fb15cc9fe4afd8de610c4328825715fa188499d85ab21a211e48b9541b83de08d2965c39d02964b2a48ec34712390b1635782c4a41f338485280faa0af15bc47e90568447483c1115415a096406241cc5d91071503e010925aa7db10fca0753e393f227ec39989d2a7bb103c2db929aa7a3076c03553c98c6a1d6a9c1d1eb24b51f2e72a85d90f96003473043f58d5e1ab41fa537da33a34fa8e9c7fd047a4c6a23ecfe308fa3e3c8e9537785d60b9c0ce53758c0e1854214514da29a50a27e0c24f1f824e4a99ec4f125094bc620b85faa1cf135436c90e69d4709f47514fed84a610d42f3862300523fb49c946f7a3b21bda975c2f505ce08b294bc2570ca20ae2054c0bd0fbe05ec00b80a8a48b1c0c7fd8631082e16cc29f84892785468e7b087f12346142a033c4110b02019a887c243221e20c441d8e550f063984000925aa44f150c12e87010c8d433612690cd1cd147de142945ca39f05a42cb91b3842a4cfc0374e97887e100c74b516986261882872c5e7086a10a241ec83d2009412e1048eef0459410610e9296a03b0cdc7dd500d81f603324a6c4672509250e11f8d189283250c4a6872f1281) (q (ReplayFast.packedGroup 6 0x360626a8e788a4b193c6c043f1a71246c2078c0f107e21bac7638524a1e3098c8de48fd8db615a447e8602a1373b9c2b491ac9e233c4422d50798802479282fd17b235d0c0e12086e10605409e77387fa92771b742b7883321390dd62cf83752439020e4c6808312752d569cd824116a93f9650386dd0ade20ca7d9d3c504711b4626a85630a15027e01490191c9e3fb4052809f21ca0064368846b25093e7e2f391689eef508462d4f51999215a46674f1f89c6464278bc39f05413be67f08ae29dd305447f24be98dc217fc7ad8be89dbb1dcc1cf8f169daf45d476ace55040d1ba6374909a9d8713446df84ce9d5b175c9a14e898ef61ff453d438d8c820e3273ec1750886051c8794e6392861e126eac4f31f2136fe34c8fb29ae31ff49e54c5588021dca59dcddd167303ec66b49098e521cb44844971a2f651c21afd16f0d250d6e1af835b11951e464b98e7112e10dc618783710f21268e4d1900a8d1b1a342419270965f0ffc91b4acf958a04fc7744ac59df2341255ed3c90ec12aee0208449155b103c1fb4aab881a48da53ac14b048a01f2513c5d916aa17f247dc01f11f519166028c031d962f82104c2090c89285e5e28c0317ae4b645d149e3828234424f0cd071a4e052469649b1903a1ce241cc245107106c66b88d3881fb06c407e49a3854a404227bc4f70fe1253607d8cda8cfb19f4185484b85d64922185c30b10964862432caad015921261c28e4e8fdb082413a47e398b61b8462a47b7884e467a3d2c14d28511b8e21a92e6862b0c54371478386ae268a3bbc44927b91dc61288a168ed715e44324751854a4962166c4491da900f6166803c8e9711247cf4749a7564ada39ec01f24811c76023927c8d8f212489e46c3884244da350c43128451a4e21e94308d1305d4682431786fa0c5a33dc7a50f6d185e69b8d0b028a30ca2e2cd4b0db2351a1bfc37f27e115362a68eb08a970e3c73e45198a3237541d38da68a330e7c1d08d9a8a27393c3648eb2899702b40e380b0898f47bc80c43f385d23a221f6c63920310fae0278bf287af15c476e43bf8ffa42721dac21d0ee10ebe34985b08753008411f905f00f50d1607083151d861a8216cc42b08fe0d12169c4e914d90b460bf8f8484f70cdc727413ba1f63e32083c14f2809039e16880d92509038e17482d72519029e053813b0dd2038c083802503ea00a42d286930c12039c26087510b16076c0b380cf018e09ec4a240e7814e04ec01280290c0e185416c80e70852112c06483b9018d039e16c8025014e185c5a2813b0dd200a40098423129a0ff4356928508c60b4c06780e7018d0b6607186090c2e2d1409d86e90d86005430a83a8814f182430b810701c62d1409d86e90d8600a400a80a705b2162c1b9c1db06e50b663af82d9275612ec25783be814f029c09d80e3020e1b0c014801b0b5a181c30a85970ea20b642149007075e059c0df844707d614dc63d8c850596325a1d7c0e30c0e185409d82d9085216b4012900707da112c21c874b0b2e182430b810707fe029c5a286e903ea00a400d8015128a230c0ed813522fe0ec40b482350516097417e928507d611b42378c1501361e1c72a87e50ff630f41eb8c7714f62e0a16cc6090c2e2d140098615084625341fe86ad28e9029e30a80a70896185c3048b45267251d2169c58b0e960764265427b9b7e09ec8ed40e78e960ebc15483b50996039c27040a7820e00940148609014e076c0b380c7113d029e16980a7027607d42d686170c120fcc8bf8d3705b234a21f9c0250052032409d86e901c61b0c00a86150c120a341dc84770b160ea69d5875f250a12ec25783f285a7029c01285ad1761029e2cb80e307fe1d9c2cb801b01c60ffc1ea87e31caa1a4c30b8607020e2d1405380250052005430a813d02a2230c5d78aab075210a409c84390896520c9798ca6814f038c1ff8107004a00a400d80150b5a181c30a86170c12165c55e8abb1a8e2ed41ea87e31caa1d9c09e88c3075208d4a3a813504ba029c21c82d286e7059c44f42d9843a08fc45c42d39f5232b209dc13b0b5a0b646a785ad1a8a0b4c30b85ad01c60ffc5a2810706e61ff418387731c190dce30486150b5a00a40838c330d860094303877b1ec235242b489fd06e61c0c59d8bef1c22408480382e507531b1c99e43738b5a1b547bb832982a234da16cc2d301c60ffc08380290036165c1ea87e70ffe0b6461f8c350ee63234183c43b27990b6607185970036041c16982d9060e35446ac85651aa50c1e1ff83d50fce1ffc1838773235e359a183cd610ad2356a16cc0e307fe165c30b8b450ece0ca40a88d3901c60ffc2cb801b07aa1f9c3ff82cb08ae1dcc8d782d9060e359a194c0e307fe165c00d810707aa1f9c3ff845d1aa104ee07181070c2a1a4c09d83ed23b21be2172ced71a8d04ee07181070052004c25483fd084604ec461813d002a041c3499441027104ee07184a9002a004c1fe84230982041c169858d03ea1a4c304894503820b94a20813a85cb00a4083816485a7004c30b8b4505ca111c9cf40e38c1200a40fa810705a6038c19486150d261be422391d88653160c3a481670e3a076e33d876b020b052c0a78c3681c7038c08385ad1a8a35441d48d5281c70b4c2b081070d8607ec012801b0b5a18242cb84c70652101c47281052912) (ReplayFast.packedGroup 6 0x26b41a389dc87170e2c740470f8eba1d843878f46926704ac727492d804241ea19dc93712660cec49654cb923e34e2484d4cb12122ffc012950984521a5c68452978c22183c94b81feaa0f11a400c5503862e393a484d32508922ffca65806180c2242494d54cb97fe530e01290b2a76f0094684532584a218727e5c44907164d5276dc469202d3aa649b891b0526249a6c9c047089249fc31b94ee97ff3384573d0a5019126f6a828bff1c15265e2038bbc92172654484c6372031237e485890915ce237a188c8931142228c1888894932b0ff425483f886970d2c1ab89bc9313265c4ca87331311272e0108eda8a9f247c22e87fd0ef601f45c08c7129fa306a144c4490c6a153c1fe418d831a0a224e3c6af1b2526d67e5890a93570e7c4e949a5934a26d44e349a5934a0d4c1a389bc934b26941a089aa937326e45048347139527361c5874506624afa101c2e90412080a4ddc1231c9d269e4d389bb06762732684c251040926be4d78d388413212c104822c87170e3c1c586468413391c10449c18d2a3aa24d7d3252996320a494cc8329863212492c2c70269247e203840117c924768138d088f0724a4492891d123d0cf64fe89f90e5a274a02dc33d00b61e0c4d7834313811d9ea8187671a9d25169db8944aa0b101c2008bf4a76f4edca81cc991902324c5c7801f2631384e11290f71c81359e6b385690ac6384c3b38c929acf359c64687671c19359e2b78d66867b0e4419e805aaa0315ac5e954ff8ad6158c6d44dc7a63e43dc80b436986d2371aa7ec01f208153ee1ce856b1e4153e6237840b249553de2b890a6a9eb00c4a3154f384a653aaa77c04729dd53c60a78baaa9df292425483fc92db0584047471783121c5c2ac496192da2582a76c253265d53ae7438f0302aa03329d3d3332626158c2b7843f1a014bde2b893a68da34bdc368496f858e42e2321c5b70c8525b64b6872912dd53a602391cd2152033aa73c21d117d53960b9814b1105538e7f18a6ca1a71ff43bd92389daf461c76b87fa824b00c4201801d21a6049485746e98922125c37454e189ae114aa6fc4890a7d392e8ff840b0026392a913c43f1caa1fd4913922ca9bb052477354db9dda3d22a6cc1750ac645f2a6bc43b15b53da67b480aaa9ab0ffc8d7520d8ae23e223d4c16b02e634423d3c7a90f4e1e6c72a920ca9a720143d687fb02e615ac77381b51b060e746bb54d18b0a1d22a44d48923c1533e9bb92d085870b0c97f534982a24c9a319c0210c651ba622483f5059a192c2c58f2f0dd21d2284dc43f213532e60a88147197124ae4958ca6a52f47647594a19886a094c50c8155011d286621a9296910715b49a4405d80523a3c4418a1900ba3caaa66c25106261872a65c1491891532621892968d1305cc34454c7828a343273bce771e2d53161d385730369530e2b28c8a9cfb007473e4a97952e46246824f89829a37e43c0877f1e361eac1d38f88a3731cfc8dc5127a24e10a20b8cd3922fe05c46ce446b803211ac06d5473886a51caa60cbaf02a22ed2763c2450486349a2f2c5e51d8d52fe6708bf2a97b10ac87554bb9ff2076a534c24300fa1dfc73587811e0a29a457050ed848643b2a5cc23f1a6d52de11e94b58b2e4442a59c14d1ab952c60a58d40a95f05340a58dfe91b70f0446e48bd917a0a5446d54ad9e7a2b6aa55c587232d52a611f888ca94f03ec658465f8dd6197aa52c33701cd495e23c9256a94700ec0129373294600628e1c6a30d4e470aa51c0ed1ec911ce2d0847307a1528672284b5211d1c4e13c87130d2103a62f680e88a0f158c2834a6994d206e2074c45101d148f626b923ca93f16048f85311851651ac1749310a4b3179492c490f921e0184488549d98423fe460e5495971a02ec613467b9922525463f426984d219ec0bb549b97d602ec671422b8b0a08aa94ac0c5021e4a52a4cc16711354cae902932a95c31b8457086d2a92b3fe45c651fb905247ec6b954899dda46baa41c58b02cd51a612190baa8833e9433b543182b2438a01fd0191c9e049c1988019007e0a2aa14d11902aa2b8aa11c0c302aa41a29fec25d0f3140767cd901d20594fc626a8563106649e29f0c15522314f760aa80c31d314f367fc8d28a793161c0f453c78bd23b1a990d32119b14ed610e873aa75740344e1539f816a3a3a9c4cf590bda3eca9a1d01517314cf60148a9b0cc619bc2d88fc09f7b02fc7de5315816a3ef2813d027235d4bce0b090e2a5e333845dd52b78dc209041ba529784a63e7a7c3c1551f0d02961278f7b1f660294214528d84ba3df4708527d99c22e92938c0cd1d1d3f5e37093b51fad496627684288f331e647b15249819a270a920c4ef27c11dbe7a583e90edd2b9600f8ae49e971b849788f4aa4632d846fd520385fe0be40ca8d02a3f705a43808544a35b11447ac51a59f2644ba8cfd46d0369464621985ed236d1d5e3a787570a5145fe8b48d350742349a8bdc5750ad638da240c6f5090129a62cb8a6896ff1b842b892ad0ffa3d847758b7e90cb00ec4324f4b8dc23d2a4e4c44d13922db28aec01522b945be0a793fca2d30e7498a5165829e050c5df514d80ea4592036d1fb24624dc4036513d889a44822e5c7dd0b96443a56dc02115b544de90b807c9cf315bc9934a07889a3d6202cd3c700b2281a6e3c36d1b8d)))) (q (q (ReplayFast.packedGroup 6 0x230c01e80f70c12182c306864b19c217842f98bff21724f1402d8d271a86225444683a7052a0c44964888a83970d241a6411798820c8445188951486228207bc03d0b5616b42cb8ce10b2a11242f08745022e09440e5837f039e375c0b381651d760bc40df81d7058e0c1495f937520320cdc0fe827f250a004c07b8f2f05aa086c24c8556843707440b381bf03ae11241bf81cf027a0e0c10d83ff0922133a10dc4910a6e07c447c8d671aa507c63b38d5881ef127407b41d183a6033a0e5c03d03960d9408b816502ce2ffc0e8817f2585074601e81cb17fe16ac16b82e905d60d9406f84490bc21d146eb811702ca059c09e85ad0b2e393c0918f0f1d62082c6ac95050ecd072e0e5803d17fe11242ca85e10e8a375c2d5811702ca0b1c9ba816704a216b402d8123024e156c4e69019066e09fc94281d10932527a0e8c1110922079c236858b096e12d4758820b137a23441ae88e88397165401e85ab089217843a28ce11bae045c0b28bff058e4dd4128813929061d7438481d101ce072a0e8ca410e91072e22485e10e8a1d7438490c12509045e22485e10e8a00f46eb81f104a200f42d581d11d7617842248ce11bae0bc41828bff0e8a165408b815382a60d6c46a83611181054e448888d06ba228a08bcebb1a72349c44f81db1186068408b892502fe072c4698905117e34f447b821b0ac6054a182c01503f907466eb84490bc21d1401e81f1007a07441b285ab05ae037c6708bff04a2393c182832103b607a40ef90ab11d6153410543058272227c3b0858b03b507466708bff1bae094422485e10e8a00f42d685f303e20744a6581390e46227c0ed88dd11a624144728683060a2904373858b0a050bc6975831f041107c630a947483a325fc2ad8895069e224209ccd2703a24b2446e88c9052a22fa09ac72513f901960be9370807b04d4020802505e2242467081f102720c6401e81650032049c727403d8082019416b86630bc2530c54d804100ca1a5c99780df0892271c01e83ed05120c5c1c081368633010401281eb081e01a2185c72511490a2646f84c483e304d402089090272019434b932480cb0094114831b00c904e69db813583e204d430790b9027224cc0b24139826a338409c92eb121207c430790b905e2184422491d91d664754144836b1d160c2c18c88c3112a228439688a4863324241788ce102723a2c0f881350c22112430791d91d660c2c97590b923aa0a241b585e1209e0c6419281df1f6e3a542568a02864b076c2c6894111290c660978e4e8617350c475889511220d3c4464135827217842248ce11bae4bac104831903e20bc41b58e8b121204d40b3816513763a14128901923aa0c941058ce102724bac0f885e10892375c1048909026a0bc40b283191c9e0cdc37c867906d60c2a2a4c34f11a50c2e481830b11a50c9622491b90c82152209ac1390bc211246708dd725d6082418c832503e20bc41b58e8b12120944a668d092332005444f813503b607a4724869f0417082c46e45139f7234e2105c9030e5a241a0f8d32519c20bc409c836b1d1624242f0851302ce05940d08e4f02560fb40918127200e237c74886130a9e0c640f8820b0459153e6a18d350ab60b042a78d088ab723149a888ca8a274c9467082f102720dac7458909098a0fb446f44c59a8623ac1958895114607ac1a9889086d73bf450184af05990cae6a188eb064322544518357111907466a181c5920a240c39988dc8273338417884490a2604e494b81c506420dac80c41c585e204e4195844919c224242898619034207140b281d103763a4412883ed0ab6237c69a84c5058242cc2a7c7db171e30a400d9040898b231c2a788b88657037c25984c52456405a0e2c1390892338448482f10a261864128932f03fe4cfc06f9235118604d40e2817f07da26d4475832a8a9f34d410e90c91ab104e609c8ce105e2540c7a341398892338448482f10a26186409c854f03ce094494f85130892242a2a7c9bb02c90cae6938d430a7222f44c4413988920bc4289929719c2112448482f10a2618640f481df0656037c2a7932f267e48d446181390a9a1bba2a7cce10892242417885130c32364c309854f118605fc0be90b91fb21bbe46f869f91d6350a195c44919c2242417885130c3207a46c981df1bae16540ff922b0c26271c2a788c302fa42e419582c7096a130434f454f847a33842b08909112a228c3778d391a4e41bc2a746198782076c0b38895111622748bf8619252e228c1a9889101be172445046ef8bc20d041ab8893111a04bc30990068c33349c10e8bcc8a274c9417882510a2607fa195c449132a16e480b8dc709560caa178c2f10e822424325810f06e50bc63a0864b19c211242f086191d2a0c9497582f10411186630c950b135918663258741089217843a285950e1e05946eb89ad0dde4c5c16381ff0c32401a387c7410e1e1bbc77d8f468e1f17cc484864b0e820dcc22485e10e8a12c42c58761271a1c3c2598a028e8324244d68741004a0104a8480648e8326b422485e10c96242467089bf1d021d04a8781650b1654323a0c741076e5234116550f937e24242c581e89d0326fc4d68e810b16542c0b289092a1b26ec0f34e81937e26b44848e8103d2542e7608f4784a207fa740c58b137f192c4848372935b192c9924347937e) (ReplayFast.packedGroup 6 0x393c80c86c903e20a8c7598ebf03fd07c672786c920323acc37c8ebf0d163ffc152820a83b315bc2b48e0c80b7016c0ebc4310397179c1288620838b0a943c84153a03203d6424946a80b7016c21a825b0591016e12880f5004a00f402d8ae90c3a51f406283f321062a6207ac25100b62ba407a89c70026131c85b40f7952a2d645a58595147503d630e85a515d2016c01e80f71d160eb407a40f7807a016c3a181c507e6032413a81d91a6a349c07b81cb062e054a0e2c05b07660eb487b861d0b4a16b42cb8ae9007a075c3a181f10576476c4ca83f907fe192c0e241f1855240620ebc84305aa19942d5861d03e2095c17783f31d1616ec91581d680b7016c35486ab1d3e2a545378b6316b22dbc6a1843f02a2158c9939161004211bc8478b4a80b7094402d42ef85de07c432f86b9081e1994417929a85df009415ec1ef04f50ae638f871905ce198c767422585f239120fac4ab09820fda0f8c41d25f5071634f81f0827323741a988d280b700f4574861d0b4a016c32f882f1531016e02d803d282a187402d80c9027216ac2d28ae9007a08940e282ef071207d2112c61d00b603242d68597137a199c19541f59d9e07d41748eee80b718742d585a50b5a4cec574803d250e0ae411286b903e603d417b831d1d3e3a9c842838f057a016c69c8d3d0a72532c9f181d5026e329c461891d1a750c766a1805b070a42b215cc03d0c3a169415c91db10b24a1c2d585ad0b2e2ba418e8e9f1a8626f433389bd128a3562333c13d03e10c76767831d03fa004c0ebc3fd095e0fe207bc1d303ae03da1adc35b1c9d197e012827a83eb03240ec8d351d3e077c76788f705d212ac260912881eb089441792a303ea03d4a48464d8afe4ea2247c48f06d1192e47b89030e56241a31cc4f529ed187e2018ae48c3309447cf461588623e7a0d6c077159d027e5a4809e81ff06b407f44b78ce212da309d4af259d0da6227836884371c8c10d460f8d562702306c447148d139e273865e8c171abc6df45e1884e3eca2e6c4311f2916562018f548ab75064982454f889653ba240c43109011536208868c85470a8c3f6449589d612522a3c441248914de0168e668a6310ec2984103861e040a288c0730f95140e72590468613160438e40ff861203fa267c23f259513162028a8a8977100494544b78cd23e9225ac03d218912b60148fc0893b01cc333449b94f23a4a24ac0d7093511b669e94ff1a7111ae26a80210ac6119e0a8907a86bb161c1ae446385d2433a176c2ed05fa08b21f6c01f0d810e0e332866f0df10db621a8e6486d7032c47b4369830e40d21aec10f099d0d6e18b81fc869f0e7c1a3434d8d561b3433b846708c6133217cc4bb211d0bbe42182d500b50b4e20794d0807b0bbc128803d05a6178417c84310b2a112430f86230356428a17cc2f906990bbe12885ab007a16541a782f905de538a1a7c5ab007a0b4c2ca834d0a2229b401e434d8cd20d267e38e4e864b3cdc80b4321804a1124020801908d22ab213dc041081e1e5a02fc05f043609eca0b8db886371a2465e8cc686330c646748daf02d6362a18cc689198a05b465d4311889201044e3840f059a4c0a086c4490082271c166810d00d504d64fc813513f50a564e98993052a25aa185c2e705d200940208f2b0892271c207910d039d0676275819c860b007c0108b7885131124166827f87ea020213dc56d0aca36da10dc57506da15a46e041df83be07ee2b2856f1bc9077e6f585691bc5076645f88c9051e233a0cfc9470ad64dfa07bc0f711ed04a648189070e4a241208bc9fd13f61ca44e940f7920e1c9c4824081a1ee452c180405d8b9a22fa01ec03d1d1e017405f90e3086a42e40b081291add01762f0803d04b610d485c90e300ba05549e28fba80c710ec588900480bb018c2d5803d086a438c747859501ee01740669339010103de03185ab007a438c21a859508921784146864d08ee1d14040c96f02c1018e01e84350052096c22485e10dc6187c8ec864b1d66342202fc3691ab100f62248ce1007a03dc012805f03f607640ef85950b560094305811702ca1824306864b08920f040408365033e018c94d863505110206020808083b303dc02f81df03b107ee02092fd09662ab20efc02528f9076602f837281030094807405f81ee00f42d68ce100be077c3258753078207640ee808083bf017c07b802519c211242f0837f0f86103c82481ce8103010420784d1202e118482c405f81ee00f402f80410b560b5c17581f70bc24d0404084490082271c13d80e68103036c3388a9a80c305d46c2405f81ee009401e805f0102112403040818c1a07f202fc0f7004a020402f825103f9067e01281fc8103067c22480f70082271c012803d0b5616b42ca85e1081e405c0358497092207bc82c8b450dd24dc494292c91fde1c540ea8647070a02046a18e9f0c2a47620e7c4490082271c012806b202e03d49b8419f99c242940654117889201044e3904912dd03de01e85ab19c216542f080f70356192c306860b0c12067c4b781651186045c3a98e8b1d762b9c85c93c50f06349c6a1888f1146228431c830a833f112417682fd138e0b5c1168fb4822f00f407b86090c16183432585ab19c2073c06f82d703f60d9417582e70436032408b81e903be42e42a3819e8437011c2358494839f)) (q (ReplayFast.packedGroup 6 0x45fc4ef908512fa25549ad816d1aed14f66cd803d19a205cc1e0917f08be25544be8462897f00f46a68549007a04b41a780b71a9a1c0c2188723097e09645408d1b1a6e0e842318169249a0c6225fc7030ad21c8c60e8c5702e631c41d0835308c61d0c4be895488c72574a6789de820f024c218803d292a4fec30f40b7869e15a40968723007a163408380b7072e117e1e0917f13a50e5e01e85491b4902de2b4872308be0e5c2b480b71879117e21d85690a7a50d21d2c5690e460e946cd8de10e0645fc1a943a58ad21c8c1d2845f072f1c0c197c9fd06a61c7c84287430e323b141d08397071e271435d93e3065e256222fcc7f016f02dc47b43a58e4636cc62b8703086a096454089fc820f15a4391854f08c6041a197c16d034e0cbc48987d1096612fc40689f308be27c2083cd330ad221f443d87230c9615a4083912d074a2eea083c43b0ad2116c3fe8f61020d192e6308dc5225a2f6400f840326564e9c2eb859706d9153e2b481190e46353438189fd0e3e1c6442c838f0cc6256425b8318820f32440838c74874b10ec91987fb1caa4bbc659434f887615a4096803d069e0e942a7864b0a7a34ca325c0930ad200f405d85490c95122e22580470e0610ec2b4848a8c97008421d864b264e052ca4d93f50c3d192e0108bd9080611aca5b93128a9f153c1d2453d8e0614f22a7c03d1a9a1526381843b0ad214f6023844b08b6122e3fd854f25061fd412e85b31f0648541fe43a5869e04b429e864b0a91099621d856908b61fec3fa8e550e061c8ca2f817302de00e44ae922d0a8615149bb92d104ca1364353848b13be20441d287ce8c971c0c2188077087615a4391803d08b61ff43bd8785047a2a04312c907018e103c20089ee8a9304b41a7853d0e0601dc2b48723007a15246688d9b01960dac30ec173287115263818431087615a409687230a92116c40287ad1952539469b454980ee10ec01e8da7198a2bcc22d87fb247e341412b8a81120e031c8398e4f294a35ba29ec03d1a9a008421d8569007a14f4a5893268a7b008466693ed047a1004a5a931289bf53940a58eb8869f15a40968723007a16341a784638e060fe64fe87431d8a0ece15c93e2869f10ec2b4812d007a0d3c1d98021087615a43099326876736cc6f08e11017605345f9801d264d0d3e096803d069e00f42008d25272e357a1a7c43b1b6633b4708927902e60534456412d876604b41a783cf89d2137a1a7c61d02590cee196833a825b0d3c6a983b3025a1b3c1a78c39007a0ecc1a7812d079e05ec69e83f922ce41f46f5823f2186211460043f9804215bc36e81510602104c83d43cf8d9e31ec7068d3d108e37749608eed079d04b61a78d53069e0ecc01e812d08c60fe46464463825a35941fc8d3d11ea313426b8fe4825b34f4391807711ea04b41cf823f00fa1e043bd8f1b0ffa0a7412e83cf0042118c42b926d0806432405c91cc879f49cc97f8e0c825b34f409683cf0a7a41f46f5453d887a0084180412d80ee23d469e8ddd1c1a02ec36e812c88c7315471643cfa0fa37ca1a7c625069e10c41e784630a7a1c0c1d987230d9e30d469c803d047e09442a44625869e18762188618869f118c29e8d39069e0f3c38183b30e4618743678c8312524b144318f610a26501230ec7030c3a0fe4641461d9a72159496288631ec227a4a02434f879e118c29e87030e4600f469c861d0e3e42143a187191d8a0b9c33182d7069d187669c823f04a2267230ad0851c9d118e29e84631a55165656984dd1b21153e22580470ad2110438188030ff64a0c42087f50b663fec1fe841729bd14f61d98723007a14f41e783b30ad21c0c4fe926d250616cc2a745499502267229ec71f10b206147c1436186c20d5439c43cf867a0f3c1d9803d1a9a15a421d853d273e30f229ec45b0ffa1dec9278784898f05449f843cf876600f41e7907d1bd111ae2018ef2879f0ecc1e78463007a10c423b8b2b08cf112ca3a4463a0fa0eca1fcc0b514310f3e01e83cf20fa37bc69383f9273e31ba1fcc6dd08d50f3e72e8de087671c8c1d6c5f30962016a1b8c1c900dd0d4e4fe874313a50d0e0ee89ce867b00f46ab432b88b64c9c9f6880306c20d544d8431d8dba119a18bd08510b2519a180c56f26910bf6802882523e90be606e837085df153416a405b80b610d487181550c3109be84794490d8a41b2107ce4f04a240641c2946b0417118c14541f193fa256429e89f281ef27641e789d081cf27141a189b2814f0cf405387370e5e282a053c33d13be1cac4ed405b81ee00f402d8e4f04a24064364838528d60a2c17d82fd05d207c48888615014e039c10741f19c9e1b241288ebf0d2e07fa096c56f025a41ec2098e78825b00740108be523923f945f940f784ae07c4888805b03e23ff4105843104ae00f42cb8607014e393c80c826d04de46a430c82ef0852055c0bc80f707660c045a58a6f16b22dd401082ca81ef055c8d4817904de165c943812d042a03dc951420b80b607c412b803d1d8a406488880a705de082c1d982a3219d082e21886192352179c214825722224064727803d04160a94096c1fd0f22055c1f7858706ca4d0409681e285df1f1c3124275939e27ac39689ee83e3095c02d81f11a86393c80c86c91d663afc0ff91ef054a23242a488dc83e3095c01e805b1d8a) (q (ReplayFast.packedGroup 6 0x7e601082431f32496a0f8c6fd1d42402209ac2290715041e216907681cf07e401e856904de1c0c39180e7026a117c1e081071b4904d601e85690e4607c476280e7016e0b247fc8723044a04d44fc80a70b463a2c4fa85c912d50b2601e80b70ad2039c0f887231d8a23dc2f984b1070604d405c805a826b1c8c11289f9014e0fcc74585bb12d6170c4fb40f78e4609bc07b870105de04d20f8c03d016e15a407394a10e4603dc0f883c082533a7c0ee812883e310b439189fb04de03dc47b87250e02071c4fc81f1291e0b5425785a907c109be39183f883f3528405b40f78e4603da073c24d01cd03de1d9811681cf02dc7fe80b701ce1c8c13740e7885a0b2205bc0b71aa60d7c073812d03f203dc1af94c903f307e4073812d0e4616342ba84668603052c19e40e7816e354c1af80e7086202dc01e81f9097e09942ba912d086234f41d089e3060215d434988050f5a06d40b48519178605aca278ba08a333444a2b944f195d0c068968979060112fe05b8d4886bf02dc1af8d5288c7111488e435f816e07e469e835f029630e2197c01f065d0d7e05b81f9007a35246b2833d18710d4e2ba816b1f9e1a4a19ec02106bd0cbe201931282e34c8c8f040e7816e04b4391805f0b1a05c40fc8259086a1c8c69e83a113a6039c4fd86dd1ab5039e4c98ec101ce1b2475f907286033664605945719fd07e609680b71a4105c605b8d53016e30e405b81f9007a05c46a4802106be05346ad41f9825a02dc01e8c5d1b9636e46e08daf004210f41808d3c839710044f241719c2e325c716802123121dec3fe8c5481ef094c047c15909d210c4785808f1e1a033437f80a321c902de05b812d01ee05c40e5833d065e1c8c8bf83c10e0610c401e89df28de1c64762861b0cc619bc0fc432f867a1c0c2188723007a2a041e0917f13bd072e0b8843101ee15b405b812d0e4600f469c83a10396355c3818979086209641328d39007a3eac18d8197097e0cba0e5d07d007a02dc07b8171025a34e46ab8703074215b43918353049a10c401e8a8108c605cc60f9347129614740e544bf88622a0448c851d05910d0624485b307f50cbe18d8197065e1d0c4a9432f8636065c4ad417181ee15b409687230b1a117c07b80b71a720e8409687230b1a15b401e832f086a096454081711c3e1c0c4eb901519e205cca67895a82e31c8c01e8d39074215b40b8814f225a00f45fe834f202a33ca197c32f01ee02dc69c83a1025a1c8c2c6856d007a05c42b6803d1c3e322426a814f0dba24b2197c0f7016e34e409687230b1a00f4701832f029e0d048968bed069e4054672434f82e64bbc87d88828683380c0a78c77280a206c3d694e520fa3392197c56d0e46376470483a702e31c0c1a940f7816e04b4391803d1b7a1c0c07b83c102e218544ef40f7825a02dc07b426582b22a4a07bc0f7049a10c457d8af72222072c2d586190b4a1bb48c2867681ef1c8c2c6805f007a36f4381835313fa421476289c513f60d0469c40b7825a1c8c01e80b7051a03dc21a8265074e0cbc38183c1069d0cbe05b826501ee0a342b4812d0e460cbc25f845f089610d42f382530a36188225fc0b704ca0a342b4812d068f1c8c2c6845e865f02dc13283a701ee0a342b4812d0e4600f41e088dd019a008c1b188050f5a467c0b98cb284cb15a41978265068d0e5ea3787190d9a10a21a3c32f0e0604b407b80b70ad21c8c01e8347072e0e7c661826310be2f34207926d074b200c3fd88410fea151a1cbc28d078210d41a7c9df04a62a021a3c28d025a1c8c01e8cc504c60f0428c89df10b2267a197c12d007a3492083c9ab1b5503de05b8569025a00f40838431065e0e5c1b18803103a0d3c1b188050f5a1ff43bd828d074e0d1c218856902321c8c01e83a50896119c1e08c7511ba44bc0678c51081e13a491b89cf085212ac25080f728de181c74f44678e46117a1d2c4310f0a08fc59a8466872f04b405b8107007a0cbc2188d4d0ad20d8c401881d069f4e9436a81ca868f1c8c06588da865f10ec2b4832f068e0d3c1328c60869f47ac73143478ad209946d9432f851a10ec2b4872301960cbc22d87fd0ef6398c6308c170e06098c4838859119d0cbe62b8cc51b66250c1318a4524d9041e05b828d0ad204b4391803d0b1a0dac0838363065e1ff4381877b1a9a30f40d1d1f91abd041e2b4810703460996245926c8347371463089431cda36aa083c43b1b5a36cc24592fe816f04b4391803d069e02dc2188107034609941cb8703068d0e5e01e8d32868f349c1e0917f13be4214a378ec51502186c0fb834684cb0e5c01e8da51982349c129870308621c8c540854f1339068e391803d18de314c381832f0a92314c60c80cb0c39041e0d19015025a0d3c05b83a5034609942a4810684cb00f42a48c6083470e9405b8431025a1c8c01e84bf225a0964540853d0e06187c13283a108c6277c0b681731da624540d1894b02b23282132cca70ad205cc132917d1449187e3818259133a3464651854f8ad210ec22d870310061fec40e87f506c247d44a581591a0914f6896843b0ad2349422d87fb1caa32cc9778bba897f0e9405b834f025a12fa1a3c3a1068d0cbe2b48723065d12fe1268723007a30f42188a810e0618921d2c0b7069e15a40968723007a353438184bf18ca366c29e83a50782) (ReplayFast.packedGroup 6 0x1ab42c78e712882036a2d1c42f03de3e2a25fc1731029119e048831b032e253a220c05d08ce30d425f846f005a090c88d84411a3912fe016911b097d150631f83fc897f033c01682431192102c2ae83e303de107445f84bf043a2f445fb8b9d0ff237e225fc243008e02b412e8e7b1765119e61a8ff91a3a119c237824300ba11062208d5088cf090c24384671a39121e013840d07ce40a40f788c888cf0174065840d00823fdc20e83f709123c942d9802707ce165c1218d5109aa159c6fc87810ef23c143fa838b0bfa355c20a91fa888313540a68567240d03b60768018871711043fa87f70a8240cca2843039caa0bbc81c8cf085df17644359108841b017c47b41a5848234e2041c6610c8d01766978d53034a083402e8e150106302202ec20d034a354c02e846705de0c0c1c591c086072e8425d825d04c63df4605405d841a06946a9805d019212fa02ecd53041a069402e809301f6011c22583b31c322fc4121801d203612bc10e84071fa639ec85790bb1bea1e042b0839104ba002c36a87691f0653a4843876102d2362c24391df0a4e3832106c20d1ac509ae019803506de09aa106c1a51aa6017410693150605146e7708e3e860734f4120842f049e3d8ca75813d02b60c0c203840b13190c0e60091c908160c0a28cc131003108366a981a5005a083406485190816446c4728407180234f40a892c10f021dfc7828e6b07bf06e457083458b2e29ca106cd53034a01741a28a63193229845c4858b0816011c225923714920874203845d092e25a4975820d1dfa3dca1a2c02d1aa60f340d2805d04860d14205911b008e112c69e83df181a300422e86d30bb2302a1a2c3ff080e3fa46068c01008e112c22e83451815121e22580470d62174c25290d488e7112c02385ed105211747ac8fcb1fb10f7e10e801d095e3b84a3483df07c9117641482851ae63d9438490a90671069602e920903490c36120824f119106966b1830d1aa60174012840f04f63b3410a8229034a31ec1d9859f080212ec4f3825d04c6506c2f68c96834b103c72c8b3f1c3233a43ee8e17089217b43bb8289034a4a6a186c05d2412009c6a9805d061a38d41798c95286e09ec1108229042a3fe47158cfd05aa38cc17a90e9047a4a440a88d3c861b009ca1b845d04f608841148ff9004e41242398a5f1932323416a8c9705ea43a411e830d0dc234f2239c229042a3fe43ee848708e638b2243c02720923fe416a8e2f08e734f40a88a6888bb50dc0138c231a0209ec1148ff919ea2a3416a8cff068b17643698d3c867b43a417ac4250b263c9216ac411089217b43bb82891e4a069617a8f2c80bb01746b1408381f6007c8208cfc80bb0b546a9805d034a020c23380cd00524de4177840111ca167c19e933308ba23dc00f87fd098613042548c010fca221448188f308e60d12177cce917e248a412e82631efa385a0d2cdaf01f6332425d825d04c63df46e5408385aa008c02e8d5303520bbc19e838b1a7a0e742438401081e23944e780831f4206944ab4487849e02441a6c1970632253a19ec5711c1a33d425d825d04c63df424342ef867a0e2c69e82ef073a161470c83c10802103c4e7433d867a1004207824f0716263219ecce9067a38320d4c0231ca501766a982d5023210bc1a6805d1b9a2c145ea840b043a101c71f924b11ca25a434c847b019a212c923902d089648dc2d384a5059101766a982d5069a146c0668d3d073a23741e08fa1116601740d48c4b1109017669e839d11ba3a1c47b840b0eaa38fc472890303de017228dcd5305aa0d3401581190a3615c488d8d5a8a3710bc205844b008e4ce471f924b246e2b242d385af0942129c13c89e50592101c606434d885e046420892651c7e11ec2cb834d16022c14a238cc90ada168c6e5434d882238fc2cb926508f610bc7fc8119288e146c2b88b5f16b633d42b6834d0b470e2c513456da05a010434c90170a9f375429e451b8716146a29ec041094e11a4720945a8a37511c02084111c7e165c932846f1ff2262c1a69017094e263c0f7945a86ff1284253891285ab358c6a982d506fe033c25fc4bf18f60ecc9c28b88897f090c72c8bf1257a39ec9b68ce886ff0b546a9837f18f612ce2009485081e23921bfcd5305aa39646a442d59aa60b54067837f0a3212cc20588e5080e2e842e58c0a8967090c205844b239a29242598e7117aa302c16c843d260230021bfcd5305aa033c28c8243097e0dfc20588e5080e2e8421f93011fd2300228ccb8909fb102c97244bf85aa4e42259c243043a101c73d9105215d12bea6d901a86ff332495e8bd485ab354c1bf8ff9095e3174646941f05a912be7fc8d5b1e4e3fe46ad824300e21f4c22d938326021ff40038dcb0ef63bac27e9088890f372c2b88e2c86ff354c0138ff90082104408c82cd0892405c1fa8491090e032c833942b239612cc253836b1fee3bfc02f8421205a1c241bf875e890f354c08c830b8082104480b8497092211241fa830b0906129c7c7945b1f964dc2185c41108920fd41668ff708420c2c7e5808088cf03ec6a443f988ca0f8682c869d090d0ece63d80fb18450e2e1208d3c8707098c3f5434d99fe38b419ec43f05a90bbe127899285ab2d8469e42c9a3b212843ac86cb069a10a2137c5d904c6111488787dd0b7e18b2112c78f0939)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9048b0895900c20f7a143c40b249611ec71f85af085e15841278f6320763a1ca7581cd0bc20b147c8902d1fea3e6c8258fbb1eae0ccc16b82e90515035e07f828705461214023844b00564e2c99c842f1df2093c7438091003212b405284690b4e3e6c1fe85bb01ae18fc78e42a3810603fc143842f05460f74205858d132e2792151c3dd00bd0a1e07f808300ba02d474c92811d3610bc47b856307ba102c9728c0681ff0a1c206804105de03fc013808300ba0c0c18590f92236032c013859505450c2e013911b06160904639430b88762aac244859518b6116c3fd88050f5a1ff47758a5d14b2103452485b3023201341e6830b0cf6262c1c59283273219fc2cc84db09b214ec37281db1f190c0e2068041004e158c1bd830285470a8c1b5437b89aa158c206811908762aac52484890b6649e440187fb1e361fd41c5856d04ba08441bd8241294631d21bdc40d14922aac14d821528b6129c2ae830b21050bbe12180ff050e010420682ef019643e48148487119207bc25382d51f150bbe143840d010603fc02e8aab09120bbc21d837b08b61ff43bd8243297601f21bdc56b1ff2347a177ca490b66090c038843b0ac61354980927927061ff440187fb000e1dec9028f1b0fea0e2c96085dd0a7e4c2c2b6837b04ba1f6438240ff80ba020c14382ef01fd0b5620e83f681ff50dc013827b044208a423280ff047a090471d833d05aa350a07fc0270876116c4018f1b04f608a410a8ff9286e01341e6829b01fe296c649949d04c60b5433d40ff804e10ec22d88031e3609ec10a829b04ba0a842d1846f01fe45822d1cff71dfe1084a0d4465804e09ec11482211ff250dc21d856314b6324c232823d05aa0cf2232d437079a52740398ff914b6009c13d821505aa32442ec876504c6003414d91630f7614cc3f842ef8486009c21d827b042a0bbc22d87fd10061dec78d807d054203fe0878ff901fe162c34f40ff9326244c0f781eb13ea26cc34380fe85df158c7fc8d611442009c13d8229042a50dc7fc82d505de1f746af42ef9ff232b2143c08300ba0a1c23280cf05de13f45c742ef819e21a4435843b081613f45be856b06c623dc3fe87fb0b0a1fd45c384d505de48149548b8d0bae2ddc2248173244d16562b58f768b1f00749c1446580ba020c14380cf08162394205843b1fd2101c204845b0ffa2ed43bd824308764c049608bcc8813158ca80428781060a1c02e8409005a446c64992790ffa3d8426a840b171e101c10e887711ca21e44b4936308ca03240f78f4f193d1026041828700ba2ef421d84088adb48dc8a88f8288cb157443c887713ce11bc99585f50a0d0a1e02e8287010511761218f391bfa01f2220d4c100f910261218ad4850f0a1c064802d2236102c472858b11ee158c2038bb487bf101c5cf4287805a102c5248287246d0f76205802d07ca0f8c2d78208850f125c9c5844b2672162c1ee94e904223cbc1c686b71dfa037c1438818871b1d841c6875e87bb011ca83433b8082119400c43358c1e1342181c0cb21f223dc151c4b9239610747fb40818d6e0202041c0831aa9080e217824f1eb253ac2f040838882080c041842f2779020e0418bb3040634e40d280830546388437d86e1049e266a164c42f049e3d8c0ea8e86854710bc016840b1c7e492c2d7847b04122acc10e8e3f0b5e0694217824f29d6257c2f082ed1f223e6c8744209a6724e2c1644203a356020c69c824104062e145fb8151054601f2101c05d0882020c69c8241005a08741818a551916320c37083350192307c46488bf120a110c0188f6f25d607ac0f7904d1912097422485ed05e23d04101864704121b2474a873f1d0a47140f44335843a00b42059237008e112c69c8c830482117400c8c8908d24e6ca74883b04ba41aa181c05d0882020c10e8d39048200b40388fd3003a406c73d83910ef21df412e8e551ca21dd419a8e21169e2d3419d80c919e2232445f8303088600c480f92eb109607ac0f78e1f00a205a422485ed04064f5219dcd390896011c7c194e9210e05a42ca89af1b22248c48d811b03d60cea19ad01b05471dfc73587811e0a102c0a883de839f05449448ee88107110408794371ff2104401381cf0906163c162804104f6020c33a8777044208a42d38f8b083a0fdc5648081003211a47c083351a7207ac1988fdb134e26e44db82a30b8e273a041c1a5004e110413d80410822043c0e7858f058a0f747c5841d08423cac7928279105e01041fb849704524dc438a808287bb1044162847b004e01341e683dd03e607bc4c0898d209210242b687ef261221449e19219094a266219ac2d70409073e2208411004e0f8c20e804107ee124413d8eff1e4a4c241fa90490842043c0f78e41039e40b423483350471163e2c58d588883168c2e984408593112c023923714922b2425084a70b1e0b2476145d38816492c71f842f00562b8c241840b2672112c023938b246e292456484a70b1e09e41648d588b9706e469c45c9885e3e2c74381ef2051170e2178ff708f610347c594550ad9168e220842f1fee10347c586990082168c2e1945b094e4f0c80b80e32105170e220842f1f161034020947b088210bc7c5840d1fee11eca2394550d5e08842b6833c8b4710bc7fb847b081a3e2c34c804128aa00ac2d1945b0216129c9e190170032) (ReplayFast.packedGroup 6 0x694012924302b2065c18d8faf08cd0c0e01294850082103c0348d39048223240f793868207040c036830301f60fa49ef8c1e87d34f7c1c5d44d17090c0e010824300f61df43f38fa282073564036810301f6167c7f58c1f04862a245438589109e0f641ff802508de043c13d84c903823cda081c05d00da009422180730b123fac1e3810f081e09ec162810314aa167c0e08c4909ba35bc20780411fd634e41208469202e1f3464441c1844216240ab84e902f24dc4797817d1d91040e012827b0b12090c081899303de167c4fa4103834213d42bb88271056213412182150042496c3c08f1b0536097c15087691e0a1f7469c83990b3e39bc0fc85db292e16d42e7406d80c201b46a5806d1aba03ec036805d020607041818cb10ac60dec0b9917d17710deea7e8bd6860701b4a5381c100ba040c036840f087648743fd8d23232a11242b18d69051725c493641c1820603ec03681c1196253f45dc41c1a4120174081806d004a01342b1843b021e103ca3e827b042a100490e81cb121e1ff42c581dd03921dec64e89cf12ae4b043ca41039aaa01b6030805d00da040c14581c106f636b46ba830308760d8c3fd8e550716339c7f08e1110063c6c4c585972726085439d8df6871751c40b98e11256a026a1bdc24f0716339c05a837a8717093c1c58bef0062101c91490f125190e2e05f837b91920c0e1208df683830a2c081806100da01740e0837b060603347f0843b24f21ff4775838b24f21ffc3ba87fb09aa247c5f28dfb00ab087402a438b84822dfc9cd8db286f70dec059830286f710ec1bd8cc516c233721bdd2790ff613542b1843b06f617b4224922702e6346a0e0c05d02060a2c036838b00ba01842b183e9016a3a4447b81c101110fa612792790ffe1dd43fd8e550ac60fa4003800d10d621c443e81dd10e60a443a38f5d17350fa693c87ff0eea1fec26a83e91736101c10e846519da01562ec800900060152232d27910063c6c7be825d0536090466e43e9849e49e43fd8e5509aa202c2eb823504ba1d1c0188bb0875f1e6412e9228871702fc181c86b06050dee28892311b650a2e081805d00da03ec145837b195a10ec93584bb00020974131945f1efa37121bdc28b01f6040c02e806d241210ec1bd8f4d173d0dee5da8375803e0cbc2018ac322e90c0e434932b049e0224464813d0bf24fc2145c103051601b402e843b0ac603ec18184c517210c0e1e392790ff61354181430d84ba12ea145c10300ba01b407d8061051610ec93c92b709aa1fec1868ca7066710eca3c430d878e330c181c4bb1d5a202a145c0bf0ac623dc2c5927505150bbe37d8904820701846a280fb1956040ca268bb2820701840818d44844b0f1c11242d79efa0a0c1444225844a51c2081c1031aa10a2e2cf88ff120a3e041d7410380ba03ec0818cab1a7212fc68e410380da02fc1868d3880db0bbc16b80fb051601b40818c2109660094207827b0b3e100425d89e704ba098ca0d85ed1921040e14582d701f601b402e84b3004a040c11e8303081e09ec11090e9084a164c94d4303881e112493c88030ed2158c0128041253616cc2cf84010ba223944f2821527a1040e0d0927910061da478d87fd1dd60094026843b081e043c13d82150542167c20083750372244408185d485df0b5c72c806c85af0184619828b00da017403084371a8e090c038843b0ac6135493c930127061ff400380030ef642242eb92c105ae35342248ca9148a09743238d6f04763d64098881685af04846d3428b80da017414580fb20ca396416b8b87289a308216bc56324f21ff43f282a308761314200906116ee17ac5be42a38ac610ec47b858b098a2e3a145c06d00c2017414580c90546320463c8c1d1706158c01888f728be162c62b42a385462fbc95e8ce6854710ec2b1927927061ff400e877b25822f92145c06d00ba10ec0308437051631e41518c5716c231c2151d2790ffe1dd43fd84d5170611cc63f85d90012000c7ae428b80ba01b421d8061086e0a2c1518d750b1e2fba151c2430876158c9809383003a2f3a145c24308760a2c56a8bee851701c421d856309aa4e0c003801d211211cc5f9408385161442036c08300c201746a280fb05ae521461a802504861e143c08f0505462d3c5a68db719e205cc4278f5311660ffc0368e1e85af30d402082430f0a1e0478282a31c422d3c5a6884f0b3e3d4c1ff81f91c3e0b3480b86d505ad0a8e12187850f023c142cf85ca810701846a28bb325da30d2030c2ef00c200ac88d82a280c30bbc015911b00ba020c030830305de102c9258e3f0d3200ac2178333041235aa199c2f5249611bc71f80cd1d323a1c47288f7027a07bc25c9161117e22140278c0286070184041830300b90c2e205924b1c7e1a6423d8f8f085e3e448da902c860735ac2c5840b1aba158c4f2840717710bbe8d582ee85eb158c2b58dc285df020c030805d187635742b1843b08b61ff43bd92c11a7d0b5e24b915a81ff101c205858b13c9018607f802b223603fc03082a3885e3fdc7c586990b9202fc6b78f63049e058407181271f7617b417a40038006001c995428b9d9614ec8a240d78482289a030c0ff01ae2b8c07f842f277a03fc06b808300c20172143c1b907d23f5a030c42f0816492c2378287049e3d8c1648e8729d6264c09e81bd13ca)) (q (ReplayFast.packedGroup 6 0x378c6338d9d09aa3b1c2b381ce808703ec00b8d3500ba34ac03080431a4e01b460c8c691886158ca6e8813247901b621d8f4480cb3b1c26a8563039d018602e80171a56419403082a318d1018621d8d271d8e430c0308be0808734ac1e6843701f6349c23b804300ca253466a94811831019603983c71a4e010c03285d926564d6463440659bde31bc030c6e1098d010e2f68449200e1d1427884f30082162c087840f0eee405c16682c7092e3cbc35a8f7f066a1d8201bc6e127e1005e03080371a96010c0328061006e040c02e806d002e0204547809d01a236d46c78d430ad646941b140d1826a0d8c3fe879b01e204f40238029003203444048d0a81e310cc1b188050f5a1fec3fa856b267210ec2c280f110f6112c0238f9d09a604740dd8dfb225e363209acd0509ba01d46d38241008e00a47f0824f003236cc4388469165e4d8a078c58501e1027600b936b00d90206066936b02f9010e03693df002f0174030803700ca040c00b80cf18fa010c0408c5718e20d8c1ce831b23990206435843b010243b403e83ff0ef61ff41b18bcf008e292400e8f150b6614c46d940819192473412e822f11ae0c0c3c0877b1e361ff414e8363067e369a021c04318ae2e0c2338c1c80870c0c09a877b0ad61ff45e792b31989005e081805d0876019401b806118fa005c5fa8c81003a541485d4017802e018401b831102060174032806d0b1202045c18c4700ea13741698c7f013a011c225908704fa0a0463f8a4f14a604440f1908b03a206fc02141e397063bf4203821d10de4d8a04ec617013906ee43e9088813b311c26e807510da101c9b1408180da005c03080370622040c02e80650b1231f421d82d3013a04f4876807d07fe1e0478d884101023a448e68a49037609742d9888505361fac1f5408187fe4ce40e881bd089629247c185b304220e3412e82810fd62d1c040409d85a601c42c48c7d0876185c22e90ed113e248c3bc83ff03c6245c04e81c7014224dc4938293123607b4234923683c724fc43685332436101c5f94017862200dc03680611a9e1f7c00b84e902ae05e499886bd0b124ce40bd8337066235cc390844b1d6e0edc3f081e28623019401b806102060c44619426f908209ba188cbb1257a32a2169c285197e20a2032c06d00ca10cc9a5806d00ca3fac219810300ba00dc03082d3032e0c64188836322aa20143d6856b29a63e3466e43119b4e0904127894e85a701b49b58064821b4dc408640658206017401b806100ca10ec169845b0ffa1dec61983039a36069653a8d3682734dc418841358876116c3fd8e552706000468d90f5195101960308037020601b402e812118fa019409a843b08b61fec72a87fd0f361dec6b78139183a311c86e84dd02ea0974131936f18fd04e630b807c826b01942b08025008235bc087840f28fa09ec11482210c2e11a41ae84c907ee4f0c3478479083a108c09a90170a3e16ec76780db03a61d7433782f70e4104d62b08135027224bc29441358082103c76d406588760194181845b0ff639549c18001195204d47308d4c80cb13a40ab81790d7a00942b08d6f081e043ca3e827b034a0b1403282b086070c0c64041358bda00942248d6f081e4a6c0d2947d04f604d415842d38ad6346a0e0d1450a7614420bec197063222ca081c061006e351207ed23f0ef248ba01bc0fb02fa32c401b80fd020605f402e8bb9080600c4a31837a81fb040c0be803700ba01b421d93df295a53f45c5403782fa03ec658805d00da040c0be82f3006e10ec07e8dd10ad605cc145921d1c721fec2248e55245a09742f68fd51e8103f607d84b30b0a10cc2328f62806f35ac21d8589004a0134087840f28fa09ec162822903820b4c1d88401243a072c3fd8e55012e451401b8acb16e624444ab81c70ea2273c4d0830f06de03f412f8e5a876305d468942d3881e162408782c500821ddc80b828909220ec4169446582b21a240cb89590ad6348a1d4c56b05150b4e4c382d282fb01b40be8433075200a49ef93aa87d32e540b68b9287a3098c25d43a981f60ea465a83a9020605f4036805d01f60f442b58585081e072a1e8cfeb19450ea61e8805d00da03ec0be83a91a850f4602e806d020605f47f585850876167c200921d24d61ff43fd80010fca39541e8809708de418c34443a98482093c0118feb0122065c344894e82fb040c02e80fb00da05f472c83a907d230a21d4c05d020605f41d48e5900da11945c78c6308cf00c4a2f446581f616141b5856b289a2df21f4cc170ad616141b543a9820612cc0bec10302fa03ec72c8c1487170094207827b0b3e10049c0898c82fb05f4081805d08760c96182926a82fb040c02e817d064a090c1208c30864b009472c8041081e09ec10a838b0536098c1928c3c871710ec78d8803243905f6081805d087605f4036431b84ba4b1a0bec0250606350c61f947d021e161c0ab84e902f21af4012802128d20ffc16282b102d205f41d49371005e01aa158c10f0b0e055c0378f711d920ac48ae43039ade07de20781a5821e161c35e82c50382457209cc93f127a14d44a541039aaa03ec6558103060640340368139086627fa09cc1a500ba040c18180fb063605cc8068443071647a4782859f1166232447f86031a723e840fb8138863751345e8430380ba01b4081830301f6) (ReplayFast.packedGroup 6 0x1ff21aec58120010d6e72a87fb14f50a8e20382a28687054419a433f9daa1fea19ec6e11be90c46619833f06220cf45d84311a97e0ca4810877b0ffa3384188433f86360cfc5d8843d07950cfe19f8e5d179d0cfe18d833d86520cd674490208643462c3bd8d70863733846a6431197e64acc676420d83961634106430ba736098c41d87bf1f8508be0c7902b045e1e8209dc14f0ace04ea183c23f0482321a01fd0e3004a00fc0b0413b82e604eca3843038c0617fc2cb84171eda0f9a096c5631b01043605f812d021a426432b42d585b63d02163c44722410af60a8823f00fa1e043bf8f051cd605440dc87e915c10ac66b7833108d10a268a08df084434e8485d8121887a336a05fc121017d074621d81d0821b04b4207810c83ef08fc1218d3e821b11246b780410356405c94d80ef0c6e3d040868331064104360208449138e009408640bf817e04b40128220817f02fc09681cb1ade07dc1904221841e195a105c8490415034619b8238817f034405f8023213e04b40688657017e0882068c12101a104c621f927909aa14443fd40d1826203441448131825a00f421b8449081e2aec94d86371ade3d647a0813108d107b612181ed00f50a4e72c94ac8513195c0964229847e215a110c8ef1efa022414181551f8e198c33785b10959072e32e803d0cb505be11f8b5c825b072c84c81cb02de04b486c81cb007a00940b787232032393c128858101ea0e240fe835b1086029a0e5c1cb044234c20e5c1cb1ff205bc11481cb04420a247de8c3a851350dc658802704f608548a0827d087e116c4018f1b1a7e08fc78b427d8ade15a471542299aaa08860e58fbd03963fe40e5802728fa05bc0e582212282077c11486d91a5908a6391802704f6010437d8d27052627ec0ee822903de07cc4bf422182de088436d86d91a7508a6208802707ce3a9425082d4844305bc0e58723021e08842a686b928b508860b781cb08221c8c37d89ed04fa50dc0138a09056208f41208ec71c7631cc2b785c104f627ec502822904420cf4094863d05120a0c11a42b18e461bec20889ed0b8e280401382bd133509f60b787231a721b6c1cf827c85472fa47ad841710661152148c43f0876308a0e5d209039507e639185c505dd072e0e58d31039634a40e58c2f03f205bc9ac8021080241843f387ff060e450459c41cb839607e40b780250522450413d8e15042a10ec2b4845b10063c6c69f8c7d1e2d0a460e58c3b039615440fc8cb11e7a18ca0ecc2630749072e0e58c7d03f205bc0ec8c71228231ec21d856908b6200c0128f1b04f6085478b41d983960764148812119b90a460ec81f9039631f40b7839f004a4504207827b1d9a085467482a1087615a478841d9839634dc0fc843f039631f40b78723073e00948a0840f28fa09ec10a82a10f763c6c3bd880323d248bc22d816903b215a41588d8a839715440fc816f0e460a8c1208ec7183600948a0840f28fa14e420084bb03960a441a142a3871607e669581f91fd60a8c70e816f0e4634e436e8feb0df602fc48242a383f202fc0b78feb0e4634e437d93b283f3355461a816f1a721b6c0fc8d4484fb1bec289827d12090a4e4a481d513f509f6515894884df10fc8794211aa0e0fda0fcc59f03f105be8a0816e83db09bc3c041e38fe646dc0df852116e1075e3268f8e82df00dc0b780bf1431074621f940082df05bc2078037105a0eb20b7c03702de1bcc0eb416f807a05bc2078041089602e48e68e91149248dc0bd8a9d04fa19b498f8165215505be01e80d1804a054c13d409d90264d9a02ecde70ad64c840688dde806f005c698805d006e05bc00b8d35085e0f7202ec03702de0174032c02b2235017600b8d2d002e32940b7803700ba005c07e8065013a017400b8aa3153e074204ec1e3019a02720f1c19f0816492c2378e3f0b2e2bbc2e18da5023b262c08e916083a300e4693416f802e34a407d805d002e03f46958d17026b0ccc65240ffa32a22aa01cc4430ace1354931803910261764a29403982e61354931814f1026206c72a87f528a61eb487a816f0136150c2ee81b50072475c1bc839a81fb00dc00b8d3500ba03fc07e411d847a480207fc02b085e34ac23b8fbd01fe446c2058be1164238fc925847b0906082466a8103a45209747fa40ff9a5611dc2b180ff0056102c925842f1c7e120c1048fbd172e01cc511856309aa162c0dd830b17c503f607e805d002e34d401b8d2b08ee040c09a8b151bb6056c0e880b5239a09f408e41d197ba33440ad83ae826b34ac09a817d88763d3209ad3df17c1040e02e801701fa040c695411d816a3a448558f08820734a42b1843b098a2eb207ed209006d03c6a7a8c1881a305cc8be409d88164b945e54003829a15ac21d9301264e4fc42fc80028103167c98c4065802e34aa01bc01700ba00dc04080651a5646ac21d8c6517ba3b1c56a4081a79a0192036c6ad07f501966958c2f1a4e01946964037802e017407d80371a5601b4030cc530666306201bc01700ba00dc0368c2e8087100c15f403780ba005c6338ec71a6a00dc3c2877d0fce010c71e8bde8087349c07d8cd318ce03f46bc81571d8e162402087850f023c1458d84770b3e213c7a983d907fe37a423790170a4e12443bb92ba806f005c02e804300c2349c0368c5318d2053c01b40619a4e))) (q (q (ReplayFast.packedGroup 6 0x62a23cc479090a2e645d08b931746127e370814927e1121623c903f25ee10f427a845b0ffa1fec7b0848522ca30ac5e68487a47a3412242d2f7239213d4284850b08de492c1ff8a170dc200245e6945f1a7911e69ee92f7087a116c3fe8f61175e2edc5d5926317710d0e0b9834306f511ce3bc802f24210fa634483e887ef158c5db43d988ee11cc5bc83f70c4e0fec1ec4473818e13d40ed816708f211cc1fbc3f7177111ce44f84f50ca218e444d8a1b08e511e627a81db018e059c5be85711136227c5c08a1309ea11cc5c586e111461d3437d4473885a1944281858c87ef52045d743d989ea53045db916108de423a1d8c5e7280d0d0e76c922c86230fd41a1411581aa0c4408a901501aa0c441d88114876f10b492943b1887a13d41d885d90792102c9718a4907b239740ed83b724da5084236801d1e510ede3fe87fb0ef60eda1ecc5b31f0609743f58841100629ea1dbc16909ea408481287e31a0a4fc49a743b189ea397420592e3246e12240ed93d902d20ec453d87fd0ff61dec3fa902106ee32521d8c44b06350d0e21685a9076d0c6e553812f287504561a1903f022a00ac21784f502c2445a08ac47706860454015842f222e04f4205924b063611bc8b08cae86f3102c1ec91fe822b11dc1a18379207e102c925846f1c7e165c018802b085e10f427a9117027a05848b083b10ae24ab43fe87fb1ec23bac72a8f4b227e025c69e81151a850ec6217802b08ca084c582922904ba126a1bcc40b2496120c2378e3f085e00ac232903f006213d488b813d02c211741bc912304262da480e4379960e40721a2c5e7088e1784863434386860d1208ac16902290d16063840b09ea076c0b383b0868711dc1a18345003a3ca4313840b07f634f400e92791e5201c42ec824907ee0de46a1434588e6306c37085d90c4e101c20583fb184646bc3fe8f611dd6141c1a285fa88e711e45259229005a11ca23cc0730bb2189c27a86e108160fec124847924f24fc41fb83790d3d11e60168a6308e648a21a1c343182a41bc23c445d849a179c01685ad20321174a244479806210f45338a7b0ff600b472a809908e70974808849b0842119620592d688bb0a9c8054343881639141a18d3e87f7102c22391ff0926160482183f50026012c84185bb07ca19bc20f90010aaa062438d939d02223a721bcc58b080e0de21fbc80310821ff47758f610bb2439c8a48ffb08de165c12e914e876f4344893431181aa0c4472e8ce1076e34949718d6523161dec3fe840725c10fae36c93f087c3158c21d87790ef61fd43fe94d50ad90ede80a8c3c86ef10ec2b1930a8623035418883b7275a338456583e1005a00c421f840b080e11643fd8e55012e05a41f58c970b0247fc821837720010fae1f08407087e11643fd8e5524520974535900518a2092411a849b084e11ec1f543e183420cfe20380dd067e158c26a91c286ef012c8418a6481cf350c0738d3c84d3101c00e843f0ade3b5c3b94219889a0f8420583f481bb0074018843f080e4acc91487fd0ff646fc8ba877b1caa0864578809706ee037413443eb892235b21bcc563235e21d41bc41cf848a073a1f0c40b059a11242c0849320861c5c2db81110e264b6a1dbc311076e338456583e118c22c3419fc01d006210fc20392b325260cfc8df43e1887e0f2c61e43b786223384613832119990ec62038896862340fc1888477076e25446928951087e101c22c87fb1caa4014224840b07ea0ec469043dd881647fc71f83d9a086012c84143b7994615c49e587fd1ec253e49b343b188160ebe9258e3f085e410c89e9138874b38fc89c924a862311dc18883a51a2a00f468943a5874a34941d6c03d1a450e961d283ad081639146b443ad807a00c420394630426358a1d2ccb3073700f4658438b999600f4666431186220e2c914825d071b3df46924311862241446a0438ba0a2333218dc4ef088e0fd489543118ae24f2c3fe8f611dd61dba109c42f0317102c22384931c7e492c1fa85af08f6084a06acbb106360c4406a90150316471c6a5418ba846062c68581491a6d062ea11818b006201cc2ec80c3087a13d401482551d0610848088a9b04ba19c4331874707c212b43c38e550b2e3bac3fd85fb24da13dc27f8866831732ec66e84d70dc23f949f88cef19d2030c74188ef083e062a06ac311202a03521b6c44b008e125c2498f68838b096421a896c81ab035468d418b902e183206ac47706220c6c06a8ca912a2342a06ad01501a9039627790e481ab035431380e51b623a3c871843500522bcc80c8e4f055a0a9409394751eae00641f780df0389039606a843d0c4e4ab43fd8e5501ca062c018874704ba40646a5418b99d63a3c72790190bce00a4093812b04da0ab4152836d003243948418f5707de037c4b940e5887a4ab43fd8e5501ca00c49fe874681cb438c67540d5a02a10f406a83af01ca09742f9824b07162bcc7bd82330316499c2f781271c2616c434d8f568717097421e8571255a1ff47b08eeb155e34dc7a585970317092c014823324ce049c00c804925464e4a072c031071503565428cc519ba00a412a8571255a053c37087fd27e23d847758ce91e96165c933900b2546062c06a80e5093d0e2e21e91bd0e8e0ffc3c68e5510821fec3f592ad24f216cc8218dae86f71354a294379a40a) (ReplayFast.packedGroup 6 0x44ec36142139fe610fc0ca831906b6407a0cac433088e124c27192030ed60784214885d071e52440ca82fb0b25040e2ec878d1caa21043fd862b0c5a49b4380825d0ac239fc11a406f8056446c656903f00de00c4015911b0206517c1098d5a820710bc01584652236102c57f810280df00ac88d8d5f207e102c217802b08ca446c203922900de097457f8ff480df46c43fd8e55006246f4231825d15be126a024cce1009e01240378c33056e353415d907d066904be22593d9154e04bc73443778862112c27184810ed6078492c842921a2064c92b871a866b0cd421e801d06ee0f2470a8d3f06f315ac0a5932686ef36c46d3824515a90cd621e8047265a1dac22c818f0ffa1dec76890208577211c30b8334856f384421e92af0ffa1dec8108e5d1b5a052c6fb42b58de619441d8406f8092013c619806f018e32a419e8d4d087a00746d6840714f645d456a87fd0ff6085411e877b1caa4084480813d04ba406480882bb056e108421387570ca507862bc92a681ab05a43b5406f8092353423b804f00920354619806f1952161c12b8e89204204f4350837700b6101c029c031087a00748d891bf00a61fec07c82b51caa44040f043779352185a037c407195246c43fe877b20421fec72a801d087a00c48ba82151202025c12e8169087a42ec11e90110bde0db400a806f0c2d0db69ab900a868b0e4495040d59866339c708843f15aa29ec3fd8e551202097480c8e0f048a37da024c0d500910d0e21e91a081db10f499340d5a5c600b4023827127b239740768a768093012406a433d880e012e9eb91ba809311dc0168447081647fc82183f5009601241bc85932016408c80843219dbe3092118c17f1ee1035602780d52356102c61b801d04620c8466f8cf919f620e2190cc370be6074419080c700be163432988f6864317cc3298407006200748de92932176097410a823d048a502429c89e4846330dc1188cdf19f209141ef9442846330dc0e88407003a11648df90bb0ffa1fec9eb80f9048a1dec72a8da91a7a408454883b90b1604f490f406d8d5e01b206ac0d5046211748d5801d19ee38ac6c38d97006205d41374231864230ec2b0842d049a179c61b847f04610c8622e8c4f184a32548028e550ff63d22118c3130bc2148a06ac1d101aa08c422e941314650a8e2ca8c8c8463117462f8c2508ce325206ac45d1ece459c64793ff1465013e06a804f175904b601684e5205a128c1f240fd8896063c2778f830abe097493d408b89161a4a027c04f01aa34a2027c0d509ea11dc0459339008e112c027840b25c6292491b8497092203f4096842f005638fc925902d0b5e2b242508dd5157e0062096c03d019e473431b812c81fb013c205923725c608c498a817b02d2122401e8d2701fa1ff440f837718d637c4a3f801d067a4aba118c685009d04a6637848b18d503f61d58d270ef63d848108c6b188631b42b1923c809f03f4027812883eb053c0a48d048253112c023840b246e0db4067802b0421013e97180fd09ea067c09481f50cae00dc391858d0816292491b8e3f24962794984837f009e25aa0fac44b025200ac870825320e24392094c0fd09ea033c09481bb8cae04b601b8723041904a622594e901fa033c27a819f0816292491b816703b60edc250889a81fb4c5407e812925c617cc32b80370e4615bc36c84f507561bec4fd9281129104a607e92e30896011c85485f30cae13d401b87230ade1b6442c86fb0896011c4fd81f5025103f68378d308117035407e8ca5064204b40668231085e00ac0dd808a846304b406683211a4e10bc015808b027a3a1c11e803d1a6243ac37084f5033e0a8a096c3cb08ee086409684f51a4e2784118412d807a11dc6bf8407025a417c80242318dc24fc4697412d843237c207ec0d501fa04b20ddc4f502c104b6571832081fb0354090832108ee06ec09680fd196e086403a8cd719b633642ec8657006e101c39186d90e0650fc4408ec510fd03f666c8cdb29d608f411880590cae03f2096c32129e632dc096834519ad04b66938149080e53e409641bb81aa0c841a183eb08ee086424f865700e635f412780371be237cc26b8e871e0615bc0ea81ba893f195c297824f006e3c0c09e909b1a0d0fae06a83cba8520c82118c155085e3f2411882d086870d0c3b8434584a60d121a1d4f306430d0c24f8c2f07960c8466043cb887e0f2c3138aeb067d0d0e24f84b306860fac31381a101b912ce61784d50ac600f425984b919b112ce2f684b28973073c69344b3803a158c21d8407235e3bc43fd823d1caa4bd411a449f81920c6c32b84fc87d711dc10c8cd6868711dc10c8c6a824310fc090431b805a40642d68251209608020c5c14f07d600e208ace550685035608a80d503164054670831a890f34141e48bc4890b2e2c1e48b7c8637035408a818b1776397418d83c917550c6e22593d906362ee223cd02d0b5e37520c5c18b25e10fee6708b8c843308641fd43d997162e2424f8b7a874b00bc8ff418b87b210f423b906f08f2062c81f83a50966121c1eb43a58ae2121450f840b208613b41d2448788b61ff47b08eeb090d0f5e9a18bcd07ae2efa259c4b31745121e3b7848689672f5c1eb8bc483170f64837818b08f112b6a788bae890b111c2b0863916da183420590430e160e920c5c42f08ee)) (q (ReplayFast.packedGroup 6 0x2baa076c403003e00f400881d70ac207a49cb8da501da011c9f58ac483af100c0ef81d703d304848c6923315da33043fd87ff00621e748c341d7803e100c9cb81d71b49077e201801f0ae23694576843d03ae330439e91e10a0247920ebc49322da0faa0a2c053185e014c0a28d3503ae077c024801f080609a46f5843b24661ff43f283d503d2099e1338d3484d3014c0a28d3503ae077c0d08049079a0b8419f923304d2128a19fc43f08762cea134c071003e100c1e683c708d648cc3fe877b0fca47841ea84fb0fe217dc9908b29164e09a218ac65925f2239499a84c1098612a42388903110a23cc070925f06290b860248053028a34d40eb8267879a00f4123c65b06bd07a62cf8dec83af014c61780530092075c0f48def007a1b7c6f6935919a907a658f8b1d0342100c21e91b110061fec4208e550612099c66a41d78b02014c0a28d35034201242b781d701f641940f492f883af15bc0248053007a075c09092330ffa1dec57889a91a0d075e024840300a634cc21e91b110062104184414580a630bc0298d270092075c0a2803d1a5a091c16ec43d087637ca0a2c14503ae160c0c384931352400478084ed04a22a6a123c151040f47843bd87fd260d05160eb8053009205142018d27040e335460c8cd702a25222103cd270342100c61780111a5a05448f0877b0e7a1ff48d78b22828b00f44d4814519aa306466d8cb902e105164d48d27080605141d5925d185d05166348d7b028a49720f4c6271a5a329454f833e83cb07941e581e883af012402980d581f634c400f87631949014e029901501a905f632886f3231e1614310933b12ea148c2c885e481ab014c83e80d482ef10f421d8e3681ab012402980d502ee100c0be8c3b1ac64b843fe877b282247820bec17d100e30e20bbc2e1100e007c41f80bd048d0356029824904e24f6411985f110a9014e0bb805301aa096421980291d060244092d019055a186206ac04901aa11e422e805281ab05dc029847709c610cc5038ff30329018e219815b1dee516434a857d09c611348db8b6d03ae1bda029c1770092100c06a8063158e00f40e8805305ba04941038ccd25c21ff43bd91e10296338a103c403158e049401e81d1003e0b2c98685970ffa200c861877b103a08f48f0918f040e4fbc6678cc30e060d82103c56b1ea1049601e8cc919fe4c343fe877b23c2052c69e405388062b1c01e81d10862007c029845923ca1ff4237877b23c2161c8cb892a80a7100c563803d03a206840088b110b0e081c092823d0862007c20182cb261a165c3fe931b2026145c029919880c7305406a82910092007c201803100c649ac58890b5192a518c62f406381aa0124031803105220eda190c4310569018e024817701aa007c148806319c249ac64d40638522007c9c78c9500c62c441658249189e407c8e783ec81ab05dc024840301aa3b7c56340d5876205dc1908177009210fc58880d5203d128e33587fc890b085c3b584930aa6280c08843b1890a012440383b119c2309a24dc4990cee3e3c3214485a71e012210fce2d007a38aa0bbc177202a087a154c64f0e1a15fc2aa8691084e3dfc1548f1288f3007c233ccaf0876121210fcce1043d0ec69c28048808710fc00f84030fce1f943ff93b90085087e1d88177009211e410f8cb303a2007c201849b094612cc3fe87e508ce0f52251c259086a007c20190df027a055465785632632165c2518ca0896746bc8bb8cc8843f087c65944a3878e48cc25187fc893f05548c0421f803e100c1e3843d093e126c21a82590052438c09e8ca30ae245dc3fe87ff088e124c16587750b2e128c85e8ca107fa3f242c9821f0401128e7b084d722a6453224fd1c7093710f400f8485a4d632c222ec45d009111e6024817708bb10fc1ba43b1809205dc16f801f076211741ba8cf90596119e2cb80291d1e179c4d1445d85be0dd467b43b19e9a0b7e21f843d19f1091e7008c5c82ef33840bb83b10092091c83e82de87d74c8c54b43df8926157a16fcd6905be100c21e918d05c3397469142dfa0fa38c472e8dc3261a1ff43bd94b323c1091e0bb83b120fa30ea0bbc04902ee091c6598403158e10fc16ecb1107d5081e21f83ed11f62b34103426787da081c47d4247987a05de21e83b10092007c20183c707be01c45638011261a0b2c2cd85a10ffa200c86191e50ef621048f0845d231a478c0a884710a0213ec3f885df048e1ec43d787d70f461ecc35186a505ba0b7c17091c302ee18c48be826688bb100c98687fb1caa2b1c65683eba0ea24021efc0490762305421e8031076e30ea1e5c16901f248ea1dbd075162202621d8c0490762201c9c78c911e9a507c96e8c611c7a3bd49e543b18092201c51e8f4c82130424622404f813e3a3a024c04f009234a2188c31104210e3e0458036800b10ac02385ed050a3c548d68d73019e00140e5874a809f46ac027437f84a212d219ac42f1ec6093ca3042fba56a48a2027c049009e34b20d6cd7b035a367c0b5876c832b04240ca404980922ec4024804f0dad0aee7af8c0a856f2ddc2428b8c80933384024406f805610bc224840b08ca38fc1fa84788093012480a806e842704449e4406f8092013c23b806f1a8e32a46a68ff30062084c0848d1b28be3522084c15909d246142198447092615e47e4810916da) (q (ReplayFast.packedGroup 6 0x4b52022c08100963fcc024804b008a02040218477233a092450985f3079a07843b588170312060c11993af254609b421085ef06da004c36340458102012c7f9804b0086012423b81d71716011456e41d79dbe020206ecdfd16f102060218baf0102012c021804901ba508c5da840103c640545c88ba9204e2eda06ec04b0102030c06e815502fe3cfc00a903c81bb010c06e8049009602045da9015177210040eb8b91087e07942b784550ffa3d8491e8ba883cb2eec2928bbc83c705245d441d7878e0fc45d4408181ba012c021804903ae02f404089a903c62b745bb8b8900e6158c26a8b8b078e42241fd41e3908e012a05ed37d170102060248043009603740eb80bd01023974025408188022b1c5bd8b771712020481341d7970e467460140bd817a4f3c200819b958e2dec1fd8ac717160f1c1f840bd817a10041e38ac717162dec5bb83f10102135c2238493171a24ec1548b8e81bb012c8e380dc824305c460240dd808601245bc803d29820372079cba51dce302a078cc011dce2e7a06ec1711775020645b814702922e0202ec17325c2099c456405380421bcc22c91d32175012e5d6804380a6012400f83cd01ba012c19f805d00920f3402980dd00960cfc0218d350102007c078926b02b610cc00f8403079a4c846f88569213a45f43fe81750fca35fc3c483d281e301241e6805301ba012c19f80430102007c93583cd067e34d46368df10ad211ac1e6833f080611643fd8e55047a0cbc2cb93211be2401454883ed1afe05a48d9404b80a6012406e808109c6012c0798433140e03ec07840f3810215e4024805301ba03ec0218d35009603cc0e5836b0aea33049ac8c5281e7100c1e68c6d2642368c21f93d70aea48ca025c08109c611dc2be804b089a2db4079843328b244f49e3842881e7014c02480dd01f6007c20180f308de479421f8ca481e7012406e805320ca0204271857d009611345b682170342010c23b849303c2072c50188f3090a23b40888843110a524c469404b810215f427180530086012406e80fb003e100c09091e508b211bc3fe94590ef609a48f0813d0a4e40042a581e08087014c02480dd003e0f34021804b067e0176935805c80c7195c01b404b8102014c02480dd01f6010c025843308ee138c2bd8063033611343f98f1f0e1a46dc5b680f308c212942f492b10eb61b0c1c08fcc83370124040805301ba03ec021804b01e311dc0ca40638102138c02584330af6148c37880530092037407d804308ee111c0cd8b6d1f59012e029804901ba03ec0218403079a012c19f80f108b2430c3fe877b00c6478202ecda300ba37c2025c0810502012a031cd271d8e052c6d1404b8092014c06e826901f6010c00f8403079a018c110804b1d8e368a0cdc44709c6126489984951eea066c2ab4063840e07a2021c72300a6012406e80fb0102007c20183cd08ee1624021815b00c60cfc01b91e508b20cbc23787fb0b2e418c8e891930a4e395437881d71fc62a9432b41d794fa2c948028ad080c703ec00f840308ee5164237806303ad010e04085890e46014c02480dd01f6007c20183cd20ca010c19f803723ca116423787fd0ef60b843a781e303ca306410390c285c3149c0f1c13d23c230ba021c04901ba014c832808103c611bc14092610fce1ffc07d840304d2214c09e80432362336a0f1c08100a603740f186570503124c78f41e380a6020402480dd0b1211dc0f186f10dd60a042268f1f0e1a272424d42818092014c04080dd09c6162407d801f08060f34090826908b208843fd90012262081a0f1c4e30b1203ec20185270a4604f421081e3024245c4134cc6f271e31b2103cc191d8e4c820f4cc192886336a0efcf0d062605761b8919681bb057406e803d00a601241e68d350cb602da0aec04900a600f406e82dd0102057419785970806007c8f2846f0de653b48b9415d80a600f406e82dd0102012420183cd02ba077c078820703d103c663580f118a5081e379803d003e100c22c91d30441077e01e83cd03d200f416e8c2f03be04f410342678296349a0efc01f0806162437992210a4d0576029803d01ba0b740408049003e100c0ef82672442161437984311b2a057411541df80a600f40ef8d3283d3091c69a41df80a6037404080490806077c69a91b1091634ba0efc03d05ba007c2019221089610c42c486f3141e011c273822b210e0a041a441d78242479206ecedf01010356809942e8103014c02480d501ba0204029804903ae067c201801f007a0b7491987fd0fca0f542cb8fec83af020422380e5010203b621a844701d906b62278047092615047c140eda4b2094c4c140dd80a634b406e808100a601241e680ed01f60cfc1ba8ca481db0374040805300924e7c65280ed1a0e05160aa90e281db536469740dd80a6012406a8053007a34cc024808124aa007c06e82cb15860fb206ec053194902060298c2f00a6051406e80491a5a007c20183cd01da00f419f918d1b4602046d040ed88060b748c68d1681bb014c0a280cf009203740298c2e81bb0f3406e80ed007a03ec21b8cd521d606b2076cd9f1bde03b419e8cd481db011c9f5930d21a635ea06ec01f080603b407d80dd0242075c8c685610afe0c5206ec0fb08060f3406e93e9029a43bc99040dd8c4e14bc06e8cc083af100c09081d7231a) (ReplayFast.packedGroup 6 0x206200916b1cdd0056022807509d2005402580430092020405e80c71a7a15ac5f5843d170200849f39326818f0124021804b002a011403a84e9010202f406380d501ba03c45c58333171103c602480430102012c00a804500ea13a405e80c701aa2b7206ec1d116ee2e84010837881ab024c15b8021029647843be87e701e2418460740c789d204bc86680dd01e62e345c48b8f02e6035406340f381ba03c460584df182503c60a5817081bb2ddc5d28301174d02f65be8bd917aa00845b28bd717b210f45e6812f219a2e545ed85690e060caa040c075008a005402580430092020406e8beb087a010c22380450096012476f81151a7e0ffc1e490430d661dac2498b990b6600bc0b482490179037604086811dbe037421f830501aa1dac0b48179158e09bc1ff92aa81bb2b745bb40d582962de2054c4311f92178c22381e1230a12043558b308103111c1e38b7d17b22f34010843d0d022e5476f8bd7158e176412283ff00f615e424984730d6501d602280150096010c024808100ea00f405480d5179a4d0c69e83331a7d035601e901501ba34145e180d51725037680a8433079a2eac0a080dd087e05ac22482730bda092c7ac823709a60cb408d871110020d8c78c845881bb189c93e40a980ea01148c8808080eb11dc024804300960054022808101522ebc03a8ba881ab0ccc5e240c78d263e4c4414075a02a10cc1258bab0282031c0be8075181603cc9a94075878e01d45dc80d5176d031e0a08b91176e426c5de40a988ee012c00a8045010240540ca40818102025e670804a8103005405480450096010c02483c708ee031c04080f10206025c06e8bbe81e32dec5be8b8d17122e2c03a80d589ba15ac8444097878e040c93b91e10ef61ff404b83631785025e56383cd16ce3c62040c4770092010c0258015008a02a406380d516f62df45c682b7171628f40b5808123621ff43fd87e51caa025c000906081ab020456340c79dbe031c0788bcc818f09340e88197018e03545bd8b7d17122ddc0a084dd02da15ac0c187a71162229c0da851d06ae22d206ad27723c21de40908163178e03545e14163a3c21de421880f316ce0c040be8c0c82432e546828ee717a902a6024920f015104567ee8b808153011400a804b008601240548093078e04bc15b810303322f1c6078c0b2472420421d856b0ef20ffc3fa8475246d040e0388bd9179a34145eb8bd5087a176426e90cb245d03c65df8b8101bb2d9c69e40d58ad610f40109277264d02a602280150096010c23b80a9179a2fac1e48d3f26720dda054c093008a005402580430092442c15b927723c21dec3fe804b0086024c00a82b7008a0124a06908101030ffc111404580862ed40258ce100862eec04080490086012c00a804517564054200843d22ee2e445dc81890ff9020602480430096005404080451756405421a85e71f922eec20080d517222edc08a87fa808b00540218049008a2f4c5c3802127ca47843be87e7015200f48308c0281532e1c5e993e50241011604080150096010c02483cd015201145e68b811732247c9f4404599c202a406e814f16f202a402240dd96fa0544022c401008902a690780a920fa09c404982b723f24f641f0818f18160f2460440a984e22df45e6815127b2063c0814081808600540258049010202a480a80dd0802066c50b80f125ee47240b186e10a1639ac400909d2805058e5e68bbf25b24d0a06ec0a904960372078cbd31782300407887fb25c102a60cd81630152060e063819711120fa45ea8bc302d62e82054c19b015209c420081828333121c1e48b671811060e049818319c20ada0c1d08123c2300c1f08c08815300f4553832d01520ffc9ec9237070e125c0cc410396fa2f541f091e0815302a43fe80d517a64b8460040d5a5ee46bc82a845681531dec3cd91e116f62e2455c8b7c8103010c00a804b009202040c18401015102f608180968153405450b80d519c2066c05e863901521b643b983d70ffa3d847f3923d0a162f1c20c84f881ab405429280d48337066c5f38bd302822f020cdc1f522ca2f3206ac3c70afe03546028b9f05be46c42ec844709261fec889921081ab03541e3843d23620fc43fe8b93031301cc27c418380960204125801501bb10d40e290ad055a3e7a06acba5178e4b645ec40bd97ce2f4c5e08c05173e301c1d0835281532f6c5d392d91791020600a804b00860124200808101522e1c5c58b7d03360f241fd40a9804242046018d3f178a2f5c26b8571234e0c7421e8c110a4a303a040cc41007a41f45d48045170e2ddc96c8b7c808b05c46028ba527d22f6200ac081008a13a4025804300920f347f98015017a2e0401e843117d6532c2c380d4802b0124021804b0102011423b8015080202a406e8ac7052205e61928b8a81bb02a40ab84e9007a435c12685e701a21c6480c805b24ce09b415582ad176e05e406e8bba82f3284c10940dd860a03740b8835511c62ef206ed3a117210116040804b1fe6012c0218049008a46745bc4045802a02040258043009210040228b8b16f610c406e82b5171d037601e8b8d171210ec2b484550ff61fd48fa8e5d16ed011606e8e5d04922b1c21885e706264b4c31140158102012c23b80451ed600540ab84e302f208c40bf83310afa3af412492a303fa402c34d87c11d76))))) (q (q (q (ReplayFast.packedGroup 6 0x4082008c0ed0152039407080e700a60054146843f0086025c008865717d6302c2cf8017048223f2076c0e101ca10cc021809709c6111c7ac8bba81cf112421985ed1eb2093c98785e081cb014c21f8325015103860728053015203841868f7c81cb025c0218bba81c3014c054804301c24d645c340e18152100400a8053087e010c22c87fd0ef63baca07859f03722e02054c01100862ee2029c011002a0a3407d8b910087007c02190410022007c0218053051a03ec23340538086111c0298403003e124c974859f043a00bc2de40538022014c021409781520054146801101f6025c5c840dd8d66410c01785b31cc2447c1c140a9802a0f4400880971771027e20492f71801025e021801110be4e3c029c28d294d0046029803d00222eea029c053013e005414692710896035404b409f80a6025c0ad843d086a179c12990e1130a3c3400d82391cea0e14858809f02ba11bc83c409f8626416a04bc011176a00540298097013e0a34938409f80a602a404b8401087a004422c87fb175e2edc5c894dd028a2ea204bc011002a02a406e84ad25ee49b440287ad2672014c04b8baf1f1a05a404f8e9081bb4e7c02940a980a6111c07280ed00a5025e0088baa80a7004401e805317d600f40088053171a005411f87850ef61ff404b8b2d1815025e01e801100a62e3404b8a370be612c41bb80e6812f00f40088053171a03745ec8015051a033c60291f9029a15c43bf877b0f561ff404b94c5036a06cc60983a301520d8c60540a98a5e124c2bf88f101c204042464097802a0a3406e803d0022014c5c68bd9180a47e43bd87fd019e05a474892231749014e06e8011012e014c5be80a9022a2e02054c01101ba014c5be80970be612c48d8836307fe02a45c44115802a20143d68edf171215ac145912f16ee0f3c5bd40a98152088a081d0a70c724fda073c6331749037601e80111776100400a801100a603745bb8263012e10c421e91b121e21fec0008e5523ca3b7c2378b8921ba52ac5bd40dd81e2025a029c097002a100421e828d00a6023c76f81cb01cd025e200801123621ff43bd8b7929824782047c0210451004606e8103012e0044021828d003e100c08a8121025e0f542cb84310bce094c0a0808f062505062f392e6825f100c01e85f30fce3a5c3ff838b25c233fa090c03d020604540e880dd0022007c201845923ca1ff423787e502b610c42f38253130a077ca0541159dbe004206ec103012e0372081c01101e3112c06ace4f203239a41c290b0812f010c21e832f0b2e004414685e706fd004606a809701e20044021843d10be0cbc2cb823d051a00f460a93930bce43a206ac0d52672013c00880bc81ab10f419785971fda03540088c3681ab10f419785971fda100c02191b1100a1eb4008828d01aa033c748816918624cdc61640d58806010c21e91b11006210478d8097002230c41848c392032097410e829f06aa0d5c368409781aa025c07840f3807a32ca078c03d01e210fc65940f181ba00f4197859719664e541f640dd8022010c00f803d2082309a06ac0970022010c201803d01aa03746488dff1b8a0e74078916709260874790856101e503c61ce840308b21ef440140dd81aa025c0088043003e100c01e80dd043a03c421d81031e0e15c43ff8f210eea0e541d1839d22d23d745998d3d0afe00d4019880f04b6124c4c84103807a010c04b80d500220374078843b043a100c6d58dcb1dba124c6e9857f01e745b497940f1843a007c201845926f6200c3ff8f1b0eea0a847ae8fdf06de00d4019830f01e249a46a040f1961a2c2475740dd8086100c63a8c61073a15c410e8f2081ab025c008939f017b00f461e40978086100c8d888031e3639cc80c407584a2393c80c90b31a123a8c1c289348023010c01e801100ea025c05e803d1dbe07448614097851a007c201803d087a46c442b832f0ffa08f42cb931b0dea179c11a8849262101d600880430be612c401e9339089601d404b823f06ee34f421d80dd01aa250a06ec23d0862007c201858708b247943fe846f2636404c8cb8427062503569948e6909d2362204bc01100ee010c1468097019e3cc204bc5f309624ce401e8377080628fc2378047089601dc14683cd2186025c1238176812f423411540758022010c146801f080646c442b87fd047a08fc98d86f30582122c76f8d3c8023010c01e801100ea025c05eccb3080610fc8dd83ed0ff60a3c9f94097880600f400f93a1196501d600f840310be215c11f8ca6802301dc021828d007a004406791cd1d2209740b48075012e184c810877f0ef61eac3fe80bd08da031e11f8e7a817b48cc21d91671a7a4a3c6e54097803e100c21e8857047e250c8c68d3a80eb01dc021828d0022033c8e6825d008e112c01e93eb09260ff431f91db0cde01d2008c043007a068404b80bd0022493ca6b40118022100c01e85f31a7a087c5b592c1047e08747e9877d215e0e641c98775006a00cc17193651fbd02f6023844b003e100c8d888570ffa200c3ff823f0ef63c6c3ba8d3d2042122c09e8d430b1602f40bd90a904ba08747ef8345053d02f620191b10ffa1dec6879020812f01dc021828d28ba061c12e89a9092606b41b484ed00eb2a6c11e8e7a8097063c7484045887e10ec5d040158096011403a80150866099200ac0970029) (ReplayFast.packedGroup 6 0x3954041404381fa002400a80110092010c2058e3f0b2e015402b8c05145a035c5f340578012004402480150ac628c46058b551a7901560048ba5174204745cf4043801201140088049051a00542f9845b10061fec4208e55008601546008c050382191202ac009002a004402481011a7a04c45f5404380122e945d08b9f0816047201acf5f000a002401a8b77087e28440088049002a2e1c021845b0ffa3d84775821916fa40bc5c040438012001401a8a110ae208645be403587ba111c053403381ba2852002c00925c600cc01a8043000a2e1a021d2e3006600d42258009002a0044024828d0be60a14a7483d9170100d60048b890022012414680150be6195c0978b8c8067010c0238a39085e00ac2058465246e125c03780db0031002608480110092005402a8243003a406c3be877b0eea1ff4004821d080e3f4c95e8e7b1eba29ec02b830f150629fc1354009802a0044024805520361df43ba87791ca21e04782801d04860424004828d089608742038fd315aa12bc73d8f5d00ae0c3c2098415087637d412e836f001600cc01a85fd0e6a3e0ca2e94e90b3a05a459e8b411b16114c08f87cf24160d6442d86be80ab04240048011009200542f98a51149a08742038055183a10fc914825f08b2200c3fd87ff1e3639543ba8c7118fa045202ac009021200442038049043a0a342258055011a048463d843b08b21ff43cd87b526f609747c194e902d2311c26e8f41065a185c08d4121889600240088049051a51749d1864103c1023600481090022101c024828d002a17cc32b8c7f011a04bc63d408d889600240088049002a0a340904055889600240848011080e012410e8015051a31e402a8c7f011a31ec21d92790ac61ff47b087b526f60974a748c47247a31c2046c1090012004463c8055011a31fa02ac44b012600240848011080e012400a828d0be601541d98121a8ba4e8c12e85b327a5045629680570e760be4150405589aa101c0088049002a10ec22c87ff0eea01543fd410980120044024828d002a17cc10e84070212032420592e51176195c0e592eb10960bb41668723126a3bf4468867d11cd042622584070022012410e8015051a17cc971840b246e292424b810924de0b34016938b022a477431f8641006e25a41788efd04e90456004801100920a342059237005a112c02394e92a0d042632b866d006e25a439192eb1c8e1c7c18f832704e902360088049051a47dc004c00905f60234084801119510426046800901fb1124053c01100920a34101408d9fc20022025c2410229002600a85f3002201241468657001210cc025808d277a0332025c009002a17cc0088049051a195c0218029055e012c0848037014e101c8d88549100636bc69e8f1b2769029e0088049002a36cc6fd8e17043a101c12094fa808700440248015051a17cc05340098022012400480fd024205040218ce682830044024801514f61ff43fd8eeb1caa4e6c81c8cdc811b00a4146824f011a108487494e681fb002400a85f3002201241468657005610bc2058465043a101c28d8969047a412c17681af1fe9002600a85f3002201241468657014e04846a3843d002200542f98049051a29ec3fe88030ff61ffc77588410eea4e6c00480fd006e152469e40fd8896124c9d185b301fa360a097c549006d012e92a804b006d04860088d4c814f112c0238657005610bc971840b07c60f9401b923714922b2424184a1041239c48418211072e3e0c17486cf25a2029a004c43d002a1764008804909ae453400480071eb90476925846f1c7e165c00a8563023904565b0814f1eb5040600a80110092116c3fe8f611dd60a1a072c42f089a093c7ac90eb0bc1038605a918280870d6c81c401581ca00f4021801500220124146831b01c103b622d926d01d310fc5d240e5802a2ee2021c0151772112c02380e1008650ea070c0111761025e2059237092210b4023844b06220f92025c029016a3cec0fc401589620044024828d002a012c0708097085e00ac12783351ec653ac74380cd0592074c0e681bd0bc2039420584651c7e0b142d78f9b1f22195c874801704fa0a52072c447058e3af42ab8f9d093214da070c0150052025c88d8015049e025c74380b51fc20044024828d0096195c07080170e4609f42c6845f1a45038697180968153024423440978022352c025c01500220124146803d04a6012c0148053a03203d4105404b802a4ce40274015802a30ec00a80110092012c95e8cb080970044024828d0896011c0258f15050a35cc06794e9099649fc0c281811e8203a416988170672436c2dc81cb1f623aaa002c01100920a34002404b809646ac0088049002a0a3432b80530686005c13e845b0ffa1dec0fb8f3880a74b8c025c0150022352a00ac01100920a3401e801501260c6c0088c3300224af40244015807a0044024828d002a0c6c02385e70896431c021ce4f005a14643b84015802a00446194015802a0044024803d080e0074a5c8042802b00f400880491dbe111c04b801519da38440239251009602ac203821d1b6636340b4814d29c1005676f803d003a00440248015080e014a00ac011008e012c996942d0029025e76f801d0022012401e828d0192011c9968d4d2362215c3fe823f0ef601e41948df680a733741148cec808749cc85d401585ca)) (q (ReplayFast.packedGroup 6 0xc024810d005e046403780cb20523fe410a8011008a015c267803319bd01160028049021a0464001806f005e3052008c00500060124086811900de3fe40178c19198233547638010805f0014024810d0126000c08c806f019601c48148215008a0164017803d099e34fa037c4491e4a16dc020840d00da405c013806e808b01c40018449000a1034017843f007a01140178005000600f47fc8c8e80e30124002810d000600bc1d64059800a01042068003202e12242248049021a00bc01e8da300b231b47fc8ded029a451c144405980920014086802f000600f46d184491e4a16dc020840d00da405c08c8027085e38fc92585af0c1611bc19d847d227a37546f6819f1be235fc8ca809c805f0014024810d0126016403b80cb000a012408690671d8e00ba02cc003000a112479285b70082103403690170092043408c802700b201be2178e3f249616bc19d854f0c150166001844900b2024c0028049021a009c065806f09ea15c48e587a5293101be0018449000a012408680271ff245048e582a302ce076c44d40598126015e0028049021a0104206805700ee3b1c06590f9005f40a403b8ff9005e156c0b381ef1119015e0028049021a01042068003202e046402c8057000a04348a084f518ba1f8c0ed93f080b30014024810d00821034001901702323fe462d805780de38fc29e924a809333840014045a28203fc64a40438a9a1ae2001c0051ff2000a019c2430021000e02b8043008a00cc00a80031c6238ac6e180490cae0e3a024c045002a00cc02180031c6237b46e18e2b19ee51c432b8e55006e1fec34940438066011408c8005004e016403b8043020e025c06540438092010a02cc04502320014013804900b2025c002804900b2041c02280330196009ca36804900b200140229143002a11bc8b08d2080b301140198015000600142068dc918be368c6e782f5288e195c936801703b2332a024c04900af42640024049802a01142b880330cae0d1c01b4043808a000c6914033808a001405d803300850116002801b80824a540864003800600540e8801b0be601140cf845b0ffa3d8477581bb0196195c01b80490e4637bc6f58cd51b3e1634381817312b219244fe40498be6195c01b8005081a492c237804921ce37ca024c5f3000a103471f86570b2e452401b4045800a00cc0018043881a010487c802f0492089c0139102806710340608e3f28ca492a017c041081a4112008cdf90ef61ff42b8845b082610540084003803617cc00280bb288e005416e8657033e116c01b8129005e37cc6f780031b4900be00280bb033e116c3fe85f3006e3bac13b8d26803717cc1468015003600cc146801b005e00540e885f3000a103471f86570b2e00dc391821b0b1a116c3fe8eeb27761b5407b402f8036005414685f3005e00ce06581ba805f005400d81d1051a17cc002840d1c7e492c2cb846f0cae00dc391821b0b1a00bc22f8dc4805f415c36c92ff047a1ff47818f610a1d006e00a828d0be60014020844b288e195c01b801b087a10eca0f91671b96090c906401b802a17cc1468657006e086c22d87fd0ef6006c121807d0c26152402c8d5a803700542f9828d0cae00dc00294470036324462d808b1919006e002840d149216cca23942108b6200c3fd88410fea006c1208c750bb218b412e856d1a79006e14685f300360164031401b851a001420694472842116c3fd87f50be6318464b856d04ba0b0c0314015a2820012008c005004e37e40a69216801315240314005800a00440048bb0800f1c0c0314005a356006c00480050066010c0178044800b006c21d8009000a2edc971802e800b102c00d843b0872001c0088049000a0054121807700120a342f980cf00ae01146008bd5008e29248e68f890c6e00da02bc01b087e001400492e323fe2e7c5ca8013029a006c20a8413002201240028015048644da00dc40b1fd200245da8009003600cc02183f7005f001c0088049000a00541218009043247fc4d48a15145e04cc50e802f0e8e395c81b40438ac2001c224840b07ea002408c8103013e1c348ff84932086183400986910b6e107ca1e40338ac2001c224840b07ea0b340088049002a002414685f3008e4b8c91b8a49013e432424b8723006e06ac31b86351e5e02b47c181c31e121adc3ad84d10d2a0b5200dc0150022012400480050486116c3fe877b0881001e0048071000e10f4074400780e200440248005002a090c02180070066015c88d82d900362d42019c40b00120044024801500660862003c043081601c400380051fd2004402480150486002404f80dd172a4c045cf4043800e00240088049051a00542f98a3500f62f6410c804280f7001c0088049002a00141218009260215ac15d8c0480e3102c7f492e300af00440248015000e002414685f321921c8c03140438086302a003c00900f6001c21e843b25c6302a003c07b00220124002801504860024146845b000e1ff440184171dd63c6c42085fd1776015c12e807080f700440248005002a090c00480ed0ffa1fec3bd8e5500f600045dd8e61172101c6225807728ba2edca7484dd1751015e0088049002a090c14d85bf0fd5001e0088049002a00149c1800700e200248448bba808715a4031403590061fec4208054800b00d4004800516f200ac88d804280ab) (q (ReplayFast.packedGroup 6 0x165c2379397008a337a025c017000632940178021121a01c2017c04b000a0024a13804b00b20a340298009000a0434017404b800a012c02ec40f267248dc5248497000a0094004803d203239c403a40598012001402c9427000a002402c912d002e329202cc005009602ec6174053807e0024002804b225a014a025c0171829000e0018017195100fe22580d50011008e12690ad054e3e7a00bc017051a00fa00bc02300ee005c0498009007a001402c81a10082450420790f901f201ec02e804b295e47843bf87ab21fe359202ec05900f600148a08023002e10fc004803d00da37cc200805c80db0024218805900f600148a080170be612c401e825702fa45ec200806d077d01ee00b8057801200f402b4059802e002401e80050082103c02c93c11a490166004803d00b20012036c023002e002401e877b2962478202cc10d1b49014e0028041081e01b4004825b004a17cc258803d012208442118425096a16ac2d280e30b764f0c24880a90cee3904376806b15d2129c8b981ca80470024029825b00b20a340114059802e0014004803d00a644b46994053802e02f400440458ef6478409e81a100124c6c25a86f30a5645fc46d4017802e00fe0048251004500be01e803e804700140128093001200f4029401780b2011400b8023010200bc022843f00f60022017c003000a2b5c1b191411c19008e00b80090be612c4218825702fa00bc21f845b10061fec42087f5002e00bc21f8003000a353c0209141081e008c6a4407ba0ea01ea040c1a10006521a03dc7fd0ff61dec72a8f2300f101c600482571fe20012022c04500b34c343fd8e55087e00240029019253a09742cb809900020b2a022c005001244b404980170082000c5299075034217cc2589141081e31ec87c856b02e603e4916878d0f1621043d588210366151ca458afd1901005e00280250126002401e805900ee0114020840f00c2002412b800500b2005c010931d0595005e022801680c3032c0a98068808b000c0028045017d016602c8093001200f40a9800500b20434020840f004a01ac089800901260184065825b219d01860028059021a103c02080250126002401e80031d1e01a462b907501ea10044664059800a00248968059018a30b202ccb190009012e004803d0ae215ac716402382e61c0c011402f800600142b5857522823862011d4250045005e0018d1a802b10d42f390e11f920582004c005001200542a88cb1087e00bc00a8293002d00be00a8009005e00142a88cb0805f00bc02580091a7e0184004800527b635740a7805880c3039c030402f802e0024002828d005d018600b8009000a4f6c1d48d6880b3005c2b5836302e63e4c7c64017801234c40028071002e00140d080150aa201042078058802f001400a8551002e2b74002801700e2012e0048c3a802f0024002810d1b4500560018d4b001300540048021000a1544025914108cd002603d804b00c20014146810d2282528c02b800522820024001807b0096018414686270cae005c0458d488013000c03d8005051a043404080091b650206002807b051a04348a0804b29460182004c003000a01ec146810d228236bc02580610c4e002203dc04b0006001403080bb1a5101860018ca88097005421f8f45000a0094049801500ee012c146810d0196000c0209141081e01a410a8d1b099e51dc00a843f0006116c3fe877b0349012e00a843f1e8a012c0018d2880b343e4008800480af000c6a6404b800a0126113802504924a746b781fd081e0d948ae403582ae400c37f40238c560d042a24015802a00140118551009201ec0258035066604d4653840125c2200c78d843b04823f0c7568080806b005401180490096001403d8551000a0434651843b000a043490e84bb04ba345c01a838c809700142a8807b195e10fc25d825d1a7a34bc12091350101012600280230aa200540248c39000a0a34086804a809300140118551002a0124086806118d501260248015004600142a88c39009730b41998c1480930014022c025018a51f2011c0150006001402b804b004606a402480450106023402c8cdd06c61fec72a83a902e6026c12e80031efa37ea046c0050082103c03681a900460a340868119000636b466281311b662aec16b849705ce04e2041c0050352011402480230006020c02c836319ba00d40738dfa810710cc002828d021a000c6d3824126d20014146810d0006065c18c824f01ce4ec2022c005051a04340018daf008a000c002828d021a008c69e8241049e039c0488657069901661b188050f5a200c78d856b000a103c0208003073a1cec10a806b01f206dc0b98ca8808b38340228d3c8097001402b828d021a046400a800314a631ec62b843b0ad60d8c3fd87f50082103c0128059009648dc244849726c204e40c68c4680b300140128003051a043462b836310063c6c0658069042a1cec6384057802a000c002805700b201ec0868ddd1b362c4c5878ddb035233440c58d2680f70014038c0c1163101660018005086644546944057800630ca025c003051a005463d8657025e31fa024c003087610fc67440458ae2012a008c227004a4a7412491028007000c0028049021a0114008402f821a348a008c011005e0e6c0014011800a012408680030022011600a94a280671b5455e4011800a) (ReplayFast.packedGroup 6 0x12d4202805b202606b2069c101233a062a065c0990296025c0648151003a01e43bc8e55207201ec85f825d1e5242b408040c98036026a037d1890ef21fd472a844500dd02062ec82450c01004600890f880df159c26a817306f618a48af40578036057481c82630226457c9ed4051a0861acc8f380048097198c0cd4035851a11dc01a404582624e6c081402da7360e749af401b807a0404025805100d2011400d806702960914037877f1cd6015c03b816511861604226803d0126020404c86e109ae14342378ce10192226437d802d0e1a107c3064095812e019e0868a2900cd020602580588037015c028804b008a01a400d8059013a025c0db809880af01a455480691ff20144025814b048a01bc02b877880df3ce404b405780b248fc04e405180a2023c072806880a301440478069008a0194217804b007a026402b8723006e3df4127863b2711015e0a586e103961bec01b824f0592266c4fd824103f501460348045207e023a025c045135200f4080809300a2011467080691ece00f4037804b0102162c02b84150da6052a02bc09300ee043402b877f1cd61de472a87810faa3c1406480691f52407c12e816902963b1c0be8f410dc21b4c301832d082e165c1b3850d072211bc0f380f90a0a0ffc2ae408180ee043406481cb006e1b64177406f808a3384036c10d012d015e80d807a80a301a402293e1011d012e03480451ece0262022c1cd19c201bc034803d03ae011402b8103024204a40368d050096250c018801d20361e043bc877d0efe3c1472a8e510eea39ac20591ff1ebe004c02e821d028e39ec7e98303057a014412f8261061e1b6406983c480af00f408081c3036a07340e1804503ae01bc0348057027e07040b591fd003a053c3bc84131caa39440e28094808b0734670803d00de01a4022810300da52f420591ff01ee0172022c1cd00ee338404980cb007a01bc02280ff0102124c0799241029a041c0e58573074e227c47b8ee511b9011603781d719c2073403480ed008a06d60e6806f00d2102c8ff80f780260742022c14d008a462c20591ff09261e043bf801324823c147358d35227e1fa40da40ed83ae07340378069038203dc80d82430f023c6c2498f5f248208749a680ec8103020403740f799c201bc04080f683af450403741d1857a052a0e6c1cd011e01a46708ef8839f09e489984e4839b01a4208808f011604bc03483af00dd071612e8f43023507067af805280af3d7c02b413f827a04fc02b842b220d053e1d290f2810352f4034406f810602740b9844300de020404b809f82c61c1a040c08300de020404e803d0202159c26a81cf029502060348ff9013101be0e2806f010600f4080809d0382026201cc14f069e040404f8081007101be04b806900de023a0a1c14300b10716034842b1ff2024c047802b20a249220dacfc5082e06d2034c03d01520404034944d0387338403d41c1a5de1e1c7b08183a4c6052a0b6c3c10df624e209cc6b709a104ce0b381db078224da053c7a9030501a609c8ce1012e01dc2248093021a01044e38069014e103c55d82cd02da43e2034c069021a024c0208077081e43e41668abb0892271c179816c80d3009403b8093021a032c020840f00d2085455d90f9059a11244e381c1281e090c3c08f1b053604cc0b641c195760434049804100ee103c87c82cd0892271c550816d8382443209cc097089201044e3816d004a2aec24b8139038317b414182b1047506ee08680448373043406e41b7806239f20dac6d90bf500b68ec802c83671fdc02a41b1a29a1e1c8bc405b851a11dc80c8321055a016a0d7c2411edd06b600e82be834b4e6c37088368347179c8908e5f033d04b6357812c80ab111402a402d805a07c2037d45500dd067e1288982833719cc25b419989d6123a0cbc4450a21063610090930409062e08081ed00f50626794814a83071a24071418184823f0c9ae8f528007000c183417d8006144a0bcc003298d05de0018ad282e3000c0d8416d80062b020b1c003268d05760018e2682a7000c5a9414b800634e20a2c00314a905060018c88826b000c6434131800636f2097c003156504a60018af48243000c57c411f80062e1208ec00318b104660018b56822b000c57d411380062fea084c0031c45041e0018e288207000c6dd41018006355207fc0031bcd03f60018dd881ef000c6f140f58006320a079c0031c3903b60018e2081d3000c70d40e780063212071c0031b7103760018bf881af000c5f640d58006381a05fc0031c0502f60018e04815b000c70540a980063512053c003166d027e0018ab4813b000c6a9409b8006355a04cc0031aa1025e0018bb2811f000c61a408d80063562045c003156d020e0018d1c8103000c558407b800634aa03ac0031c4901c60018e1e80db000c6ce405d800636da02cc0031a19015e0018d9080a7000c5fb404b80062f42022c00317bd00fe0018c76805f000c63340178006295a004c0031955001622384e30851000e0018009007a17cc002802f002e02ec0228401009600fc9cb9141043e0d8c77681a2807f00fc00b404b800a0434004803d1b4a250c56d843b2282372a022c00300ad005e00b800301e60022001c00500ba00bc03b843d002e0014025828d021a032c001802108022b6c98682cb011e479411e89430ffa)))) (q (q (ReplayFast.packedGroup 6 0x26400880d902960dcc00a902d066e012c0508136802b04640a9802302290046000803b04210036000803b004e006405d8411288e0264a19810d023a005c0178135028221942ec8167042204d400b80d9029640b40018f33066e012c07380a11f09002e0009433007602ec847800b0cae10440858f35001a132426680430e4615fc01b400b801600040c89372801b03ac07782ff05ee0bac01383e71c824892005c00101760434a514009801241bc0544009808e112c004800b00ee033c055816901f6025c041855b00f6462c3bc8e5104a2393c196903100b2048ca54814a80174ce400480fb009e023a004c00920fa0402004d015012e5114047400180020022003c1430131001612180608003001c00080050022006c005807100a606bc0a540078002001c005914101d100060068011002a001400d8001028200742ec82630c5e1c040f040158296007c00a800d00360f748a080d6803f001406481af0021005621993bd0192007c00a814a803f003400d809315ee0652006c0070036003403a4015800a098c0c08010801b0014131800d051a001c00881b901ba038c7fc80bd030234f2006c005000e004469e81af000e006c03a4005800a001c04e4005801a00542718579003e10cc00d8093088e124c0f08005001e1edc23b8195018600a4028400d802a007c21980c90022006c0498aa1032a3d7c0dd815b01fa003477b402982b63ad425e91d0801b1b5400640078002023c003807b002a10cc0148035223602a2003c52f0022006c2f9828d0062026c2ec800700b500c61468031012e04340418039873a052a018c00b01320004047803100ca02a2018d3df086600c401ac3c7222a015401a40318106004400d809b00f6089401884dd047a01640148090806b002c04c84330022006c04d85d9152605648ab80588063004484b81b30f710076000803100690046080801f002200560058098802300a400d8093002229c4107401184b600a404890e302b63a3c21a8093024a0332007c4ed0d9610a2006c00d1d1a38f2005c01f001e00748e3800a801f040400e800b018640fca118e83084209542f9933c8017003c29780150192020c02c800b0021003e00a801d0192111403981770106027402c81430ace00e404b8463107a002c17e8787001e0404046843504b2010201cc0150106050c02c809d014e00740648445225a04042ec90251026060a00ac01b002a0f7400a814b0106032401c81010bb2011404e4039803a022c015824b0bce10bc14684770816119471f80d1224900560a58083002a040400e801b0052438c7478e4f2032049c09582ad054a00648728f5701be0fbc3c84015803a13d42f986e100ae005404e85f30072025a02bc6e1019202a42cf93bb106a1f9c71e9141012d00568ac80c1044e0052006c59f2775002e005800d088a019c00540418ca2468a005c4d70bb211140d8849d00161e7c9fc401d80f6010400e814b010603242f9813b0023004404e4041803a052c020807a808b498c1bd8812808301044188e55008a015c081404581920c2c04140418192006c9cd804502760044084401d8082007408040558062025a00ec01b01260072020c14b00f603249cd88311caa1fdc0cb80552072451476584d3037205a4380804080cf003c82e401591de4e4c7ab81230d360d9475d82db110e23840d388b48023040400f801109ea00a400a4035a282047a008c011003f00040474011803e01ec2c0801b002201640a584d70b02030c064844500ce0f1c0398149006a471c08085d9093a106c3cf87e700d205a47df8e3d012d01a608d832d11dd00d62c080c31d0641a420f81bf20010046061817f02aa00d41688011071222ba00fc06900ce006c202801e80d30a34036401f803e0ed404d4067815201a403380c9029606bc430821880cf006c04d800100ce051410c406780ce01bc848807a80df40fc07f406780ce024c1468f6f047a53ac3b882f3043101a604a80a880b700c4131862e806b030c1dc849e803b00a4107401182aa47cc7c340018002016c00e80991dbe004200ec0c9088a000404b801d00f6098c159823f029500760008097003a13d403b80690f0e1dec01a40698002025c00880c9088a3ea412e90ac8083111c1ef401180820044000809300f6025c0349299015101a60008f5f00b5010606484450002098c02082430566025a030c07d1c9a484a020c00102260074146818b0191004604c8001012e0044080403582fa01e2008c0c9003a0622000c01b01360184012822704f6004400080988047091458180808003004403b80930082103c8a090f9013a156c04180f900de000487e4011802210c48a0809d081e3fe40548061006a0164721808300464a9201ac40f0116018403480c5021e4a94829803480d300448a08083013a3fe405480610642052c26f808c8023103c0208ff90152008403080770126034c0084061881e01040868025016e027c1e6806900ee024c03040b7813e0f3403480210316026a04fc09f2282027204fc10d010601ec00d809b015251c47fc878701321dec58b8df908de090c847810080b7027402d80970192111402c81750e0e05e40a5405b813a032c02d8097019211140418173013d016e2748097003a032422280931ece055c2c380a901a61734218808d0a5202dc30886050c12) (ReplayFast.packedGroup 6 0x1c023858d006210bc00e8010800f00b4022800680a300f4039802d00321c8c00281c90c920102016c723005a014475880670e46014415c802c808f0064026804680a30064002806900fa0082016c02d010e0144003c00d000a015c0418007074e02f4013c00d0e460584013809e810f0014039c01900d30024026808080a313bc04684ab0149011e00c804b010100b6391802d00b201a2016c0190e460144016804703aa010602c8040808f003400c8049008e015c0a5839f00cb24e436e8098805b003405880190e4601342c68009005a0102028c08706460064391805500a201940ee837d1c9e01ca043c00d00321c8c0be804900a901ce391802d127e2524393894a80d71c8c02a402586464b4200ec0b7072d00660128019007a001400e8723062e01ac02c890680d700f404e87030135014e07387030281009600680bd0032002402b872300d6028400183a7015a024c0068017004a057c44a8053016501ae00c8009003a1c8c006806b004a230ca0e406b801a163402f88c68033003403980f300ae01ac07a8243003a1c8c4648019005901ce080806b003a015c36c808f04862c2c04180730bb2006404d406b803a3a1c010401d803a0224023801d113e1c8c02c4047801a05f200ec06b027a015c0a5839f003a09740b7808e803b0034035816702ca010c00e804680d7003402b87230012021c03d814b0df600b41cf80bd004e277404b806a817b003404c40bb800a020a048c00d003e1632006c00d1fd202ea006c00d08160082020c041022e1cd43978a0c8083045c4ef872713b9004e0098041012102ee00680208173090c7e940b79d62019a05ac93100de39da059c06f111502c600f80818006020a008c21d0021014e0408052812f06fc02a4061809a000c08e404d809a0182027c04d009d007e00f80968097012c04b40318062025a009c05b002501fe03f81ce815f031c02b40ad89ea076a055cfd300ad02a673d80568143028402b40a7803a2b22052c0170abd003e00b800e8147005c681406f843a015a029c31f00a500ee04b803b00dd02864a1811c80e7007c4548096804301cc05440118022258200ac0150041018e00a8062813f00540b64095802a04ca000cf970001024e00a820c806f005401b4091a6aa0002046c3510001021600a83f281031f24000407f859e000203ed2e3000101ee95c800080f329240004075a1520002039c001002a03ea038c085000101be78a800080db3f84000406b9d220002034c8290001019e7b2800080cb00547714061802a033a02dc4510001016600a81ca80af005403d4055802a0f02029c0150785014600a83bc809f0054116403b80760002025c0b90001012605a8000808f02bc0004045831e0002021c17b000101060c28000807f0284000403581460002018c0b3000100be0238000805b005432a40238f6a000200ccf4f000100560008e5d19c2005400c802280534f8c01487350e62276a014c9dd0e6e2822013c6dd0db234fa012c001000a059c41140238002020c08083c90135004e20585b904fe044409c40058002001401286df030e011c5a1871b09da0d72002c02525ba072c01186df0136061c2c088af000a004c0704005804e14542c0907f09da061c2ac8199115e04bc09692dd004a00142c0907f030e22bc09784271d7a0674850400581f602fc01f80ad01aa1b6400240278a2a16040c388af06a204f446180b50f25009624981870b063af42278557083e13b427592dd004a04bc27280a9034603ea012c0230dbe061c2c1919b008e436456c80e1089e155c27684d323e20974237814b118600940a080f5034a067c09a4025829608fc73d809680474b7403d4013802602d44e1402183964efc4a4401180221cd4397897a803f0124086401d8896000200dc009011d006683e8000802f113c00040098012179c0008435014a3a3a004c253286200043679473001250c404c4015a02a0002008c9670e4e2592005c2410059000e0a580970016000a006c0f10001002e00080f10002002c2a8847f0151000e000803b017606840018f15001a426432b944706e5003601280010076002c05480190021000e0128001007602ec00580b3001a08f40c680110b5a000c07f8245005d003600080b3011e000405d807b034200040598167020a0094005846f073a00743bf8e6b001a005449092cd002e02a42a891ed0b2e342200bc1a1000202ec1ce810512420f0439190992946018a00ac0152132002c237800101760684a51809922de018a00ac01b0001003600080b3020a00743c08f1b073a06840b38017004a002c2378001007602ec49092cd002a00340ff83ff07b6272c054401d9bf2026200bc39d0002002c0d08017003702a400cc2510aa1005e22780b3004a4d1401d841108f608bc00c80db05d60bdc17f81910216138414c9224801b113c01d80bb002a01ac3e2800d1ef100562278215063e0a5c1dd825d001900461fc8018801b064c058400b801a023c008814b0016000405d810d02c6154411f802100fe1e0478d8083047e0e7483a829c8017002c0544011800202ec03d400d83520002005c001001a002c01380bb021a00eca51828526e6512c7a08019067219c406d400d804e3fe420883e3083e107477f908f000202ec086944702ce003401d802700321044a1985970cae)) (q (ReplayFast.packedGroup 4 0x740738053258a3e9c43140078032003c008804b000e0c7c3918085009d00463918055001f0034007805702960e7c008817d02ca0192008c00d00ae052c1cf80190e460124004817102c2027c01386db01e5003e0068011001e001c10a80190e46015c0a5858d01220e7c02481d502fa24e436e80f5047e00a2008c005008a004427780a3002e0064012804d00120b1c016401180220062007c019002a003c008c0110049003e015808d001e011475e84ef002e005400c8025009a0024016cf9d00fe0082015c00d002a001c391802d1d62011c004814b00be00844d2802b085e07cc84a402d8e46010200ac723000a00547588040802b003400c804902fa052c02b8015003a08fc00e80190096015c1cf8007042a00a67e88930803b003400c8049000a039c2b280f4802b015c0a5839f000e27544d2834b03d6037c4c44007800e003400c801d009205f2003c019003a1c8c02c8007005207540ee80148053007400380190052074c46c401d80320074037806b00321c8c026802d00b2258a016c00d0012015c39183a700ba040c36c805912ed009600c801d8062011a008c04d001210bc010400780321c8c0168007038e0092003c00d003200b401f80570e46001c02481bd0086230c02c8ea8800f00340288019005a00d402b87230042) (q (ReplayFast.packedGroup 3 0x23c00380110026018c01180aa80030054003801100c6000400980230156023a00ac0070026018c036804c8027000c009804b0105004e003803b00c50046008803900ad004604180110036001c0028063011e00060248000802302f40418011000e00341c88005007a00dc02c80150356016c03b8057003e162c080809d0116090c80d80a90efe0974735802f081601d403c88c3002611bc053803325bd005601e80208023020c003801f000a018c007d01904ba02bc0a54007801a001c03b80190e46015c0a5817d00b20e7c11f8095016a012a003c00d000e1c8c37d86d50032015c01e814b001203d40be8061000a) (ReplayFast.packedGroup 2 0x34008800f0006001c0478001000a002403781010132015c0a58161001601c404d4011800e023c00491190041003e05d8000800f000400280810022003c02b80b9020100060588007001e0002003c01b0003001c03180210002004c217807a8027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33220 : (runProg 6 (evenMask 217) (s33220,get4 s33220 0) p33220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h52 h56 h74 h82 h85 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s33220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 (R Z932 u81 81) 82),(R Z5858 u56 56),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u52 Z1830 52),Z6869,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2778 u38 38),(R Z7730 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z285,(R Z4719 u56 56),Z285,Z285⟩,⟨(R u85 Z1188 85),Z6130,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2155 108),Z7000,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z4894 u8 8) u56 56),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1393 91),Z6329,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2342,Z7166,Z2342,Z2342⟩,Z3211⟩,⟨⟨Z755,(R Z5439 u56 56),Z755,Z755⟩,⟨(R u91 Z1585 91),(R Z6720 u94 94),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2468 108),Z7341,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1018 82),Z5982,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1892 101),Z6895,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2803,(R Z7807 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z334,(R Z4765 u8 8),Z334,Z334⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6186 u10 10) u74 74),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2250 108),(R (R Z7037 u10 10) u74 74),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z645,Z5091,Z645,Z645⟩,⟨(R u91 Z1426 91),Z6472,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2375,(R (R Z7197 u10 10) u74 74),Z2375,Z2375⟩,Z3263⟩,⟨⟨Z777,(R Z5547 u56 56),Z777,Z777⟩,⟨Z1622,Z6743,Z1622,Z1622⟩,⟨(R u52 Z2555 52),Z7429,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3456⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3824,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1110,(R (R Z6034 u10 10) u74 74),Z1110,Z1110⟩,⟨(R u37 Z1972 37),Z6917,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2850⟩,⟨⟨Z391,(R Z4800 u8 8),Z391,Z391⟩,⟨Z1253,(R (R Z6214 u10 10) u74 74),Z1253,Z1253⟩,⟨(R u108 Z2266 108),Z7070,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z674,Z5175,Z674,Z674⟩,⟨Z1504,Z6551,Z1504,Z1504⟩,⟨Z2404,(R (R (R Z7246 u10 10) u74 74) u94 94),Z2404,Z2404⟩,Z3294⟩,⟨⟨Z807,Z5661,Z807,Z807⟩,⟨(R Z1656 u94 94),Z6773,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u52 Z2655 52),Z7474,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3563⟩⟩,⟨⟨⟨Z186,Z3883,Z186,Z186⟩,⟨Z1156,Z6082,Z1156,Z1156⟩,⟨(R u121 Z2093 121),Z6944,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u27 Z522 27),(R Z4857 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1376 27),Z6274,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u37 Z2296 37),(R Z7123 u94 94),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3178⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z5366,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1520,Z6666,Z1520,Z1520⟩,⟨Z2435,(R (R Z7282 u10 10) u74 74),Z2435,Z2435⟩,Z3316⟩,⟨⟨Z825,(R Z5757 u56 56),Z825,Z825⟩,⟨(R Z1759 u97 97),Z6823,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u101 Z2729 101),Z7650,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z967 91),(R Z5869 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1840 u35 35) u44 44),Z6875,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨Z2790,(R Z7746 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R Z294 u69 69),(R Z4751 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1194,(R Z6140 u104 104),Z1194,Z1194⟩,⟨Z2170,(R Z7014 u104 104),Z2170,Z2170⟩,(R u57 Z2956 57)⟩,⟨⟨(R u108 Z598 108),(R Z4901 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1397 27),Z6341,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2351 u38 38),(R (R (R Z7177 u10 10) u74 74) u94 94),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3239⟩,⟨⟨Z760,Z5457,Z760,Z760⟩,⟨(R u91 Z1592 91),Z6726,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2477,(R Z7351 u94 94),Z2477,Z2477⟩,Z3385⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3763,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1029 82),Z5990,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6900,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2821,(R Z7816 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R Z347 u69 69),(R Z4771 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1235,(R (R (R Z6190 u10 10) u74 74) u94 94),Z1235,Z1235⟩,⟨(R u108 Z2254 108),(R (R Z7043 u10 10) u74 74),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z651,Z5115,Z651,Z651⟩,⟨(R u91 Z1430 91),Z6483,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2379,(R (R Z7228 u10 10) u74 74),Z2379,Z2379⟩,Z3268⟩,⟨⟨Z784,Z5596,Z784,Z784⟩,⟨Z1628,(R (R Z6748 u10 10) u74 74),Z1628,Z1628⟩,⟨Z2584,(R Z7438 u94 94),Z2584,Z2584⟩,Z3470⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3854,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z6058 u94 94),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u101 (R u99 Z1996 99) 101),(R Z6924 u104 104),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,Z2858⟩,⟨⟨(R Z402 u104 104),(R (R Z4809 u8 8) u56 56),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6224 u10 10) u74 74),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2271 108),Z7077,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z681,(R Z5188 u56 56),Z681,Z681⟩,⟨Z1508,Z6566,Z1508,Z1508⟩,⟨Z2414,(R (R Z7252 u10 10) u74 74),Z2414,Z2414⟩,Z3302⟩,⟨⟨Z812,(R Z5694 u56 56),Z812,Z812⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6778,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2662 52),Z7480,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3572⟩⟩,⟨⟨⟨Z190,(R (R Z4033 u8 8) u56 56),Z190,Z190⟩,⟨(R Z1170 u21 21),Z6094,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2106 121),Z6976,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z546 91),(R Z4866 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),Z6289,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),Z7132,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3186⟩,⟨⟨Z724,(R Z5378 u56 56),Z724,Z724⟩,⟨Z1525,Z6680,Z1525,Z1525⟩,⟨Z2443,(R (R Z7290 u10 10) u74 74),Z2443,Z2443⟩,Z3326⟩,⟨⟨Z829,(R Z5779 u56 56),Z829,Z829⟩,⟨(R Z1763 u97 97),(R Z6834 u94 94),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u101 Z2738 101),(R Z7665 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z980 91),Z5954,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1859 108),Z6882,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2794,Z7757,Z2794,Z2794⟩⟩,⟨⟨(R Z298 u69 69),(R Z4755 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1203,Z6162,Z1203,Z1203⟩,⟨(R u108 (R u99 Z2198 99) 108),Z7025,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u108 Z610 108),(R Z5017 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1401 27),Z6454,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,(R (R Z7183 u10 10) u74 74),Z2358,Z2358⟩,Z3247⟩,⟨⟨Z768,Z5481,Z768,Z768⟩,⟨Z1606,(R (R Z6731 u10 10) u74 74),Z1606,Z1606⟩,⟨(R u121 Z2519 121),(R Z7371 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1077 85),Z6009,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1939 101),(R (R (R Z6906 u10 10) u74 74) u94 94),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2831 u56 56),Z7840,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z352 u69 69),(R Z4777 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1244,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1244,Z1244⟩,⟨(R u108 Z2258 108),(R (R Z7050 u10 10) u74 74),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3052⟩,⟨⟨Z663,Z5127,Z663,Z663⟩,⟨(R u85 Z1487 85),(R Z6509 u94 94),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2385,(R (R Z7235 u10 10) u74 74),Z2385,Z2385⟩,Z3276⟩,⟨⟨Z796,(R Z5613 u56 56),Z796,Z796⟩,⟨Z1642,(R (R Z6754 u10 10) u74 74),Z1642,Z1642⟩,⟨(R Z2588 u116 116),Z7450,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3530⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3863,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z6063,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u101 Z2000 101),Z6930,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2900⟩,⟨⟨Z406,(R Z4828 u8 8),Z406,Z406⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6248,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2275 108),Z7108,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z691,(R Z5243 u56 56),Z691,Z691⟩,⟨Z1512,(R Z6610 u104 104),Z1512,Z1512⟩,⟨Z2421,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2421,Z2421⟩,Z3306⟩,⟨⟨Z816,(R Z5721 u56 56),Z816,Z816⟩,⟨(R Z1733 u38 38),(R Z6785 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R u52 Z2670 52) u56 56),Z7487,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3593⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4355 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1177 85),(R (R Z6101 u10 10) u74 74),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2122,(R Z6982 u94 94),Z2122,Z2122⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z555 91),(R Z4876 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),Z6310,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),(R Z7146 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3196⟩,⟨⟨Z731,(R Z5404 u56 56),Z731,Z731⟩,⟨(R u27 Z1559 27),Z6702,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2450,(R Z7299 u104 104),Z2450,Z2450⟩,Z3351⟩,⟨⟨(R u82 Z923 82),(R Z5798 u56 56),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u99 Z1799 99),Z6843,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7679,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3747,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u52 Z999 52),(R (R Z5962 u10 10) u74 74),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1886 37),Z6889,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2799,Z7762,Z2799,Z2799⟩⟩,⟨⟨(R Z323 u8 8),(R Z4759 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1223 u56 56),(R (R Z6172 u10 10) u74 74),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u99 Z2207 99),Z7030,(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u121 Z2980 121)⟩,⟨⟨Z640,Z5072,Z640,Z640⟩,⟨(R u91 Z1422 91),(R Z6462 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2367,(R (R (R Z7191 u10 10) u74 74) u94 94),Z2367,Z2367⟩,Z3258⟩,⟨⟨Z773,(R Z5503 u56 56),Z773,Z773⟩,⟨Z1617,(R Z6737 u94 94),Z1617,Z1617⟩,⟨(R u52 Z2542 52),Z7390,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z6026,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1958,(R (R Z6912 u10 10) u74 74),Z1958,Z1958⟩,⟨Z2841,Z7852,Z2841,Z2841⟩⟩,⟨⟨Z384,(R Z4784 u8 8),Z384,Z384⟩,⟨Z1249,(R (R Z6209 u10 10) u74 74),Z1249,Z1249⟩,⟨(R u108 Z2262 108),(R Z7057 u94 94),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z3100 u116 116)⟩,⟨⟨(R Z669 u69 69),Z5146,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1496 u94 94),(R Z6540 u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2392,(R (R (R (R Z7240 u10 10) u74 74) u94 94) u104 104),Z2392,Z2392⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z803 u8 8),(R Z5647 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1652,(R (R Z6761 u10 10) u74 74),Z1652,Z1652⟩,⟨(R u99 Z2639 99),(R Z7463 u104 104),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3545⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3875,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1137,Z6077,Z1137,Z1137⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6938 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u65 Z450 65),(R Z4847 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1365 27),(R Z6261 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2287 37),Z7115,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3172⟩,⟨⟨Z706,(R Z5294 u56 56),Z706,Z706⟩,⟨Z1516,(R Z6628 u104 104),Z1516,Z1516⟩,⟨Z2431,(R (R (R Z7271 u10 10) u74 74) u104 104),Z2431,Z2431⟩,Z3311⟩,⟨⟨Z820,(R Z5739 u56 56),Z820,Z820⟩,⟨(R Z1737 u38 38),Z6791,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2703 37),(R Z7644 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4575 u56 56),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1183,Z6110,Z1183,Z1183⟩,⟨(R u108 Z2144 108),Z6995,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z2946⟩,⟨⟨Z565,(R Z4886 u8 8),Z565,Z565⟩,⟨(R u91 Z1389 91),(R Z6319 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2335,Z7161,Z2335,Z2335⟩,(R Z3207 u94 94)⟩,⟨⟨Z751,(R Z5414 u56 56),Z751,Z751⟩,⟨(R u27 Z1571 27),(R (R Z6714 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2462 108),(R Z7335 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3372⟩,⟨⟨(R u82 Z928 82),(R Z5847 u56 56),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R u99 (R Z1814 u97 97) 99),(R Z6858 u104 104),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2762,(R Z7694 u94 94),Z2762,Z2762⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3694,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 (R Z933 u81 81) 82),(R Z5863 u56 56),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1831,Z6871,Z1831,Z1831⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7742 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z287,(R Z4733 u8 8),Z287,Z287⟩,⟨(R u85 Z1189 85),Z6131,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2157 108),(R Z7010 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z590 u44 44),(R (R Z4898 u8 8) u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1394,Z6330,Z1394,Z1394⟩,⟨Z2345,Z7172,Z2345,Z2345⟩,Z3219⟩,⟨⟨Z757,Z5441,Z757,Z757⟩,⟨(R u91 Z1586 91),Z6721,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2471,(R Z7343 u94 94),Z2471,Z2471⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1021,Z5984,Z1021,Z1021⟩,⟨(R u101 Z1895 101),Z6896,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2804,(R Z7809 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z335,(R Z4766 u8 8),Z335,Z335⟩,⟨Z1232,(R (R Z6187 u10 10) u74 74),Z1232,Z1232⟩,⟨(R u108 Z2251 108),(R (R Z7038 u10 10) u74 74),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z647,(R Z5098 u56 56),Z647,Z647⟩,⟨(R u91 Z1427 91),Z6475,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2376,(R (R Z7199 u10 10) u74 74),Z2376,Z2376⟩,Z3264⟩,⟨⟨Z778,Z5587,Z778,Z778⟩,⟨Z1623,Z6745,Z1623,Z1623⟩,⟨Z2573,Z7431,Z2573,Z2573⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3833,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,Z6038,Z1111,Z1111⟩,⟨(R u37 Z1973 37),Z6920,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2853⟩,⟨⟨Z393,(R Z4801 u8 8),Z393,Z393⟩,⟨Z1254,(R (R Z6221 u10 10) u74 74),Z1254,Z1254⟩,⟨(R u108 Z2267 108),(R Z7071 u94 94),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z675,Z5177,Z675,Z675⟩,⟨Z1505,Z6552,Z1505,Z1505⟩,⟨Z2406,(R (R (R Z7247 u10 10) u74 74) u94 94),Z2406,Z2406⟩,Z3297⟩,⟨⟨Z808,Z5670,Z808,Z808⟩,⟨Z1657,Z6774,Z1657,Z1657⟩,⟨(R u52 Z2656 52),Z7476,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3564⟩⟩,⟨⟨⟨Z187,Z3888,Z187,Z187⟩,⟨Z1158,Z6084,Z1158,Z1158⟩,⟨(R u121 Z2096 121),Z6945,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z531 27),(R Z4858 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),Z6282,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),(R Z7126 u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3180⟩,⟨⟨(R Z721 u94 94),(R Z5369 u56 56),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1521,Z6672,Z1521,Z1521⟩,⟨Z2437,(R (R Z7284 u10 10) u74 74),Z2437,Z2437⟩,Z3317⟩,⟨⟨Z826,(R Z5764 u56 56),Z826,Z826⟩,⟨(R Z1760 u97 97),Z6827,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u101 Z2732 101),(R Z7661 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z970 91),(R Z5870 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6876,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2791,(R Z7747 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R Z295 u69 69),(R Z4752 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1199,Z6146,Z1199,Z1199⟩,⟨(R (R Z2194 u35 35) u44 44),(R Z7015 u104 104),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u108 Z600 108),(R Z4902 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1398 27),Z6342,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2353 u38 38),(R (R Z7178 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3240⟩,⟨⟨Z763,Z5462,Z763,Z763⟩,⟨(R u91 Z1596 91),Z6728,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2480 108),Z7357,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R Z5998 u104 104),Z1032,Z1032⟩,⟨(R u101 Z1936 101),(R (R Z6901 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2827 u56 56),Z7834,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z348 u69 69),(R Z4772 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1236,(R (R (R Z6192 u10 10) u74 74) u94 94),Z1236,Z1236⟩,⟨(R u108 Z2255 108),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z654,Z5116,Z654,Z654⟩,⟨Z1446,Z6488,Z1446,Z1446⟩,⟨Z2380,(R (R (R Z7230 u10 10) u74 74) u104 104),Z2380,Z2380⟩,Z3270⟩,⟨⟨Z787,Z5601,Z787,Z787⟩,⟨Z1629,(R (R Z6749 u10 10) u74 74),Z1629,Z1629⟩,⟨(R u82 Z2585 82),(R Z7442 u94 94),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3472⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3859,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u85 Z1124 85),(R Z6060 u94 94),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6926,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,Z2887⟩,⟨⟨(R Z403 u104 104),(R Z4811 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6225 u10 10) u74 74),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2272 108),Z7079,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z685,(R Z5189 u56 56),Z685,Z685⟩,⟨Z1509,Z6568,Z1509,Z1509⟩,⟨Z2417,(R (R Z7254 u10 10) u74 74),Z2417,Z2417⟩,Z3303⟩,⟨⟨Z813,(R Z5702 u56 56),Z813,Z813⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6781,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2663 52),Z7481,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3575⟩⟩,⟨⟨⟨Z191,(R (R Z4035 u8 8) u56 56),Z191,Z191⟩,⟨(R Z1174 u21 21),Z6096,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u121 Z2109 121),Z6977,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u91 Z548 91),(R Z4869 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),Z6301,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),Z7134,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3187⟩,⟨⟨Z726,(R Z5399 u56 56),Z726,Z726⟩,⟨Z1526,Z6683,Z1526,Z1526⟩,⟨Z2444,(R (R Z7291 u10 10) u74 74),Z2444,Z2444⟩,Z3337⟩,⟨⟨(R u82 Z920 82),(R Z5783 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u99 Z1796 99),(R Z6837 u94 94),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u101 Z2740 101),Z7673,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z982 91),Z5956,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),Z6883,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2795,Z7758,Z2795,Z2795⟩⟩,⟨⟨Z300,(R Z4756 u8 8),Z300,Z300⟩,⟨Z1206,Z6166,Z1206,Z1206⟩,⟨(R u108 (R u99 Z2201 99) 108),Z7026,(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u108 Z611 108),(R Z5038 u56 56),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1402 27),Z6455,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2361,(R (R Z7185 u10 10) u74 74),Z2361,Z2361⟩,Z3251⟩,⟨⟨Z770,(R Z5490 u56 56),Z770,Z770⟩,⟨Z1608,Z6732,Z1608,Z1608⟩,⟨(R u121 Z2525 121),(R Z7372 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6010,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u101 Z1940 101),(R (R Z6907 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2836,Z7846,Z2836,Z2836⟩⟩,⟨⟨Z380,(R (R Z4780 u8 8) u56 56),Z380,Z380⟩,⟨Z1246,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1246,Z1246⟩,⟨(R u108 Z2259 108),(R (R Z7051 u10 10) u74 74),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z665 u69 69),(R Z5134 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1488 85),(R Z6525 u94 94),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2386,(R (R Z7236 u10 10) u74 74),Z2386,Z2386⟩,Z3277⟩,⟨⟨(R Z799 u8 8),(R Z5634 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1649,(R (R (R Z6756 u10 10) u74 74) u104 104),Z1649,Z1649⟩,⟨Z2594,Z7451,Z2594,Z2594⟩,Z3536⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3866,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1131 85),Z6064,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2016,Z6934,Z2016,Z2016⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R u1 Z417 1),(R (R Z4834 u8 8) u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1330 u10 10),(R Z6249 u94 94),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2276,(R Z7110 u104 104),Z2276,Z2276⟩,Z3155⟩,⟨⟨(R Z694 u10 10),Z5261,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1513,(R Z6620 u104 104),Z1513,Z1513⟩,⟨Z2427,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2427,Z2427⟩,Z3308⟩,⟨⟨Z817,(R Z5734 u56 56),Z817,Z817⟩,⟨(R Z1734 u38 38),Z6787,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R u52 Z2672 52) u56 56),Z7488,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3602⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4539 u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1178 85),(R (R Z6102 u10 10) u74 74),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2134,(R Z6986 u94 94),Z2134,Z2134⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4879 u8 8) u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),Z6312,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),(R Z7150 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3198⟩,⟨⟨Z733,(R Z5408 u56 56),Z733,Z733⟩,⟨(R u27 Z1560 27),Z6703,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2451,Z7301,Z2451,Z2451⟩,Z3352⟩,⟨⟨(R u82 Z924 82),(R Z5819 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u99 Z1808 99),Z6846,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2753,Z7680,Z2753,Z2753⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3749,Z35,Z35⟩,⟨(R u52 Z1007 52),(R (R Z5964 u10 10) u74 74),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6890 u94 94),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2800,(R Z7803 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R Z324 u8 8),(R Z4761 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6173 u10 10) u74 74),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2209,Z7034,Z2209,Z2209⟩,(R u121 Z2981 121)⟩,⟨⟨Z642,(R Z5084 u56 56),Z642,Z642⟩,⟨(R u91 Z1423 91),(R Z6464 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2369,(R (R Z7192 u10 10) u74 74),Z2369,Z2369⟩,Z3259⟩,⟨⟨Z774,(R Z5504 u56 56),Z774,Z774⟩,⟨Z1618,Z6738,Z1618,Z1618⟩,⟨(R u52 Z2544 52),Z7424,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z6028,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u37 Z1960 37),(R (R Z6914 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2842⟩,⟨⟨Z385,(R Z4789 u8 8),Z385,Z385⟩,⟨Z1250,(R (R Z6210 u10 10) u74 74),Z1250,Z1250⟩,⟨(R u108 Z2263 108),Z7058,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3105⟩,⟨⟨(R Z670 u69 69),(R Z5153 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1501,Z6548,Z1501,Z1501⟩,⟨Z2398,(R (R (R Z7242 u10 10) u74 74) u94 94),Z2398,Z2398⟩,(R Z3289 u56 56)⟩,⟨⟨Z804,(R Z5648 u56 56),Z804,Z804⟩,⟨(R Z1653 u94 94),(R (R Z6762 u10 10) u74 74),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2642 u116 116),(R Z7465 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3546⟩⟩,⟨⟨⟨Z172,Z3879,Z172,Z172⟩,⟨(R u82 Z1140 82),Z6078,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6940,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R Z455 u74 74),(R Z4852 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1372 27),(R Z6262 u104 104),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2290 37),Z7116,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3173⟩,⟨⟨Z712,Z5297,Z712,Z712⟩,⟨Z1517,Z6653,Z1517,Z1517⟩,⟨Z2432,(R (R Z7278 u10 10) u74 74),Z2432,Z2432⟩,Z3313⟩,⟨⟨Z821,(R Z5747 u56 56),Z821,Z821⟩,⟨Z1752,Z6792,Z1752,Z1752⟩,⟨(R u37 Z2706 37),Z7646,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4657 u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1184,Z6122,Z1184,Z1184⟩,⟨(R u108 Z2145 108),Z6996,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z582,(R Z4887 u8 8),Z582,Z582⟩,⟨(R u91 Z1390 91),(R Z6320 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2336,Z7162,Z2336,Z2336⟩,(R Z3208 u94 94)⟩,⟨⟨Z752,Z5417,Z752,Z752⟩,⟨(R u27 Z1572 27),Z6715,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2464,Z7337,Z2464,Z2464⟩,Z3373⟩,⟨⟨(R u82 Z929 82),(R Z5848 u56 56),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6860 u104 104),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7695 u94 94),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 (R Z934 u81 81) 82),(R Z5864 u56 56),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u52 Z1834 52),Z6872,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2781,(R Z7743 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z288,(R (R Z4747 u8 8) u56 56),Z288,Z288⟩,⟨(R u85 Z1190 85),Z6132,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2160,(R Z7011 u104 104),Z2160,Z2160⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R (R Z4899 u8 8) u56 56),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1395 27),Z6332,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2348,(R (R Z7173 u10 10) u74 74),Z2348,Z2348⟩,Z3233⟩,⟨⟨Z758,Z5443,Z758,Z758⟩,⟨(R u91 Z1590 91),(R Z6723 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2473 108),(R Z7347 u94 94),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3757,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1026 82),(R Z5985 u94 94),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1896 101),Z6898,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2805,(R Z7810 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z336,(R Z4767 u8 8),Z336,Z336⟩,⟨Z1233,(R (R Z6188 u10 10) u74 74),Z1233,Z1233⟩,⟨(R u108 Z2252 108),(R (R Z7041 u10 10) u74 74),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z648,Z5100,Z648,Z648⟩,⟨(R u91 Z1428 91),Z6476,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2377,(R (R Z7200 u10 10) u74 74),Z2377,Z2377⟩,Z3265⟩,⟨⟨Z781,Z5591,Z781,Z781⟩,⟨Z1625,Z6746,Z1625,Z1625⟩,⟨(R u82 Z2574 82),Z7432,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3837,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,Z6042,Z1115,Z1115⟩,⟨(R u37 Z1974 37),(R Z6921 u94 94),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2855⟩,⟨⟨Z396,(R Z4802 u8 8),Z396,Z396⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6222 u10 10) u74 74),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2269 108),Z7072,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z679,(R Z5183 u56 56),Z679,Z679⟩,⟨Z1506,Z6558,Z1506,Z1506⟩,⟨Z2407,(R (R (R Z7249 u10 10) u74 74) u104 104),Z2407,Z2407⟩,Z3299⟩,⟨⟨Z810,(R Z5689 u56 56),Z810,Z810⟩,⟨(R Z1658 u94 94),Z6776,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u52 Z2657 52),Z7477,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3569⟩⟩,⟨⟨⟨Z188,Z3891,Z188,Z188⟩,⟨Z1168,Z6090,Z1168,Z1168⟩,⟨(R u121 Z2100 121),Z6972,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z541 91),(R (R Z4864 u8 8) u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1378 91),Z6285,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),(R Z7129 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3181⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z5371,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1522,Z6677,Z1522,Z1522⟩,⟨Z2438,(R (R Z7285 u10 10) u74 74),Z2438,Z2438⟩,Z3321⟩,⟨⟨Z827,(R Z5770 u56 56),Z827,Z827⟩,⟨(R Z1761 u97 97),(R Z6829 u94 94),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u101 Z2734 101),(R Z7662 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z971 91),(R Z5871 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u99 Z1848 99),Z6877,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2792,Z7754,Z2792,Z2792⟩⟩,⟨⟨(R Z296 u69 69),(R Z4753 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1201,Z6150,Z1201,Z1201⟩,⟨(R (R Z2195 u35 35) u44 44),Z7022,(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,(R u121 Z2974 121)⟩,⟨⟨Z608,(R Z4903 u8 8),Z608,Z608⟩,⟨(R u27 Z1399 27),Z6343,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2354 u38 38),(R (R (R Z7180 u10 10) u74 74) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3245⟩,⟨⟨Z764,(R Z5469 u56 56),Z764,Z764⟩,⟨(R u91 Z1597 91),Z6729,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2485 u104 104),Z7360,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3388⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3794,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1040 u116 116),Z6005,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1937 101),(R (R Z6902 u10 10) u74 74),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2829 u56 56),Z7835,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z349 u69 69),(R Z4774 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1237,(R (R Z6194 u10 10) u74 74),Z1237,Z1237⟩,⟨(R u108 Z2256 108),(R (R Z7047 u10 10) u74 74),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z656,(R Z5123 u56 56),Z656,Z656⟩,⟨Z1447,(R Z6494 u94 94),Z1447,Z1447⟩,⟨Z2381,(R (R Z7232 u10 10) u74 74),Z2381,Z2381⟩,Z3271⟩,⟨⟨Z789,(R Z5604 u56 56),Z789,Z789⟩,⟨Z1640,(R (R Z6752 u10 10) u74 74),Z1640,Z1640⟩,⟨(R u82 Z2586 82),Z7447,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3475⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R u85 Z1125 85),Z6061,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1998 101),Z6927,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2889⟩,⟨⟨(R Z404 u104 104),(R Z4816 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6227 u10 10) u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2273 108),Z7080,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z686,Z5191,Z686,Z686⟩,⟨Z1510,(R Z6606 u104 104),Z1510,Z1510⟩,⟨Z2418,(R (R Z7255 u10 10) u74 74),Z2418,Z2418⟩,Z3304⟩,⟨⟨Z814,(R Z5703 u56 56),Z814,Z814⟩,⟨Z1712,(R Z6782 u94 94),Z1712,Z1712⟩,⟨(R u52 Z2667 52),Z7482,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3578⟩⟩,⟨⟨⟨Z192,(R Z4175 u56 56),Z192,Z192⟩,⟨(R u85 Z1175 85),Z6098,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2112 u97 97),Z6979,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4872 u8 8) u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),Z6303,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),Z7135,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3192⟩,⟨⟨Z728,Z5401,Z728,Z728⟩,⟨(R u27 Z1554 27),Z6686,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2445,(R (R Z7292 u10 10) u74 74),Z2445,Z2445⟩,Z3339⟩,⟨⟨(R u82 Z921 82),(R Z5784 u56 56),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u99 Z1797 99),(R Z6840 u104 104),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7675,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3743,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,Z5958,Z989,Z989⟩,⟨(R u37 Z1880 37),(R (R Z6884 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2796,Z7760,Z2796,Z2796⟩⟩,⟨⟨(R Z321 u8 8),(R Z4757 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1212,Z6168,Z1212,Z1212⟩,⟨(R u108 Z2203 108),Z7028,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z612 u74 74),(R Z5053 u56 56),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1404 27),Z6456,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2362,(R (R Z7186 u10 10) u74 74),Z2362,Z2362⟩,Z3252⟩,⟨⟨Z771,Z5491,Z771,Z771⟩,⟨Z1614,Z6733,Z1614,Z1614⟩,⟨(R (R Z2537 u81 81) u97 97),Z7383,(R (R Z2537 u81 81) u97 97),(R (R Z2537 u81 81) u97 97)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z6022,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u101 Z1941 101),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2837,Z7847,Z2837,Z2837⟩⟩,⟨⟨Z381,(R Z4782 u8 8),Z381,Z381⟩,⟨Z1247,(R (R (R Z6203 u10 10) u74 74) u104 104),Z1247,Z1247⟩,⟨(R u108 Z2260 108),(R (R Z7052 u10 10) u74 74),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z666 u69 69),Z5136,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1489,(R Z6528 u94 94),Z1489,Z1489⟩,⟨Z2388,(R (R Z7237 u10 10) u74 74),Z2388,Z2388⟩,Z3280⟩,⟨⟨(R Z801 u8 8),Z5636,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1650,(R (R Z6758 u10 10) u74 74),Z1650,Z1650⟩,⟨(R Z2620 u35 35),Z7452,(R Z2620 u35 35),(R Z2620 u35 35)⟩,Z3539⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3868,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u82 Z1133 82),(R Z6070 u104 104),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6935 u94 94),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R Z2907 u116 116)⟩,⟨⟨(R u65 Z443 65),(R Z4836 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z6250 u94 94),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u37 Z2278 37),Z7112,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3158⟩,⟨⟨Z699,(R Z5264 u56 56),Z699,Z699⟩,⟨Z1514,(R Z6622 u104 104),Z1514,Z1514⟩,⟨Z2429,(R (R (R Z7269 u10 10) u74 74) u104 104),Z2429,Z2429⟩,Z3309⟩,⟨⟨Z818,Z5736,Z818,Z818⟩,⟨(R Z1735 u38 38),Z6788,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z7633 u94 94),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3603⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4563,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1181,(R (R Z6104 u10 10) u74 74),Z1181,Z1181⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6990 u94 94),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z558 91),(R Z4882 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),(R Z6317 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,Z7158,Z2329,Z2329⟩,Z3201⟩,⟨⟨Z739,(R Z5412 u56 56),Z739,Z739⟩,⟨(R u27 Z1565 27),Z6712,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2455,Z7304,Z2455,Z2455⟩,Z3353⟩,⟨⟨(R u82 Z925 82),(R Z5839 u56 56),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6847,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2758,Z7681,Z2758,Z2758⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3750,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z1008 52),Z5966,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1889 101),Z6891,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2801,(R Z7805 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z331,(R Z4762 u8 8),Z331,Z331⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6174 u10 10) u74 74),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u99 Z2211 99),Z7035,(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u121 Z2982 121)⟩,⟨⟨Z643,Z5089,Z643,Z643⟩,⟨(R u91 Z1424 91),Z6469,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2371,(R (R (R Z7194 u10 10) u74 74) u104 104),Z2371,Z2371⟩,Z3260⟩,⟨⟨Z775,(R Z5505 u56 56),Z775,Z775⟩,⟨Z1620,(R Z6740 u104 104),Z1620,Z1620⟩,⟨(R u52 Z2552 52),(R Z7426 u104 104),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z6030,Z1095,Z1095⟩,⟨(R u37 Z1961 37),(R (R Z6915 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2843⟩,⟨⟨Z387,(R Z4792 u8 8),Z387,Z387⟩,⟨Z1251,(R (R Z6212 u10 10) u74 74),Z1251,Z1251⟩,⟨(R u108 Z2264 108),(R Z7060 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z671,(R Z5168 u56 56),Z671,Z671⟩,⟨Z1502,Z6549,Z1502,Z1502⟩,⟨Z2401,(R (R (R Z7243 u10 10) u74 74) u94 94),Z2401,Z2401⟩,Z3291⟩,⟨⟨Z805,Z5656,Z805,Z805⟩,⟨(R Z1654 u94 94),(R (R Z6763 u10 10) u74 74),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u52 Z2649 52),(R Z7466 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3550⟩⟩,⟨⟨⟨Z173,Z3880,Z173,Z173⟩,⟨Z1148,Z6079,Z1148,Z1148⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6941,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R u27 Z518 27),(R (R Z4855 u8 8) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1373 27),Z6270,(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u37 Z2291 37),(R Z7118 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3174⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z5309 u56 56),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1518,Z6654,Z1518,Z1518⟩,⟨Z2433,(R (R Z7280 u10 10) u74 74),Z2433,Z2433⟩,Z3314⟩,⟨⟨Z823,(R Z5748 u56 56),Z823,Z823⟩,⟨Z1755,Z6819,Z1755,Z1755⟩,⟨(R u37 Z2708 37),Z7647,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4659 u56 56),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1186 85),Z6124,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2148,Z6998,Z2148,Z2148⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4888 u8 8),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u91 Z1391 91),Z6325,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2339,Z7164,Z2339,Z2339⟩,(R Z3209 u94 94)⟩,⟨⟨Z753,Z5431,Z753,Z753⟩,⟨(R u91 Z1580 91),Z6716,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2465,Z7338,Z2465,Z2465⟩,Z3375⟩,⟨⟨(R u82 (R Z930 u81 81) 82),(R Z5849 u56 56),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z6861 u104 104),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7720 u94 94),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z941 27),(R Z5865 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u52 Z1837 52),Z6873,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2784,(R Z7745 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z293,(R Z4749 u8 8),Z293,Z293⟩,⟨Z1193,(R Z6138 u104 104),Z1193,Z1193⟩,⟨(R Z2168 u74 74),(R Z7013 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u57 Z2955 57)⟩,⟨⟨Z596,(R (R Z4900 u8 8) u56 56),Z596,Z596⟩,⟨(R u27 Z1396 27),Z6340,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2350 u38 38),(R (R Z7176 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3234⟩,⟨⟨Z759,Z5452,Z759,Z759⟩,⟨(R u91 Z1591 91),Z6725,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2474 108),(R Z7350 u94 94),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1027 82),(R Z5988 u94 94),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1901 101),Z6899,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,(R Z7815 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z346,(R Z4769 u8 8),Z346,Z346⟩,⟨Z1234,(R (R (R Z6189 u10 10) u74 74) u94 94),Z1234,Z1234⟩,⟨(R u108 Z2253 108),(R (R (R Z7042 u10 10) u74 74) u94 94),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z650,(R Z5111 u56 56),Z650,Z650⟩,⟨(R u91 Z1429 91),Z6481,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2378,(R (R (R Z7227 u10 10) u74 74) u94 94),Z2378,Z2378⟩,Z3267⟩,⟨⟨Z783,(R Z5594 u56 56),Z783,Z783⟩,⟨Z1626,Z6747,Z1626,Z1626⟩,⟨(R u82 Z2577 82),(R Z7434 u94 94),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3469⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3840,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R Z1117 u18 18) u21 21),Z6054,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 (R u99 Z1995 99) 101),Z6922,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,Z2856⟩,⟨⟨(R Z401 u104 104),(R Z4806 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6223 u10 10) u74 74),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2270 108),(R Z7074 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z680,(R Z5187 u56 56),Z680,Z680⟩,⟨Z1507,Z6562,Z1507,Z1507⟩,⟨Z2412,(R (R Z7251 u10 10) u74 74),Z2412,Z2412⟩,Z3301⟩,⟨⟨Z811,Z5691,Z811,Z811⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6777,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2661 52),Z7478,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3570⟩⟩,⟨⟨⟨Z189,(R Z4015 u8 8),Z189,Z189⟩,⟨(R Z1169 u21 21),Z6092,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u121 Z2102 121),(R Z6974 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z544 91),(R Z4865 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),Z6286,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),Z7131,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3184⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z5372,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1524,Z6679,Z1524,Z1524⟩,⟨Z2439,(R (R Z7286 u10 10) u74 74),Z2439,Z2439⟩,Z3322⟩,⟨⟨Z828,(R Z5775 u56 56),Z828,Z828⟩,⟨(R Z1762 u97 97),(R Z6833 u94 94),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7664 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z979 91),(R (R Z5886 u10 10) u74 74),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6881,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2793,Z7756,Z2793,Z2793⟩⟩,⟨⟨(R Z297 u69 69),(R Z4754 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1202,Z6158,Z1202,Z1202⟩,⟨(R u108 Z2197 108),Z7024,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u108 Z609 108),(R Z4948 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1400 27),Z6453,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2355 u38 38),(R (R Z7182 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3246⟩,⟨⟨Z765,(R Z5477 u56 56),Z765,Z765⟩,⟨(R u91 Z1598 91),Z6730,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),Z7361,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3390⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u85 Z1070 85),Z6006,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1938 101),(R (R Z6905 u10 10) u74 74),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2830 u56 56),Z7836,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z350 u69 69),(R Z4776 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1240,(R (R Z6196 u10 10) u74 74),Z1240,Z1240⟩,⟨(R u108 Z2257 108),(R (R Z7048 u10 10) u74 74),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z660,Z5125,Z660,Z660⟩,⟨Z1470,(R Z6496 u94 94),Z1470,Z1470⟩,⟨Z2382,(R (R Z7233 u10 10) u74 74),Z2382,Z2382⟩,Z3274⟩,⟨⟨Z793,Z5606,Z793,Z793⟩,⟨Z1641,(R (R (R Z6753 u10 10) u74 74) u94 94),Z1641,Z1641⟩,⟨(R u82 Z2587 82),Z7448,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3527⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨(R u85 (R u82 Z1127 82) 85),Z6062,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u101 Z1999 101),Z6929,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2894⟩,⟨⟨(R Z405 u104 104),(R (R Z4822 u8 8) u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6232 u10 10) u74 74),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2274 108),Z7081,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z687,(R Z5218 u56 56),Z687,Z687⟩,⟨Z1511,(R Z6608 u104 104),Z1511,Z1511⟩,⟨Z2420,(R (R Z7256 u10 10) u74 74),Z2420,Z2420⟩,Z3305⟩,⟨⟨Z815,(R Z5713 u56 56),Z815,Z815⟩,⟨Z1726,Z6783,Z1726,Z1726⟩,⟨(R (R u52 Z2669 52) u56 56),Z7486,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3579⟩⟩,⟨⟨⟨Z193,(R Z4299 u56 56),Z193,Z193⟩,⟨(R u85 Z1176 85),Z6100,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2117,Z6980,Z2117,Z2117⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z554 91),(R Z4874 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),Z6304,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),Z7136,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3195⟩,⟨⟨Z729,Z5402,Z729,Z729⟩,⟨(R u27 Z1558 27),Z6688,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2449,(R Z7296 u94 94),Z2449,Z2449⟩,Z3341⟩,⟨⟨(R u82 Z922 82),(R Z5785 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u99 Z1798 99),Z6842,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7676,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R (R Z5961 u10 10) u74 74),Z995,Z995⟩,⟨(R u37 Z1885 37),Z6886,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2797,Z7761,Z2797,Z2797⟩⟩,⟨⟨(R Z322 u8 8),(R Z4758 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1222 u8 8),(R (R Z6170 u10 10) u74 74),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7029,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z618,(R Z5069 u56 56),Z618,Z618⟩,⟨(R u91 Z1421 91),(R Z6461 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2365,(R (R Z7190 u10 10) u74 74),Z2365,Z2365⟩,Z3257⟩,⟨⟨Z772,Z5492,Z772,Z772⟩,⟨Z1616,Z6736,Z1616,Z1616⟩,⟨Z2541,Z7385,Z2541,Z2541⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3814,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6024,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1957 u104 104),(R (R Z6911 u10 10) u74 74),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2839,Z7848,Z2839,Z2839⟩⟩,⟨⟨Z382,(R Z4783 u8 8),Z382,Z382⟩,⟨Z1248,(R (R (R Z6204 u10 10) u74 74) u104 104),Z1248,Z1248⟩,⟨(R u108 Z2261 108),Z7056,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z668 u69 69),(R Z5144 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1493 85),(R Z6538 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2389,(R (R (R Z7238 u10 10) u74 74) u94 94),Z2389,Z2389⟩,Z3283⟩,⟨⟨(R Z802 u8 8),(R Z5639 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1651,(R (R Z6759 u10 10) u74 74),Z1651,Z1651⟩,⟨(R u99 Z2632 99),(R Z7462 u104 104),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3542⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3873,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u82 Z1134 82),(R Z6072 u104 104),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6936,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R u65 Z447 65),(R (R Z4845 u8 8) u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1356 u74 74) u94 94),Z6254,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R u37 Z2285 37),Z7113,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3166⟩,⟨⟨Z701,(R Z5273 u56 56),Z701,Z701⟩,⟨Z1515,(R Z6624 u104 104),Z1515,Z1515⟩,⟨Z2430,(R (R (R Z7270 u10 10) u74 74) u104 104),Z2430,Z2430⟩,Z3310⟩,⟨⟨Z819,Z5737,Z819,Z819⟩,⟨Z1736,Z6790,Z1736,Z1736⟩,⟨Z2700,(R Z7641 u94 94),Z2700,Z2700⟩,Z3613⟩⟩,⟨⟨⟨Z247,(R Z4573 u56 56),Z247,Z247⟩,⟨Z1182,Z6106,Z1182,Z1182⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6993 u104 104),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u121 Z2945 121)⟩,⟨⟨Z560,(R (R Z4885 u8 8) u56 56),Z560,Z560⟩,⟨(R u91 Z1388 91),(R Z6318 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2332,Z7160,Z2332,Z2332⟩,(R Z3206 u94 94)⟩,⟨⟨Z747,(R Z5413 u56 56),Z747,Z747⟩,⟨(R u27 Z1570 27),Z6713,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2461 u44 44),Z7333,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3359⟩,⟨⟨(R u82 Z927 82),(R Z5843 u56 56),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6857 u104 104),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2760,(R Z7691 u94 94),Z2760,Z2760⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1016 82),Z5972,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1891 101),(R Z6893 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2802,(R Z7806 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z332,(R (R Z4764 u8 8) u56 56),Z332,Z332⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6185 u10 10) u74 74),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u99 Z2214 99),Z7036,(R u99 Z2214 99),(R u99 Z2214 99)⟩,Z2998⟩,⟨⟨Z644,Z5090,Z644,Z644⟩,⟨(R u91 Z1425 91),Z6471,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2374,(R (R Z7196 u10 10) u74 74),Z2374,Z2374⟩,Z3262⟩,⟨⟨Z776,(R Z5538 u56 56),Z776,Z776⟩,⟨Z1621,Z6742,Z1621,Z1621⟩,⟨(R u52 Z2553 52),Z7428,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1109,Z6032,Z1109,Z1109⟩,⟨(R u37 Z1962 37),(R (R Z6916 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2845⟩,⟨⟨Z390,(R (R Z4795 u8 8) u56 56),Z390,Z390⟩,⟨Z1252,(R (R Z6213 u10 10) u74 74),Z1252,Z1252⟩,⟨(R u108 Z2265 108),Z7067,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z673,(R Z5174 u56 56),Z673,Z673⟩,⟨Z1503,Z6550,Z1503,Z1503⟩,⟨Z2403,(R (R (R Z7245 u10 10) u74 74) u94 94),Z2403,Z2403⟩,Z3293⟩,⟨⟨Z806,(R Z5659 u56 56),Z806,Z806⟩,⟨(R Z1655 u94 94),(R Z6768 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u52 Z2651 52),(R Z7467 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3551⟩⟩,⟨⟨⟨Z184,Z3881,Z184,Z184⟩,⟨Z1154,Z6081,Z1154,Z1154⟩,⟨(R u57 Z2067 57),Z6943,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u27 Z520 27),(R Z4856 u8 8),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1375 27),Z6272,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u37 Z2294 37),(R Z7122 u94 94),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3175⟩,⟨⟨(R Z719 u74 74),(R Z5323 u56 56),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1519,Z6656,Z1519,Z1519⟩,⟨Z2434,(R (R Z7281 u10 10) u74 74),Z2434,Z2434⟩,Z3315⟩,⟨⟨Z824,(R Z5749 u56 56),Z824,Z824⟩,⟨Z1756,(R Z6821 u104 104),Z1756,Z1756⟩,⟨(R u37 Z2714 37),Z7649,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3619⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4715 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1187 85),Z6129,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2154 108),Z6999,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z4890 u8 8) u56 56),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1392 91),Z6328,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2341,Z7165,Z2341,Z2341⟩,(R Z3210 u94 94)⟩,⟨⟨Z754,Z5432,Z754,Z754⟩,⟨(R u91 Z1584 91),Z6719,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2467 108),Z7340,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3376⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R Z5857 u56 56),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1818,(R Z6862 u104 104),Z1818,Z1818⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7721 u94 94),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33220 ok33220)
