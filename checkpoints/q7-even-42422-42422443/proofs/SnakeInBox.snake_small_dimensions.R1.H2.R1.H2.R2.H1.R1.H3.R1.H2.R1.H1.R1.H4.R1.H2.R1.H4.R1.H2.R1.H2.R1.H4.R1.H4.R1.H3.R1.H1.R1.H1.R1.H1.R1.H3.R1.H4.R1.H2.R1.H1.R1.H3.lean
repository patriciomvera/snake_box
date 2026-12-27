import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s40915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 8781532972581023940640) (lf 57349)) (node (lf 8486285992611741450374) (lf 864793392365174842) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127556839325832) (lf 1117002669220626460) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150634525732254580904) (lf 1153049059969204328) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918828892453707914) (lf 3293533) (lf 8560280145480326545468) (lf 918828892453707914)) (node (lf 12685090997) (lf 1144037463741677664) (lf 12685090997) (lf 12685090997)) (node (lf 16443416773) (lf 900825490133614636) (lf 16443416773) (lf 16443416773)) (node (lf 7315726417) (lf 130851279847436) (lf 7315726417) (lf 7315726417))) (node (node (lf 6862900449933387776138) (lf 13422952515) (lf 9445804944504986124382) (lf 6862900449933387776138)) (node (lf 68723839311931) (lf 963864887921655852) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298154428528259072156) (lf 12013600776) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141303956185273) (lf 103364428267546) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53330676293661) (lf 878300893987373086) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 9150548914451132366872) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 98416626106394) (lf 1876069) (lf 1876069)) (node (lf 141304358887615) (lf 140753058660456) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335443) (lf 3375413) (lf 8781650066171335786528) (lf 1335443)) (node (lf 1044936279962468488) (lf 109964250579008) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695883) (lf 9371972895929856196636) (lf 1695883) (lf 1695883)) (node (lf 7315742821) (lf 103363220307976) (lf 7315742821) (lf 7315742821))) (node (node (lf 12147957907) (lf 3375473) (lf 8191345268403510935620) (lf 12147957907)) (node (lf 2023609) (lf 1144052856904466556) (lf 2023609) (lf 2023609)) (node (lf 5839167513) (lf 9297969756748374245422) (lf 5839167513) (lf 5839167513)) (node (lf 111830139851395718072385586) (lf 720652911562194956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478164998020239958042) (lf 139651064135806) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570745373) (lf 954865385248292922) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862815) (lf 9395658764) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816731) (lf 140748226822176) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677893785) (lf 878307491728326696) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197728417) (lf 8412471988117571960860) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906709733) (lf 135804450734128) (lf 15906709733) (lf 15906709733)) (node (lf 70927023808609) (lf 999883785980215322) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 891803995751907463) (lf 3375425) (lf 1062957271447273520) (lf 891803995751907463)) (node (lf 59927477723149) (lf 123158725681248) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376005711) (lf 7822257249148155150376) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598604) (lf 1044909887320358920) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268893331) (lf 3219847) (lf 1153030364848586822) (lf 10268893331)) (node (lf 4362543145) (lf 1008892088102420508) (lf 4362543145) (lf 4362543145)) (node (lf 8255135771) (lf 1008916280176803898) (lf 8255135771) (lf 8255135771)) (node (lf 8121131109) (lf 1152998479011119116) (lf 8121131109) (lf 8121131109))) (node (node (lf 121508719763613) (lf 1035911486507892760) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472885) (lf 126457260146790) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838175) (lf 1112511163147206668) (lf 8657838175) (lf 8657838175)) (node (lf 141304224768237) (lf 129754989428796) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 319523) (lf 864785695783780396) (lf 319523) (lf 319523)) (node (lf 1459212463387459588) (lf 9371720694350722990108) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108608413863) (lf 1112516664463523908) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304359002337) (lf 999883785980477466) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 756688309946753158) (lf 3195211) (lf 1062970465587003440) (lf 756688309946753158)) (node (lf 35737416622121) (lf 1144030866671910996) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 8486529186987256873000) (lf 14698569875) (lf 14698569875)) (node (lf 1144045712696983726) (lf 8560280116893024223240) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893321) (lf 107212853870620) (lf 1071977664975962192) (lf 10268893321)) (node (lf 1531963) (lf 1144001176435408926) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 1035953272043389028) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547861) (lf 1044912086343876620) (lf 16443547861) (lf 16443547861))) (node (node (lf 122608365609119) (lf 109964250284060) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592303) (lf 1117019161089736806) (lf 4362592303) (lf 4362592303)) (node (lf 123710025212065) (lf 1466448) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445872513900345131228) (lf 14764703824) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125356406538402) (lf 1035935128356700206) (lf 125356406538402) (lf 125356406538402)) (node (lf 118210990497927) (lf 9297969746852769595420) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258153) (lf 129754385449040) (lf 7047258153) (lf 7047258153)) (node (lf 3547567) (lf 999887084515098656) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3211553) (lf 8781541979780278698016) (lf 286727)) (node (lf 10920940896786848227366) (lf 954870335869190202) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 745539) (lf 9150539909450900865052) (lf 745539) (lf 745539)) (node (lf 7449976939) (lf 76974940848136) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731932296) (lf 3277151) (lf 8117459212916736180292) (lf 9731932296)) (node (lf 16443220149) (lf 1135032459752079460) (lf 16443220149) (lf 16443220149)) (node (lf 6376054855) (lf 1008916279237279788) (lf 6376054855) (lf 6376054855)) (node (lf 7315529777) (lf 6936669403027247153164) (lf 7315529777) (lf 7315529777))) (node (node (lf 8043618172539877081226) (lf 117657408987222) (lf 9445804952201567518828) (lf 8043618172539877081226)) (node (lf 33539064438813) (lf 837765197866680366) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690001951) (lf 98415417884680) (lf 53332690001951) (lf 53332690001951)) (node (lf 1121531563521933496) (lf 127553684439066) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10625756967207516209176) (lf 1008893187278503966) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862567473) (lf 7822131141761518780444) (lf 70922862567473) (lf 70922862567473)) (node (lf 107598678076773038304280644) (lf 1071955127940530202) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 140203773386943) (lf 720660605996105754) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 872488965) (lf 3522869) (lf 9445777888822361391136) (lf 872488965)) (node (lf 1342130966965370924) (lf 1008913531800387648) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1794187) (lf 9372080982320913285148) (lf 1794187) (lf 1794187)) (node (lf 8389501029) (lf 129751499767816) (lf 8389501029) (lf 8389501029))) (node (node (lf 14295670931) (lf 3482023) (lf 8707863109667572662340) (lf 14295670931)) (node (lf 1564839) (lf 109961364504600) (lf 1564839) (lf 1564839)) (node (lf 8120967253) (lf 7084387492795500675124) (lf 8120967253) (lf 8120967253)) (node (lf 2007251) (lf 8707583855704349605900) (lf 2007251) (lf 2007251))) (node (node (lf 121506840682651) (lf 878294296514854936) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557187765) (lf 1144016569598197818) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194702) (lf 806229005090111500) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9372081034554964132026) (lf 655408) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123708011454621) (lf 1008898684836642856) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545760) (lf 9371702679952213475356) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134706081079493) (lf 135805524607024) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023611969) (lf 7305757414586021543962) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1188972293469052934) (lf 3547567) (lf 990900775847247920) (lf 1188972293469052934)) (node (lf 130304812884109) (lf 136352864755832) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449862223) (lf 9298023796645367906344) (lf 7449862223) (lf 7449862223)) (node (lf 9298226494919463764140) (lf 8117414143935113560072) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546515) (lf 3441021) (lf 9445723866517553774662) (lf 10671546515)) (node (lf 8120639529) (lf 1134992877669023772) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 9298167921729048674362) (lf 14832853147) (lf 14832853147)) (node (lf 8389566549) (lf 8560136003903971360780) (lf 8389566549) (lf 8389566549))) (node (node (lf 121508719730829) (lf 1135014318682636312) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 1008922874427998292) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329633) (lf 1153019920293822476) (lf 70925010329633) (lf 70925010329633)) (node (lf 139105067180221) (lf 13153992772) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11611218083) (lf 1008900883859898412) (lf 11611218083) (lf 11611218083)) (node (lf 8412670172896167502018) (lf 7822203199355556839452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266394278) (lf 1112519962998456388) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358772929) (lf 8191345245313766752282) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 900812294652559497) (lf 3342667) (lf 1071978764487606320) (lf 900812294652559497)) (node (lf 3288703017) (lf 1117010368419266646) (lf 3288703017) (lf 3288703017)) (node (lf 5704933445) (lf 9372080988917983051816) (lf 5704933445) (lf 5704933445)) (node (lf 9372022478413690945710) (lf 8707908112678497615880) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12416393353) (lf 107213659177000) (lf 1071978764487606352) (lf 12416393353)) (node (lf 138001528627387) (lf 864783497096069160) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839492372788973043740) (lf 9150548947436481200212) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 991351) (lf 8191345237617185357836) (lf 991351) (lf 991351))) (node (node (lf 999887088878043286) (lf 963877533110681628) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4228341791) (lf 900805697581842456) (lf 4228341791) (lf 4228341791)) (node (lf 123709958095008) (lf 16577691740) (lf 123709958095008) (lf 123709958095008)) (node (lf 9335178535360133824700) (lf 15972810832) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3154452519) (lf 837768496066019380) (lf 3154452519) (lf 3154452519)) (node (lf 7896134315035445444742) (lf 8264979100320919928860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659657) (lf 140754065293392) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227913) (lf 7231970441589584003104) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548899) (lf 3408169) (lf 1044923081460154400) (lf 548899)) (node (lf 10920940896786848227336) (lf 1026922978950807610) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1695949) (lf 9371909845535072895004) (lf 1695949) (lf 1695949)) (node (lf 876643) (lf 7305541231908302716936) (lf 876643) (lf 876643))) (node (node (lf 1812127763) (lf 3424613) (lf 8781541999571487998020) (lf 1812127763)) (node (lf 466983) (lf 1117019164512288870) (lf 466983) (lf 466983)) (node (lf 122609976533143) (lf 9150539918246993887276) (lf 122609976533143) (lf 122609976533143)) (node (lf 8657707057) (lf 8191048000041778364428) (lf 8657707057) (lf 8657707057))) (node (node (lf 51129505521691) (lf 125353990381668) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738221977629) (lf 1135002773273673774) (lf 35738221977629) (lf 35738221977629)) (node (lf 105784551419033653416149022) (lf 990890333439754248) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389615723) (lf 103364830920736) (lf 8389615723) (lf 8389615723))) (node (node (lf 123705863954589) (lf 1116999920575774750) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288241696) (lf 9150296715071022415900) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 130307766132963) (lf 1112516662047604768) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881518900173848766) (lf 8560009910810986151962) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 990895278289027120) (lf 2617319431)) (node (lf 3288702989) (lf 1116998270033264704) (lf 3288702989) (lf 3288702989)) (node (lf 15906480325) (lf 9371720695450234617886) (lf 15906480325) (lf 15906480325)) (node (lf 13429788191944845590572) (lf 693629114774667272) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14295670941) (lf 3252619) (lf 9445777908613570691140) (lf 14295670941)) (node (lf 2023591) (lf 774704907478728732) (lf 2023591) (lf 2023591)) (node (lf 1549304248956272724) (lf 8265006135112823734324) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056419) (lf 882782497342357516) (lf 2056419) (lf 2056419))) (node (node (lf 103914386186381) (lf 878307490654584856) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399665325) (lf 1026926277821235264) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918370892693662) (lf 135799081664524) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889361469) (lf 15838576688) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123708011454609) (lf 1035935127954047016) (lf 123708011454609) (lf 123708011454609)) (node (lf 565315) (lf 7084324429206577840156) (lf 565315) (lf 565315)) (node (lf 9003074085041039229124) (lf 882808893070671932) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 8658067553) (lf 8781496940485470027802) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 110510650499207) (lf 3260741) (lf 1071965570347876400) (lf 110510650499207)) (node (lf 12752117926) (lf 139651400097918) (lf 12752117926) (lf 12752117926)) (node (lf 130856783569094) (lf 7896161319033439420456) (lf 130856783569094) (lf 130856783569094)) (node (lf 8523735147) (lf 8707745983091911983112) (lf 8523735147) (lf 8523735147))) (node (node (lf 14429642887) (lf 3408255) (lf 8707908146763358076998) (lf 14429642887)) (node (lf 16711622837) (lf 783713206245113886) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 9371954901322555981888) (lf 14698569883) (lf 14698569883)) (node (lf 7852433461) (lf 8560172032700990390284) (lf 7852433461) (lf 7852433461))) (node (node (lf 52229017165847) (lf 878294296783290396) (lf 52229017165847) (lf 52229017165847)) (node (lf 7084401006900703232156) (lf 1117010364996714582) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010313297) (lf 1466416) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719037) (lf 130855037943876) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15369347235) (lf 1135001673426501676) (lf 15369347235) (lf 15369347235)) (node (lf 1026937276964839618) (lf 8486285986010308657180) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1908841) (lf 1112510067527876678) (lf 1908841) (lf 1908841)) (node (lf 141303956119745) (lf 9445723842328297963546) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 147336437276676) (lf 3260753) (lf 7305793462074738245692) (lf 147336437276676)) (node (lf 483379) (lf 1026943873429831776) (lf 483379) (lf 483379)) (node (lf 7852433477) (lf 900818893063749676) (lf 7852433477) (lf 7852433477)) (node (lf 7449976881) (lf 103363488743436) (lf 7449976881) (lf 7449976881))) (node (node (lf 32437673631771) (lf 107214061830190) (lf 1153052355081388112) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 1116985076229275688) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218709) (lf 9298276029010826690656) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089207) (lf 8560289126291302236172) (lf 2089207) (lf 2089207))) (node (node (lf 999903581552459926) (lf 1035935127148740636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575611) (lf 9150359763266782461976) (lf 12953575611) (lf 12953575611)) (node (lf 1859683) (lf 15838666860) (lf 1859683) (lf 1859683)) (node (lf 115457138711704186634747966) (lf 129757136912476) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11745435815) (lf 954870335466537012) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147973) (lf 9371783744745506291740) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 1062970466325332060) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244301) (lf 8707709967489032486944) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 8707854082677108604960) (lf 1597575)) (node (lf 12416524425) (lf 1116999922454822970) (lf 12416524425) (lf 12416524425)) (node (lf 1679499) (lf 9371954881531346681884) (lf 1679499) (lf 1679499)) (node (lf 16846266603) (lf 8559919828922833928200) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403111059) (lf 3408231) (lf 1044942872669454404) (lf 10403111059)) (node (lf 1515699) (lf 1135043458626453624) (lf 1515699) (lf 1515699)) (node (lf 1108007568553853078) (lf 9298167914032467279916) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13577380158383141290032) (lf 9445426597056309575692) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 33537319477261) (lf 136352529252472) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311901) (lf 1008905282241953844) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862871) (lf 1112516660436992008) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980599019) (lf 120957017227296) (lf 16980599019) (lf 16980599019))) (node (node (lf 106113677910161) (lf 878296496611885096) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691421857) (lf 7084306414808068325404) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676963) (lf 107764152565808) (lf 15906676963) (lf 15906676963)) (node (lf 8658083965) (lf 882790193923751962) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11208302727) (lf 3195197) (lf 107757508788272) (lf 11208302727)) (node (lf 7315234829) (lf 1144019867797536832) (lf 7315234829) (lf 7315234829)) (node (lf 15906480269) (lf 6862999535715749363752) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590605) (lf 882780298319101960) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 116560313417874) (lf 3449251) (lf 990900775847329862) (lf 116560313417874)) (node (lf 4362543157) (lf 864776900026302492) (lf 4362543157) (lf 4362543157)) (node (lf 6376104027) (lf 9298167918430513791028) (lf 6376104027) (lf 6376104027)) (node (lf 1728691) (lf 999876089398820876) (lf 1728691) (lf 1728691))) (node (node (lf 12684894365) (lf 1008889888743620632) (lf 12684894365) (lf 12684894365)) (node (lf 139100906021037) (lf 116561655496788) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690051153) (lf 1112497969007476748) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852675792889672658419772) (lf 108864268189756) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8265006124671624773776) (lf 878297596391964716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1728707) (lf 8412490002516081475612) (lf 1728707) (lf 1728707)) (node (lf 131407277777123) (lf 1112497972765573188) (lf 131407277777123) (lf 131407277777123)) (node (lf 8658034753) (lf 8707745992987516633114) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 92919001391241) (lf 3211591) (lf 129749620490288) (lf 92919001391241)) (node (lf 130854635823270) (lf 1026937276360065108) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698586323) (lf 9150548923247225389096) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 9445624753240890982408) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31338296188937) (lf 83572548526104) (lf 9445795924111591833670) (lf 31338296188937)) (node (lf 12416524441) (lf 963857191340261406) (lf 12416524441) (lf 12416524441)) (node (lf 53332555816989) (lf 1008923977697722454) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114357) (lf 8707754992490189996044) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357615255) (lf 878300893853155356) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298010295745849426076) (lf 1117015862554853472) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6510223393) (lf 16577429564) (lf 6510223393) (lf 6510223393)) (node (lf 139104664527069) (lf 127556637229126) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15369412777) (lf 878307492130979886) (lf 15369412777) (lf 15369412777)) (node (lf 12027736546106338197510) (lf 6862999529118679597084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121032807) (lf 1153030368271532102) (lf 8121032807) (lf 8121032807)) (node (lf 1157564758855778496) (lf 882793492458635296) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 95118293082253) (lf 3277145) (lf 8781532987974186729532) (lf 95118293082253)) (node (lf 1466515) (lf 1117015865977405536) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 900822191598682156) (lf 14295916741) (lf 14295916741)) (node (lf 8657952849) (lf 120955675049996) (lf 8657952849) (lf 8657952849))) (node (node (lf 10404369013426366930962) (lf 107214867136570) (lf 8707908158857985982556) (lf 10404369013426366930962)) (node (lf 1548349) (lf 810742500590780460) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344076) (lf 9372081032898448162936) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8658034793) (lf 8781713105571002810380) (lf 8658034793) (lf 8658034793))) (node (node (lf 35736342749209) (lf 1135014318951071772) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325103) (lf 7896161310237346398232) (lf 12819325103) (lf 12819325103)) (node (lf 15772459235) (lf 16577839214) (lf 15772459235) (lf 15772459235)) (node (lf 141304358985967) (lf 129757271130206) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15503515811) (lf 1035935128759353396) (lf 15503515811) (lf 15503515811)) (node (lf 127556839325892) (lf 963880281889751068) (lf 127556839325892) (lf 127556839325892)) (node (lf 136904835670185) (lf 1062971565098647603) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162395) (lf 8117450185926272122912) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 9445615759235775758368) (lf 155653)) (node (lf 1384489) (lf 878307492936286266) (lf 1384489) (lf 1384489)) (node (lf 127556839309448) (lf 1135017067730141212) (lf 127556839309448) (lf 127556839309448)) (node (lf 1117020816129196200) (lf 1153057309863182440) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 88520417976457) (lf 3342685) (lf 8781641074365243818044) (lf 88520417976457)) (node (lf 12685090997) (lf 1035953271707844708) (lf 12685090997) (lf 12685090997)) (node (lf 1098999269653364932) (lf 8265006130714777223212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7315726385) (lf 140746884644876) (lf 7315726385) (lf 7315726385))) (node (node (lf 8043492070650799079562) (lf 13423370384) (lf 8781713156148537688168) (lf 8043492070650799079562)) (node (lf 33539064504365) (lf 1008900884195442732) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976408625308) (lf 16577003528) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153058410315284712) (lf 108861986488346) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 53330676293657) (lf 864777999202385950) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 9150593950447406153752) (lf 17114325151) (lf 17114325151)) (node (lf 64328745951333) (lf 990890334647713818) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358756543) (lf 130857722298476) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597587) (lf 3391797) (lf 9445732852826087604256) (lf 1597587)) (node (lf 3959808045) (lf 954870336271843392) (lf 3959808045) (lf 3959808045)) (node (lf 1794243) (lf 9150620974244193681436) (lf 1794243) (lf 1794243)) (node (lf 7315742765) (lf 107761266884616) (lf 7315742765) (lf 7315742765))) (node (node (lf 14295441555) (lf 3408241) (lf 8560280149878373056580) (lf 14295441555)) (node (lf 1564851) (lf 702645114417414168) (lf 1564851) (lf 1564851)) (node (lf 8120967255) (lf 9297996778346138517550) (lf 8120967255) (lf 8120967255)) (node (lf 2023669) (lf 8117288045344570212364) (lf 2023669) (lf 2023669))) (node (node (lf 10805813403) (lf 702645114081869848) (lf 10805813403) (lf 10805813403)) (node (lf 95507501207548606221221916) (lf 1008908580776837178) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 122610245099679) (lf 12013633548) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816699) (lf 12616958000) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863938201) (lf 109964250382376) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197695649) (lf 8486258964412544385052) (lf 141300197695649) (lf 141300197695649)) (node (lf 134705812644037) (lf 122057803939888) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023808577) (lf 1044919782925008922) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1122313) (lf 3408193) (lf 1071964470836232240) (lf 1122313)) (node (lf 12684992653) (lf 125357748478052) (lf 12684992653) (lf 12684992653)) (node (lf 7449747535) (lf 8264979106917989695528) (lf 7449747535) (lf 7449747535)) (node (lf 1135037413930598572) (lf 1062924286098276360) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671562903) (lf 3375485) (lf 8191345269503022563398) (lf 10671562903)) (node (lf 4362543129) (lf 1026906486611935260) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 1135017069743407162) (lf 14967087323) (lf 14967087323)) (node (lf 8121131093) (lf 7231970430594467725324) (lf 8121131093) (lf 8121131093))) (node (node (lf 12684861581) (lf 1035935126880305176) (lf 12684861581) (lf 12684861581)) (node (lf 106115557073053) (lf 136352864796792) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510338081) (lf 1044933529236733964) (lf 6510338081) (lf 6510338081)) (node (lf 141304224768221) (lf 130854501072956) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 811043) (lf 878307491996762156) (lf 811043) (lf 811043)) (node (lf 1459221259480481796) (lf 6862972507520915324956) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407143526599) (lf 1062957276212330564) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304359002305) (lf 1044919782925271066) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 900803498022609030) (lf 3244363) (lf 1071977664975962160) (lf 900803498022609030)) (node (lf 3288719401) (lf 1008923977362178134) (lf 3288719401) (lf 3288719401)) (node (lf 8043744303020015894674) (lf 9150611973642008690728) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1076488969238724782) (lf 8707854069482969071624) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 88520954929289) (lf 86871083409438) (lf 1153042459476590672) (lf 88520954929289)) (node (lf 4094124059) (lf 774711504548495400) (lf 4094124059) (lf 4094124059)) (node (lf 12839492374438441861204) (lf 1117018065336205412) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443547829) (lf 1062926485121794060) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218076311) (lf 954848892238331932) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592287) (lf 1135043455203901560) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490593) (lf 974928) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345131196) (lf 14898937936) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125356406571170) (lf 1116999921649516590) (lf 125356406571170) (lf 125356406571170)) (node (lf 127007083520135) (lf 7084387479601361141788) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500738601) (lf 130853897093200) (lf 66527500738601) (lf 66527500738601)) (node (lf 3383707) (lf 1044923081459892256) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3277089) (lf 9445624766435030515744) (lf 548871)) (node (lf 10920940892388331929608) (lf 963877535123947578) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 876611) (lf 9298113862040845713436) (lf 876611) (lf 876611)) (node (lf 893035) (lf 5682227753418909384712) (lf 893035) (lf 893035))) (node (node (lf 10738606220) (lf 3318163) (lf 8191246189211708604484) (lf 10738606220)) (node (lf 16443220149) (lf 1135032463510175844) (lf 16443220149) (lf 16443220149)) (node (lf 122609976631495) (lf 1026930677746794540) (lf 122609976631495) (lf 122609976631495)) (node (lf 8657903697) (lf 7305604284502109274124) (lf 8657903697) (lf 8657903697))) (node (node (lf 1286173) (lf 117660831580246) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 864786795630952494) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 135798813229064) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315186360) (lf 129752707727386) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88521357631641) (lf 1008913529518686238) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567457) (lf 7895918118056491204636) (lf 70922862567457) (lf 70922862567457)) (node (lf 13134604257418583777378) (lf 135800423841824) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 9445881521099734106334) (lf 6936696432321592819738) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 8781713116566119088160) (lf 4630585349)) (node (lf 1342130966965354530) (lf 1026926277485690944) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1925259) (lf 7822176178857304195102) (lf 1925259) (lf 1925259)) (node (lf 7315693613) (lf 130851011411976) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147990681) (lf 3391859) (lf 8781650085962545086532) (lf 12147990681)) (node (lf 1564823) (lf 1008889889079164952) (lf 1564823) (lf 1564823)) (node (lf 6510256153) (lf 900822192135553076) (lf 6510256153) (lf 6510256153)) (node (lf 2007219) (lf 8781370831999322030092) (lf 2007219) (lf 2007219))) (node (node (lf 10537361549) (lf 878296495538143256) (lf 10537361549) (lf 10537361549)) (node (lf 106115557187757) (lf 109964048859200) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265145767599913156766) (lf 1112473779751305228) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2072701) (lf 14764703792) (lf 2072701) (lf 2072701))) (node (node (lf 106113677861009) (lf 1008913530189774888) (lf 106113677861009) (lf 106113677861009)) (node (lf 1153027620231151776) (lf 6420241642551826022428) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443613413) (lf 130853897093168) (lf 16443613413) (lf 16443613413)) (node (lf 8658067577) (lf 8117414153830718210074) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1188972293469052932) (lf 3178821) (lf 999907975236206640) (lf 1188972293469052932)) (node (lf 129754989961356) (lf 136352865214584) (lf 129754989961356) (lf 129754989961356)) (node (lf 14966972615) (lf 1026930677478359080) (lf 14966972615) (lf 14966972615)) (node (lf 1135037413527748780) (lf 7305793433487435923464) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14429642899) (lf 3539325) (lf 8560289158177139441734) (lf 14429642899)) (node (lf 8120639513) (lf 1144000076923781148) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 9150548936441364922432) (lf 14967070931) (lf 14967070931)) (node (lf 8389566517) (lf 8781496932788888633356) (lf 8389566517) (lf 8389566517))) (node (node (lf 8117414157133615939724) (lf 1144021517937393688) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100905971885) (lf 1135023663994601556) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321745) (lf 12013797408) (lf 6510321745) (lf 6510321745)) (node (lf 139105067049149) (lf 120959433146436) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12148088995) (lf 1026915282369413164) (lf 12148088995) (lf 12148088995)) (node (lf 954875284611965122) (lf 7895990175650529263644) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9076843046387410583718) (lf 1153029268759904324) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224751841) (lf 8560280126788628873242) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1155211) (lf 3178833) (lf 1062977062656868400) (lf 1155211)) (node (lf 4362477613) (lf 1135024766928781398) (lf 4362477613) (lf 4362477613)) (node (lf 51132995625029) (lf 8264925065921484406828) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449976937) (lf 84671790792716) (lf 7449976937) (lf 7449976937))) (node (node (lf 101715631349897) (lf 94567664803884) (lf 1153043558988234832) (lf 101715631349897)) (node (lf 138001394393243) (lf 109962438246440) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441811996) (lf 9150593983432754987092) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1040503) (lf 8560280119092047478796) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140627843104918) (lf 1008892087766876188) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341883) (lf 8264843990133075312664) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564941984) (lf 15570722920) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872510601273245884) (lf 17180917840) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6912548903) (lf 878304193998700596) (lf 6912548903) (lf 6912548903)) (node (lf 8486430125394151096454) (lf 8412553052910864777244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659625) (lf 1112511168515915868) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326217) (lf 7305757417884556427296) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 1153009474127659040) (lf 1138823)) (node (lf 11342766217) (lf 1026927929907249210) (lf 11342766217) (lf 11342766217)) (node (lf 1679555) (lf 8412724189696705167388) (lf 1679555) (lf 1679555)) (node (lf 1007723) (lf 630578719991365640) (lf 1007723) (lf 1007723))) (node (node (lf 1237139) (lf 3457381) (lf 9445624786226239815748) (lf 1237139)) (node (lf 417831) (lf 1135033563021803622) (lf 417831) (lf 417831)) (node (lf 1108007568553951430) (lf 8265105209906579554348) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13577380159482921549904) (lf 8559982881516640485388) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 33537051025421) (lf 125357412974692) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 837768496401563700) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664121374) (lf 1112510063367127048) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389615675) (lf 107762877497376) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521357598865) (lf 1134993976845107230) (lf 88521357598865) (lf 88521357598865)) (node (lf 96718788228421268288176160) (lf 9371657643955939688476) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 128108474425541) (lf 1112519960582537248) (lf 128108474425541) (lf 128108474425541)) (node (lf 9408965512754617893054) (lf 8707583863400931000346) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 999902477677985840) (lf 4764803079)) (node (lf 7315267629) (lf 1116999922857476160) (lf 7315267629) (lf 7315267629)) (node (lf 13758931085) (lf 9150539910550412492830) (lf 13758931085) (lf 13758931085)) (node (lf 139104127639781) (lf 8117261021547782684680) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 98966516727954) (lf 3375481) (lf 8781713136357328388164) (lf 98966516727954)) (node (lf 2023575) (lf 783712106733486108) (lf 2023575) (lf 2023575)) (node (lf 1549291054145634328) (lf 8412580087702768582708) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056403) (lf 891789696731316236) (lf 2056403) (lf 2056403))) (node (node (lf 121506572230797) (lf 109964250251288) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399665309) (lf 1116998270368809024) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371950412022486253726) (lf 846775145632071692) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 68727329366077) (lf 15972810800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7084274890716363292816) (lf 1116999921246863400) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 581699) (lf 900814493943431196) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1112496872717058108) (lf 1892455) (lf 1892455)) (node (lf 8658067521) (lf 882790194729222170) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 92919001325703) (lf 3293509) (lf 120952453726256) (lf 92919001325703)) (node (lf 130854635823270) (lf 963886881576763476) (lf 130854635823270) (lf 130854635823270)) (node (lf 184724396580942) (lf 8265096200508301541416) (lf 184724396580942) (lf 184724396580942)) (node (lf 8523735143) (lf 9445615746041636225032) (lf 8523735143) (lf 8523735143))) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 8781695123058330501190) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 837756401773658142) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 9298276011418640646208) (lf 16846119067) (lf 16846119067)) (node (lf 16980582645) (lf 8707745985290935238668) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882915351) (lf 774704907143184412) (lf 52228882915351) (lf 52228882915351)) (node (lf 9298023808194401697964) (lf 1144031962760986710) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332555735073) (lf 974896) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224653533) (lf 140750642741316) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15369412771) (lf 1135014320024813612) (lf 15369412771) (lf 15369412771)) (node (lf 1630279) (lf 9150368772665060474908) (lf 1630279) (lf 1630279)) (node (lf 7047274597) (lf 999907980940656710) (lf 7047274597) (lf 7047274597)) (node (lf 1157564759124410592) (lf 8707908122574102265882) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 147337511018500) (lf 3342673) (lf 8117450201319434911804) (lf 147337511018500)) (node (lf 1482931) (lf 1035951068926492768) (lf 1482931) (lf 1482931)) (node (lf 64327672045637) (lf 8264952087519248678956) (lf 64327672045637) (lf 64327672045637)) (node (lf 8657952873) (lf 107761535320076) (lf 8657952873) (lf 8657952873))) (node (node (lf 10404224882845128286226) (lf 98965711314996) (lf 8560289170271767347292) (lf 10404224882845128286226)) (node (lf 9224227824150620029082) (lf 1134999474738790440) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 9372063005305799114848) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023655) (lf 8707863078881247084556) (lf 2023655) (lf 2023655))) (node (node (lf 1318945) (lf 1116978478823964700) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 963880281621315608) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 16577822828) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634616894) (lf 130856648556636) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11342766215) (lf 963877534721294388) (lf 11342766215) (lf 11342766215)) (node (lf 110514274869385) (lf 8265006121918684200988) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 1071977669606621276) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260685) (lf 8781496943784004911136) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204363) (lf 3195179) (lf 8781641058972081029152) (lf 1204363)) (node (lf 15637881001) (lf 1135009370007896122) (lf 15637881001) (lf 15637881001)) (node (lf 1695939) (lf 8486529180390187106332) (lf 1695939) (lf 1695939)) (node (lf 16040943843) (lf 84671522357256) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161207443) (lf 3424615) (lf 1062957271447371844) (lf 14161207443)) (node (lf 1564857) (lf 1144050654123114616) (lf 1564857) (lf 1564857)) (node (lf 9076798001593970114710) (lf 9371954890327439704108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007733) (lf 720652909414711308) (lf 1007733) (lf 1007733))) (node (node (lf 51129505521677) (lf 138548129915004) (lf 51129505521677) (lf 51129505521677)) (node (lf 33538661785629) (lf 1135006071808557108) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025162911) (lf 1071955126732570632) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980599003) (lf 127554087092256) (lf 16980599003) (lf 16980599003))) (node (node (lf 123705863954577) (lf 878297596123529256) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197744801) (lf 900812294920142876) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789637) (lf 135802839924784) (lf 15369789637) (lf 15369789637)) (node (lf 70927023841377) (lf 891797393312710682) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13355786375) (lf 3277117) (lf 990899676335603760) (lf 13355786375)) (node (lf 33538393350157) (lf 1144021520621748288) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062970472097415308) (lf 7084360464600666636328) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127590573) (lf 891787497708060680) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 116560313417880) (lf 3473785) (lf 999907975236288582) (lf 116560313417880)) (node (lf 3825639465) (lf 109961632940060) (lf 3825639465) (lf 3825639465)) (node (lf 6241869851) (lf 8265006138411358617658) (lf 6241869851) (lf 6241869851)) (node (lf 9224480056518695862450) (lf 1044912086343614476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832378013) (lf 1008913529116033048) (lf 14832378013) (lf 14832378013)) (node (lf 139100906021021) (lf 117661167124566) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329693) (lf 98415686582284) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658288700) (lf 12617121852) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8265006124671624741008) (lf 878300894926897196) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1859779) (lf 8486276978811053899804) (lf 1859779) (lf 1859779)) (node (lf 128108608643271) (lf 107764152664132) (lf 128108608643271) (lf 128108608643271)) (node (lf 70926620958785) (lf 8781532969282489057306) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 110511187435657) (lf 3227975) (lf 130849266335792) (lf 110511187435657)) (node (lf 26941189365801) (lf 1035944475614822484) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 9150593959243499175976) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452495) (lf 990866690986868744) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214797321) (lf 107212585435160) (lf 999920069864292432) (lf 2214797321)) (node (lf 16711622825) (lf 1008893187614048286) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057749) (lf 1117010368754810966) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549861) (lf 9445624755439914237964) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282395) (lf 837755301926486044) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808193998979228) (lf 1135030261064368224) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8657838113) (lf 13154803780) (lf 8657838113) (lf 8657838113)) (node (lf 139104664527037) (lf 129755660517446) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15369412781) (lf 109964250431534) (lf 15369412781) (lf 15369412781)) (node (lf 12027736550504384708614) (lf 7084360458003596869660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274537) (lf 120958292295760) (lf 7047274537) (lf 7047274537)) (node (lf 1157563659344150720) (lf 891800691847594016) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 774704907479523466) (lf 3178845) (lf 9445615774628938547260) (lf 774704907479523466)) (node (lf 1482805) (lf 1135030260728823904) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 8264979109117012951084) (lf 134705007206597) (lf 134705007206597)) (node (lf 8657952817) (lf 122055186694156) (lf 8657952817) (lf 8657952817))) (node (node (lf 87421711769747) (lf 105562781081664) (lf 8781695135152958406748) (lf 87421711769747)) (node (lf 35738222026805) (lf 837764098355052588) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265136760400524181660) (lf 630578718045208584) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 113643749955258445950943288) (lf 9445804899425009385484) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 53328528793625) (lf 1144000076588236828) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325087) (lf 8265096191712208519192) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 17181335680) (lf 15772475619) (lf 15772475619)) (node (lf 141304358985951) (lf 130856782774366) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 11745419399) (lf 1116999922052169780) (lf 11745419399) (lf 11745419399)) (node (lf 110514207752328) (lf 1008916278163537948) (lf 110514207752328) (lf 110514207752328)) (node (lf 1117020816129425608) (lf 1062971569863491678) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195163) (lf 8191237162221244547104) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286725) (lf 3440927) (lf 891800692518862880) (lf 286725)) (node (lf 26940786663433) (lf 109964250529850) (lf 26940786663433) (lf 26940786663433)) (node (lf 745551) (lf 8265096193911231774748) (lf 745551) (lf 745551)) (node (lf 1117020815994978472) (lf 1153052358504087662) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 87970662154376) (lf 3162463) (lf 8781695117560772362300) (lf 87970662154376)) (node (lf 1515701) (lf 1117018061242564708) (lf 1515701) (lf 1515701)) (node (lf 1761367) (lf 9298023798844391161900) (lf 1761367) (lf 1761367)) (node (lf 8657936465) (lf 5903651734897633214476) (lf 8657936465) (lf 8657936465))) (node (node (lf 8043618172539944263818) (lf 116557897359444) (lf 9445795942803289505896) (lf 8043618172539944263818)) (node (lf 33539064504349) (lf 1116987275252531244) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 806229004821676040) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360888) (lf 10335420442) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10625756950164884652056) (lf 109964250300446) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 6420178592157042720796) (lf 1581121) (lf 1581121)) (node (lf 59930430971973) (lf 1112511164086730778) (lf 59930430971973) (lf 59930430971973)) (node (lf 140204578824415) (lf 140753327095916) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1597603) (lf 3424565) (lf 8707908125872637149216) (lf 1597603)) (node (lf 1342104577880981538) (lf 963877535526600768) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925315) (lf 9298275991627431346204) (lf 1925315) (lf 1925315)) (node (lf 68726792478821) (lf 9127460872) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 12147990675) (lf 3441009) (lf 8707854102468317904964) (lf 12147990675)) (node (lf 1466535) (lf 774702708455473176) (lf 1466535) (lf 1466535)) (node (lf 6510272537) (lf 8265006131814288850990) (lf 6510272537) (lf 6510272537)) (node (lf 2056437) (lf 8191075021639542636556) (lf 2056437) (lf 2056437))) (node (node (lf 88521223397517) (lf 878287699444989976) (lf 88521223397517) (lf 88521223397517)) (node (lf 95509714830349899919622172) (lf 1116994971833925690) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699579551) (lf 9396215820) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846250171) (lf 13153894448) (lf 16846250171) (lf 16846250171))) (node (node (lf 106113677893777) (lf 954870334661230632) (lf 106113677893777) (lf 106113677893777)) (node (lf 869299194305118368) (lf 9150341751067296202780) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443580645) (lf 127555362160688) (lf 16443580645) (lf 16443580645)) (node (lf 8658083937) (lf 1071941381091885082) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1188963496369373188) (lf 3440961) (lf 1153029265336860720) (lf 1188963496369373188)) (node (lf 15906349229) (lf 125357748936804) (lf 15906349229) (lf 15906349229)) (node (lf 6375989319) (lf 9297996775047603634216) (lf 6375989319) (lf 6375989319)) (node (lf 1067481769849749676) (lf 1071931485487235080) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893319) (lf 3391869) (lf 8560280150977884684358) (lf 10268893319)) (node (lf 8120705081) (lf 1035913685866692636) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 8486457139288823463994) (lf 14832853203) (lf 14832853203)) (node (lf 8121131061) (lf 7305757406889440149516) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832345229) (lf 1116999920173121560) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472877) (lf 138551888052348) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329681) (lf 1112518859728715788) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768189) (lf 140750105870396) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1368227) (lf 109964250415148) (lf 1368227) (lf 1368227)) (node (lf 11953940565910645915652) (lf 7084333436405832597532) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143297191) (lf 1112518863486812228) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358969569) (lf 1071941381092147226) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 900812294115631238) (lf 3260747) (lf 1044957166320730160) (lf 900812294115631238)) (node (lf 4362477615) (lf 1026938375871692886) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 9150620980841263448104) (lf 1744981) (lf 1744981)) (node (lf 1144045712696787118) (lf 8781641045777941495816) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10805780617) (lf 107212988088350) (lf 1044957166320730192) (lf 10805780617)) (node (lf 94905178124558541550665754) (lf 783718703803252776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 1117019164847833190) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443416757) (lf 1071933684510752780) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365592731) (lf 954870333855924252) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523358271) (lf 1144050654458658936) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474209) (lf 2023504) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872513900345000124) (lf 15570108496) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125356406571176) (lf 1135014320159031342) (lf 125356406571176) (lf 125356406571176)) (node (lf 127008023044231) (lf 900822190524940316) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121032745) (lf 135805658841168) (lf 8121032745) (lf 8121032745)) (node (lf 3178761) (lf 1062937480237809696) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3326241) (lf 990879885126402080) (lf 286739)) (node (lf 10920940896786378440712) (lf 1008908580441292858) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 876635) (lf 9371900838335818137628) (lf 876635) (lf 876635)) (node (lf 7449960547) (lf 6936606350433440595976) (lf 7449960547) (lf 7449960547))) (node (node (lf 10738606216) (lf 3375461) (lf 8560181070686570725444) (lf 10738606216)) (node (lf 2007221) (lf 1144039659006836836) (lf 2007221) (lf 2007221)) (node (lf 122609976631447) (lf 1035937877001551916) (lf 122609976631447) (lf 122609976631447)) (node (lf 8657903665) (lf 693631313797922828) (lf 8657903665) (lf 8657903665))) (node (node (lf 18143888236557) (lf 123154967126112) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860061) (lf 109962840899630) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418591) (lf 98415418146824) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056315) (lf 130852219371546) (lf 2056315) (lf 2056315))) (node (node (lf 88521357631633) (lf 1026907585788018718) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862469153) (lf 8264852999531353325596) (lf 70922862469153) (lf 70922862469153)) (node (lf 13134568226422340206660) (lf 98417028759584) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 9445881521099734106302) (lf 720660608143589402) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 9445804910420125663264) (lf 4630618117)) (node (lf 1417261) (lf 1026927930309902400) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226382986) (lf 7895981169550786134046) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8389500973) (lf 140746616209416) (lf 8389500973) (lf 8389500973))) (node (node (lf 14295474329) (lf 3424627) (lf 8707908145663846449220) (lf 14295474329)) (node (lf 2023615) (lf 711654512695427100) (lf 2023615) (lf 2023615)) (node (lf 8120868889) (lf 8264979113515059462196) (lf 8120868889) (lf 8120868889)) (node (lf 2056439) (lf 9445453618654073847820) (lf 2056439) (lf 2056439))) (node (node (lf 12684861595) (lf 878300893584719896) (lf 12684861595) (lf 12684861595)) (node (lf 106115557187741) (lf 963875883037933632) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194654) (lf 1112477078286237708) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889492573) (lf 14898937904) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123705863905425) (lf 1026913083346157608) (lf 123705863905425) (lf 123705863905425)) (node (lf 1153027620231119008) (lf 6641602571436743295004) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 135805658841136) (lf 15906676933) (lf 15906676933)) (node (lf 70926889590881) (lf 8560136011600552755226) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 84122371432583) (lf 3195205) (lf 1044943972181000240) (lf 84122371432583)) (node (lf 1433647) (lf 138551888011388) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1035937876733116456) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 882780299124572168) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 3359103) (lf 8781650087062056714310) (lf 10671546503)) (node (lf 12953526453) (lf 756691608480841758) (lf 12953526453) (lf 12953526453)) (node (lf 16846151899) (lf 9150593972437638709312) (lf 16846151899) (lf 16846151899)) (node (lf 7852564565) (lf 7305793435686459179020) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302559) (lf 711654512359882780) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 1144030863249358932) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838173) (lf 16577200160) (lf 8657838173) (lf 8657838173)) (node (lf 141304224719085) (lf 127556503011396) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15369314467) (lf 1026927928967725100) (lf 15369314467) (lf 15369314467)) (node (lf 1026932878649893058) (lf 8264925057125391384604) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266164902) (lf 108863664291910) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751809) (lf 8707854079378573721626) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1269899) (lf 3211601) (lf 1071984262045827120) (lf 1269899)) (node (lf 4362477609) (lf 1144031966183538774) (lf 4362477609) (lf 4362477609)) (node (lf 6241820741) (lf 6862999537914772619308) (lf 6241820741) (lf 6241820741)) (node (lf 8657952877) (lf 87970325725196) (lf 8657952877) (lf 8657952877))) (node (node (lf 828750302635278472) (lf 107213927612460) (lf 1071984262045827152) (lf 828750302635278472)) (node (lf 138001528610971) (lf 1008898685172187176) (lf 138001528610971) (lf 138001528610971)) (node (lf 123709890978005) (lf 8412724221582542372950) (lf 123709890978005) (lf 123709890978005)) (node (lf 974951) (lf 8781641047976964751372) (lf 974951) (lf 974951))) (node (node (lf 999903581619609754) (lf 1008913529384468508) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8523341871) (lf 6862963498122637312024) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668512) (lf 15838576691) (lf 140752589668512) (lf 140752589668512)) (node (lf 2089087) (lf 122060555403356) (lf 2089087) (lf 2089087))) (node (node (lf 6912598055) (lf 878307492533633076) (lf 6912598055) (lf 6912598055)) (node (lf 8486466154191170060422) (lf 9150422815860589019164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 1062970465587003443) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178765) (lf 8117414157129253093408) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 8191345248612301635616) (lf 1204359)) (node (lf 15637749927) (lf 1035935129162006586) (lf 15637749927) (lf 15637749927)) (node (lf 1794253) (lf 9150593952646429409308) (lf 1794253) (lf 1794253)) (node (lf 16040960235) (lf 8117197971152999383048) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269907) (lf 3539301) (lf 990899676335702084) (lf 1269907)) (node (lf 516135) (lf 1144040762276560998) (lf 516135) (lf 516135)) (node (lf 1108007568553951382) (lf 9371909854331165917228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13577380159482921549872) (lf 8707556834106585333772) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 51129237069837) (lf 126456924602470) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 864790094165835828) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025195735) (lf 999897532694511624) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523833403) (lf 108862389141536) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677910169) (lf 1144001176099864606) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268019740704) (lf 6346436651858344083484) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638241507) (lf 1153057305031344160) (lf 15638241507) (lf 15638241507)) (node (lf 2105473) (lf 8781370839695903424538) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 1062952873400696880) (lf 4765048839)) (node (lf 4094009357) (lf 1135012668542779456) (lf 4094009357) (lf 4094009357)) (node (lf 15906611405) (lf 900814494748737576) (lf 15906611405) (lf 15906611405)) (node (lf 130307900350637) (lf 720650710391455752) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 116558702772370) (lf 3408249) (lf 9445795923012080205892) (lf 116558702772370)) (node (lf 9076653869361316282518) (lf 810733704497758236) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1549304248956256280) (lf 9298023803242437673012) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2056371) (lf 76971183046668) (lf 2056371) (lf 2056371))) (node (node (lf 121508719730843) (lf 954870333587488792) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021045) (lf 1135012668878323776) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 1112496869495832588) (lf 1843297) (lf 1843297)) (node (lf 68726792364093) (lf 17180917808) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8264866511433774596240) (lf 1135014319756378152) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1614019) (lf 7822194192156302082076) (lf 1614019) (lf 1614019)) (node (lf 61029942616135) (lf 1112497972228702268) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889394241) (lf 8117450182627737239578) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 110511187370119) (lf 3342661) (lf 122052099571760) (lf 110511187370119)) (node (lf 15973343398) (lf 1008922874092453972) (lf 15973343398) (lf 15973343398)) (node (lf 5839167571) (lf 9150539916047970631720) (lf 5839167571) (lf 5839167571)) (node (lf 7449927727) (lf 891787498379329544) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253401) (lf 3473791) (lf 9445777909713082318918) (lf 1253401)) (node (lf 12953526425) (lf 109961767157790) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 9372062987713613070400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114405) (lf 891789697402585100) (lf 16712114405) (lf 16712114405))) (node (node (lf 52231030431771) (lf 878296495806578716) (lf 52231030431771) (lf 52231030431771)) (node (lf 9298023808194401697948) (lf 1026943870007279712) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313249) (lf 2023472) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224653501) (lf 13288210502) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12148121769) (lf 1144021519279570988) (lf 12148121769) (lf 12148121769)) (node (lf 12027736550504854511682) (lf 9297942725255005323292) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66527500755045) (lf 1112511167039520838) (lf 66527500755045) (lf 66527500755045)) (node (lf 1157564759124410560) (lf 8781695098869074690074) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 147337511141389) (lf 3211609) (lf 8560172059089269456956) (lf 147337511141389)) (node (lf 1532083) (lf 1035951072684589152) (lf 1532083) (lf 1532083)) (node (lf 121510330785989) (lf 9297969755648862617644) (lf 121510330785989) (lf 121510330785989)) (node (lf 7449944145) (lf 108861046964236) (lf 7449944145) (lf 7449944145))) (node (node (lf 10404368998033204142098) (lf 107214464483380) (lf 8707863122861712195676) (lf 10404368998033204142098)) (node (lf 1126003273486450842) (lf 1144006673993547816) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218653) (lf 9372081019704308629600) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023639) (lf 8707908114877520871436) (lf 2023639) (lf 2023639))) (node (node (lf 35736342749213) (lf 1116999920441557020) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575583) (lf 1008916277895102488) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 15972810803) (lf 7181475939) (lf 7181475939)) (node (lf 115457138711701987074490430) (lf 140752253354076) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15503532199) (lf 1026919680415924276) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147913) (lf 9298023790048298139676) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 1153042462899437660) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293453) (lf 7305793446681575456800) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335435) (lf 3309867) (lf 9445723845626832846880) (lf 1335435)) (node (lf 15637749897) (lf 1135014320964337722) (lf 15637749897) (lf 15637749897)) (node (lf 1794255) (lf 9150611967044938924060) (lf 1794255) (lf 1794255)) (node (lf 16846282987) (lf 87970057289736) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161240211) (lf 3309933) (lf 1071964470836330564) (lf 14161240211)) (node (lf 1515687) (lf 1144050657881211000) (lf 1515687) (lf 1515687)) (node (lf 6510272597) (lf 9372062976718496792620) (lf 6510272597) (lf 6510272597)) (node (lf 958563) (lf 6936696424625011425292) (lf 958563) (lf 958563))) (node (node (lf 51131384602653) (lf 138551552508028) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570810925) (lf 864793392700719162) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862863) (lf 1112519958971924488) (lf 140202833862863) (lf 140202833862863)) (node (lf 16980598971) (lf 129753110380576) (lf 16980598971) (lf 16980598971))) (node (node (lf 123708011454623) (lf 878300894658461736) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171361) (lf 7822176177757792567324) (lf 106115557171361) (lf 106115557171361)) (node (lf 134706081112293) (lf 135802974158896) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841345) (lf 84667764441114) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355901063) (lf 3309885) (lf 999906875724562480) (lf 13355901063)) (node (lf 59927477755949) (lf 116561655914580) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695823) (lf 9297969753449839362088) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 990866690986606600) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080579607) (lf 3539321) (lf 1044943972181082182) (lf 2080579607)) (node (lf 3825639449) (lf 954848892573876252) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 8412580091001303466042) (lf 6376087579) (lf 6376087579)) (node (lf 2007157) (lf 1062926485121531916) (lf 2007157) (lf 2007157))) (node (node (lf 103914654638221) (lf 1026904287253135384) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557138605) (lf 123158725263456) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690051105) (lf 990890333708189708) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852675792889672121417788) (lf 122058407919676) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8265006124671490523280) (lf 837764098019508268) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1613893) (lf 9150359765465805717532) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1112511166905303108) (lf 131407277777095) (lf 131407277777095)) (node (lf 8657838145) (lf 891797393983979546) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 110512261177481) (lf 3260743) (lf 999920069864292400) (lf 110512261177481)) (node (lf 35737416622125) (lf 1117009268907638868) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 9298167911833444024360) (lf 14698602707) (lf 14698602707)) (node (lf 140203773452463) (lf 1152996279988125704) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825410057) (lf 85771571781660) (lf 1044956066809086032) (lf 3825410057)) (node (lf 16711622809) (lf 1116979578671136798) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767837) (lf 1117015866312949856) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549845) (lf 990868890010124300) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606352326811) (lf 878307490923020316) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 1144037460319125600) (lf 1564735) (lf 1564735)) (node (lf 70925010214945) (lf 13289021510) (lf 70925010214945) (lf 70925010214945)) (node (lf 139104664395965) (lf 130855172161606) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 98967590600866) (lf 1008901983371526190) (lf 98967590600866) (lf 98967590600866)) (node (lf 127007486189767) (lf 900818891990007836) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500754985) (lf 122057803939920) (lf 66527500754985) (lf 66527500754985)) (node (lf 3252619) (lf 87966299324448) (lf 3252619) (lf 3252619)))) (node (node (node (lf 918820095555379338) (lf 3195229) (lf 8117459208518689669180) (lf 918820095555379338)) (node (lf 11363716799950966136882) (lf 1135030264486920288) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804037) (lf 9150422824656682041388) (lf 14832804037) (lf 14832804037)) (node (lf 7449747505) (lf 127552744914956) (lf 7449747505) (lf 7449747505))) (node (node (lf 102815008792731) (lf 107215269789760) (lf 9445777921807710224476) (lf 102815008792731)) (node (lf 35738222026797) (lf 864785696119324716) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344028) (lf 806221308240166920) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141303956283625) (lf 87971265249306) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 53330676293663) (lf 1144021518205829148) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325179) (lf 9150539907251877609496) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 17181892736) (lf 15504007331) (lf 15504007331)) (node (lf 141304358985919) (lf 129757942218856) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 15503581351) (lf 1135014320561684532) (lf 15503581351) (lf 15503581351)) (node (lf 1044945627757707400) (lf 1026930676673052700) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129425576) (lf 1071978769118249054) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277083) (lf 8560172043696106668064) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155655) (lf 3178785) (lf 8117459193125526880288) (lf 155655)) (node (lf 57727649128457) (lf 954865384912748602) (lf 57727649128457) (lf 57727649128457)) (node (lf 876623) (lf 8412670146501176623132) (lf 876623) (lf 876623)) (node (lf 1925227) (lf 1153057310265835630) (lf 1925227) (lf 1925227))) (node (node (lf 87970662154376) (lf 3211615) (lf 891820483728162884) (lf 87970662154376)) (node (lf 1548469) (lf 1117018065000661092) (lf 1548469) (lf 1548469)) (node (lf 5839151175) (lf 9371810775139363586092) (lf 5839151175) (lf 5839151175)) (node (lf 8657936433) (lf 693631311650439180) (lf 8657936433) (lf 8657936433))) (node (node (lf 8043618171440365453450) (lf 116561319952468) (lf 9445804950002544263272) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 1135001673762045996) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 1112473779482869768) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315284664) (lf 122056126218266) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10625756967207516225564) (lf 963877533244899358) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221944865) (lf 900806797361922076) (lf 35738221944865) (lf 35738221944865)) (node (lf 64328745918533) (lf 1112516661644951578) (lf 64328745918533) (lf 64328745918533)) (node (lf 140204578824383) (lf 140753461313646) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 873787397950750854) (lf 3473717) (lf 8781695102167609573408) (lf 873787397950750854)) (node (lf 1342130966160048162) (lf 1008911878976176192) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925339) (lf 9372062967922403770396) (lf 1925339) (lf 1925339)) (node (lf 68726792478765) (lf 120955406614536) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14295474323) (lf 3457393) (lf 8560289157077627813956) (lf 14295474323)) (node (lf 1466519) (lf 864774701003046936) (lf 1466519) (lf 1466519)) (node (lf 8120885273) (lf 9298023799943902789678) (lf 8120885273) (lf 8120885273)) (node (lf 2007267) (lf 8560009903114404757516) (lf 2007267) (lf 2007267))) (node (node (lf 103914654638235) (lf 878288798956634136) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714816837451367415836) (lf 1135009370343440442) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202699514015) (lf 16577036300) (lf 140202699514015) (lf 140202699514015)) (node (lf 16846119099) (lf 13288128560) (lf 16846119099) (lf 16846119099))) (node (node (lf 123705863938193) (lf 963877533915988008) (lf 123705863938193) (lf 123705863938193)) (node (lf 1153027620231151800) (lf 9297915703657241051164) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 135805256138800) (lf 15638241477) (lf 15638241477)) (node (lf 8658083905) (lf 7231970438291049119770) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1188972292462395396) (lf 3522881) (lf 108857020432432) (lf 1188972292462395396)) (node (lf 15906218125) (lf 126457260564582) (lf 15906218125) (lf 15906218125)) (node (lf 7449731143) (lf 8265006128515753967656) (lf 7449731143) (lf 7449731143)) (node (lf 1135037413930401964) (lf 7231970428395444469768) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14429659287) (lf 3416479) (lf 8707854103567829532742) (lf 14429659287)) (node (lf 3825541145) (lf 1116978479159509020) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 9150539925943575281722) (lf 16846135515) (lf 16846135515)) (node (lf 8389566565) (lf 8117414146134136815628) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832607389) (lf 1134990678310223896) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472861) (lf 139651399680126) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332689952801) (lf 1071955127001006092) (lf 53332689952801) (lf 53332689952801)) (node (lf 139105067180253) (lf 108864805060676) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1859747) (lf 954870334929666092) (lf 1859747) (lf 1859747)) (node (lf 125908377215173) (lf 900815593455075356) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394310) (lf 1071964475467087940) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358969537) (lf 1153006175592775706) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 900812294652502150) (lf 3293515) (lf 1062971565098647600) (lf 900812294652502150)) (node (lf 35737416605737) (lf 1035945575126450262) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820755) (lf 9298275998224501112872) (lf 6241820755) (lf 6241820755)) (node (lf 1144045712428351662) (lf 9445723832432693313544) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12416458905) (lf 92368641548328) (lf 1062971565098647632) (lf 12416458905)) (node (lf 105016045559963) (lf 837761899331797032) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441861148) (lf 8265105231896812109908) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9298276040562678857908) (lf 1152998479011381260) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 855771900802187414) (lf 963856091493089308) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228341807) (lf 1144052853481914492) (lf 4228341807) (lf 4228341807)) (node (lf 140752589668572) (lf 14765416540) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513899808129212) (lf 15838576720) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368103) (lf 1144021519413788718) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093634) (lf 7822257242551085383708) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835916005) (lf 140749501890640) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211529) (lf 1071944679626768416) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3375401) (lf 999887084515360800) (lf 548883)) (node (lf 89464347826477860678582280) (lf 1008913531397734458) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486246157188972610) (lf 8265105201110486532124) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 909419) (lf 7231754255613330292744) (lf 909419) (lf 909419))) (node (node (lf 87970662154376) (lf 3391845) (lf 8707755023276515573828) (lf 87970662154376)) (node (lf 516153) (lf 1144039662764933220) (lf 516153) (lf 516153)) (node (lf 118211661586583) (lf 1117002670294368300) (lf 118211661586583) (lf 118211661586583)) (node (lf 7047094321) (lf 8117261023746805940236) (lf 7047094321) (lf 7047094321))) (node (node (lf 33537319477275) (lf 123158389719136) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221977645) (lf 1008901983707070510) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424664186958) (lf 135798813491208) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523849851) (lf 10737811488) (lf 8523849851) (lf 8523849851))) (node (node (lf 106113677910173) (lf 1116979578335592478) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268288241712) (lf 8412426952121298173980) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13134604257418583777348) (lf 1112511164489383968) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 9445881521099733975230) (lf 8117288053041151606810) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1105927) (lf 3424567) (lf 882808885621522480) (lf 1105927)) (node (lf 4094042157) (lf 1035935129564659776) (lf 4094042157) (lf 4094042157)) (node (lf 14832738501) (lf 8264916051025648255006) (lf 14832738501) (lf 14832738501)) (node (lf 68726792429613) (lf 693629112627183624) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14295670937) (lf 3473779) (lf 8781695121958818873412) (lf 14295670937)) (node (lf 1368215) (lf 756690508969213980) (lf 1368215) (lf 1368215)) (node (lf 8120967193) (lf 9297996781644673400884) (lf 8120967193) (lf 8120967193)) (node (lf 2023635) (lf 846753699786522636) (lf 2023635) (lf 2023635))) (node (node (lf 14832345243) (lf 878304192119652376) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472891) (lf 1008911879311720512) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161129118) (lf 98415686320140) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889492541) (lf 15570108464) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123708011454617) (lf 1026927928699289640) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620096901280) (lf 6862963500321660567580) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 16443547845) (lf 140749501890608) (lf 16443547845) (lf 16443547845)) (node (lf 70926889590849) (lf 8707709964190497603610) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 92918464454791) (lf 3227973) (lf 1062958370958917680) (lf 92918464454791)) (node (lf 7449485359) (lf 138551888470140) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1117002670025932840) (lf 16040845519) (lf 16040845519)) (node (lf 7449960551) (lf 8117450172732132589576) (lf 7449960551) (lf 7449960551))) (node (node (lf 14429708439) (lf 3383707) (lf 9445732873716808532038) (lf 14429708439)) (node (lf 12416622745) (lf 774706006990356510) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 9298167925027583557696) (lf 14967070875) (lf 14967070875)) (node (lf 7852564533) (lf 882782498147827724) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165851) (lf 756690508633669660) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905906333) (lf 1008923973939626070) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510321697) (lf 417840) (lf 6510321697) (lf 6510321697)) (node (lf 141304224719069) (lf 129755526299716) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12148121763) (lf 1116999921515298860) (lf 12148121763) (lf 12148121763)) (node (lf 1026937276696404162) (lf 8412499009715336232988) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870067985174806694) (lf 135802974240838) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224555201) (lf 8781641055673546145818) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1155085) (lf 3244369) (lf 1071986461069115440) (lf 1155085)) (node (lf 434227) (lf 1026943869671735392) (lf 434227) (lf 434227)) (node (lf 7852499029) (lf 7084360466799689891884) (lf 7852499029) (lf 7852499029)) (node (lf 7449976913) (lf 9395634188) (lf 7449976913) (lf 7449976913))) (node (node (lf 1269787) (lf 95667176431662) (lf 1153049056546455632) (lf 1269787)) (node (lf 855787295844221082) (lf 1026913083681701928) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103322218715) (lf 9150593984532266614870) (lf 139103322218715) (lf 139103322218715)) (node (lf 2040055) (lf 9445723834631716569100) (lf 2040055) (lf 2040055))) (node (node (lf 999903581619609750) (lf 1026906486276390940) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8523341855) (lf 7822194189957278826520) (lf 8523341855) (lf 8523341855)) (node (lf 140752589652128) (lf 15839158380) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023726687) (lf 127558113624156) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11342766243) (lf 109964250480692) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489704943750) (lf 9297996768450533867548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 1062970470351863900) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195149) (lf 8560136014899087638560) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3522857) (lf 8560280130087163756576) (lf 1335431)) (node (lf 128104447402121) (lf 1116994971498381370) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925325) (lf 9298167905236374257692) (lf 1925325) (lf 1925325)) (node (lf 15906726115) (lf 8190984947447971807240) (lf 15906726115) (lf 15906726115))) (node (node (lf 1728659) (lf 3359079) (lf 999906875724660804) (lf 1728659)) (node (lf 93696104730989123072213014) (lf 1135043454868357240) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108003719927611542) (lf 9150593961442522431532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13577380159482652917808) (lf 8781343810401557757964) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 51131384569883) (lf 136349106659448) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311917) (lf 109963243552820) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862875) (lf 1044933528968298504) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114833147) (lf 10738073632) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863954585) (lf 1144021518340046878) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228420168508112928) (lf 6420223628153316507676) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 130307497681093) (lf 103366105989168) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841401) (lf 846761396367917082) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10134560903) (lf 3178813) (lf 891820483057057840) (lf 10134560903)) (node (lf 7315365933) (lf 1135014321366990912) (lf 7315365933) (lf 7315365933)) (node (lf 14832738445) (lf 8264925063722461151272) (lf 14832738445) (lf 14832738445)) (node (lf 139104127639725) (lf 720650712538939400) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 116560313385106) (lf 3424633) (lf 9445804930211334963268) (lf 116560313385106)) (node (lf 1515577) (lf 837755302262030364) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1135017069340753972) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 990868890009862156) (lf 1859795) (lf 1859795))) (node (node (lf 10805813389) (lf 963877532842246168) (lf 10805813389) (lf 10805813389)) (node (lf 103916399599773) (lf 1144019868133081152) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510338141) (lf 891811141905858572) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792889672658419804) (lf 107764756545596) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8265006124671624773784) (lf 1144021519011135528) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1630403) (lf 8264916049926136627228) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798886) (lf 1112516663926652988) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 8658034785) (lf 8560172040397571784730) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 110512261111943) (lf 3162439) (lf 127550328799280) (lf 110512261111943)) (node (lf 15973466287) (lf 1008922877850550356) (lf 15973466287) (lf 15973466287)) (node (lf 14430150867) (lf 8265105207707556298792) (lf 14430150867) (lf 14430150867)) (node (lf 8523735087) (lf 8560181037701221892104) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677910025) (lf 3539327) (lf 8781713137456840015942) (lf 1677910025)) (node (lf 16711688377) (lf 954849992085504030) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 9372081002112122585152) (lf 1810525) (lf 1810525)) (node (lf 16712114389) (lf 8560181039900245147660) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613844549654) (lf 878297595318222876) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 9298023808194401632412) (lf 1035951069262037088) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838161) (lf 12617932860) (lf 8657838161) (lf 8657838161)) (node (lf 141304224522429) (lf 122059079008326) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15369347241) (lf 878300895061114926) (lf 15369347241) (lf 15369347241)) (node (lf 12027664488512300269574) (lf 9371729701549977747484) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 57731273498665) (lf 1112516664597741638) (lf 57731273498665) (lf 57731273498665)) (node (lf 1157564759124213952) (lf 9445777885523826507802) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1206988891270258692) (lf 3227993) (lf 8707746011679214305340) (lf 1206988891270258692)) (node (lf 1466531) (lf 1117015862219309152) (lf 1466531) (lf 1466531)) (node (lf 14832804051) (lf 7084387488397454164012) (lf 14832804051) (lf 14832804051)) (node (lf 7449944113) (lf 9395896332) (lf 7449944113) (lf 7449944113))) (node (node (lf 10404369013426501156891) (lf 102264246198330) (lf 9445732885811436437596) (lf 10404369013426501156891)) (node (lf 1126004372998078618) (lf 783720902826508332) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053717661) (lf 9150621013826612281444) (lf 139103053717661) (lf 139103053717661)) (node (lf 2039929) (lf 9445777877827245113356) (lf 2039929) (lf 2039929))) (node (node (lf 53328528793629) (lf 1134992877333479452) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114341567) (lf 1117002668952191000) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 15973376110) (lf 15504023779) (lf 15504023779)) (node (lf 115457101795695841518534718) (lf 127558247841886) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11745419427) (lf 1026927929504596020) (lf 11745419427) (lf 11745419427)) (node (lf 128106595131529) (lf 954873082634993692) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 1044957171353976926) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326221) (lf 882793493264105504) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597579) (lf 3326251) (lf 8707863089876363362336) (lf 1597579)) (node (lf 128105521160329) (lf 1144021520219095098) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925327) (lf 9298185919634883772444) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 9127198728) (lf 1941613) (lf 1941613))) (node (node (lf 10537345171) (lf 3285391) (lf 1153029265336959044) (lf 10537345171)) (node (lf 1515671) (lf 1144052853146370172) (lf 1515671) (lf 1515671)) (node (lf 8120885333) (lf 6862999539014284247086) (lf 8120885333) (lf 8120885333)) (node (lf 1007715) (lf 7231844329804901122060) (lf 1007715) (lf 1007715))) (node (node (lf 51131384569869) (lf 139647641542782) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 109963646206010) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025097375) (lf 1153019920025387016) (lf 123710025097375) (lf 123710025097375)) (node (lf 17114816747) (lf 130852622024736) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521223381137) (lf 878304193193394216) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197728441) (lf 8264898035527627112476) (lf 141300197728441) (lf 141300197728441)) (node (lf 130307766132933) (lf 120958292295728) (lf 130307766132933) (lf 130307766132933)) (node (lf 8658083961) (lf 990876586591256602) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 1044942872669356080) (lf 13356032135)) (node (lf 59926672416781) (lf 117661167542358) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465223) (lf 7084387486198430908456) (lf 5436465223) (lf 5436465223)) (node (lf 139104127393965) (lf 999873890375565320) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838725143) (lf 3187075) (lf 1071965570347958342) (lf 5838725143)) (node (lf 8120639541) (lf 963856091828633628) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 9298023806540972556346) (lf 6107586587) (lf 6107586587)) (node (lf 8389599349) (lf 1071933684510490636) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506840682637) (lf 1026927927625547800) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557138589) (lf 125357748519012) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338129) (lf 999897532962947084) (lf 6510338129) (lf 6510338129)) (node (lf 114852675792886373586534460) (lf 127555966140476) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1335331) (lf 878304193461829676) (lf 1335331) (lf 1335331)) (node (lf 1459221260487139394) (lf 9297933718055750565916) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407277777063) (lf 1044942877702815812) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002361) (lf 990876586591518746) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 110512261243017) (lf 3162443) (lf 1044956066809086000) (lf 110512261243017)) (node (lf 3288719405) (lf 1135023667417153620) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 9371954888128416448552) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983758) (lf 8191345235418162102280) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10805780631) (lf 85771571191836) (lf 1062970465587003472) (lf 10805780631)) (node (lf 9150449853405299277976) (lf 1134993977180651550) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057693) (lf 1135030264822464608) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549813) (lf 999876089399083020) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606352326807) (lf 109961632899100) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592315) (lf 1117018061578109028) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490653) (lf 655411) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104127525053) (lf 140750776959046) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125355869667490) (lf 1026916381881040942) (lf 125355869667490) (lf 125355869667490)) (node (lf 127008023060679) (lf 9150395794262824747036) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121032805) (lf 127555362160720) (lf 8121032805) (lf 8121032805)) (node (lf 3318163) (lf 990879885126139936) (lf 3318163) (lf 3318163)))) (node (node (node (lf 918828891648401546) (lf 3277149) (lf 8560181066288524214332) (lf 918828891648401546)) (node (lf 1387172460663054386) (lf 1144037459983581280) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16443482325) (lf 9297996777246626889772) (lf 16443482325) (lf 16443482325)) (node (lf 8657936489) (lf 129751768203276) (lf 8657936489) (lf 8657936489))) (node (node (lf 120407194837147) (lf 13422952587) (lf 9445777922907221852254) (lf 120407194837147)) (node (lf 35738222026781) (lf 109962706681900) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811278492) (lf 630578722608611336) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 136905641238713) (lf 10335158298) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 35736342732825) (lf 878294296917508126) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819226783) (lf 8265105198911463276568) (lf 12819226783) (lf 12819226783)) (node (lf 8634112179769926238370) (lf 135800021188634) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358887647) (lf 130857453863016) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15503515783) (lf 1144021519816441908) (lf 15503515783) (lf 15503515783)) (node (lf 1044945627757707400) (lf 1035937875927810076) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1049465172316979368) (lf 1112519965414375528) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293467) (lf 8707745996286051516448) (lf 3293467) (lf 3293467)))))))
set_option maxRecDepth 524288 in
private def p40915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156482951d785ca01ac0b9808b121a23ec3da8b7d23ae060c0c088d924162372172c17300d647f4908842905ca05cc90683ad06ee0ab479a872b083201ac90c810b23fe140423f808b0e0e245c3cb891ea4330b940b983ab0ade01ac0a3921781162372906c2e51e6a0b5c16a8173241a4804035808b122e23643cb891f0a32484e2538908a41b484c8f742e5a3fa05cc03582e5242147fe036806b241a3a1c08d8f9e85cb1f443e48795242605cc036806b011647bc48f891723fe4804375836f0e1e1afc2af8773119a234446788c7118620d490b814b2322237447b830d04e203c4172521785f21cec39c862d11d60d0c19588dd11ee044490ac27105c9484e8fe817300da01ac0b4851b2426022c48488fb06ea1f440b389170186129c46c521382e647f403591ed2423022c47d520f80da481614f829b02cd47b603691eca3fb05cc03591fd1e6a1e7490291af0116247a902d20523dd47f63ca920523fa05cc036806b011647bc8d781690a0a247c375870f241e0d943b988d9119a05fc16188cf11ba21040a582f9071d483e48f870f0dd601b40b981690a0a01ac061816706ba0dec47b920b0ee609c418088dd11a2231c41a82e5241b04340888eb6a41701b4061816706ba05a4282891f23e61bac387877324132104903c8cf119948168fe838502e601b4035814d06c648143ca808b14f646dc0a582f9015602b4479890505721b4413e918b071d48168fe81730add47f68fe855f0f663cd28fed1fd240748048f7c17300d647ba900cf2d23ff01b40a78efea3fb05cc036806b235e05a42af808b1e6a1e7448f51fb8dde0b6c38251f985560eb28fbc1a5075547d68ef8072a3e701b406180ab02ce23cc1bd837511ee443c47d484d918221328f8c06b011147be04588e2a3db0dd41d6829f02cd47ae89487eca3d30ec48f0c02d23c201c28a6c5f92299479e06791e588ae125a8f1c3b100e647861e091df8fee20fc42a51dd80d6022a8edc37f04a20abc0b351d9910a22fc4354847908e21244654b7d82e601b400f801d002610848eb81690a4a0e0c0b38b7d121a060c46c51d791c605f44864a7b91c605e446c482591722092419c8cf1065251e53d8183128d47561bf8250a3a713d48dbc8dd236e238a8e8c06b1cd9473e03691cd866a45ca8e5c6df017123be12e88eea39323ec48b87a3123d471e0fa85caa38b0dcc8de51c38b221aea8c3c6ef05b6461a8e0c6ef0bea1c128dfc6ef230d2a6e54d87a514ed46f60f88250a3771acc3b2517f8702198a8a5d17f0f721edc5134a7f94fe452a8d3c7b7234d469605784fa94ff469453f51ad92d61eb44bb482986fa46b23f0c7e1105109f6137827ca3731bc438b878aa36f05d447d518589ea06a4036806b230946d646788b2a3671eac3dc8a34a363246c3d788fa902b22a440a51af80da14840b451ad80da09d439182f694ff28e43dd8a7ea357211445bc8b9116d46a636d8764a34f1e7c53f51a58f421e8c513519180da09d48c851a3902a22a445d51a18c7607820b6c823116905a60b482ab02d9467e0c2919d8fde466e4608808a3331b7c3b251978fc2211a8cac3770759464e2bb85b0a3230dc4177518f8dde1b641688704a31b15dc2e5518b9086208e463882290571c8c3c747e38fc620ac14b5189908a204e45c8812912f233c44b51878da61c12453c8a9114d46161a3814a8d6b1ad415a51838e2e1aea8c0c33f016d45fe51887bd14ed45f606982b4a2f709d437887230d7545e654b8a9b0f3a28c25b8c897119e203a12bc7170f19095612a82a904ad2dbe5b884a916dd45de0e28200a2eb1324081476b82b60564083827505e21ab415a47678ed61a943b3517384ea1c7417a51718dea031c22b8494a2df1bbc36a8b80a2db09d4177516b8dde45aa898c395052e44c44204c518dde31421d7c6f303f215f42e443ab875e0a6c1d5516b85b61b5c3845169827611f427d407d827e01f28b3c6e10b6145963e483770f1d458e16c8220a2c304dc8afc06b00f9457607681610569456e3c087d8a2b301ac123843900fd213e458884ea2af0b4c110915585520e9a8a9c437028a01f28a8c2d70e1521d642688c110e90fae1db83eaa29f1bbc8a6c2db0e15452e54d8a770f5228c262acc5505561e428a4c2d305b206ea8a3c6a50d66120a62cc2d9018e03b262bc2790192449262ac6f1092a1acc3c54b8383ea17325c0c2db0e112df606180c10a5610a40134b7b96f62df45c0849d1705314e16e870a98a30b743844b7f96fe316462d849d18a92dfe5bf8c57093e314a5bfc4a3095231425bdcb7916fe127c5bd4b79894612a45bc51458daa1c0a40cc8bf1031450e1d8858500560f0a3eec0730fe21f7442783c287530b341d451418fe6207644f887e8fbf1f7c40e513f81ca02ca89ec4cb0d75206e460881aa277133c21651398066011a89bc60f049e089a89ac6d30e0d44ce16a83ac90af22fc42b5131919e20aa897c819117e1fb2896c21d00c9449e1c18717224d44ae07182b4a25322fc3fc51278de214843e0878ea24b1bcc0fa82b4a2470df439182f2a2430734013511f88660f3288ec2d5035603b288dc6f10cba44660fe85ce98cb174c2f08c64a22f07d42e4511583ea17c41ef85caa227174c2b9858aa223031c24a510f85720bec1c7510d8ae616da885c1c9004d) (ReplayFast.packedGroup 6 0x110c22090cca47f04ec27d47518ac61d4291ec7890a5d48ee075821900d148e63bf8664a46f1b4c3b452358ac245a62179168a4671c74178523187761aea41cc8c1107148be16a83a4a45b14ec273522b85a60e9a914c0e90569489e07280629c23081c708483b913e20ea912c2e306491fde41f87f6a447039405a480b913e202a910c8c110f9487e08b854b09cd487637a8496a437130c297521389861dfc90952198986484e2af852ea41f1b743b1520d823a139a905c3b50866169c1e6520180da02548ba51ff805201ca8fec415082247ce37a86f10a5147be2de8662a3db086403351db80e21fb43f788bf11821fe43f380f5000e011a37fc6ff0d75475e0148046a303460405a47fd913e1ff23a8c77f0a5d1d163a287510d75474e01d83f307d546de1cd83a3056946d62098419236709e413b8026a363152c2ac9014a2f3152c77450338a9643ca818c5bd07e20faa54fc77f0fa52a5e439888308a610142724a3994722a5c29f854b21ed2a5e51c90e30a6e43aa51cc5410aae153486d4a35843e03a40334a17885e11f41e5498f83d6443244ec88b113914c621980808a5b14c420e852c9307032c24a482b8de20df4415478f8de21e3a177c27506620bbc0e78909812a009a3cdc2db04411c1e38786eb0f32195c3b8428b84ea24220bdc17b02ee10a420c806b0036042c3cd903105160a0c1aa80b31052039c16e90330e0e13fc4c18f3485170a2c4c79031021605ec0bb8429083201ac4c184ff206606dc0dc80e50111260e0bb8f0f0aca46c2145c98f206205ec79a828b130603c438388291402286c3d78a168e0f45e454b8a350f2e28e2145c79b0216006c377870705161b5c05c4a978f461ebc54f4a31a36628c43d98a96931f40c44c791b180d63cac08a8e6ea0673a6c08a8fde931f042c0bd81770852106403584ff0a0211fc4c785610abe14846c58f35011640ca4c7c4190852042c280847f09fe05340bd806d02d215940cd8f35131e05c415683832065263e79a817b05661c1c4c74993853e0a6c0b8498f9306066c8d889169307260c4c987af131d44d62b084fea0671c1c8e4503180da3bfa434c869081d3e5e1d8802d08a60f044a6c84d10d91e6e085817708521064036806b0f363e247cb8e87129a08d427f85010a6a158423e8fa11f3a3e642208a7f805a2626039845312f71fdc41f887292b70b44059490986f60bba3cdc06b1e46044c737417b88521064035817b121206c40d284ff13121e6c4a6895b022e0454757495b9d6e044c818494d80da01ac53f479b931246440bd8909033206ac0d281b112d6248c4ad879b1e6a25343e384af12e525364a6896b085201b4210852f12f6142c81982e31f411e6e4bb8795226a1e6c16b91af86ee0e9a8d6c6ef0e0d26260bd8909034a06ac8d6490982f6246c4c481a9035e24248d6c01b050e02ca4c4c91b13123cd43d8890ca29b1bbc8a6518580e61fc402387e991621fa289ad1ad12e51c2e377870a94ff3e5c743811f1f3d2936526895b0616254a526c30d064226f24c4c17b07424644215841900d6246c47b8947060e0c2c47988eb0496076c320494787423c8a484d19111ee01b40d4819d11ba238c18680f11f2d0b9612881fd0cbd05ee787817782f6251c48d817705ca05cc1a38909075505de0bb894705ca05cc53f89891213293417281730f86233c4844a7f949a05ec2148419241625da526c94702f6246c0bb894705ca05cc3e78989a3da238a0bbc94705ca05ec0b9801b240229344c4817723fe246c486855f09e20eac1a080b8949b48044a382e502f629340b988cf12360d1c3e183aa949b251c172817b230a246a4c4c8dd128f05cc8ee48cf8852108429791d70a510b960bd8173119e0b945268946919b46d446642e585ca05cc4c4920f119e29fc035808b02e601b42148169084214a4067816706f60d74282890d11f6247c47b818103061bac38a88dd11b21dcc46b919723e529fe3ca8a7b14fd233e0b9806b011605ec48d88cf131201b40b981690a36483c17291351e6a1f2c48b921311b144d63ca91c914f71bbc89a48cf85ca247c4c4817300da030c0b3837b11ee1c54375817b12360d7415681690a0a29ec79a87730abe23348ff88cf11ba21048f94a7b8f2a480c8e4499580da476a4c4c2e502f646dc4c4899523a628d24cacf3502f605cc2148421132a48042998a7b23ba247a53dc1730f46477437a8a7b122e480c48d499582e626544c987a3131e1bbc90191ae931346dc79a82e50852108429792011312260c3d48994a36f0b942148421236e14bc48451b782e601ac90891fd0f2a05ec0b9806d00d6022c48491ef236e246c2af836302960cec3e580ad01560be447b8917120a23cc16286c3221e462e8c5827ca3fb05cc8d7c06b011629ea4a3c94714690b960bd817300d60b948d7808b12361f048e94a4d923647f452642e582e601ac04582e4a3a705cc035808b23a615ba901c2dd226947f6035805b0109475e036837516fb033c0b3479b92d61e6c4bd42e596fa23ea0bdc2e502e601ac045890d23ae47f40bd88d8a3fb483405691fc921305cc0368169240505ee0358173011601b40bd91ef06ea059c06784a512114836035817301160b94395842908322374905c4ff23fd47f6172806b02e6022c486872b0852106427c890509b6)) (q (ReplayFast.packedGroup 6 0x4c4e208841f0c894c4622b8494a61f02c40f2530d8c2a1912985c4bb01f14c2625c84e4a25703ac89553078922034a974c4b925d14c163fb8070a607168432253019112217297fc6dd0ec94bf621885ad0c891f9642b87e4a5f7087403052f987e600ec03152f78ea21dfc96c52f58efe14a2979c0c9019a009a978c43322c14b5e39586308b0f16dc2c392d6a5df005403152ed8b7a0f9a975c08322c14ba629b84e4a277113c89d52e7a2e20fa2972c7e510ae0f5a971d2dd044d4b8643d84e4a5bf4aa403052dd903e21a296dc43322bd4b66213865ea19b071c86652d7911e226296ac12324bd4b4e1f883cea5a300b4967c46d07814b360e28026a59711e435d5031824640c22d7c59b0b5e1aea964c4cf0ea14b1e3bf87d6a58b00ec1f98064a58716d413f52c181ca06ea92fc095020549060148070a47b03940305233885e11f49295213805a0f028f7c3f1142d457622691eea21f08fc8ff40e781be039c15a510d889a0fa2866c5950b7215fa818c0950169315626284c70b361aea5bcc72306fa0bc24c7c0210165231e1258ab0918b16f41f5476b80da1daa460c0c322b922fe1d8925e8ea3113c3a848b9889e48f2458c6ed131d22be3788c54915b12bc5bc47778dda44322dbc6ed0b6d0f061d883c0878b0ec41e243bf87620efa1e1c3b107851bee37486fa8ee71bac3b947758dd61dd23b8c6eb0eed0f6e375877087ab0ecc1ea43d987660f6a13fc3b307b109be137827e87af0ecc1eb48ab86be443a454c2752465227e920843f2199224622690309093113c90948179092205a401c84910051a8645c86a0852f22e414b483f9172224240fc83f103d200641f880090c3230443048939152224a447c8c71155222e46388c4910b231c4474835918e20d241ec88b107921e644f887890ef22c443b485b9162216a417c8bf105d219e45f88848d4322b43504865915e1a82207c865081d218e431840e90c32184207485f90ce103a417c85f081d0a5e4178296905b20b414b52bf80da05a2901c6ef240514c603585308e0f0db438351c78de6471a4c1c45f1305095e3788256a3830b6c8e0518d8de646328b2c6f122c945d6036917498a71bbc62951458dde45128a8c6ef22a12e063778b8097071bcc5c1410580da0412080c06d0201041e0368106821301b408443ef876e0fba1f3c3b707cd1e2e378878a85ef09d417b42f584ea0bd23c9c6f10f251e36378878c820701b408144638772118a040c06b010101ee035807a8e131bbc38447058dde1c12381c6ef0e050f2e1da83ca8f231bc43c845cb8de6172a88cc6f32231173e37985ce8b8f1bcc2e351178de6445a2e4c6f30b91173637985cc87db0edc1f643e9876e0fa22bfc3bb0afd0f261da83c8879f0ed41e751158dea445203fc06b00fd444637a911089271bd4249449b8dea126a24ac6f50929126637a849887a30ed41e8516f8bea45ba88fc3b5223d222644f8888a57b0ad407392bb850a02ca95cc84d0fcd0f46217847b0b5e0f4295bc44d08594a4e2639292a56b12f4959c489081e0f5c43088c110b14ac6208841d09f5168e2c985a30d754abe21783cd876a10041e652ad827603940de47ef91821fba951c0e525451fbe3f792aaa55300dc95452ab847201ca03ec08300f94aa601c82b4a5474a8c05a52a7889e130c2b0852aa54b08e403a52a3802a01825b8cb71041101f6035843700f9285e1da8a168fd720fc3f552a18db61d8a94fc73509cd4a7601991d6a53700cc7c7529984360ad294bc6db0ed14a5616a80b2a527131435d5291801a03e23eec02d0fb949069208445088e43a2947d24b0cbd498e0a58ab090fb21f44608809030d087e10f82b49f1b3e3408c92629f1b3a840898f8ca51b1f7c3ff4831852e212441852378fae48dc3ec47fb91821fea945d28b022e04747c6528ba01a043c7df5289804202da943c2d307494a160c4919ba33621f2622c26318893fb61fd85fe9f1708740f24e899f163a7474481111d8d3e2e7c5810d02363eaa7c5cfed022a3e2a941c20700914a063f3927f91821fba93ec3b9085949ee1da83cca4db00a4936507ba0e61cb483d5123a4f601c27e4c275224521fe43f889f10a13ba625584e89d233f2477481171d213f26089811f1f91476e390878e98d300a48ed4c6798ce31743d08c68a4ef0dd493b816e85e709d41bd82f2a4f71fbc46087e71f1f036c0224e859d0a0464087811d1d1d3a167c7811f022e3a127c7cea302263e3a4dcc999138609844dc44978dea1aa424b527984ea0bca93bc29f07492df61bf8b7ca4eb1aec92583bb0859226e45c889aa4e70a140ee527188ae1aea937c7010fa949b61039138915722ac3504837880a20da932d26501f149ae1718fc6a4d3005c0ef5267802e0772932c00d0455498e0878e8c906f0c9407b9129106d48960879224a4c30ed41fb8a16a4bf00b42c287dca4bb153c272525b821a053c2a180db0309012e910886c8093012c0008048a4b3047c92bc46d23d1454e0359152a4ab11ec23a924aa4a70ed41e852518fe6202c0c451e78dea479a403c1f104a50bc613a82f08ff31fe445f8806a49f0b7415a5135898644d2406c83f1019479637a91e4a49b45b4394524b8c3a186c35d5249870e061a923c24d0451491616683a4a4870a1415a5241a19a42fc22490baa19b) (q (ReplayFast.packedGroup 6 0x114aa4ec2fd1629526e2179252a93319f488454978eb21d3c7c2404984060122a4ac1470175524e21b8149010152460518026a8e712544564c8f8b5e494a636c31506360c246544bad98da313c5d682fb1761313e63682ff060a31ba626d473189e17646264c8b9916177c647548f8882523629f845298ef16f4128866298db2ebc636831118ed31fe11c82371d5d03160628c8518ea0bec63f40c5818a31dc1838c6e818b0c041898c6c818303140608026a91700ac0225489805a01caa43c0331ab952160a094838eae13f2a40c59125254de60169378a8ff032c0134cdd8b860fba5bbcb031602128c5824b7586c209840f4944496e72dcc66e8b7509462dda66ec4a7094a33725b9ccd916e612bc66d4cc3863e0c14661547d884e51ee20a8640a7831b149e054798fc2232aa3bc8b7114951d641988c2a8e717942ed8ce4a3c700b48f15471884e1074675c6f30de2197a674c03d07d5339e7978e6f117e3c925bdc5ed0e1122b65bd88ad19ce12942508cea99cf33a42558cee915b12b445684a719cd4f4e05d80b504e64f4aa37d2a900cd51b610e80889897312c2f085e519c5312e62785df189551ae08a84bb01e951a68a084e4a8cf21b4a3154658972110443045038fe249fc427886d0782114c232853509fb13f420a8502a8c7152c2295461821a08fc03a42f38e3a0bcaa01c02d2805517e40e84eaa8bb133c0ae852aa8b721fc27454598c5218849ff5457878221fc27254558872457a141c0e9050602caa29c53f1f2d5146305822aa89f1894273544d80660f5aa25c54b08da114c4a683c0a89300b4038544585825112325c5f91701190e32184170c95459638b851922c9511e267810483ef009c8d981f7056951161079189a3120e5238cc7190e3610b2a21c2dd01d951061b683daa87f005c0f1543d849e08a2462c3f500762312a1dc437027e13eaa1cc7d90fae50de3698b808fbb0ec43ee54358e2e1f043b054338e2a4852a18c6c909c21ceaa17c70f07b550b6189827ca8571e741b28390a8530d8c1c842f381fa0bcaa13c6150c8d509638b878ea45b12e491654238986113c216479387061e4aa10c815104d4ef69de925ea8370824a0d858aa83f109c322541da226506e4428810a833109c27d54178df646ac1c754158abe4bd2a09c1450101504624092caa81f12ec9e3540d899e502e095925ea8135014a03c97b27dd50160149403823601c29fac02927e94a6e94d93eda7da114aa00c4c9020d4bd622792f4a7ff103c40e84e2a7fb048c0ae925ea7f71bbc2fe53f98b3e4c329fbc7530aca13fc2138640a7eb01cc9f8d27f27e221b4229447b8c32185c23d93f388ea1aea9f8c0330fda1fc442b87e9008a12941eb53ef8aa6114a9f6c7eb10e54fa621f93e8a6bf1d4c27c52af8b5a4aba9a4c43f00524d7c9a4485b90b621ba9a4c0330fce21649a453eb809613aa9f4c03300e21fb43f888570fd24d229f3c4bb10c147b607491eca7cb157c27f53e38b820ad29f0c01500cd4f7e267816ea7bb076c05d53db80564b3a9ecc84d07814f5e30a8664a7ab0864109910b27a7024c15a53d185e21c9421652798e3a49e29e7c02b08da497443f83c0a79b4d7432253cb897649729e4c85b10c54f1e3058860a6df0fdc9b753c58efe197a113c60b0466089a9bec10726fa040a9e1c87f26114f0615f86faa77f13fc27d86dd0e321aea3c6c72306fa1e329dec37b020d4eee4458738a7730ae414b53b7893a0f5a92ec46d24b94ed61f98a16a6b718549ad53b3819e126243ac3c110ea12ca10fc217043d4b8625d93950a7a44a497053b1889220ba9d7c4630d754eb69b08076a75711dc9ae5137801244da9d4c45f24394c2629e9308a74f12dc21653a5825e4e8e04a8106a73f4e7c94d52e5a53600cc222848925c94e8621681070e4a0bc29cfc7e724fe49029cec48d08c54e6e04b93998916118a9cbc1d3004d4e560a784bd01e94b0e22392c2a3c30ecc8f0539381d24aa29c8c01703c14e3e925913aa6eb0edc9ba538d8116018a9c5c0e105694e2601f82b4a70f30d42f28c8ea70b0dec178538380da10d430a844f22760eec9985381886a1d6423f8500a6ff185489dc06d22754df61bd88a8a6f70b3c0765379a6c201c2462c44d11894dde21c824701014dd630a92b6a6e71d4c53d53438db24d0a9b8c4ff02b622a29b7c4310b3e49ea9b2c48926c9478623691e0a6db01b404a80b30396009a9b5c0b30dca02d29b4c71d05e54d9e2b284fea6cb111c2da83d4a6c701cc9b0d1df07854d7e93f8072a6bb186430b86baa6b710d4322535989120f5a9abc2310c1e47fc9aac7f710d14cf630a85a126794d4e2cf9232a6a32184443534f876a10c4216534d8d6e12529a5c203008d4d2613f85db25394c7e218931ea68f18548ae5345838e16ec2bf534385a246b29a0c09708c54cfe01081dea6534ca494e533da19a4cc2940d1ff2502475a99dd27f267308c40395337845a01ca99ac7470d754cce26886baa66310d4320927d8eb21d1c949927d0d754cbe1bc88a8a65b183c417532ba4da4ca694091fea64f16b491953258e9a1aea991c4350ea61902990c43107e64c7e2d6927aa25f44bc89b531d8fda01da1ecc4a107b14c6e2d69252a6330df43918792a38716748e153178aee1722432c58b1126219298ac7bf0ec9) (ReplayFast.packedGroup 6 0x5d44ef8995131924460429343122201ac00e81e128da50a2757ca7b0c8129be042842b083201ac8f88a6f150a557c16b91ad0dae3abc320824a9d5f006c1a180b894df47c44fa893d12223abc1a2832b06862a24508871314de06c48ee4a6f92de2a2436282bf14de1eb426f873b282f553c4644eaf810a3abc48851f1810a24449a1833d150a3abeab583aa927b021448882f91d5e28ac1d591f7232206c40d5896f142229bc49e830513ea4d0cab34eaf810a3abc4fa934303aa2a148e7c9cb13593abe17d9558939709b441ac7b91e6920ce3dc8f449053229c34a43338582179436287b9282d02163ca8833010a2844199882190522a348f58a890e1e01ac12582f906560cdc1988a2b12de27d41b2817b05721b2c13e88210fc2481c465942f0ce21ce2199c085142220cc036806b13960ccc8c891732a6628ac54489df062e0974757823920690cce0428a11139600740f191cf2a6e0ccc515896f02f6099c12e89ad13be07c41a4c37904a102164888833069228ac0429543003a077c41a91f0aa8701acaa14085869228ac419891100d6007400d955b04960e841a181e1010a55be02c80b2aadb1b5c3255567895e2a121a4c349148700740ef883523e2244241ac91100ba290a1a4c83300d6092c4888833106a559c1a48845104a0b84ab655698d7e179437d556786020bec17f8a8913ea25bc3e087bf015629bcab38a8486930d7c170879500d60074125956f2ad20d244fa81e1115609944ef8381237955be035879504960d2c8ee89f502e60ae41c8556daaa20d2c3df89f5150a0ae4ab0555195125544ab4c38512de05ec1aa826d2ae520d6488806b106a022aaa8c34913ea0ae4a19c6cb04f920d64888795151a554446b919711a220d41c2943312de069c53787d7069e55a2a19c17306be0bfca1948338f2a2444215841900da1904322875522e61d4c5088833150a557c3df87cb14562a34537835f2ade05ccab4896f05fe554446888d7106a465ca19d433072203c4161898d032624f2aa8c71506be55441ed89df0c9a0952ab4c17300da45cc508871506be24440cf818d127a2634161850b0ee6235c8cb8395072209b417d89ad03aa27d2419c06d08561064320875522e628443a986450f2a2444ab68a2b2ade20cc4b781a7033e55a2419d56f02e60d7c16282ff072221144208825116e20ccab892150d3609f437d89f50bca55ce0ea89acaae32444078898d0336064cab4556f80da01ac0a5896f05fe3a22ab6c42b08321904488806b0f9e022c53789110356559aab5c1b1035655a65379567895e24f2ab2c2c50d7e0c0438983912ac7211c39c55618d8a09f2aafc7cd05ae29eaaaec4f50add556e00e81e2aab30c4c50891eb1511555e03695559e220b8c77e555382825512aa8c6570f4e1c54a20554f904a09f2a99c06d2a6555361c08790aa971c3c3b9554986f21992a14c01d25234d0c8a781e0a41301ac00e824b03c547ae036833922e527a690383da90334824a144229940227a41898a1a844b20648948229044a103494840f5897603d48f58074aa8f253c2f28972aa8b1d5c27f51a78e2a1dca54dd1a71535550e19e824aaa8325ec03a553f8b024de2a9ec7150a161dcaa9dc6d92a7546261609189041154ee1688708864f044c1718077064e20ee41d87f2aa731d4c125553786524642a9ac813041154ce1bc916caa631d7c323552f876e0ee4a57552d921e243401343e181a20f848f2552b8f7e29ea8d7c2d70f8e46baa94c6d718a1549e0fe8258aa4b1e0c0b0852eaa470aac24a552189760b8c07c928d2879547e1a183aaaa3b046c03a551b850208640ee551981ca019aa8bc1492a0554560998080aa2708542e091768ebb1d7435d55118cfa42caa87c4cb0a51543627f84fb085a1d743a584772461542e140821b03b95426095915eaa0f1aec92583bb284554162128668aa07090c040543d8c1e50f2a80c03b00c953fe24283eea9fb1094013507798a62d0a769ced3046a41daa7dc09525aa13448ba94f9a6d6120c05a54f7802e0ebc1f552c380760faa89cc5770b8d1f9601991390fca4b0aa7ac13903791ffe1188ed2881708bc82044098812003c20580f905c61ffc3ef822a81f30b8c08b80f882b302640ac8102a9e704f403d54f1823a4922a77c28703b953b609c83a106b553ae10981c503b953a604980e1016d03d608a80f4a9cf450403a54e58b56166435d541f882a507aa71c2bf04dd20c61388369106153868ac81a726ed217e2d087fd8872091c986440f8c1608dc171840f10be1ff43ef80f9001a5142a6fc11d0a7a12e494f54dd80560f02a6dc55708a553661fb927aa9af00cc13f54d5847e01ca9cfc02902364e7a43fc3c110fe138aa69c0cf092953462d08642a99f046ca66c4e7260b4c1444154cb909e0efaa64d1eb00e1531e3aa8642a6bf130c2af935ea8d351a403a54c587e249ea9c4c03d2711530e21983caa983030c29554bfa512078aa5ec079049552ee02d80eca973156c0c454b7a84209baa5ac2f1020d21c64388452a967110422952b7876e4adaa58c10d28914bb622692ec970f043c0a78b86a95f031c90e54ad85560a6c07654aba94202e2a54cac7157a127c55f53eda7da0112a53cac709522b029c2c107270a040aa52c43f0ab2114aa51c0b7294300840f0549f8a8e)))) (q (q (ReplayFast.packedGroup 6 0x4a12b37c7fb272959b637084828c131824223882ea79f044425d93ceacd7122451f566986ee1e42b33c66f20a12dc625c93c681b322c40f580d916e1541e3a1874f2a0d599692e84052895517ea2f88508e4b1c9417a5663829e12f4289529b8ab200ac21f929aacc3073c013565f8b8a0fbaaedc2e32bb55976436884d27b5596e0159659887e512ab2bc1c70afd595615a87010bf921d606d8874aca70814b2253e589864f92b28c7850e51593e21b81450a01593601080b8ac9716041df5649817200840f1403587aa00d4b2253a382564e8ab23c88f113222c2b22d1130eee225c44656438ed21f5295dc0e925754d660009358ac8319bc7f3563f890602dab1ec37506860e9243ac46d10e958ee189816c81330264013563984e609dc0f05637887e11048255631848658c2b1ac27904e602dab19c55320b940ae33e902aa0d741ac33a906eac63050c03d562f81c2024c05a562d8432084c15a562b88fe1aeab14c12d020d58262449608986f099c12e8c36ac4f030c15a562581c2024c0695611829e5842b11c6811d762314b0d56218976103e08b840eac3f1a04337906cac3b19f43479102a7c70fd451a93e307d5586e3378ebeac331a0475d5615ac2a19f477c561786f2094ab0ac689118a1a3c77a5273843249cab09c02103b952561439494ac23043c924560f8976583a8cdc189233613aab07c11109c945d6061809922e9545621b9514ac1b0e342a48186ac17090ca775299842a4a62946c22f021e0b8ca1e928d2bb558260a784bd0a21581e087840eac0b025409680b2ac0713240825601899e47aaaffd3bf085957f609a84fcabf70dd41d255f982562a22afbc11d0a7a537c8cd9248abeb04640c353a589924e92af9c27304ee078aaf8d1eb029557be01681152bd657b68a08076abd712ec08a84e6abd30edc1fe8902a107105421386469f9f420c089811f1f9d420e7d881152105579e22b8482a3bf01dc8ef83c0abcb110c21f9008a04714e42a89022abc71bcc1f755e187f20192aefc4350c82109c27c55ab882256aaad3d5a7293d577622084bd105d012606a8048a76312e430793b09f8312ec25c8fc0abb712f40a780f6abb309cc13a8358abaf09e413a81068193032406180b2a1ef151c2ae90f6907711b48f1432380ee20ec19155d584320182ae9c095025a0a1c05c533389a64ccaae8d3612af1573e220944aab9b109c32455cb82b62a1495e55c9888655daae3c71d0dbe4734ac78764ab8b00940ee55c3802e53baae0c28103c956fe208841f0c9156f62b684feab771bd406782b4ab730ad40e294eeab6f0d4c07e835aab6b1d54a1253fb8de64feaab2c4350ebe050489a54f9aa6621aa4a6c3c3129a55c2065c0cb29f1290e3ce8a42a9f7048ca7d4327846a0c9a4cac6c713290cce1368332aa4308bca9040f5822a03d2636c7af2ac9313e6368c4eab6710fc9f753f7886a4fda9f4c02927d14b8608892e0a5ef113c97b4f8f80563e3a0b6c2bf02d903e625d80f8a8534514a1455258ac65492ab4c7ab2ad110260088408a60f00f498355838872560a4d6c5d31359469e15f956086d70dac8d354e38d8a538a66ec44d19b92dee36b8b7aa90b1594a425443818e510a964c15d259122c62eb88b0a82710dca095517886e545aad8c7cb240556be2199252ab5b031c8f250cd8c3643324c1c6f51305470636a91c0ab57107c32355a9850e07925b3cb65166e1ebc5b35531886a54c2ad3c94d07855696061816eab4708c48f155a186e60962acfc6a9235956763af9588ab37087403451d9a3b2144aa7cc0c7091e53e2accc84b25a1565e37185b0ab2b0394818517fa2fe197aac9c5770bd6445aac8c56109f5563e0979200ab1b0fcc93d548b8066522aac5c43f29ad562626481350a01561e09382e702b60402ac2c15d099e049c0815583849201faac0c1cd292155fe2a18489088a1442abec5a103bd55ee16e91acaaf300b499c5577805a512aabac23923c555ce0508026aae3110429c8452aad711948f1549f8882527aab3c4b909cd22fe11f88beaab710b4918c3b924615566015944aaaa3091c324554f8d123ceaaa1caab094e2d3aa9ec6d70e0554de11c93f5887e4fd2a99c3b30972111441753fd899e4ff2a36c7e910de518aa33c03314dd50ae01987ed26b3215c537532f89ca1104438c81d10e14c6e92092cda4fe519a904c431263547c61f983caa3d7025408451dd88ca484a8e7c45709253a2625c93b08ccf0ce499746618cce107c330416daac205b49e04a8d88720202544c09502012a161db803f259929be222935894871c3cab1942a94571c4c39d4a118d8e1c4c314873893eb01b403589df9d0a3a224d6c1ed0caa1dda4cac3170c5e1ce2467c4290842233c0ca852e931b1b042f1896f85921bea49ec36b2a792446215842105cb0b9412a4833819e05c2410c28703c502160428a42872309ac79a4085810a29bc5158911150a0e4454487af1e6a20cc4108a1106be09944ef82550c9a24f4469942f151a0e0412889cb03e226b249ec93d14de28ac4888a8507222a243d7806b1066092c41088252aa120ce1c8842b083219021c8c08514de28ac4888a85127a0e441228832872324f44888a8514de28ac1628085239e07544fa95611046210c8f58a1106be48241a7896f0f723cd41c8826502e6) (q (ReplayFast.packedGroup 6 0xa641d2827704e6012c045977d0c76078410e9778809735446a58d57070e5ddcbb282a305320e9413a8273011e23f4bbe8b15163a18ec31b863f16621b3c18282e31aa219f4348872b087e352cbbb8d051a5235246a3913b0ea634fc69e956700964fba682d78900ea1fb43f8927f10ae1fa44368d510d1e19f46a5861f293e341494e96532b1534166828d1b22763452bb2cd571aa25ddc6a5978905460a641d2838724222bf44e1808f2eca3202699c231045e34cabc4c22d2f125ddc6a8827704e6078c2d0868f1a855e2e2029456af1308c46a85783848a5dca7c5c2450b423e2abbbcd4b2eee10e4bc4977708723544151978305320e946ab8247045e0e1c035807f1902270cbb257898492050c0405787870e23f2bc2c2a3053209d4139835106b21d541d65783811a4564bbb57818d1235babbfc26511e15ddebbb8d6eaefb09d4139977b962a2c741838b34aef31a3c6b557778d123542bbac06b2ed946ce03583b523655dbe0a3976eaee709dc13985ad03c55dc62528452879310c41f883c8aedf1d7caec5395886a4dd2891c029272a04340039122aedb0edc01d91b2aed70ae417d918b11552fd65fa830717c55da609a975caecf00bc013576580a246cabb1cab7156a0bec55c576181da02ca546c24915195d7e02680ecaebb1324aeb575b80f2022a68dcd090cfa346abacd12901f158a621a93cd0eb2190a96bc58125ae13e2175c09505d658a2b9ec11d2e79003e25e9395089201c40079354aeaf1f6c3eb87010f060ad2baac57b0b915d4e2b487d6aea31b8c35d50eba1c614f487554818b5a0f3292cd2591e752e0e2ce948081e72e0c89c80f2ae9f02540a5574d883a1402022c029050e00cc94e804504060354b68574b942e48cc2d384009fdb16042d98fecae931cac3e9574788024c7aba2c03310da21ac437884d10ae1fa41e1958b008e16042d982030bf9592621a9648abbf1604aef5743a7e201ca1e4c59f07915d061d984b927934f24a33573f85920822b9ec73509d55cee9d8887b2acd5ce60008a6eae6f04ac96d5735a4fe21b4a5250d18cde19d486857338cde421ab98c5691679193e32783d4ae5f031c24c4d2b9a5634a415a555b8e8e1d6431b955aa3771aa48dd5727805a2134b93475d898610d42af875c92f725ecad956498ebe5ad23aec7532d6d1d2e3a5875ca1ef154c87b50db8aaa436a35ac6ad0d69580e09c828706a148fe23b809701693fc6143964884572ae43d38aca81ef10d491f40f3875e077a006c0f301ee0034206822a9f5f3fc47d781191f25572e09d95caa7bf4f7c08342e782b60b9cb01572d955e175c562564987860f042c084652c915cae5a185df167d5ca69fe8f0aae4f0f0c2c08642ae4b10fc22957238ea61594aef57218c262192b8fc4350c86420ca9f84feae3b197c3df85fcae3702540918106ae330084944819f01715c5e202840724c95c56b1780b904f20ad2ac8c4c302765642af6c2e12c0148b6016811f2bda1cc49165713829e3c12b88c3fb0c095c3e00d80b6a7e310fc9f8570d968612b4554570b884e1402b84c4431ef51dae3b5925eaa7f042ca9f56ff812a048c0595085adfe4212b83c8a90c855c1619a80b8ae070fd41f444d989b220bab80c7410d755bfe33c8f44adfb1d7c21a86488d5f1abc24154db90de536a9c9c065272601a2b7dd343235a1b540f056f986ee1992b7bc12d24bd5bd637986ef0c055bceadb96f185ee0d4ab77c27304ee0772a01c0e125bd25ee4bd9402addb046408d8e48add7027435d56e9aa7a0b7ab73ca7b235a1b5c280569f84e65a7ab72c55f258d5b8e3e59342adc30354b0256df8ab229fab21c6a30d5a1bc4b2156dd823e044c7df56d382465b4a68cc03b07d9345e68c8d1705695b6e9c4849107dd5b663788660adaf12e427156d5850e5b42b69c09525795b464c794eead9f0a149c456cd931e0782ae5c4c902b204ec03684c925aa0254ae556cb88ca40c29b1c58126c55b261ef88acad8f1bbc37887d8ad8b08e48ff56c3837a030c0dc56c1950a0ad2b5fc31315f13886713811f1c415af69998108aa030fd4a8056bb805a11b408f91dead73169436f81e4a7b3478c2368f72a63b21b423293d8844b0b8c089822526395836086814f2c195ade01684f909fe119408591dead6b132409a84feac0b0a1cb025691ad221252b1bd63714fd5ace2b094c8ad63109c231924aaacf14f4ab355fd8eae57f2b57c2e304495ab6220853f046229fab55c4410a7e29fa7f8c113021a3fc2a41c14729055aa621f8a7eac0704a4b0156a78742049c0db56a586e20cbc45454c9827613f257bc26315ed1f9610387e4a72b0434a649394ad470eec0e38026a72b04349ca46518ca2143ab50c8cd07b55a7e16682b4ad3b08c457f569b812e120ab4cc561098622e2b4bc2e328795a56170872b06a94b8e00692e2ad2719742fe569188ae02d2b47d14705ed5a368db81bcad170a1405d5689a43a14cab3fc4b908820ec49e3967ead0f216c53756858d02417aa79c24329e55a0e37a86f10a595a060ea80baacff21b4ab846ff856a4a6437f85fcacfb1cd408b84e6acf712f49e356798f86095ab3bc98307dd59d607595d4ace70dcc1d356718712404a8cdc7352335576e0a6958ea9bf115c88880b28ff3043caed87f92c214a1629e94df023a) (ReplayFast.packedGroup 6 0x52d29b3c43526cd5876344961cac3f1a24b0f563d831e58f2811c553204531b61af8c6caf231584bc84da38b32368a9dec09527794e6e265939aad330584b4c5625806e5892bccc6d72bcd55a61649568a08b033c8224d8d809636326f0c0491bc131de2268c76aa1b051ca8653a180da4e829dfc427277d51a62a79468af2f02549de86aeaf2b1de432f579380524fc49205031899211f4ac79169032e40c2bc8c4c328755e3e2848f3ca5eb14fc79e52d98efe4bd422792d8af1b111401993018a7e4c02977c06925de075405953e380764f8a304c3b30c115e263448f40a06b08e41189034af0b4ff47d352e787e600ec10e85a700ce56341e7841125cd5e0601d912ca4170fdc905577d8f021f5abbcc4390b5a217c1e65777848e504abb9c02927e1368e0e385c31b455d9e09b9376a7db10fc9f65765848e1912ba2d17f04a15c8e32f917f23b55c161c68f44883f107c32054b9871a036ca5c5687892a0fa29b8cce9262142d6ac793712749411628d93108cff19fc85690b50d1a410233fd687207e19fc82256878d0e1a0c8585665a68602cab23c23b2d7558ee23695a2aba3005c032558989322dcaabfc6a317c658b2a9fc37306fe06ea67cc7b919f1334e3cf87a70f32334a12cc37f04b133e63d98cf8a96b1e5c3d08cce8d730a9c35c8494a9270b4cb3952d193264522432c7f1109e4b42175c4d305d515d62ba8864a6035a1c2294a6f94de4c04abf51e7a3ce56229b3c75326cd521ead785310c761402a23d08309fd5086af89446a46b130c91a53e58492524a9d4c44b26d700ec1f5959300c94d7e0a1915ea58f158c963525587f2240a6b7d2551add4c7632f866503fa49961b98250a4731d54a134711828e13fa312c5750c4a1c4443241318262540a908c43526bd15f60fc857d0b95479e0a380952e0a4e928d9c13701064b6a8c2c5e52781421606383df01da4ea42e5805503f2009a702c2d70daa1f448d64e018f5e58ea6f9c27d28420832627c6ed0ae6591a357c095257601b43518be3228e4aa435780af01c20ad4b1681c503c2009c37092308d5f02548a3936b2c0a120c22c94b48d471a8c3574be38d721aac2414bad975a313c5f18bd905fa2f6a5f1c30f06062f8a6d7cdaf1be633343d38cf29be71e943de8cd49b5f1ee43db879f19a136ae51c8b4f16b2127c5a44da58f2e2cd26d1c6170afd367e7a2868b2109365e26192f523ce21226b7c3b5085e508a28ed39100cd145e28e85170859356e2d681de9a9310d43a994269a8f04dc0464d43822a01c269bc43f281134be36b91ac95d32ba41328ae4903f08c4a8e48019002207c9324d1f882e10541bb83710e51346e213814d0ea1345e8a981371a21345615282991c02345c2d082209a0304f49bb4049809234046ad4d118d561ae41398279090602e2684c6ab0d72120c6fa4cfd889e48e2024cd6f1be63424348867d0d1e012467e8d110b4200ac68b8d471a9218549918d3d289610f421f8d151a6d345e13b82731a5d34461528299044238046a14cfd854a0a8c14c82a71a36345c42f8cfc8093342434786911ade37cc15282a305320a9c0248d1f1a2e08c42d0804b23c611b423297231a2101266848d97046247fc8f187f108ca1fa4b1c80492c69365e01685812ba134266b78d011be63422697c24703c53426684827704e638146d58d970b42217c69796390406367c11681e29b3f00ac02596ab23c646146d1846508da00bc6cf91b52b21365e684802b04ea012c35582a5053209cc11084030e123694700868b189634bc6d78581078621543fb8073045a08d46cb875507420d4a702c02b0096110c33c944b1b5e367c21a87530aca38146d1813b27c93816015944b1b3e012c29f8453263a5322700c27704e6091c0ee4dfd82525d726fbc615086a508a6fac0e52c6937ce680804b0d561ae4139827901ca02ccb1a813b09053766041843922c1374e5918b19060e2d6a69fc27504f234fa6e5c8f711e60bec47d4d6b854a0a641108dca9a472c7c58b82fb165534066b78d231a024dbcbbc8d509a47354415282a7008635ac69191b30082359cbbc4d6b808635441da82a5053209dc13c806f1ba602246ec8d671ad6088410388e72ece4a026b3c4311acd3766a438dd32502080c6e54dd3845a5dca6e5c27704e616b40f04d898a962a5a6b3c59f298934fe0938100962b2d043298b4680973544bc097451a7e012c6a58d5105460a64348867d0d1e2c541d68e051c0218548ae8dd9087e359c6fa94072a7d359e13a827309ae10d43af92111b952c566b38dfd0096359cbb48d510cfa5d14bc48d4b1b12043403a927f10da5e0c58a8dc69acf012c6a8867d2e8a352ca9f87f3103a359c6f98dd32f06371a6e9c11b005a59926b3cd510d1e34fc30a8d67087a110421f86650efe37dc8ae8dd29acf54fc93f886d1a964fbc6b3553fae8a012cbc4953eae8b5ddc691553f80ea042c12297849b9738046fa8dcb0ebe3412908c6412a7e0d526fec04b1aef18546ab4d5d805a4de4039810b0a05355e12295309a7f0a9415182509a5300acba24d15854a0a8c63b4d058862167c3204b15a93e1d746fe404b9aa20a8c14c83a51a965ddc15297651aae0e1c908804b1aba022c128977d161618dc33e826315d25db4110915d1aed012e6a88d4b1aae0e1cbbb97650546))) (q (ReplayFast.packedGroup 6 0x1acc3b28ae116462d2456d8b5b01e213841868faa95c32b5c2858b6509522d3256bcad715bb12a456e4ad9afee2d4c570850715b12b3e7488f3c8aff4d0c08580af04e6454c27e92b10dbe486c2bf81cf038e4a4c07b87630d66444456797f730023cf2567cacf1a633d1479e85451e752b3e6a28ace8aff042c05792b1243613f436f915326860394698857f01ee092c3b18acf0d6660048888d4596a65f1c5bb4b538a12142c5a9457f821602bc27e86df1f5e50649a1827308521c6c26292932ae61d8ca72857f00820f8c6a0cb3d167212a45a14d319e8a3cf42a080af09fa35043598d309a831b7c057876301ee1314698d1112fed341e16783a52d3e03945c9819503422a240d781ab074e5f94057980b1ab25a0c37786f51a6236146838d7f045e30b40ed81d516fe081c9fd8d869a635a0c08981171a8235a437a915309fa1d4c6a28d31049608f46164d419a82454c6f5580bad061bbc37a980a844b08d4112580d86e607ecb4f580b92d62e2c50d82e31b09602651c8ac092c7258c4b9565f86162eda5f3c03f089a597a4b5cbe717da12a45f4496392c612a44b5580783562b1a749ce931d92045c7755805838a077a7d7c413084613ea74acfaf1d293c060888f00b0070ed41fd4c11aae601540764ad3839e55ca4bbc953085610644e88647182225da567cacf06122b4ac00cb0306122c8a7e5c113023e3f2ab85c4172e155ffe5588ab706162b22bfecbb517ce0c2c60557fbaff62c9c1848b06aff70c841868afaaff33cec86e81171f855fde5ae8b4f0a1a2b6a68ccd1907d211341d757f5aabe1f4427e57f39f6e41d40898ed0afdb1bbc37887d2ad63088c5d950818b42181283dd08120f63d02840c7310e5e42927f7cfef0f621e6460c4fef984a1edc60b4fadad6219927c8cf911fde3eb408890809f235fb47c88117202d5fbe17197eeafe3468cb9f57ef846a2ebabf6c11d021e3f2a5ffcb9b12c2176c6328bfeafd727d44af554798062f941858bb2a977551c16794baaa8f02ac2e880af1896551c62685770b620ed41e58c650822105cbf286650b91551e4fa9546afd32a142e44c238b8a185422697e50cc9293652685e50bb22e8a526cba50bb6308a50dc52d17163cf24e8ca4d13a2286c1848976afbf0154bef57e788c61ca435d57e58de20ddcb4f57e381425a8cab983b70b952d862ed8b60820304040b357e18aee31941f185caafbf06bc07657dd80aa0f8c0204ce58ba6177c6724ea980b64472631c5810bbe318a74ace95021e3aa2761c2371d855f6e3cb8c5eafb32e6c2f18c00afab039420153df93ea23724a7c9730bc6253a671c7971e89338667185d919c1175e61185d7174904069ef810099ef307c5f5830b177131960fc97d498c726cc2f08a8698c331846328c6319ed5f5e27084df14ad5f560ff9572afa7138426f8b48a7a31b1c31486592c89233616488cc97270b3c1b88b93074930463168f40972706540d083711726497c8b64b93883a108c9e84b8d86e20bc25c5cb8b171a303c2868c18971b142c2848c1097172e345c5850717255f460148988af9f028405795732a5a241ca97849d12155f365648b4b09ba2d6abe5d7c9208619bc81c57c98d1219c484e57c7af8e08ec1209066af8f3ae411e8ef284b307c412c53a98e2a481c1279440a5f34ea497c564f8c6e1d9aa43c55302365e2a774c4bb1dd257aa950c4c3076a10dc0358145246611f4a4384fb2c9e157c38c92a0a7a310549e857c584722622be1d17f28494d86015936123fd560638191450da61902928d40502364942113c011044d461656391852f822b0a8c2cac72b022abcab491850bca2b2455a86fb0dbe1b0cbe15581958e238446e81d9156a4f042e885d915762b140fa918d07be0f8c55f94a9094e560455157c3957a02bc55184af094e2aec5608abf078e13c4af357c18d82177c37d53b3a766260c249845d0211233632b879f06da1bec46687748e3f1c7c3c557bf82563bfabcfcf232c0a3bfabc5c46d2f16512ab80c43509861d4c90884ff08ca5e7a9d8c3b1276121c643884eaa7d7154c9f593eeacdf1e0c1bf852ea833105ca0c560985ae5b9a362c6c527824eee9dd88b48b2316449ae874d0b3a190a2c8c6450c8e16742c8970094df150c25e814f088a58245378887000e59babdec3b7076a0ffabddc4812b5d5ee665c82fb199d146e28d93b2af6f1adc35884d4af6b182cbd9c4452e815ec635b86a70905318e2ed8c6298c317942ec85df18c15ebe2f791c68d2f194c34b57ad8c9a4462bd5c983004e0f940688498af53195c34bc3db0d2e5e9e45388d4af4b010c07657a39e8a0b8c7eb57a182862a329e8d16d05e2025426993a082cb20044414131899e502c9d1816502624f42bcfc10b23d15e760af81612c5951d621891f0a7db010c046521580524b92898c375074d31d601993ec98df31d46378321063632d2637cc75190a0c7c6374c75862a0c641888c74908f1ecc180838f108e284239fd47524291cf62f18e00872f1cf434d873e87271bb416081eb22610a3e1cb828f0725325618e830b195130c60d883a4985f0e3c8d593c0985b30b46498c2f0a1a326a616cc95185a141c6184c958a12142c64a4caf85fa0c5c1878caea5f300ec1f992f900ca45c4ac98d18af370fcc01d8066a06b08d481a54b58f46) (q (ReplayFast.packedGroup 6 0x2f0431790351d792f065e086570e0e2eee31497a70d292eae05797fd178613f47488b9509b63adcbf78f9e972b2fbc1118bbe92a72e4c932857f01565f944e888c3045e27440578b930afe02acbf2926511865ff45e182cf12a62fe42548bb7035e098c5ca8ab112ab016407648c38b023c8c4aa8bbb177e2f045d78bab177a1e5c9d488c314212eee3218bb99e4608cc7a04bb595922b2c3cb8ac692ab3c8c2c089530466190c7a04953859e02bc4a98bbf176a2f044aa8bab0d92098c5ca81cb2ae6014c11085ef1776194c0f686292c89274649e80ab0afe49945c989d11e462ee40ec8c0d1756098c5ca4bb997d62f3c1118bb8981b08cc7a085a104623b224e8c0ab0afe341c5c980af19ee5ff44e881af07363a449a184a917f127460e989d0980b17cca9d49d1815e2e4c2bf80ab13a2341c15697e5059e03b46c280552a8d2fe65f68c2506162ef25e1cbc317aa0c2c5d54b898d861b24612493d815624f24b5c2c903d2083249ec93d12d606ac8a9496b927a02bc1d597f5059e24f4932857f086e0eac3ca941303b6454c4b580af00d6341c1ae97e517262e242af87cf01da3aa4b858ad30a0201640268c4b0c0a199426284232ae63ddc88894f71eb212245fc4b8997d230640ea8715180925ae49e806b015e0b3c29a8faf22a6504c0d581cf2ebe55ca49ec57f1a0e0dd41ae82ad24ca5f945c980af04e6361c36f80ab26ee1d9c3b48795236e1f3c3e6870d1bd630144b58f9117122f246068c09173a24f40f482c904c617947cad53511a5301660c8bcd180a30545cf86c30cae5a847c94deb815607546f5807a9f2717944b74f919b0e1b7c05593770ece1f343e782731a0e0ab48db87950afe0dd493297e5172602bc7c8896b1bd63e4c2548b919722309c5e98ba5127a07a413188d310264fb41054f93a4ca52ea7c8c0ab00f6076c0ea8ac70d8623365598acb19ca2abc56185df1199361e2bf80af1b0e0eac0d781ab03423b2e55e9343294d3a5e2548ac69b0f02ac74b92650afe361c559805b178d361e2bf80ab1d2e0284765915f082602ac6c38aba9d975f942bf8d07055a02ac74b8b931d9601ac02d804d1f2255cc0e796b09f2301ac05780251b093b2e765807b00b62f92765c0af00d6073c6c2804d156d3a5e16782731a0e0ab48db80ec9d232fa4b2f8c169c2b2b0c56385e3155d361e035805500b63a440134d7f9e8208bc75e4ce1815633826acc53d0a723f72672cac1155a142c5654bfdafb22ff2609cc151826178c5cf4ce19726341c1ba8a888aff341c1ba8b9302162a242bf4c1199ca33822bfc57f035e0eac3e7810b24ca5f940578c111ab2105c04080af0afe06bc1d587cf02163564b858d7e9ab302bcbf292650afe06bc1d587cf18221f440858d071c2a361c0ed8e951ab23d0421b94ad22be3aa402c8605189640940878fd29d2b10e43204d878142361a70ac0af2fca49942bf81af07561f3c60880a10fa238546c3d413021601ac040807b0826023402c804d272e361a70ac0af2fca49942bf81af07561f3c60887d11a0e38546bfc2cf03b602bc5c997e524ca15fc0d783ab0f9e304403587d11a0e0ab40e781d51afe5f7c6c24e1583b602bc085843715a652b4332915f00b601643028c4b1c2a3a54087954f1e453a567ea866f1f853856813866f2021304608589df2e162b4c3328c112646076c21a864695a71044ba6457f8216341c1ba92652fca2e4c057857f07562a2456989df09fa506495887530cca30466088e151d2a3a5c3388e8702323e2274bce9702323e5274ac10f02263a6c3388eaa9c2b3c8c3388fb11fe604347654c89883210a427d4c119d2a3d02569cb931a0e0dd40858a890afe5f94057806b182213f456983b726f600ecab98f9100b632249bb8d599c2a3d0408e81171f25322608584fd0c3e073c0408b4d1ab24a2c6448cdf8a7e46c2644cc890642337a7c8c10b1d23073c03d4e159e8240640878fcc95a7042c6088b931a0e0dd42bf82ad2fca2b4c7488e1502164dda748c06b01420dd415680af04e6020403d8413082a2d3468f804d2e5e55cc231828d1c67071c35d4e15821602bc27e806b1512073c6c2804d00aa457c59e8b4d2e5e356456c91b12515361614680a104e655ccb518423084a54bcbf34ad3821601ac2bf8d85082602340208ad300f53616085808d22bd3046035810b015e30448a994131f5e073cab9804d22393046085857f07561f345c98d0706ea2a246088d851bd701640464d859a0e0dd42bf8b9302162a241d587cd182201ac0508d850102104c6c39397009a02326c3cd7f00b602326c2c57f07561f345c98d0706ea042c54481db1d5235fa608c10b059e01ac8af807b0826076c0ea81cf182235fe62586051f2135667918d45aa9e3d025a9c10b2fa65f32570c1131d6d2b5e7198e15022639223d6cf23023e045c743457f97265f9468382ad06ea06ac1cd857f268603940858a89015e2b84467852d2a5e2d345a98ad70f5a35148cc86b30e32112c90e4d459696338e2548b628f5b1eb41868b2109522c923d6c4df1e8a3eac3d680f116492d4e5a6852d26862c8c5ac8b5d16a614bc266919916b60c346714b53aa5e0284057844b00824e5c92983fb16792d3620884150a5d2b860858a8915c23cf456794550ece28e4591830d16b52b8656c91110d52) (ReplayFast.packedGroup 6 0x4840bd80272a5a245c254890482f7007cbe74121842a54ea029c2cf009a0aa41d281a1032a06ac0d783a7172602bc139805302421b7c3e181c501422a240bd8f2309c215fc56c85d72a5e00fc2e4457f9f42045c089905d22a63ae2270cf2315122d348af95910f5a2b842bf417b85520e94072819503422a240e283a70f9a1f0c0d581af056205ec0fd85c9271207fc33085d709c214b45a6921d22be5644359876924120fec8408c4d2ff23a4c33e8fce89c313840728a892e5e3cf418485dd25e251541fd8603189a587487245dd959e54e45bb45d78a0a5cbc56c45c9aa5a009c03588cf123e3224471850b159d07ee478826311d105ee15482b103f62444a9681f7120e054625489188243014c167804d05520e940d08195035606bc5c980af09fa04848d78a8902a205ec2eb8b530b91175e0e282a9056207ec4888d848b9313841868fab01e22b441318acc89c32b9c1318b0882f70b3c02682a9074a07140d081af015e13f40d582b117263c8c0bd830d1b0a60340ff866116a62ca4584865720c50546167804d05520e945c98195034206bc05784fd00a606ac59381512f9a13820a8c2cf009a0aa41d281c50356054457944e18afe03c456f415181420b3c02682a9074a06ac158891d1236009c131980d162104860a88121059e013415483a503562e4c59282cf009a0aa41d281ab035e2e4c2548b2282430544167804d05520e940d78053074e1e540ca81ab0b921384364830d0aee232c4018173024203c456e8ada8b930b3c02682a9074a06ac0d78b5b02a20b3c02682a9074a06ac671457f95123e7a0a8c2cf009a0aa41d281ab015e2d2c167804d05520e940d081af015e13f40d58b4900a60b3c02682a9074a06840ca8b93015e137c0a88c33198e03c41868a891f55054602984df059e013415483a70f2a0e940ca8b93015e1afc0a8857f0bba17241868f23040e039472445c9815e28245038c65198915fe0d5879509be1afc4b788b511162c842bbc30d145505466158c4106d203c418687130e7e28aa029c053009a0b3c15483a5035606840d780af02a22b02029c053059e013415483a7074a06840d581e705622e4c05791af0f9a0714a9d85770afe3614c0685c9180a2b245598acb15864f4456245c98bfe076c466457f8552004c48891768aef071415881ff11ba3612029c5d1059e013415483a5034206bc05780e52a76258c0294571899614ba029c5d12a762ffc52697bd18c9013602685d12a76013449e80ab014215fc02985770832104c2b893970dd115c62bf80a10156013402985710bae5f745fe4571859e02bc5c9857f014202ac026857100a6499437181db119a5f7c2e448cd9736551c5e38bb304b63c8a029c5d122c6014c02f81cb1187257c4b080268dd32ff470a805b0dd1175e46185d71839230e4618ba10baa2e8a461c5dd0bc6306a3f1c41b2a091ba60d5808e8aef15c402685d1015615fc9328b93015e0b3c52686e90dc6074c0ed8577262e25dca1385c92fc616c4bef83ca8dd315fc055804d1186312c52680af24a615c402685d10142341c15692652fca2e4c05782cf0dd206bcbef87e29187253c04247e3851a0b3c1398d852d4600942be83af210a0f747d646e98fa65f541d54571815e15fc055804d0fc6499436f85c90ae217440e5916300a6017c60889632fc515c605792651a0e15fc055804d0dbe1f8c2e48c4b0ae20dd4bf28ea9119a2b1a2e4c5d12fca074c0ec8a4d231a15dc2e48c2323260edc22689630cca5f8c20b97e1079515c602680ab0afe49945c980af0ae21ba43618c070bca07645ce46e997da2f4c60e81db04462ef2026c2cf009a1b7c37487cd23591ba602687e3127a02ac2bf8d07055a09cc3748953236e022c05788c293a316842fe49558cae51024a9c04d0fc61ba4055857f015e0eac0d588c3958212a455e47e3835e1f3c1d546e98afe02ac60a86e90f2a601c1d546e98afe341c1ba893d01565f945c98bed24ca0ab413986e91e6a46dc4e88ac704062e42374cbed17a61ba43f1822f17791f8e05781d502a206ac5c846e99e46088c5de826303aa2e922b8c6c10d9a30220a8ce971579013602697e502a215c407287d3075515c605580af0afe341c16780ed223a0e6c76540558a0a5cbc5c5404d859e230c49e80ab0afe341c15697e5172602bc13986d9039e46b48db80ed009a485c6c2404d809a015455d4151859e230c0ed8ce1127a02ac2bf8d0706ea0d7493297e5172602bc0d783ab0f2a1f444a9815117922e145eb8bd3179e1b340ea8b9712de22cc903954b285e1414286864d0ca62f2c5e891112e5e1adc1ef86050b91054616780af06ba076c4a9857117d62e3c6108c07183a2e240a881d51741054613886e903d20b244b788b3240e1f8caa5942f02a2054c1278f888ae30b3c057835d03b6254c4aa8bf10e1e15c24aac6c7015e0b3c3898571184e07545d481e9059225bc13188bb102a5e9410745718c521b1c32b870711a2234c46a88851116226c4538737135a1a5413189d10ae22e744aa8abc93a32b1c5d28059011d15c624f846d0b1215c40458abf155e2b1488a8aba92a72fbc6148bd51816307c61287150d9a195c1ed88d3116e25bc5d380ed00be300a461cce1127a02ac2bf92652fca2e4c4e8858111862f0c4a98bab035e0eac3218795172a))))) (q (q (q (ReplayFast.packedGroup 6 0x483e7ef854b1fb948164f287af13c547d6939802125750b3e10c80692ba20b3c0ee409980da00dc04c51e7907a0c92431d4cb10c52e2e16a837317160ad40638532a3630dcc1d651ab86e20e9a8c9d417072d45de411826ea2d3136c1cb511d8f6609b41c74513a6a2144a88ac63b252d222607e837b111142160d0922ea04b177c0b64fd5859a0cf41d24c0b85aa48bc1d682f918153f4e162839523565f027e7c1eb041d3ebe9c483ee9f5b1b5c5ca4fab803602ca15ec2bd2865249e4c38991094e249a418c1ab226502f605e88309f430b3419e83a69f3f037c0264f91a40a57ea417c65f03fa1992113c60b0fea1fb43ef8227105d3e262be85cb0776009a78dc6150cbd3b2e23b847f24e93b0611d8f408b1f1d04320458d8b1a1a742c74ea98eaa0a1c12294ec90cb00b443294d49d2f09143214c55a46645a41e88c548e7f1d7c39f4bd197a25c2a748d23317d616ba719c4c70e32140239fd53117a21cfa70ac7490eb648242d684791c6633da6f5c5652a892e0e5c193669b0f110c7864d8587424b1a5c1cb8327ed360e33c8f349ab349fc436948e878b11941e24d4da52657fa6a5c6f50de60f9a695c689009133d6436822d2e4d33ce6798cf50f5e3342671c5c32cad335e14f829b02dd18ce31986390859308e217847d23cd0c8e1918cd68e5f0b3416981e086470c8c2c0872f084a104c6a68d4b0c8a19041a28c2286470c8c3978d4d1a9630cc6114323876a3c4c1918e6d005a0f0c42a87f7084a104c99b86468647091cbd0872f1a9a352c1918c2398820eaa191c413077235346a583230b2234ac78d496f8d1e3c6a397c72f19c625bc6ac8e6d076a3c4c0168c229ab33c3c0eb82431a2e3c424b7cce312de335a69ec6891e1d25be2d08f1b1a5625bc7904d2b882635346a58c41284e3c7c33a8f1699c71cbc6718e6d19ae091c6834cd799ae3c7268bc26d0846008c474807912a20c6417f89b5133e4df48b94cd799ae3c3a683c413084a1912671cce304623c3a671cce31a9635340908f111e1e341c1c48f20824330cc12281209a0f10942098d4d1a9631043204cf7848a2082671c3b51e263c747878ce3117e3c6a671ccf719c601bc04588e899ef09b47874ce3876e3c54101821d26523872670c1432a051cbe787872f1e3a335e3448f16998f10941dd83b9083616942f497950d751cbe39789c31e1e331c1178f10998f1cbc4e18f0f04625e84736496f8d163c5a397c72f0846104c1da83b9003e106c6a68d4b2ab63c644b78a23198b1b74241496f876a11b4789472f848a1cbc736822d076a3c4c2118413003e106c6a68d4b1e2225bcaad96bb1e3131063a0874d246125be78883b51e2610942098a370c8216040ed89ed063e4de2397c323076e3c5420983b91a9a352c1238591284e3c6c0798f1f0b6a28ba191cc4106463c447908f0f07120eac1838a0316f21e6451d43239e423c4462087311e323c3c1c483ab0646280c9d2955486473c447908f0f07120eac4f68cc5045a31043988f190e5e3c741da8f130846104c1dd83b905c2091c736802d0646042c280847f268645ec4b74cc59e223c847878389075631043988f19138608c4a098e6c92df25bc5194c65884a104c3234c419e423c4478783ab071228da619c7490eb648c2615c719241d30a6154829b04413096016875f2a621904611c22d26c5148e29194d2984307a4131973e983f07b432c877698370bdc1aa4c0d8986554a605c79502d930262678102980f14e425c932e980b49fca8e4bff825e1324ac793bd02dd2ff601d83f500cd2fe623d932297e3117c1f74beb812e2faa5f6c48b07dd2fae0a3828708ee02e25ebc26b15712f46213938127552f3e2af97008c4b1b1c31243eb807e17141f54bcb8cfa5914ac54bc98e6a4f6c236945e978f16049914bc38a962622313c4bb022a152c1d9845310da49fc910886100ea189caf54bc1ac763c3a5d9c02d022a12eca2b4bab8e921aea5d4c23113112e9e3448f1c974718542b48cfd0add2e76557826d15712e6e3df9424972b0b5c3824b9385ae1f446974b9186ee476a5c7c28729552e2e1bf962697131b2ca164b858dae55ea5bbc7c306820e9a145c0fd05150346068947e96a70d043e683a6818303040264b4b8d9e52dc1064889867649e2327c71f2372191a124c24902921d7ca23440d816a02dc143814a880f122420684070a7e193c328c8890ca1193e244840710ba193a594c4431d012c9e0248dba878b16041e24b2189e6120a584c4f109052bd60248d6095cf183c223886895c30a941518299054e34ac0888d3c95bf046c0868d8295bb34ecbba8dcc95b71dfc91b4ad199a633e466b4abf809237323f2c0290fc925be3cb8a3a92d71afc4b58797102e22f44b74a2b81ca022a504c2fb02d9281e1398279227d25de13a827307420d524b1d33b0fcd257e9788d1692a72c6c17d8b26929f155c79a45a387e24bb420b861d079649ec22b85a28aab15442aa8ff6927b3f846ac8fde919f08cc11c8eb0878b00b48fa83c4919b1ca491848038f2e2bd239fd70b2a611ba61bb878e8bbb0ddc3e383ac8baf3b043968ebc8b931a2481d44e1885653f20f7c4290846009a026c287009905ee10998048243104c212864880a756fc5a695cd0a5d0136167804d05520e940d781ab00a602bc0f781f30142) (q (ReplayFast.packedGroup 6 0x95e32c812104ae2684c0081210cb2095c4d082f30dde266c1da86d30f4e09944db8d992fed0bce4d087b91365095e32c82d902420bccaad89d904ae604c902425782421e9c4f386f1084a106c61982a304ae198c3dc85ef13c5556e1798659024210941da841b2ab66074bd286ef186619946cc824f1b8d607630f83b50de2606e5938c32aab70b641da955b2b8d6066bca9813884a104c2fa8640ab8f3d441278f24aaa31a4479d4d4785b629ea179c2d91a8e1684179821d084a104c3208b7904ea0484454871d055a48c436997cc85e710942098025048e0204aa881e305e6571a6a3c2d9043a19642099813048e01fc6a38080b02708742d08425082619140ea9812b02f6054817838d1fd160561c4838b1fb1604e1da808911fa23c447c88f504ca0bec81757fd845e4fd2bf2c5a126071094632c4130c81196616c84250846104c1dc865905a64c0c63283a7055a0a8c1bb83712ff931961da8c651e49556e21284130836198c2f5864098cb556c16c86592606319419582d302421094211841307725f941d682a306ee5ff639491c30c815f96212841308360e64bf286410bd646f433157e58732109420983b5100e5f9432085f52fc1556e09083b508361bcc3788d9b1e3619ec6e453038cb20b4c16c955b074e0d142129302aab70ddcaad821d2abe0484be6c08912321e7c4904659af9a26dc32c81210f3e557c4d957cdaf9a19643788377074e30cc1a296eeaf9b196416c8121076a00641db82a105320b5c16a8c3313660eac3cf87b7136e26acbe681b10c0a01841fd46598cb204823f1c4a7125119664da87ab0f321ec44d989b713560b5c3f185dc85b3048432c82d92ffa0b5c1699811b02226d2bfec1212f2a5ff4c07c9a130031ecc4da42d98cb2603cbe983b5207e36fc6e08121084a104c1dd801f0836008c93e8c3320ea0e2433d90af0cbe1c5c8cc92ff3002268416c80b6b003008c16a80b6afb3162444a87e104f91966c07865902425f4c1da903f1b7e370461990750712106c20983bb084a007c93e91bf2fb228cc33d97a50f6e42bc38b8a29300a1e3c97f85191446127c51257d9afa60ed481f8121084a106cb3986630cf642ba32cd80f0242109420997d90c8e1904be397953002075c32c580180460eb47d081a930011f8e0d888e88cb326c41da837306ee266c4db87e30cb23d42c07c3bb076e471c2e5829d301e26d409097d930231eac4d9580f8b665f4c1da903f1b7e37040908c33302241d41c4980eb0230eec1db86f30b9630cc8aac29d22a9603e1dd83b7145e471c4d0580b8a32124ac03ca910bbe2a0ac02c4250776106c1db932eb00306bc05957fd85b65f62bfcc6f12fef1c5c9184b8985722e22bfac4db12d95fbe1da83b72fcf01741fe45b5876a0edc6dc85b51b915f961278f50a40b48144ec57e3a3820772bf0c9e30f562792befc7b714655f761da97d31e995f662128413237e1c1436a8640afa704841da868b1e915f3e52585e513455f3621284130776007c20d927d0e2e46a22aac555212a15747fc57c7af8e29e43d58a7caf8f1ec43db8a98af8314d44c457bd8e2e5e96bd297a78f4e1ee454e57a594761e7c5195795aebe28dc3d58a32aebf1ee43d98a98ae9b1ee453c573f92321eac48e530388264c0a8d8c2d323615cbe52584a3147d5c3649984af14955c0e1dc83b7123212bc25188db295e242ab80c5d90bb626cab68c1f50b9d5aee48a865312415ac64f6830714055a6e4d785e5150d5a0eb4182fd0602274ab41c9c3061628dab2fd65f13860c0c4f6565f85fa0bec4dd5627ac4e26fc18e8a1cac4f0c0c18389d2abff28cc49884a71449573613489c2aab7109420985a12ec935f6814885f205935ee47a82fb11f1048679a81211ed61a3c7c0867d0d123e1c42f8f8482433a0caad84250776007c20d8f351ed635ec6be82312b9a1f742c0933102423dd67ba8f44abf71b3410288571795573679a957b8d123e12aadc3b51ea549562e89254aaa70ed41db80432aa555561da83b72aa70fec4815547876e0ed41fc5545876a57a2a9cc67d220d541651b89fd05f62872a7eca41093a12aca76ca3f2a5e24ca52eca5714ba534e1dc83b7095e128c49a94af14a5532e36d85b0a97711b45d9415182a254b27bad6471ee952dea558a6909422512a55c49f095a24daa53c799146d51fe0709306a3f30a7c8fc545f80765c0a5fac6891d6d2fbe5fa82fb06262fbaa2ac06d09924e529c2c7790e5109e613c9384a88313e405884fea86702ecb4d80b2a82f0a1c12281392da14fde2d08e7ca7db00ac4a6427984f20274a7243dd87ba171a9e8c4b90a7621fa9d5c68b1e694ea6417918d0cbd4e0637986ef18994dee227865ea6c71f345ca533b899a539264bd33b15d52bde57b8c9b0f3e325a9a8cb410bb62baa99dc5e516854cdeb868b38993b3d1411d8f3495ef1e943db8c9c95c72bdc571532f8552172c8bf52f1875e4c5c0f052edaa7645ac05b5297810a177c524528b807607fc2e5477787e24bb2149c57311361a841498776a2d31c5c36987bf0ec5265627b92fe8c5f0dd40c783a48bc71ec48b4458b8c5e1b1c2f1898d117622d4449888b0b161a7c4ca527986e649ca93ac26d04120a541ca5273835648ba90dc38504da2ba290bc2430a61324638e876896df2dbc25584af1921) (ReplayFast.packedGroup 6 0x1ef4ba648958dde1d841dd83b90e960a6453d467f895a24c21a5c291004a0d2c33f8895069a0d3c0f1467f8cfe225612b834b02425e5444a93431b8d225601292908cff1d84148825704a6048427a8a290f4a1edc51d916914650d2e3b0829104ae094c090867f069613d436d876314521c5c3b3c7a5147519fe1488767069e0d2e12b825302420ed41a5867e8ecf0a443b0825704a6270c0a483b50ffd1d86148825704a6048401288951f6628dc3b3834d069e07740f186db23821d827d9c1210e56095cbca872b2686095c12983b50cfe371e0908025069628842fc81e0912b279444a4d9b84ae5e526a3c3b9076e602a4f2c7b302412256148825704a60484012889513ca1d9c1a6834f03c61b6c3b0d7bd0ec1279644a975f0241225644a895892d3225c33688b092bb1b5c241495984a60eec1da89590daa366c2d84959804a4d0c0f0914d149d225614882530ece0d341a780250da6078c3d4c3bb076a16c42fa95c48523095c129812112ba0a4444a897512b21ed43d4897912fa1b4c38b876092b322544ba8969268625624b4c96d004609ec059889512ea095c4ae81212b621ecc4bc48958522095c4ae825302421ebc3dd87a312f225b44be94350dba259425689250ade25b40d688e08523095c4ae812105221ee44ba429184ae257409082910f7a25b2148c25712ba0a44ad8892509e22594211841307720edcb73829f243a12844b442918242108c209802312f214043d78975170a599212bc29104ae351c0d4802313ca0ddc0d78895074d279612b8d470352104c0d8915f035e0a44129812108460ed46e387672c12279409084250032106c332949300c25f326e3c2571a8e06a401181af0522094c09083b51b8e41ec550879f016a2e4c54c4dc78352104c0d884230a022e4cb9f4d479a8e3ecc6e3829104a604841da876720f629f43d28aa09a8f095c09d8d469f67095c6a381a503420a4412981212f8e1d9c27b8fb314f224ec2568a569f671edc48c4dc784ae0a44129916905ae104c6a381a50242108c1da8d2f09f241ec48e4d478242094c1da89e51b8e0a446a382cd074d351e0908253076a279401180b305aa0a446e383a68523095c7d9825704a60ed41488d47034a1ffc4764d479a8e095c14883990242108c20d8023076e02cc05c8ed3035e03940ca8b852b5a14aca1297cc9a8f095c1488253076a0d046a387ff919e1ffc8204d4782424d0c6a34fb3867a0d0c1a28ed38242008c05980b9035e2e14be34ec3804a0b5cb7d43a986820ea26e3c425083636661b996f893cb2794342866d2139279684d86792165273631489cc84af048401183ab1b32547c19e834504ae10941da841b06e60ddc33295c713ce1e644f24d9984a6048421283bb076a106c1db8d99075a0aa41b983770cca571c2e789e713c2194c8218687216536661d597dd004a542a6a3c9d30f56273a632c1ab00cd0a46209829098c73b4c11c8ec29867318cb4d49d987760ed401285b10512077244ac2cd0165094e1da97d304a6351c0908691213119661da8019076e5784af442f38342018212bd2950759094e212841304a61684320425384ae080c1298c64852302040d2807e84a7094caaf8253068a455412b82030c765f4c30f81210776106c1db85fd0522173c9eb83732ce63e8415b82f30cb22a3c3cf8a868cb31b3c2c688950fc209ba179c9fb0f3e27fa148c257040618ec9fd8253068a109420983bb003e106c01183770e2e3e841d3829905aa49f497f80b684a7351c1298257040604841da82910cb20bcc6cc97a50de25e54131867b186618ec4ec96931b8d366637782910c3e0ed4c0d825305e60484212841306961902179c2912fa60ed46e08dbf18660bca32ccd4704a6573412b429184ae080c148865918cb0094abe465984a6351c14889c32fa60ed4117907485230a440ed842518ca0a446a3825304ae5f4c30f812107760edc31d8a2d04c619ec4ec858d111a225c4588a2f22363662148c257040600948d082570406048421284130cb25604bca42119e760b8c7d9420b84220a441054d99a6865e926a3c3b51e490d2e51085f32f29094ebe98121076a0e14129834b207e351c6cc4d9b8be6293a6ccc2532605351ebca85f30f66293a1a5c26d04ad0bce2128413048a191a16cc023016d094e12b8121076a0b6417982730dbe094c1a592310e2e5e9a1a5cd9b071236ca129c273070a080c1da841b069630cc37982ad05621bc46cd8f1b04ce094c4dc42f385b2048417983850c3e0ed45938c330de25e92179c25702420ed41798d4704da40ba6a3c2d90242109420983bb076a007c20d98150712366c93e83b520760ee42a68cc50772008c1db80b7017252bc0d18a7914ba2c2624f8a628cb300942d081e085e736641c48db084af0bcc12b82d98da61bbc212841307760ed41dc801f0836008c53d934324060a6493e963e84af2c24179825705b25f4c30f8121084a104c1dd83b71a8e196488d86450bfa199c0ea87b9150e2a4450c89fb0ae60ae417d86cf2fb1196609086592f49351e32c81212f4a0bcc16c861f076a0ee43788717164e470a584c65913420bcc0908b091a8e5e92584c65905e6268412b8121070250945848d4714652c261da83b90f6e28a428c8a25093e288c4cdc6dd16110bce32c82d90242606432c980f0241))) (q (ReplayFast.packedGroup 6 0x1beca3b91a09f4f0b1435f82b70f2a4c6447c8301108e0e3c48988452b2622dc48a85d90df505d647e82651aa20adc37883bb077200643bf877b0d760e543e285210a322464472890b1f4e55540ba806311c202b424f8906864723c447e82651aa2247415b83231f4e240a1cac8fd04ca0adc2118413004a006401187db2a5a177436b891509f2241c32a84db20c50c8e47888fd04ca0d8415b841b003210942118413004a008c19183950fb654b42ee8663122a4c6432a88f920b641a418085391e462b848314395856e1e541da83b70f8a246435f82c5072a211445b92550df53e9e37883b50032008c1db83f907f63e9c10f805f0a421464069530383ea17c42e54fa7876a0edc3ed85f907f1295e14f82af044124ee52e893b095a12ac53c493b92763e9c4a24a5394a624dc981893494a7294c98184a514ad294e53184ab14a550769fc9345a83a4d1453184af14d1507649d8945094624da9fcc4230772106c1db8493243a033c29753bf87720edc067849aa6c71b2c35f89faa68b129c2528a78a607128424e893aa523009400c802325214a56012801900464812948c8fd2a5a060c46d5205ae0654b23b1c763056e28da44cc2b711322a828e5c42508260eec1da86d503ae191c2d849cda38627344e951c38c5a18ac54551a18ba20adc3ca83bb076e244c2fd86290b9e193434a42958c52244a107c9192ad217944599207052a554c1074295856e1e541dd83b7052a07a40f591a111e2245449091190c9a50ba8d1d5550ba223a400c804300ca17cc2f68913122a1b1c314941d041546861dd83b703d207ac478911b1229278e15b8795149628144f7830702d9083e164820e93c3195454a48a58ca62782450c8a5114222dc903956913c61c1c54e516986260c044f54a19858245a4422907b23422864107c20f234655a283dc2c120f54686160829503d644741808a14a2d322dc4099569041e07ac548507b86be0c0488e4bbb8ba20adc3ca83bb076e44642f3864d148a2eec1ed502f86be0c041c7436d86da5ea24f6c2a713d923361bb88cc84af14d412b47a98daa1ea27d3c4a929a53b4e049947e8b1f18642c74deb845e5a5a570c1411bd51b46368827c95bf2b7c5704c218bca30825bbc37716ed2d4e1688b52981b157c6064ae787662b9a68cc03b1a31325618b8c9499f31e9c67c4ec3805a0f0a2cac595268938162d394c49be710c49fc403f807e544a6cdc6d326c5148e22e852287d711341f54d9786ee59e215bc72b056d3316b63975695031314ade49ed853e5b6a4cbc417277d256e2af8d96912b37f4ae548118dde590a2eec3bb076e5eba15bc1210f56256c09088990bba265c1bb8895056e5f841d6829d05a62a044f6881095030eec1db85d12e02172c54849ed8bba22544f68120856f17740908895056e27b6021808d2e7d0ade2ee895b024222644cb8377112a0eb416689fb0d960edc1dd911b15220b4cc0881eb2e020adc1d582f91be520462ee895b024222644cb8377112a0eb416689fb05aa25141699811056e0eac17c826303d2083c40888230579265e3d58a9c8bbb256c2ee914d1d85177644c8a5112b60b5c44a85dc92b740bc3b1895b13da1b2c0908a212a8e45342f985d10bda26845168a2f057607ac3148573283619ecb22495ba68640ba44ac763132e048444a87b1145122564cb876312b613cc44c8a3b1a8e289444a8a23094224c24cbc95b132e06a42798023035e02d24cbc95b1132108c1dc841b076e331415582a306ee0dd41b888cd07322a0450f89970a5e1b6424d89ff14da0c1cbc74cc592b633144ad82d7074e0d0c7d08ed2998b4d0c6e3495b92b61eac0904b8583da23c24b6c96d035206c4470496d804a0064011896d034a54b24f2c371059a0ca41d3495b8ec628cc09089e52f8d2266090889912b527960d8891892d312b44a448cd884a108c1568371119925760d883ac92b71e7c3cc8a98913304844ad895d09e625a49a189e513fa1b448a88e051132293a4f2c799024122668a685ed113125a63cc8a5e913304843cc8a8b13fa26d454982bb0ca622c48bb889892bb1e643d28a7c92b71d8ca5381208ec70e1409087632f291d9e8bd8a1c8ec727943b18a4f0be6551a3b1c9e502422a2c3b184f314be1b345279547229a17442f689b515260b0413681eb0ae60824a0d8969101d13ce0118b851a5e256c19bc3b5077213cc4ae4291866e2de212bcfb30ecd094e12b82530522042c01180b9170a02ca3b1c7b30f7a29f212bd34304a7048412b979504a61d8c12b812104e61b7cbfc97a4912b06b447e47638522042c12b812100460edc05c80b32b5a1d8c27887b9144a128c51447638522042c01180b90ec31b741a5c3b50772120a129c2910216095c0908023146641ec1a584f1017204841488257146641ec27882530ec6042c011876101691d8e36f871d066a1d8a3b0d07b0216108c1da8023020e286417f82871f4e03c44c88197302d0d2e1da83b9198a094c090829104ae28cc83d810b00465e948e5943485230d2c09087b9112a0d2c3b082910242366c27a907b8f7a29e26cdc8951b3540bebca812092b30eec1da9596912b22541a587610522094c090895909ea45a47d9c7bd0f4e2a024acc34b12b2048244ac34b024222544acc7b312b1371e01297e303c5366e6cd81209387) (q (ReplayFast.packedGroup 6 0x44644fc42e59e760b9414744a985f622ac79d82e59e82210433789e8841f054447e81510f420484b6382e5017a1ea41a7820f1e460dae79d86891e820124620420f817a0b943d481510f420484b6384a902e6083c1b58c4111ae02f41a788f90e3a2224648911511ca1b4c48983631fa6246246bc0bd11f2199cbbf436b84ea23e2107c1510f420484b6380bd05f62b7c1078c4104e623d2107c0bd05ca1ea41a787690e2e1e8417287a905f612a40b980250032008ca968921041e23d41b580ab03aa076c46988d711b623a44898813232e0b0c2f092748f5305443d081212d8e02f41dd83b91b2e35443a28c410f521b7c6488d8e96a70b8c7ce47a99b2e05443d081212d8e02f46a88c41004a2d4c3d481e296a7365c0a88121017a354401287d92ff21b6c0f14a1f943e0bf44ea49c386ca0d7c50f490f93865f7c51444a989521e861a5890e84af095c7d98a2889530b940a880bd07760ee409084a9069e5b1c3a28d511b2e23f2254c4a916a602f41dd83b90f4209d438e91a30d751e865dc87a113c2363c6cbc26b11d9363e79188ed05fa23e25dcc1511aa2012c6c697871e751e860a881212d8e02f4620824a89532d4c0a880bd0dee1e8409084a91b1a5fe43ec47a18dee1edc3d044a985ca054494880ad121e12a44834b0992762974a978b0896a702f436f86d30dba008c05b8a5d2a5e2c2453c849d14d12c262548b0895bf02f436f88f485cb02f41728adf0dba1b4c49d4adf95be05441729291037a363405e842308365fe448788e112422d4c10791f31b1d2d4e1dd83b90e8a481435d4adf921e0d2c09049e182a223f23d0c1512e9a28a21cac6c10baa1bea1a5c1510f7a23f2197c02500460064a9680bd08460eec1dc841b2ff21aec49091f3041e3cf2172c0bd004a0064011952d2a5e1d84485849d120d05460a880bd120e0cbc1a580af059a2ddc46d82e516a60e9c48c87cf094e4fe448542e5817a0d2c1668b7712420cbc0a88907015e0b946cb88e10826457c21183b908360edc1558375277a5a240da88e5093613c41ca890a86970cbc05e8151120e1b746cb88e10826457c21283bb004a007c00c841b004623d41a584f12a5a27843d082ad05460dc493e88f904960c145dc88ec8f430cbc05e8151120e1b7409083a705320b5cbfc89190f422482197c2e5017a365c012801900460d041d0834507320cbca968dc72e050cbe011913301650b9605e8151120e1b746cb88e10826457c1dd83b507720b9419789e115be0eb415686bb0e96451a56fc34506820b4cae249e1817a009400c802313c10cbe6cb8023084602f419781070826457c14c82a3075a1d5c56f8d8c85cb0eec1dc83ab240a4efc35d829905c94efe15082ad0749481621180230e3a1d0c08389de93370ed41dc899aa3471bbc48c51658dba5fe26cbc0bd02a20ed41dc89070dba13dc241496d87760ee4a828c330de6240c36d918292070eec1db94930b8d054648180bd077600941dc801900460544090896d0de21c5c1bb91652a5a365c3db86bb0da624628b2c0bd12da4594485837702a21c5c378890307760ee46cb86bb0da637c624f89189b2f02f414c8d5104d20e9c1a288ec92db054409080bd12421e7caaf891882a302f4012801900461f3c3e68150841f083ca534903817a009400c802311d225b46cb8921120627863e787cd2409240e05e81210f3e24648c385f9120525b647484250776106c1db91c50cc6471c2f88902923b195c4f048b1846a3c8a080c3750186040232cc2b1054a3102172c2a30749083e2828507277e242a05ec0bd041d05d644b8653116102f6172953b017a05d48d1891c841f02f410744db876a0ee43728482852b18a452f41fb884a104c32081db0c8d02f60ba88e9123a0adc3ca82e502ea51fc16684250846104c00c81fb04d20dcc4768fd5067a076c3208295122619647a086c711f20c3438988e112da02c4b1e90850352241c472806111b613e426d82c71cc61cdc6f88205017a232a32cc41322da092c092915e85cb247415b8795298a19642e8891911ea05b4a85817528fe07ec1b988f5123a109420d82f9060e23e45bc82e4a26706bc899550ba98a083e0ba88e9041e24724ecc34313b119660ba8658a75b00b49d649d9884a104c32389d8aa0b5c044d885e5152145a68b49504a98b05d4a62950b0daa006403280610be63142a85d4c52a8a17cc48154d38c5226d2a62c175004a0782a53c50b11c9524e212801f0032106c01183b7105e3e2432f547f91d209b447e5477a38e4682a1ac5d9139d4a561dd83b904e65d428b4d1692d61495637786f10fa905d60ba821d2aa905d60ba81f104a2601412a51cb950e24fc2538a64a343601c4d6c5d30bb22a1a3bec7150beb5a849e043958a1a2b3a0bac41b084a05d43328323123a248447889150f321c1c469889b116e26b44898361123217649e081d911e90d862fa91ca82eb05d41bb87630f060e543e2891d06c223f21cac6f102ea0a8c1dd83b906ee1d8c3be86bb0f0224741ca88f082eb247415b81750f921f1c94a4fa7849e3ca2191c3bb076e5b420bac91d056e109401280190836008c47e88f104ca0c8c0ba83610bba1f1433189152a5a195482d854720d10d86478826506c20adc3ca84250776106c1db89190d7e0b147d3866303ea172c2e885f10bd6) (ReplayFast.packedGroup 6 0x291a147c17506da292c1ca87c9144201fc21283bb08360edc2798059051e471c8b18a4703e2176433189db04ca1954836428f82ea13cc1b68a4b072a1f2451087c1149e1e541d485a102ea0db452583950f82293c3e48a210d7e0b143ca85d10df622d441183a90bea22f48cb888b1176229c03f8059076e162c4e2831704d60a3c1cb904f0d32390c69495b28beb18b44e2858b83b650b44f743a994961afc16285d10df622ec45383a889e70db45258175072a1f2451082c50f82293c35f879509e628f42c585d10df622ec45385f50753291431483a88beb0db45258175072a1f0452786bf0f92288416287950ba21bec45e919707760ee4370917b140a40bc13589c503b6278a2c5ca4f0d7e109420983bb076a0edc8e38a470bb21bec45d88930b1629148b381d70c8d162e1db83bb238e291c314911289e724cc2568a4a87530eec1db85d10bf6446c19189db0c9a099434a439580fe04843dc8a2103620b4c8ca436d86da29443e282b7072a293a1b6c17505b60db452787cb14f50db60ba85dd148e194c39582b70f320d843e88a45144218a43638365285e2344442911282eb268c0ba8a4b0752293c15b87950fa21f145108a51058209b41b2836d1206291c32985db03d63e54a17436d82ea292c1d48a4f056e1f4451087c514a20d9438789a304da0b043ca836d223a2104903870707b6276c3298bbb148d0db64d183a9149e05d452582b70fa228843e28a510e1e0d9427989ef0ba209b43ca853500fe109401280190836008c1db8317063207ec4e288c303b601e452285ff0c522eec33289db0cae0db477c96a921ad13ce16086cb0626462c88e43a982ea292c01195b10f9613ccb7180b682eb268c03f80250dee17d43028a450b16293c0ba81210f721e7c5108a5103620ddc1d481e082eb1e543e0898d14a2240c4598175148d162e52285e5084a104c39582b70f5655a43148641117a465c30187c914421cf42c5907b13de2714502833116f1180e52889032926291c32991028beb17d403f8121056e1ee43cf8a4f1442294436d81b106ee5fe414c83ac8beb268c37b87950bea28843e787c9149e294435f95690e1e22cc45a920711161c1c30189da8d570dbc286954a8c070dcc03f8a4f0362009400c80230d561ce430f862d0116271403c860311861b84a188a3c8c070eec1da85b10c0609442df82548d5701fc0d8801905f249cc033808c8beb1e544d182c90bca0eec1dc826d1aa217d452786db0f8229441b2869b117a465c1c786d118821aec3a182f90db61aac4f781db1922271417e8a048da3109420d86f319d65bd46ff8653148d1aae17c86db05f60c3c50289c50c76324234dc6fb0d86266c51e45f5870a0b2437b83bb07721cacab492550faa22d445e8823232e41ec502872322f64a5437089ef147a0c4c36844fb85fa3c8a197c3b507721b845904151893e12b4a7640bd8ba20eec1db86ab0db651dc4b6407f80fe04840a880bd11fa0cbc3dc8919072b1b4cbfc82992a550dae1dd83b726050cbe03f812102a223f43d3892080ff01fc05e842507760ee420d87950f961f044f0832f0b66197c1b582c50bea09cc36f84fb0efa2484b5d83650d360e3c6d686bb0e1a1c741ed88f911a60bf445b88ed072a22223bec5b32e0207648d0469b9082481c42288b713c20d941b582c5065e1e5437d869b0ca60f6a27dc5f513c2054427d45f580fe02f43e0892106d60cbc2d989e100fe02f43e0879506ca1df46cb88d70e2a23d4b5d85d90be91df61b5832f0f2a1df447a87a111a622dc2ec93c08f4327841b2836b058a0cbc2d9807f017a1f043ca96bb11f217641ed93c1185e1a7c459830f112e23b42db866717091df64f0836b0f2a23d417d88ab108a20948d3436b80fe02f43e58918865f01fc05e87cb065e24621a5c2730dbe1aea197c34b065e24541b5877d13c201fc05e87c10f2a248447a88e906ca4f0419988bb061e35ec40a88ed0cce3084478477d86d61df437989e100fe02f43e08795084a0eec1dc841b064617ac3328d510e8a1e8447a891311da0c3c81247a193c202f43338d7b1e451df64f0807f017a1f043ca815128fe365c19188d7124223d4326835f0ef913eea3f81d51b2d0dae03f80bd0f82278437986df07760ee413986bb0e3a270c3868795076e0dac4599207124225541ed97ad11e113de05880af12490dae05e86f30dbe0eec1dc82730d761d0c4f082c50f2a0ed437d86c3228e241a197c07f017a1f04197434b80fe02f43e085d1065f240c48a407f82a223f403f80bd004a0064011952d069604843a9807f017a13ec27b890707760ee4090874f0e860dac47a832f05f623e413a86bb0dea1bbc6f8890a865f02f403f87430e9e1d5c19744fb80fe02f4211841311c213ec36e87a102421d5c3a1875306d623d4188832f865e3d04aa78d5091b70c3c4df436b817a01fc3a1874f07760ee413986bb0dea1bbc9a28423082602ac8d2434f8e2e1b4c98a420fa7f21d84529407f841e009401180192a5a054447e841300fe457c3de81212d8e0d3c47a80ab03aa0184aaa434f82a223f43de8121017a104c03f915f069e0dacb8186d311b50dae05e841300fe457c1a788d705f60daa46dc15111fa02f41dd83b91aa23c8c35d82fb0e3a23e2444c1db12251ea61dd83b712aa0f6c4eb864d0ca6)))) (q (q (ReplayFast.packedGroup 6 0x95e514826d1355083e2f980bc82eb017411041218d3205d43b4820f04ae0482107c1750d3202f403f86d500b60db43a9820e86db02f434c81750ed20db403f86d500ba1b4c42196390f421d0c39e484387760ed42f985b0904b09d438e87a08ed320943b4807f034a02f402e808c904b1da41a3807f034a05d434c80bd004a0eac3e6808b011a01e44128841874a0b340ee482580fe016c1b684230772106c1db82ab06ea14bc24d934490332544131895690230a641d24769817a008c3b486d110221bbc05982e50e864d0a408c175017a1b4434c941c85430a8415683a68ed302f403f83b5076e1a6c0ba8699041d1cf602d820e82eb02f401186d1133602d403f817500f219fe0d3808a82eb008c0ba80bd0da2266c05a41758e7a02f436880b102ea1f3c3e5867f02ea1f2c3e787950e7a1b7c05884f500fe069c1a680bd0da21a641da83b9076e20644088c910ed2270c38683f907f615a42e8804300ba1414412921d05560abc12888411e46287c3b988d3116e204c10589b3134a0b1423886fa904b14142e880250f2a02c41a6827303be331c12a8825108309ac4dc482593863c8c50f877311a6204c10589b32956269240cc273084a104c62086450b4207644b68d911b6e0e1c6d3473d8e7a13d405e86d100461d8405b467f944619fc519480780fe0ed41db83f907f601742fe47a18dde1b4c918417582ea01fa3bed65f1406236c4f5473d817a1c5601187078da202ca34cc0bd076a0edc34c9165054e0a648f286d12a562f8c27893448dab0edcc0146d180fe1a7e1da83b70d351a6605e807f076a0edc34c869b80b60fea34cc6f10e2e0b9416c4603aa8e02f22fac42308361dec29445e39356269c284897e8b1728dc13689b48a1716842c744f38d962e2426fd4790e7112a64ac95c487530a8c466439788460ee420d83b72d110e3e14e82a91861060e0c18a9886db243c3ec812086970d2c4c58507130d0d2e285850d14c50c8e30283230bf50d16a6989ae862301fc4ae876285cb0eec1dc834a84b30ed41dc966c830718b44e741818d7e0b149dd86fa82eb069caae40f18db65fe205ec0f1144205d4520842508361ef409080bd0fae29443ec8365030209b4132826b1346276c4e285dd0c06199c0ea865f140a27bc12c871507520ae44c283db02fa20620c0c175148203c451087bd024202f43eb87d90da629441b296c7077600941dc80190046354462087450d761c3438e8743140a12a44f7818105ca0bfc46180ab041d06060128019004606040c188c3015624ca05ec0f102ea290451087bd02425b1c2128413077600941dc8019004602f452787db06220d141b6861f0c820d8436a89a322f61aec1608a050e1a0c04817884311161ce42f183970d9628f426f89ef0162230a1b6c34501e205d45208a210f7a048405e87db149e0eec1da83b906da0d8436a85b1134645ec2e885e705822814523902f03d654d4422436d948a02f452786291e620d1605e831101e205d45208a210f7a04843ed96c707760ee413682651346276c1c088070ef21aec36b94fd14790c460788175148228843de81210fb6293c20984251aa209b44d18361148a19043148de0817b0c440788a2102ea29043de81210f7e292cb6383bb07725fe462087450dbe02f44f784f3278222f48cb82fb1a8a22aa188c175148203c451087bd02421efc525827304ea35444f78a0504da0bec4d1839502d903c60ba8a4100fe009400c802306220d141bb87c302420db413a82991aa228141d683a70d2206640d28d3f1b02261407888c2868b29441888175148201fc3d281210f9a292c1a2838f054649cc2578932871f0c44528817514821e9409087cd1496109420d838f0b16276c332865704c6097c4d189c5072a0c8c0ea8a4713de07b49e088b3112e481c2db869f12a9162e188817514821e9409083450f9a162a1a2c07f08260d1c1a283a10102022a1c7c31114a205d4520838f0bea180e1dd83b70c9a194c88c8a468beb1e9409087cd084a0eec1dc841b0b161d146758dac8b1701fc93c970c871f294420d842513b6199432b8f3286db1f0cbfc81210da61edc5254311949e0adc1b687c706ee05d4520807f062249ccb864311949e0adc1b687c702ea29041d0970d0622293c15b836d0f8e292c1bb80c7071e0134be78c0b13dd13ce5bc8a048623293c15b836d0f8e05d4188438f80fe01640d5808c86db05d4211841b27f214a451f836d148e2944520850700fe109420d865f0ca643a42528559126606ac810436d94a229049fc8a3f0a0e108c20d8529149e01fc21284130622240c2f38a450c8218a487384a50ab224cc0d5901e86235cbc520428fa7f25cba0bac17506da292c1478311058a0b2c15f8a21126627bc057804d147a031c24f8a3e8623292c528879f02420e5403f8311144206c43e782d3149e1afc38786fb116622d4903888b0e0e276c1b983a505f21ce431689c51faa0cac4f14311949629443cf8121072a0eec1dc83850faa1a6c45988b5117a225c4119197071e0be41d48a0504ea1c7418889ef0dbe1aec15688a886230ea4502871d05f2294421280250032106c0118311061e230c4e284f50cce445433289db148a0c8c60f8a4687530bec17e89ef03aa27121c7c3650f3e0e3c13589c503aa55844f7439587760edc2e885d9238e) (q (ReplayFast.packedGroup 6 0xe5c03f820f024227341dc83b70c0605243b183290946487437e9255054e48c4249877b08361f5c05e86d5076a033c90c84830ac6022c03c962e8947128c2c5820f029218a4516458b89461a5c09081490ec6180c19486fd041e0eec1dc858b06ca0d7c3148a8f22f6284a34bc20f02420d122c5c20f09460c441368603024205243b183290dfa174492a820f0f2a10941da83b908360edc6a892310e1a18a453284a5094202f45388a59077e17b43e28483109e2a0c32f8a8f0abe21bc34b889f08a5128e09081490ec6180c19486fd0ba21e5451b89b50b16252453584a30e0e1294250918914fa297c0bf833712f11c1e1dd83b906ca0d7c3b38aa0894704844da83290c0607ac54985ed01790ca6107812102921d8c05e87db0faa1b446a391cb065218a405e812102921d8c3ed87d51a8e1b4429a84a30e0e1ce4b92886d109a52dc1e047398242104c212820f0c823d9a383c6030946083c2fe85b3017a04840a487630fb61f546a386d10a6a104c2128641004a000401687390dca3b8c67081df20b2345c7a046e5887e5c9442d827e894704842098425041e19041db8f5a865304840a487630faa02f43ed8d470da22062107c3bb09461b841dc820f22f60ed430185d1024205243b183b7017a1b441fd85f70be617a402187db1a8e1b9439c8707065226ca39cc1492bfd1c1e1368a188dcb048440c420f8c0604840a48763041e1f52355c26d1445128e25181db09460a1c1dd812102921d8c30180bd0be61f541dc84a30dc645ec35584250826191c92a92950ef60edc3bc889f0fb6351c36885350b023cec7a08453030621b442694ab077d1aae0a481212d06280c50e8317137d128e01180bd07531b4405b42bd829204848b442b788863d0a106d571276221aa0a4c121041a02f40a48023057a1c1c20984250242052415b86e10c82083415e802503c60d0e03f834329790ade0908149041a128c15b83a90fa60ddc378807f0846104c1da83b9076e120c27f8147034a02b440892310ef6124c9a243a989460adc1068149024201fc212842308260ed41dc86ef0dae1f1c1d4848309fe051c09781a51022493491844a3841a0524090802509462a6436b82d7017a55b438482bd0aef17cc0f044a38242083453e83b9076e128c53594af0aed128e1068121094629f22bbc4af129113de1dc83b70a4a124a15ec423082602c427f84da841b052409083b9076e2e4c05e86d1057a136c1068a991292129c5358d470926157c44c420d82922e4c05e82bd09b6135c09086e507520ed41db807f07f20fec02e85d103620ee415b87c90abe124c1068a9d136629a427b88d111a6222c44d85770d3a1b1c54385e91522194c0f585b68aef0adc3e48a9d0e1e1e5413988310e6e076c0c144f7856e1e54420807e841b052405e83b9076e0af426d82b70abe124c1da807f07f60174368820d06531f8c4d3420d8d7e05245c980bd07720edc15e84db056e157c24987c90f2a135c372827302420ed403f83f907f6010c02e85d10da206c41649569116622ec45a9207102a222c41885e9041a129c27b894b0aee1aac4978927065249da106ca6703d6083215ec12102922e4c05e83b5076e01fc1fd805d0da2211415b93630f2a1f2415e89ff125a26744fd870f1f26129c45989f3240e41143d4836f13010af60908149172602f442282b70f92222415b879526c61b444508a9d128a1c3c15e87e111961ce439d862909ae096454348a1856e1e541da83b707f217440b64889824205245c980bd076a0edc03f83f9108a0adc3ca93630ba206c418f831d11420afc44448a180fe25d4bad89ce91131bec8bb88b4908b0ed41db807f07f217443688b9303620ee454c894913fa129c5358d47243a226414f82ab0f2a05b417c83a490831aac4c8816901163f54a8a483187520b3403f842508464fec9188729065230c240cca6b1532129c4a447a1852a2962188c629127d0526188814902420e5c40c87a1056d0e5e36880bc8623052409087c7056e297c16b837700fe0c4441883969033228454c47a18f9224ea34fc1f10cc51a5634a8a5f12f2137453e4695afae5fd44b24397929212ac53e4149876a0edc05e83f90d3e01fc09088990fa202f436881b1114e022c0a4839700f21e821cbc6d111321f4445541498d3e02f403f81b10da205241b9838f804602dc42292448293048444c869f0fa202f403f81b1011a017404588a70ba21e540a4807912a225f44bc895710321a520a4c1210d3e02f403f88890362023402e808b0da205242b48845072e009403f81b11081052620980811132109420d866500fe378436887d103620eec1dc83b70abe0524099927709264efc1c78f410b9e201c46185a51199230e011801901a645b4b4f9627125a27c425089f29157060c450862d138e12b449548a192d2297a34ac8a10cae1a52453c0bd0da2008c08580b4872f0aac1ba839691131a7c03f8121017a1b440d884250826008c32086470b3a0ea47ea80b68db31b5405e469f817a01fc34f86d88f4325d449284ad12c91b6649d8121004602dc377807f084a108c01182730db248c43948329016a06943d04845804646023d0c2d7004658d405b86d9119a0e923b4c3bb076e46848e38c328e7b0ee41db8b0914ba24ec53c849d295e29a234cc3bb076a532a1b6c26d0725) (ReplayFast.packedGroup 6 0x94c3ca842508361f443e287cb14422944527836502a645bc4d1826d04e2291c32f86530bb650bc46a820f105109c62f3890282a701e412987cb149e1f14528870f0fa228841b2842508260ed420d8641148a18a40a990ad04e217744d1826d1776276c3328657216509c65288079084a0ed420d8a470cbe096632990b282a717442e98903148d05460a88a4a82931d0c91840bf8622252205ec0bd0dc21b5c05f40bd817a0964090807904a610941da83b9076e48c4138877b092628fc0a993230292423c24490a882a702f41dd83b904e245ec502807904a6096409092310e86293c3ca84230826054c3e383610f8a28844d1944104da27bc365976a84e30964090923104e2240c2e8828f0bce054a147c0bd00f2094c3a18a4f0e1a096426b8795148a05243638737119220fc2c64271817a294412c807904a610941da841b148e197c32982712646052485942718ca601e412980bd04b204849188743076a054c1b089a30bb642bc10785a12165083e03c83b52f95054e12c80bd024248c40a9820e84b301e421283b508361bcc3788ceb148e294412bc6531b91083e52584d700f2094c3ca870d0e86293c35f8737119222dcab489a3072a1bec9e082cb13de02bc4994153817a04840a984f122ca0a3c520415394960ed41dd861f22ce174437080bd00f2094c3ca8a4f02a618b419789c512c2076c4f78155863e05b2090c079076a04820a9c07904a6108c20983bb0772293c3e9944122f6278a05fc0bd00f20ed405f81530ed237040a44153817e02f42fd86f3029301e412983b5148a18a452786dd0e8648c4090cdbb1a56354205fc0bd00f2094c2129323076a0ee41db908f149629142ef90ad0646256c249966b215102f603c82530f2a109420983b507721d8412c848309b6190436b8a4f149629144f785df02da0c7c189831d12c228841a189c480f301e403f86d900ba02f203cc397029204843b180bf0fae01e430183290dfa104c212820f0c8249541dc83b71bc248c43bd849314a60eec09081490ec6180c19486fd077202fc3eb917b00f2104c212820f0c82495421183b5003e106c24194412a1a0af47a040bf80f2180c09081490ec60ca437e86f7082610941078641076a0ee420d83b70a6a1f1405f84650906157c05e85ed0cbe227c7b3845310de21dc2588f5b09123de205fc397024205243b183290f8a02fc3018425041e106c0a989331292252c49f89350bda1c3c36484690cbe162c4a14153824205243b183290f8a01e43018413084a083c320841b02a6298405e85ed0cbe296c3298f8282a712840aa40bf817e0edc4bf81530a36269c12b89a5017a1b44250892884af04840a487630652054c3e289b7136a083c4d786c7134201e41cb833712522544161817f0632290a0a9c121136a083c4d786c7017e25fc0a489a100f2180c3b183290dfa104c21286410f2a108c1dd83b5077202f43eb85ed22f613dc4d8899f134e1bb42b982710e260c047a08a1111921a8422a89a50e22120a05fc0790c0604840a4876306521bf42098425041e190492a842307760ed41dc801f08360edc0a6815305261f5c8bd836f0926095c05f89b5133e178c4d283011bf6120ca868f4084af1434149814914520e5c2528930817f14341b7829302a601e4301812102921d8c19486fd08261094107864108460ed41dc80bf04ce1aac12b91e30906142427f81451de502fe160850d017e0dbc1dd812102921d8c30183290dfa0ee414987d722f602f42f6807924aa1e546a892310e1a1a5c13886d506020d8c81786c72ac50d8e1b1820f024205243b1879514e20e4c54146d586c604840a487630f2a2a4c53e839382fa0e4a34bc363017e104c212820f024219040a487630f2a283c50a817d0a1237e41c9450d8c0604840a4876306520ee41db836f09260eec37e82930fae45ec1078a2514d6269c5328a0b04da0d8c251c2c1108d0dbe0a481210ec60a4c3eb814d0c060ca437e925508460ee420d83b70a560db63bd921d054e48c2149c15300f2180c09081490ec60ca437e85d108261094107864124aa1e541da83b9076e1f1405e85ed0da21b546f0804324620db4386836f0526124c282855f0ee6120c46989a50d56288c52d881305823f3a149c12102921d8c19487c50c06128c05e85ed0da21b54021836d06de17443ca8a25134e299c1498936894704840a4876306521f14211841b029a121429980790c06104c212820f0c8202f436a85ed0da2010c1b6850d1ef10db630185d1024205243b18795147626dc54a894b06c60a4e13681eb02f251120a9c4a302a6055609081490ec60ca43e2807908261094107864107720edc23681550926157c7b8415588e211a423680790652180c2e8820f024205243b1879514d6299453686eb0e1e02f439b85ed1192299c329829282a7128c232814d00f2180c09081490ec60ca437e8413084a083c32092550f2a108c1dd83b900460edc05e87d709f217b48bd810908da37bc6f68fcd24621dec24990f5144a269c5338153029e05541b644a388da1154232814d00f2180c09081490ec60ca437e8413084a083c32092550836128c3e280bd0bda1b4432f8de124621c3425084711252250c4a5893f0b17194c6ba8c4e8947121403c81210826109410786410846106c1db84f90a56431c24490f480f3))) (q (ReplayFast.packedGroup 6 0x1bbc05e85f3030607ec918870d0bda1744011879514d6298c5328a670a6e18a42b987370b1220fc46441fb829258e2090c18300321bbc03c82530bea0484918418380321bbc03c825307720edc249836d27f1052600c80bd00fe0ed41db805d0bf20ffa012c019017a00942bb40f194d618a4532408194e2127452c4023803202f403c82530f9a1b4c011864b2c72006405e807904a61f2c3df93f90dde01fc1da83b702921a6c529402380321b4c41286ef017a01e412988430e820af431d82e50ef9007e53e862914e1006605e842508260ed41db80f1003e006432085e907f1006600f801900f2094c3ed8081017a1b444a18a910032007c03c82530faa351c2538a66803f00640788081057a007c517802304e609d44fc82fb1429008e040801f004629d4078807904a61d3421183b508363104bfc86f523e62a5453385071b79008e040801f152203c403c82530c3e0ed44cd8b2714b6310437a849f14cd007e078807904a6187c1da86f3164e310200cc0f100f2094c00c87cf0ea6007c3798022803f01e412980190f86020454a80f10eaa1d4c3e7801f0047060c620401f80f201fc21183b508361bd48f993bf1b7a06641a5401981e2109420986470c8209f400c81d72a09006612c8413084a03c403c82530c8207ec13883770de202f41dd801f0032008c1db836b0b8e3e243bc82a52462082412b828f00fd09f612c8413084a03c403c82530c8207ec13883770f921bc405e807f08460eec1da83b71b7e09f41b585c70ef248c410484f921461a54147c1a513b242141c7427d81e209640fd8377010201fc1dd83b9152627e413e82f9063e0c1c9398971142a06948bd8209071d09f60408a9100f2094c3ca80f103f627e49e088b510460afc54986bf04f909c6078861f010202f403c82530f2a0eec1dc85d10b3a17a48bd8a91152627e450a8713060e1b1212cc0bd0da203c40fd80f100f2094c212841300460b6432087d3065e02ca107c3a10fb503c60788079076a3d22078c29300f20ed43448f24810301e41da85b301e2083c1478271215a0b04040825913a6273c35f828f04e201e41da80f1041e16cc05e909b100e01e41da90ad1b8a09cc05e82530f2a17dc6638999216607ac7c9867d2fe10a3e12c81fb041d096610782730b6601e412983b5051e09646208dc10b420a44683428f841e09cc36f97f901e202042d98079084a0ed420d82710cbe42b4859828f0583076c148c1d50bf90a3e32989d4841f0b04107829104ae01e4129807f0ea61d540c18c41051e5b1a0c1c3b503050a4605e802313360ea2147c1a5277d083e03f8257051e0b0412c80bd00f2094c2128413076a008c32097e51b7e3704161805b016e1b8419792310fb61f4c122903f05221de43bd81a520ea42bc8538ffd251a3edc9d2820e85870ed41db83ff01790b060788293876a01e47a7428f810201e41298795139e26ec13893c1116a208ca714271810226b4b8081d7286909664d6828f03ae5c0212bc7150179082621284130dba1b843204203876a0edc1fc80bc81e303c405e807f076a0edc10185f72fcd080eb8080f1017a01e41298425076a106c09097cb19d6331c10140f18b6603c2101c079076a4264344903e829301e412983b507721b740a4848283072f8c39e40f1900e02f2040c22d01e2341c04091c3045a00940f183b500f2410411782871e810206078822d1a0e01e412983bb076a0ee40408dc31b8a1d142058f40810308cc11680252be6078c0408181846e3c8a078c22d084a104c078864701e20604101822d00f2094c1da83b90e825c04b7785a11b825392078c181040608b401280f129de0822040c22d00f2094c20983bb076a0ee43a2834d1b8a020411c8d3481e3095c116818104065bbc2d9807904a610941dd83b50772106c0c180f10cbe2a743298dc90e8a41e20c1c203004a060ca778f4084af08b40c08079076a0be4104826904ae060c8204257845a0be4104818104065bbc2d98079084a0ed420d80f10cbe2a74329823721650826116818104065714b77827103d601e41298795059208244078817112e22f437d869d0d861afc2db825701e209643298a6084b302bc4cd941c84af08b403c83b514be136ca098c62841309a41044181845a02f403c83b5052606046df85f72ddd060605e807f030217dcbf7418184ae0a4c4d982c1136a18b412c8f4100f20ed46e2822d04a61e5420995c5252a1c340c089a1067e02043ff425980f20ed416089b50c5a371411684a9017a094c1dd83b9063a0c2c4ce899f0dc645ec6638259136d0b0611685b3017a01e4129842507760ed41dc841b0d3217dcb7780f10cbe26dc3298dc921661d1411b907884af0a4c11680bd00f2094c2128413076a191c12b85f71b7e37046204257884a104c11686472dde16cc03c8253084a0ed420d80f11882197c12b89b6857b01e41298755076a36c46d98c40852708b4138828f8ba201e4129842508260eec1da83b908365c0432386db0eaa07641478ceb292631043e1917b0efa36c2147c07904a619642e880bd00fe16d4620829902e909c62e8822d017a01fc1da84a900ba100a0a9c19f09fd054648e88a513cd02f605e8a3d02a60542107c079084a104c1dd83b52132429c7fe90a30b6255c4323824727ee21b41168c0482a702f451e94fd00f2) (q (ReplayFast.packedGroup 6 0x8c434887dd0b020b2a1c7cbc11e310b061c7802d05823c8c7f3836f846a00b421f836f13110e3e1c7867d06d70dac7ef438f9782406a1b7c6790a6a082479a436d85b239b2160c43f05810dae5e08e9a86c3277c93142efa8b60efa16ccf0f174e456478782d92eee2e9a16ccf0f05b25e845d342d99e1e2e9c16c812b26ed0b6678782d905de3c5477e843f076612ec788840f1e390bbe344901885b30b6442f896e85b30bbc16c8fe70cde3f92177cefd011a3c3c1b0936f05dd0d8ea9084bb08124b8a1b0d5e506c240247fa8feb200e37ac30783b109764b721b0c36106c608bc08b832f1e3d0d8e33e8ff286c319f480d434d8e4e0bd21a5c4b90a72139a1a2c4092c410d0e236854b28ad0cfe33a8fe2866f1184a7243358d02161c1e14331af863c6a197c60f09760b8c4008ae686531bccb6c432387f623fa18dc77f27510c6621f9462862300ac021886d10d6213442b83c31fda562a138cf0f04e22e9a185c4c328290c1602182e5811a454a164d41308fa05149ee923285275dc4a2642719e1e3c541388293059210d4021804b0cfa1a442d69209263e0f4423a840105ca185486693230c82365499a42e59b262fe481642c98d1e0b241778ea71ffa185411893610d221604991902885930b2421f85a10d220b0430a82cba6463c82160c6910cfa0b04755902d041208c4be0429384e21a3c33e86911afa1d4c1238d4929a20af2138cf1504e20a4c5d38e9b05963f7a149c0191e2a09c4149843300d610fc1d9804b05ca362c7ef8fe519c23c8c39a866f1fce182c3408fe30b4e483cad797bb2e82119423c8fe127fe492c22793a685cb09c45d34293852610fc17295591fb10b9614982e500561a247ff42e5887e1a24a258ffe85b31a248154293a0321a247ef42719e2a0a4c17282711d360b2e014843f241e518c9f8898910de490411687e90216047c0228f2284e33c5414982cb05ca0b6413886150862012c2cf8641060a00a49298d2d0dba433423c86bb0b1e1a4475643059be608b421f8bc300321854218859f0c821cac6f9843f009634b4904824508ca1b7474e854b28c621b4435922110ae13aca3384791d0a4e3c75242ef8cfa0af216cc2ef00520b62177c43f05b208c45e142e59d463f7c01482312e850b2e78a861f05260b941658f150c3e0a4c1728f15087e518c1648033087e21b4437927f0fd2011c13491ff28963a7a172c0331ff23a8c7ef957904624d249b087ed250257ec8f142d98cfa3aaa165ce9b17823f62164c02900563a7a161c20517950b0633e9000852b1dfc9bd4293852a0a4c0219778852b0a4c78a885f052a00ac7ec82bf8d1e3ff214ac85f052a0afcb2c8fd8857f1a3cb2c8ffc852b3f7c347901685270a4c21c8043052a520215ecfe70d1e409a14ac59f2b5e012c12392fd0c86186430b86dd052a19f46c592ca852b012c6c992ca85270a4c14a8003005640047ec93772f4204ac7f495211df90a5614a8f152cb20a4a14ad0010cfa3f62149d01b0cfa3f7a148c11f253d0a3e35484d484fb1d04992427180865d1a12cc0e10099095e00c890884a7048c54441f583ea17ac8c642098ea610d4b8f822d2d6e35742138bc68407185c9a797b08403117422f93752fd107fe370927083f70514a09806b0992060a0fcc7950ad9060e00c80952746040c9de816f0186033417780b282ff42e429b90ba82a7500419a96b482a31e743d18b6282932a2496a84d31719048618f831b160d03c61838305159102fe7a295511e4502f62f791fa810300640fc81ff004d01fe2f3918c80f3312c8c68c4c804b0ecc25c92b2804700e4100401f862613ca00cc02301e2007c35e80bd0032020430f884300f2094c3ca84250846104c1da83b908360094ab68345090604845458aa100fe160c16880af016251045bd80bf12f21f4432f8a932f9228dc0f5836502fe4622090c01f0d7a02f400c80810c3e210c01289cd01e21bbc03c842508460ed420d86c70d961ccc54789f704e60b449188b7b0e52197c54183310ca641e2078c01f0d7a02f400c80810c3e210c03c82530846104c1da83b90f8a1efc0128483288201fc36386cb13ed009600f802515161b3452f4025803e1b24012407f803e2a2c36789fc804b1b1c52c401f803202f403c8253084a104c1da83b908360edc011801f0f8a0fe42f985ed0c82197c03f85050926009484790b30912299c3298a6c804b01fc03c82530032007c21287c5083602f41da83b707f217b432f802509125ccc848407f80f2094c00c801f084a1f1420d80bd076a0edc1fc85ed0cbe1bf41dc808100fe120c2af90ab0cde425a03fc07f003202f41da83b707f217cc01186d1010202fc25087a0810301e400c8425017a0ed41db83f90826008c2f986411e9d01fe00c8425017a0ed41db83f90826008c2f986410526009603c82530032007c21287c5083602f41da83b707f217b432f86fd00461bbc21183b9004a487415382af24621ca4b0b81511ea1009600c80bd076a0edc1fc85f3004603c200fc1490046006405e807904a6109420983b5040617cc37e864103060484012807f215203c4011801f094a127405f80af052a020203fc413084a006405e8203004617cc320807900fe108c1da83b703f61224847801f094a14dc2a180bf2112054c7fa41fb80f2094c00c82030dfa) (ReplayFast.packedGroup 6 0x4fbc43692210aa65e8421c806b0cea1a3c9bb824702563ccc30a94270e56160a2fbc5b70dc617dc347868120c117de1f086e30b6e17dc87c46e38dc616dc39bc68f0e671a047984719ad164f4a371c5b707c210fcaac8e410d1239a22dbd7670d8d0c6e227831a87c301bc1e985d1008e16dc975843923660f847a7806f07a6174402385b725d610e41f0843f07663dc43628f7927fa3c2c25d854b08a621b44359221109a4f9c42b8d711ada174421f846d28960efc271800107ae121c31246c5aae221ac42b843f0d891b46a258f708b8f466405d45b7887e16dc2e383e10da2217c188c3d3062238a22e3c5c7087e16dea3183e10b6e1b422e3c3e10da2171c42f8f4e8b8f1b441f0886b10ae012403783d30ba2011c09b85c68b73113c23985b50eca16e49e245c7886601ac9bb85a7219a35cc71485c728ce11cc7bc45b790be3dc21f0c5b700de0f4c2e88047026e1b8c041807b25d646cc368843f0766182ca79841501ca281c977821d25f64a8c00a803700720f8435192bb257a1dac38a871910da139e34484e68e3351949f38f068e2b1054208878902c214ca388d4f92ae11c1e25d8735243d11ce22784728dc701bc1e985d1008e16dc37186fb8d12387a371c43f07661a24a31886d10d6215ca338f2d27fa503c77f46d18da219bc37186d0865f045c19746d18da201bc1e985d12ece011a273d4631e5506061d5858b1655036612d8ca4808f139c023818101b239f4235c08b0771036613880d909ce011c23546f7848a56a2376c6f1012a5af45bc917b2ba61164b7b46138ade0eac2c58b2e88d710fc9f785e31cfe21ac42b886d109a0ecc3768d211a4a39cc73d94650c265ce423546ed90d6215c21f844f1ce639bca25800104fe16cc78d877f0d931a44741418189ce011c73e84e7008e06042f1c6891cdd060606c84e7008e10fc138804b1a4e382473f929b0c2a39cc68292090e56385423293eb023a39c206cc4e71cf2011e13885e3008e0364355843f27de21b491085530b4e56bc232973d0d121bea06cc5e304e2011c02580d9076610fc9f7886d278e12dc30593e710361a2477f8d550dda06042ba40d98bc609c421f93ef0aa6011c32686891e4a21bc3f4886b10ae21b442680d91c3d178e2db80468aeb01ac095809527464aec9de82e1255251440df802688e7133430e8408808f10fc13886f7008e11cc7be861526ee16b490485751d2911ce2a9843f10be169c364404784e21bdc0238f7d1e9a4ddcad9810b10da04ac91093cb1e11011e2a9864d10be3d3cad9886d2442011c714821d0bc63d042398f308bc7050c14386ed2c1659342f18f0a88e756cc439880d10da48842a9811d24920534236925d2c1e12dca058f0a808f56cc43787e910d6215c436884d0aa600cc06c802b29ba562c1e1804708e6594a37bcf7110be3dba273c6f709cd1bee2198ce11e451bde33786e28ddb04ac375cce12ba61054bcb46e38d123cca273c4e70dbf3a0436cc67d1cdd1b26ad7846527de21b4910960f24163c2c046973689cf1b242738f7f0dab19f479744e789ce1b4634d8f8289cf09c42d086d10aa610fc1d995b310da139c9bb867d2f7d1b462d093770aa610fc1d995b310da139c0958f0c8d933dcc33e8f2a8d8f02348ac46c5ae72512a361c245298d1af601595a68c0f3eec33e8f9889cf48849bb810b27ce12ec30384e70e563a52355c6891e5d1a86765970a801b1fec40d800c8d3b113c26191f3086e01ac212861d028a3b2ca0c469b8cfa3cc234bc697142d1a662a387f88b17162c79a838b1e451a5e9a984008d2b1a447c3458f8b1e3d4232cc63717a1195e04c82b48c971a24b0d4633a81e3a1a316c62d082a5422316c12b012a4df4564461784a21982301c67d1f0518060c185308bef1a2482f45f588a210222f9c4b7278d17ae39a920c8bd31a2471c4423825602549de84228bc71194b0745dd889e51c48f945c7ab5e5eec96540d9806600ac63a958b008e03641e145b78d123caa2bac10b08ca15d22dac44f085a16222d8c5b31e35167600380f88b1f4dbc7bf431190de1fa41de803300564d2c188458b870e5c122c4c44f19d644f420445878d223d4a2bac72b27d511ae1e183c10d9a11ac2ba45838b06139c25b84bb0812113cab38f068b07047478045779cca19f471e427184e23c5215fc23500e909c678782d9057e09c44b7808b0772387228dc6f30dde180200cc0192cc1026600c80988a2f0064319450d803238ca284c0191a99141e00c8c2a89ef006497940c180320302068c01901a104c600c813089d70064ab944db80325eaa258c01926fd12a600c8516894b00646fb44a180324e5a22ac019292110b600c8718884b0064a1141f7803207da211c0192741106e00c93d48827006489d440f80324db2205c0192241102600c842c87ff006488540278032009a1ddc33f1fcd0ee61fb85a7043a0ed4acd83cf015e4e421dbc77f0ad10ed61fb912c8753091470a8648857f34f415f436d8ebe0e3a160d02320390afe78e82c106da0afc3af8f13071f10fc1c7822d23c629fc6ae84650a6a577a1c7d72710da5c9429a971e857f0e3c7ec82bf0d22400c3aa8397848a53421cac09b29c90e4e1438f8a85830b04789431980ea49fc436831885830b64160836c8597213476142c19e3a0b041c78f0f0c2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c3ac85a1086a087421f83d3219a4c349fd9293045a29fc8f1853508ca5b7c07b8270872716c41c98f4e8efb046c08a827127fa3ee21c9c5b11e4a09fc2d883928da3047c08a97851e790e4e023843f1e9608c41c98f37023e4b3403a45b18b62011c01686d08b6316c479980470ec308c49ec4737843a1bda2d8c047005a10fc3b4827f008e0e4c3488737046252243f688570b611cde7ba80468dbf168437b427f84fe3d3413f87368b3b327434888b084ff09fc2ce86df1e5e011c1c787530d223e02066c615086a104c06646df808e0e3c3a986c98d1e4eaa362cfa31e460394b0246338d1e42ba13fc3d30c6609c413f85d39efe1a3c799427f84fe167679884858d1e3df213fc27f1e9a09fc30a8047087e00b47978f6f0d223e047548f3f023e08ec99c91e914fe1fb4232912910ae121213fc737008e10fc347868b1e563cd47548f23023e4de48f494490ba611943f695952252215c77f859d04fd18ce3198047087e1b14851903f280e207a362c047087e25ec82f82312dbd18ce39b8047005a10fc347855913125c9411a822d10da3c8c93f884d1fe2042ca2446259f3258147914047800a011c36f45e38ebe3a5a1ebc4352b39011e1eb80468a1b2facae982eb2c55011e0238760898311f42868e90896b0eac47d4047808e001425a43598ebe051c122828706b20d6c1b882f6819b185421a806d099204bcac7809508124ef40b780cd01860324b02801909424df4adf40f9848a5bf2023c00501f20f4c0b987e1008d11be20e92d481f30014737868901f211bc0028e7f096b1df440b8615000a168499186c8890f11dc09d922287af00142f140f9800a178c00284c11cfe12d440785d1000a0f4c138843f1cf2152c229886d0ff618cc1eb821d1ce6512c0018e7b01ca4ff4a0b80f887af10fc2a5845310d6215c436884d244200141d98cff19f6383c70b846d28960efc00083d727fa121c70584bb27ce18942714633800a1b1473944b5800a130473f84b510320014260965b1d621a3c76844b5800a0f4c138843f1cf2152c229886d10d621bc3fd884d10ae21dc739944b0d8a0004001827f1cf612d407293fd102603e673580f91ce112d623683bf1c3217549fe84b51c16035407c88131c1913062608825000a20a45fa803303860f4c1388005087e0ecca31886d0d123ae49fe86329053001473c8049006611bc002843f28c6070c435885729ae16cc73f90cd2412349c73d844f28221e1478d44c1904a00142608e6e904b001473780050d1e39f240dc5392dad2066775868f1d6d205e3f08e7c90270a1c09c80b301760084232964b19ed204625d967c88df00142378e80901f39ccb2d8e7888df001436c446788de119c447480781023e223f1d54316b11f863478e6e8fa3046c9f547cd8a7226223e4c46501ed1ea63a393f28ae704ec1f042c7a25645f20f5c43f0fda1fc442b87e9109e535c94e948b24263b0c0f582c70ae61b34a0d47a3aa661fb4a8e47a187a634dc138978d27e23de46a197288efb00147374773805a59623b4d44b1e551d9e2368f2a8ec7155c53f4761800a39fa3a2c30b109204ec91f815f24391cf6a258eec8e771d4c2b294c8858752243f887e90fda215c8f187dd0d9a1a24161929c8e735b7c13844858a6a10fc7b78f810a723ddcaca844f0efe3c24242865e8b63478c21f8a7f08da5aac24e8f6d07aa113c3bf85b0890b16cc13f83d5000e1214a35814d0a591b4621f86d08e6719bc79846e582764d9a350c7410fa91a6630a9322898338249b786891cfd12fe0148ba8866b185467e431190da21bc93f87e923fe09a48eb43058f12199216cc6751e650b262398ada82a7026cb164009827a485a002c2d9000a563c0a284c9277a4e9421b806b001207ec670813111521a82004d58f012a13240a29153086e064c0cd80b309fe054c9be400585b200140048304838710fc98040098592354416c8699000a3bfc30586851e6a15940048f2d0d3a07063378f32801300cc21f83b32569001616482d90e66001439c8f24800b0b6434c83d3062209c41649413045a10dc21f83b319c23c8c6a98d4f1dfe581c17184c1097e52942ac886d10362134a288005001207040e186e50cde0cd2399c31105ca0b6234cc2c90e663cc2188c2c905b201f470f42c98d121a6402182d922a6023402483110e660b648a98f4f1ae60b240d68c548e73454c50b805b05910c4616c869922a61ccc021808d0d1201241888f790ac21a7430143118d1e3df402183110a7e5c9234cc2d9028a10dc035873900fa338434c84c903f60254ac7813126fa1a8628f84fe8d330b6421b873919c201f402583d304e21ccc34482d9282608b40a2843700d63d047858d73070e1a647bc84c3294a21b440d88391bd648947c1872b084a113c23986a08e731a247148733aeee0b622fbc6751e5d160e3488e5287c31d4cbf68b8285b30b641f083d30bee1cdc39984330b051cce399868f0bed1cde3478f248bef0f8403783d3008e04dc9bb86ab1ef9160e9bb9159048e16b498f9209079a017498742d987c20b642c18f710d023dba2c1c2d90bee01bc1e9843925d6011c3478f2a85b3160c16c87368dc70394b4092a28b0717dc1de83e100de0f4c023813701ca020c03d83f925dd0b662fb843925d60f4c037804707a610e497582d9087e) (ReplayFast.packedGroup 6 0x1140f582c303863d0408f81131cc640c470d41c3808e0cbc01a81eb05860114002829300e60004993836d15ae4ff40e18e5e86db0cbc0238115023e386c9fe81c31e790b0e03a8293846222c20f5c32f1c52012401a832f07a616b4218824507520f346858df30cfa3472022c049006a0cbc0238005087e0f4c047804504e207ac03a81192dda1a5c7a041eb809207ac7608e4283d708b413885ad241210c4232932708f20f342ac86130b22190c689872b0fa1011668183a91c5100d601a80472ee607aa01ac04703d65b1402381eb00524fc40f5804723fe00d41498047046a3cda01ac2931e9e07ac02391ff045a49040858035087e10d43af80450fd221bc2298535288d01160f5804723fe08b4920810b00890a4e16181eb087e0a4c02380290fdd0b0e16181eb008e137493f948906da07ac02384dd24fe522401a838f0ea6167226ec43f05271f9c42c886d0526522a1b6cf4104763cc2161c047006a0db40f580331e621a3c161869104d20c443a28f85253a5c9408587570fce14d427e884d23b907ae19781eb1c4512763378e4283d70cbc0f583198df638a20f5c035065e387c023838f0ea60cbc3488e2c806b0cbc0238583006a07ac81d90732ffa393a0f5c035008e160c0f5832f07a6046c08f82711c8e5e3436841eb902e00d42c1832f008e38e47278e4704760c6201ac0352cb63cac023868f04620b0a01ac1eb0b060cbc37d8047065e10fc24e8e3d1c9208eca4491e314fe1f743f688570069127608f84dd04623c8a0f5c047087e512493f886d09ce011ca24927f10da5c943f6885726f247a4197877303d600d6366843f1c7a19f434793b7093a00d20f5d3e90e8a07aa2c1c32f008e160c30385c90bd2388c01486890c4a03542a58c748bd3011c2c186072f260cbc2f446078b06011c21f802d0d121da22c1c32f008e160c08586070e7e429481d8e4f048a00a44b180448e7f042c1978047000a10fc1e98e2300521cfc3be90a90ffe1f3239fc047087e0914a3680448c0f160c085832f008e00b43b98f71048a3fc442a87eb008a189c39f876289bb478c26e8a7e8b070cbc1e983fb0c0e205c7278e510a96160c122828702722fec55d81b1035a0d6c3ad9432902f5e4c0234607865e0f4c1fd8047000a51249bc927f0b0221b4b92860704e204e40448aba8b070cbc023800507a609c40478d371c72394412288170b42531c2c14817865e3944122804707a60ff4b4e41eb858607aa3b1ce3d0d22399a3a2c04728921fc43f4803327d2475c13481ea8c4f38f43478e608c0f25ec94d855d1ee21b0c733446b88d603943034625823e0454312451b845a0904b6a8f22865f1d8c197804707a6146c3139261102e03943a28f2a902f09c408d8f2a8c4f146c0858763043a0cbc07b8047087e0f4c31380e51e4a1d1479588171e46090408991e32d963bfa40bd6d5292a08b4ab54745823e0454bcf462784e208e4b6f8f248a371d8c10e832f1aa203dc0238005087e1d1493083f70b4e53641e7851b082a11ac072851d1e560a14058862728de4ef477f4745865e03dc023843f07660f4c40b80e51e4a00b48f4944926f211943f686210d0a19bcaca8f351e663bfcaee87690e8a3cb240bc0f7008e00141e982712e6a5124467807490274a9402347e1981215a45604763865e03dc362c6811e5d181e03393e124d2092c1b7c287027202ca197c68901ef0cbc34d80f6865f204c303821d0b421bdc791832f264e03dc1b78f248c0f204c3628f23065e4c9c07b860706df0dbc02346c590260cbc99380f7008e0db4303c675207d0cbe07b804707a60cbc9b78607102619d43624607865e4824240847908ca10c49b785ad01ee012421f86750cfa417c6d3935d0a961d8c320432f81ee1f84303832e8ff7047c79146078b42087437b80470cfa3c8c08f8f2a865f168410e86f70c9a011c21f83d3102e19f481d8f230c1e08d43888075065e40f493f860710da4ff43fd4817808e47a433e87668d8b417c08d8115023e1b1413848138cfa03da3f0c0f70dab19d436a47738ee6011a39fc5a1298d0afe0a3873e81ef012407b82bf1e62012407b82bf0fc2498424247e1809203dc15f8047087e1f847a0823b102601d493f886d28c63dc2409cf41023e3dc23fdd3ef04e11f8607b80050fc2169c1fb821d050e4e4428e8a2b07691f8602480f7057e011c1e987e10ff6203e34790f88ff7046c08a827101ca581478547e1809203dc15f8047087e1a3c87c854b04625504229458785d65044ae945038d1e43ea15fd327008e10fc2c3850320c636b42a5845310da49fc1d48f23023e0afa1d4d209090211e49ae84310b5a0ea2281d20908ca10c42d68047087e09fc7918f2b0a06047c2a587638e5621c22c3d36f0b0e1ce63478f7e8b0f4dbc13f87390b0e011c08f868f1e7d1ce60238615241211949b792fd045a01d434787f71b123dba2c3c68f1edd140e30a8640872704e467b828701ca263a13fc615048a4bf207bc0f71e9e03dc1c9827f1e4a3d442d086990b0d03de07b8393008e10fc1e98f311f061a447c285031e8208ec53f853f2dbe3de413885b181ca1d12281c6911f0a011c21f83d30eae00b411893390a06050439c40f7872609fc0248047071e1d4c21f80f71e6a3ccc2d08435261a08b43b140f7808e0e3c3a98695008e)) (q (ReplayFast.packedGroup 6 0x1922459c72705e11f9e3f3957091631a447a248ab87f6348a453c08d0ad2337c59e48a596f25524178452d82c21e2429648a38f6a0c047a2488b9116311a450c4032219226e157849517cd22669999374912f2be457d82fb15f9223e2e1865e911731743ce8c5e8ee710c43b9864091131a3c8254885880623fa43bc4c30d76122c886846308ea100a438c7b72f4521be3478f2290d711048ec845290b71eac5ac485588621902423c115097631a2422c08f0ad62bb2421c0a71159210681b936f209920e60a38aac906315742a390ce90533cd4829922d20a9209686e90ef245a439240fc68f1e6920660af9306902f2f9c15a4813895a2d223ffcf350d1e43523f7d18d0cc11fae14f849489cb11047ab43d3ad5e3efa0fec563089e185467e877f1e3607f4a9f8250868712ec236854b06860f4c27247e790da488440d47cda0723ad41128f9c8efb4ff47824225805a08923aec4f705691d16954809b004d1be61d085668b8f1d546c24541848a57021a5d1410695124e07c849289bb10d409d8641247e4cd2249c43502521324249864089b30394aca812329f6056c3574413889e133c9eb8b7923d500ce019977709b10f4e43d80032eb10b0e08b8e8c840b4bfc2e3403380660b0a066c5430ff100ce01a83d30066136439f80cd040a104c2648dfd025205649b384990a821a4c7b1848909ba0fe466d914f2686314c8a2851c8a83132421a8615219a1684320877d01f2124e3ac87472dd64df2209c205019a1cfc01984d9006a0f4c7b18f050912104c26e8231092513767b18615241216b48e7869901f254f47b586931e7615041c48b51199606c46774493806a3d947b18489088a0f4c1fc8f49005a52248f180e502761fb43f88465247e215c42780bb09260f541e1953b0baa336a209c4350c2a49842d08f490826190434c80f929121cac7b58f3b0fea0e2408982e323cd12d620e8b910cc9104e116823b09b90f1621a8641078a13e2102c0cd0e7e00cc26c8435006a0f4c30a84252d3255942b08f3b0476104c25a8205264e3d22102c03507a60ef41fc875d0d26081225ac01d0b42087434c81e126863e848a58f6a88275a6430a8435082655948b68f3b084a15846a488eb137a49ac1c489c1033247dc1d392a719120a7c8f240cd806a3c5c25a84d9019a01bc045803507a63d247b192090b5a12242a191cf0d3215b45a744b589b20334037808b006a0f4c7a48615086a109490485ad12b603e41e684b48d273d9437c8f6a819b136403780350d26022c78b8615086a0f4c1de83f911fe109401a8745019a05a4b898ad48e8b00d47b1469389b210d403780350c2a022c2d0869901f20f341d588fb084a15b45978f170a863d8a26ed5311e750816a148a48806700d40198f28830304547744033806a389426e874500de00d41e98205011e1a4c1de80330fce0ff480880cd1f8604349bc8abb0b02051c34c81808d2701bc102808f005213743a28435006a0f4c30a86930802285c01a8ff711fe4b943e64693886a185430f864d0ba2168432093230ebe0f341d58b3111f6163421288850ada228c59786930f6e1e945998b3714f61a5e14d9424840b13743a28697006608123f3c03524da4cac3f3822d04765c9c3af8f3a840b13743a2813b006a3d94014926d26561f9c116823b109a3fc479d4033806610d401a86150c3e19342e88c251e7608ec102469789ba1d141e98697006a3d223e8c08911fd1f36212909689bb58ec01a84dd1e911dce3b992528f8316843d0c24506de0084410477d8de61bbc10e89d087b3058445c4205a9124ca49b091e30fda1fc410286cd10ae1fa4b2283d929151dce21694108c231844b90476388e616223a2c0351ec1136626c873f806a3ca2388cd01011a560a37dcc292379136637d861f09b200d47b084dd886218542d6920904fe4bf432084651e7608b4395811f00ea1fcc40e92e909ba13a237dc61f09b200d47b0963b1e911b6e1228287297d1b46232811b28d113767b184bb09b9189e13f92ff241118968c684e68c27025c04a84d48c0f5edc20445e980da052cbf545c98e2e1f043b2459d91ce09b447d45918296160e03682568aef1f04a1244e7ae8a198a26cc0351ece1364161428f885a0a3c3b244d9aece00d478b8f611e525e8479d8d61087201ac30a9377048e04aca1386451e0a1b6c2cc84d90b6a3d8a26ec4b11e09136629e87f8887f17945b043cd9e76162cb388fdc871f02dcba7871886db07842be8c60865f2e842ef8ba486232bbc2ef8af0858700d473b4293845e414a0f5c22f2071011e14c82a504425bba022c2a9231a45fa01ac047008a54dc01a832f07a65d2c0f58f71009207ac0228035008e16b49048431264e11e424093f5045a35a49e641eb808a10fc023802907660b0c1498035008e07ac08f8049008a00a479187a11aaa0ea2149c047008a10fc01982928587205c11c860b2556262426c87ec85270c44a3141eb902e01120e1c2452619011619786fb065e38a402293270069011619780350092011473187630c4e344c2bb9209086243342859410808b10fc9668035065e011c1e9804503864a94ba58e20838701140e181eb07a60cbc01a82712e96011c3448e3d022a182c70d871127fa38fa0f5c035065e011c08d810d1c36308c71341c39026011601a832f008e) (q (ReplayFast.packedGroup 6 0x641f18aba83c7277c56185e106c209a479741df81e20a141468273089a18546758da303be024c04b82b50d762f9c41787851305077e0788273089a18546758285081e077c29181e301ca4e2491e84d922da05cca9d828d016a11948a395e717ce0b1c95e8251029a057c0cc819b27ae1db43c787950fb61cac1b3801909f62b3c34f86af8fce14fca47886b10da12f44268fb524263a3a27dc32f09f61abc77090572b464262357c53f20650d9e04288e9159e0d9c29f869f85863cea1b3c9dd144e26a453b8a0d04c60d9c7e94523850a09cc9c4828d039658b40ea80e12c5e191420c809309ee24520f1c0f104e6103c04581e289f72edc4788b9f04d23c8a207c44d0c2a33ac6d1843124121dcc320847910460ae6488866483bf03c41428273089a185467581df012608ae15a840307d5077e0788273050a08ac044844d0c2a33ac48481e9271202d423289130572009c0ef88dc857309cc142844d0c2a33ac484801d038a073c47282510c864f5c8938b770379077e0ef8583004e08b404289170bbe5fcc8f18e928457185422680f104e60a140f48ceb1b46023c0f193df0ee507a652b869f0441078e078828504e6113430a8ceb1b46187c32681e30126025405482b513be2af40f385c515862b14366972d2c89078e14283a504e64e240aa801d039e239432188bb06c24da44ef8ab715722e7427d41558b06009c4ef88dc81e3113430a815503c60a8c14d892b11c208ac36781e30c2a11340aa82a311c208ac01d8f3b011607a4078805f221a0ae404a8f8d15750ae605c88fd0c82190c20c83fe81e33cec30a80bb081e50cc8a38f8d0dba229455a80f1156d08ae2268c290455078e226861519d6148c0f18d6b11c1078e226861519d6148c15c892914ae05cc0aa8f3b1b46187c68889092dfe3eac05980bb058600540108097122645b40f188c90d5e18fc36e842d0d7524a6226861519d658e40f088e11212263a291d3210a46084c10c97152afe032e01d80ca8a4758e40f08021038a02cc95d938a8573055422682b92c72238411542b9a50e0ae2115c1e527220784116964d080611944898c4b1dc2478c84c4155889a185430f804911c2148c14d892b04560554367c0e5016600840f086cf00ba06cc413c39b2ce620561bb93d68d9f039405d8fab2dfe00ec0b9844d0c2a45fc30f910d2f32451c47e84db114a19043c484150cca54941b988d51e8a22d43574515ace619920aac29b05521134110939103c2593404484031226312c88688fd15762d1458b8b430f560552115c44d0a460a6c15482ab0c3e012447089290076022c0f4822b0c86078c010964d016623f402f8d188457113430f804911c2148c15582a9053624a401d8615011607a40e4858313be1b3c02f910d0a2a260c1158789229e2e0433287950da60dcc1bc84f3956a2adc5648ab917de1c4c279451591ba009a115c44d0c2a006c4c187890cca0dcc1bc8515287208acbb18f448a2b15bc28a87d50c7e4dd2367c44d0c2a45fc05d943325de45ac36e83df0c821054105856919be303c60a84a716d5082e226892b0f1223b20f4c6151256010c0f080612c9a54a48a388a51512277c1978aaf156a2b0c15d86cf04de2d2c41381e9102a2acc1058373173924ae1c1837f0cc924a611081e100425d82291c61f0092148c470c44d0c2a33ac6d18431241256343b9864108f200747d5882303c220bc8b145238a46187c024844d0c2a33ac48480b301760054010809303c258b446488e1011206ca47ac44d120e4c4446848e1889a02240de904511a12326675922b074646dc34fd1250d3d22d645a88f51ddd22d608f81131fa1224e3ed88b11e45208e36e91828d5f2fbc5ef8bdb17c231b45ec45238c3e0124226861519d6368c29184312b1a1dcc04793de8a47187c024844d0c2a33ac2919287057200ecb1680cb8126032c07080c901a50ae630f808f0572277c4fa809501662a148b142b9956a2b0c55c86cf057209bc4138823112622d48898ac50b8a1e6c56387b92309148e30f8049089a1854675939103c200840e2964d228e22944648a890d5e041c2018523221923264ef892911922382494c0c9056a232695d808f11910b0eb6e82c31db9249e3218995297d2426bea8908924b4de41df8edd1dbe4f0c7504103a666040a491c2351d9d24861f18b72923b451c48cc1ff11a12456af380d292275e64468490f8c7246a4216890b803a0772484c3eb01cd241e3bf85630fb1240e0d281a71b5d23f636e95e691eb045c74c432f91ea0cba47ccc150f3e306247ac5e50bc23072478cbe9176e0bf45f948ed889a197c1ef853291d325cc4b384a71245239654288e1856a4e2406583e92c4a100a468c40307d1031646880c5192a32d41818cbe91b7579c8864279812a22ec13c9147017123566698ad119f21eac66a48cf919e235465c830f199d235e9bc90a091ab0c7418b8cb0919f31cc64c83131905202694494e92451061e4048441180e114c4368873109a20341df81871ff120264678809030d23461c28caf01892026404880d109a2a5c1df90a0919f3a949bc8ffa919b0254bcb80b891972c64581831d06062d6c4548b229193100c55d48c3ad9e128245ed5bb2712443245dc09500da0a341429333277a4df49c484a10c850b0687b82c085df11b417748b78eb6) (ReplayFast.packedGroup 6 0x2bc091916d01ca00ec990810b031a063c91e96750426139c62b80b708ca2f8cabf815f03d512be63d8b6d095e31f20f5c8f503d620964888303104a3cea181c91306065272489cb13061e2c72412cf231e7a301c4124911912e21ba0f5c41b1b9621ba081c0c3007602bc226861519d6052c03680950b065db4542880903d6040a465c08b00c1098647888cb1222098417d8ca704c63122130ccb5187a09846504911988a328a465c8cb060e0c0465985e11875232e4658313197a178461f48cb995230e41308c9e85170a2cbdc8cc885170a2c189830719750a2e65683011961040e0a5806d2eda0254990844d0c2a33ac6d19147114a040a0f5c0af0186052c036976d089a18546758095150a00ec2c18809015a1194990810b0516022c03082192c5a106c31781630ad223d443788cb19be225c0f591e91dbe150c75048f584f6238479d822f20ad23c681c8eb51076414a437c86f1e75238613d8871a1323b8441d90dc818702bc04480c3016202ac904953b06cd1dce3d38b468b932ccc3cf8b3686cf100c99b41df925633acb5e82ed1149030e0618615089a24ac0448c2905360aa415583e3015e33ac6d1939103c2008400e87730b92209c1b381df016e068c384870b0da65df21b3c44d10e202b40dd840311ea44348a388fd114a0d9a438c0b703465f546a045c9818630a40f0802107c602bc6d1844d01e252b405b40f1829618544958ceb01e219941bc8103ad7a57c436e947a81e318543c08b790f0e57c44ca947a81870f8c057844d0c2a33ac6d1810301860a3414280a501564e24078814b081e0224254c86b16ee17240dd440f8c82190c20c801881e30a3403696bd00325c1a061c3e3081e113430a8ceb0186242447280f10f36077ca5140f18c2a11341f188e5015e030c091916d081e33ac48481030952029c044825109ce4f5c078930703fa1e1415a89950c8210541b3852b22920f7c1888b3d168621c458f436783522052078c46522da042c470836701e1239614e81c503d20782078c1bb056a46dc8a481e5045a03c479d817906230c442f285e116bd0d9e52b840318960d9a470c465021606a42bb80ff11933cec79188bb8d1e09ea412c2311d8d12a605780c3024645b41f1840f089a185467589090206368c05b94a3297e006c04b81e905a60a74044914904a24f5c412863f095215da412c6e701fe1aec79d8f230ef222c2209cf3b1b5e08967e3909f044a3b9a081c3e3081e02bc226861519d6104c142938902062344291d5bb10661494417410387c6113430a8ceb050a0294207806d150a040a209c3e3081e113430a8ceb0186242420943e3854a0f8a209c44d081e104c291979917ce077a291c413018602bc0c7818d024645b422686150a4607f4412886b905e094433248258f0a265440ac0ff017d148e05780c3031e048c2918a5702e11b3e79e8f450a8a2cf2291c40f089a185467581e105be0714081451591263cea209c40f015e030c091844d0c2a02dca518015012607a414e825102e24f5c29288d082f33b84412909881ff5dec4a9830106262c4a076c7db0ef24c92061c0af089a368c0a5806d012a2a141f180c3081e094407693d7082602dc37691630d524e442019111221903b60a5809500da2a146d1844d04a24f5c5bc86ed2be21b74a3e40c3815e052c04a806d150a023c226861501fe4d3c9ba817922c648bc06181e5080603b431f82dd18962c5c5a18b2b1c022d120bcc44d0c2a02bc0a5806d01fe4d3c04a8a8507c633ac1c781df02f10f8e14c82212c71077e3cd9391122505e622680af029602540368a8504a24f5c30a84e702f2295c0b787850a421dfc292892712420ffa0bcc14b04a201b407f844d0c2a4d3c67581e502f2547c19a927682f30b7c081c403117903c6364827a815f113430a8ceb1b4603c4139828d03be45fc49581790206025404b80a901421aec3c3866506e602bc0d981b72a761a841f1805d0a2a0c9c364869e8a2b2da460084ad17ed0f8e00d844d22fe4f841ef85670e2a1d8a057c03b0116277c057938d03aa0f7c321941f0a661d042b49808820703c4139844d0c2a33ac0bc803b2642077c495917f050a0a346d1810303c654ec05780e500ce02d4232848308b2082c1f18acf104e1a7c27dc441125606dc29a856708a61e043ea886d0e5621343f38f4b242639e21f1c32f06cf09ec77091e9213109ee13d91e9214e301c851427b9de2301c77540af93be02ba0f1c1cb03aa009c20c8644815f022ca9d803b00ca01841ef80af295105e60ef8615089a24ac0788285051a09cc6758da302f202241b381e3012e028435d81b304f6347c32043678c2a10c49048641015e09ea0f1cda301e209cc226861519d6077c495828d020602240bc8c2922fe078c1f183e506ce06cc0578c51093f2ce459d849f16850d9e155861519d6603440a41e38c2a0224142828d03c60d9c00c84190c8209ecbea88fe86cf0224142828d0c2a190c13d97d518a2312c193ce931f963cfa13dc1b503661f3c2e4851483c709ec46e8ac3155e00642f0864315621cac1348f231c823e8c75d903f00560c9a0bcc1df18521854226892b22fe03c4146827319d6368c04781e3012a025c05089df0d762a8c5618aaf155a1e1c2f0866506e62ae45ce81791fc5078e04782730206277c46e8aaf03c6)))) (q (q (ReplayFast.packedGroup 6 0xaecbfd8ab715720c0456442bb9e763c8c15d8b9c8d97277c55b8b9d15722b241808f22861f09bc023844d0c2a33ac04f85ad1b460c3c26f81dd002e2474b2644df98520b4c0f4430f813e09bc0238089089a185467585ad061e18e426f94e50e8210b438b890f2852241226fc0970172100c22c88ff0a2d0c3e137808909be02fc637894115720c3c55a44df84de022404f804704f2113430a861f0f2a24b45d684de84f3113430a8ceb0b5616b46d1933304f109be0448da3013e16ac226861519d618f430f85810b5a08b44a2889903ae09bc3658b951212239c46e89170bca0c9a484c26f013e16ac36591551b46185431e861f0b0216b4116894526ea1d8c93284b48d9709bc0448615089a368c04f85ab19d618f430f85810b5a08b44a28899125a18ec0ed881489e7277c490426f811218542268da3013e16ac675863d0c3e16042d6822d128a2264496863b03b6075c3ca826f09e60e6c484943289e7187c04f81db0c76368c2d5844d0c2a33ac31e85810b5a08b44a28899125a02243ca80ff09bf13cc79d8f2305771a3c193426f93be2ad45648aaf156e0aec365826f060e1c4c26f489980da22624a2c049164e34ec9b08d0c91b305447a2822511b22bf45838c6d15f517262e487b90f4e2d924a1c22512832bf4b5f8b06927f2c8c597830116b50bb6452872305da20bc35a493b905e24e68ea866492432e744908f22926f1f0c435493595862ae45638ab5156e177c504489788ca2324181c303112d24ce4958c56917b0fac45e49318356022a414c7d70fb61e04927425d90523ad20c7ca39031d096e12e8bc504b62e6212ec25d17a61ebc5ea49278aa2151436490f2861b249c6618cab061a32da084c44d150a04245bc88a50cca0bb4128492f925e09941318b98925f2e5c1368bc4925b2de4aa4916c92532efc5d78bbd18da2ec23d8c7b119e21ee46674829905240e23d8c7b30f621eac666492798062f941838bdc92432fbc5ec8be106022f6a482d15711d6472411243e587ca2dca46ccb2516c60c04599415196ce05446d28b32895b245c48284ad11b124560da91310379200e579880315e1244e6218c4718b631b462e490394aa29dc256893891fb319cbed8c5a8ed702543b548f5973e305c60a8c19182625ac5e648cf815251ca438c2351d69211651c828a844b3cd41178f44831f08940c74825805a477a3e6cfc721c62ecc7734797815a48244844715899a5942367cb4516861e5c5a3434380da025454296d2844b33cca5a8cf10f3a33320f1c6f52bc5063e4678f4481e3113467540c38ad6023c4228b2f04ce2c0a057c6cf1e75027e30a80af018600ec0c780f1247a027c05281e282071b2411287cc813f0d0c061818f01e202bc091844d0206039430a917f013e0f7c99088250f121c540fe86650c8a093411688710d9223c4112c68d044921c63648f3a904b0d0c0c780f10c2a1134081892b0186039414d8827037600ec91e80af19d60a8c0858da30ace1e043328379104a2e0436980ff10dd20962098097016e119436683ff10491b3604285df122d0d0e0c780f10c2a113408180c301ca0a6c413803b247a02bc091917f013e0f7c990810b0d9a1e2438a81fd0c8a453411680bf116221c41a190ee9163417c75d883b207d0d0e7eb90b1068643f2438c3890b911b36057810b01864c8401d8615089a040c4958ceb0546063c07880e50536209c0dd923d1b46159c3c0866506f223d423280b7297e025c1168413286e14b607f8f3b1e7a41d4b558ec888271a8499287d481e3113430a810322fe02bc061818f013e0f7c151892b1b46052c04a81df01e21a9445295f12c0210542b486410da61d346d5409f889a1854151892b0076368c913806300ca052c04f806d03be0ffc352941f114a57c20c7c0c3089a1854081803b22fe02bc04580e5034e063c05280b103c6019ca9d96c8831f02bc061803b0c2a1134081892b0116069c1559321031e0174886841308ae125447e8789169a1902209c0c30076063c02e910d015e185422681031256022c0d381230536209c0729321016e52fc11689830f1222e43329439069a0934385852d0d92104a296c08b0a5a21c42ab854b21f914b60d38cc112065e8a255c8b11e75063e05780c30076185422681030116069c14d882701ca45fc990810b00ce0794a5183df045a11948a38b7b0a5a2294470886f22b628e44ca828a8207030c01d9321015e042c226861519d6368c30f810304e60a3414280a5016202ac0f1840f00c2019ca9d808b031a069c13085c5105e318438b818f0d764e6c47a42618076113467584e707be0b1a0c7c64d03ce2a142e280850d9a59144a084ab14e5040e06193210c2a040c0c7826112231134675803b247a489c10984e707be58944894261831e113430a8ceb0186040c0729321015e06941308ed31222244eb16957f1be92446b1c81e12946071412882b5066a5ba2130c0af0206069c0d2844d0c2a33ac06180e500764c846d1826104260174128910d27ae1ae44c1962d016e4bb4247914701da1e3a130c0af0206069c0d2818f089a185467580c3024645b4072803b2642042cb1c806703ca0784a51822d0042071423288f510de094427393d707be0b1c16f834f0516098434781eb83d647a479241eba2f2301c75b418f889a185467580c30206) (q (ReplayFast.packedGroup 6 0x27c05080df02aa09640ec806082ab00f406f80a1013e113401d85ab0b5a18546cc810301ca59d4a19862f1221040e1d2922f2ba9037e050803d013e037c01d81d30b061134139828503b618546cc892d074e24dc17f40df8142113404f85ab0b5a18546cc92732866069404540a1807a00ec04f80df03b2074c0818061247a02ac05081548207037c01e809f03b254ec01d81d30b0611340ed85ad0b02185449681030e5607ac055810b014a02c40a58067004e069c456914b12060f7c5b7865f044a1dfc130826f12460a4c7e082ee84df14fc2a588d722f1098697a8f3a83d7027c01e803b01be185422681d30b0624b408186390b5a07ac8d4842d228e006c51580b483d7027c01e803b01be076430a844d03c609cc0e98583125a040c395953b050a16ac2d6874129ca025c013808b01ca241c05a806708ca579c5f388e90d3e2b3c27d826104a205349eb876d0d5d040e14281db04e611340f18615284e420c20c84a1012e024ca7287150e52260c3c3881681bf00f404f803b04f2040c0f594eb0b5616b46d1844d0c2a09bc0a580e501be18e418491a9085a451cb874309807a00ec13c86151b46027c2d5810303d653ac137814b247a037c8b9863922de039408585ad120e1d04184801b0c264dd2184c897016d037e081803d007609e430a8da3013e16ac0f594eb04de1134a139083083246d449680c501be02fa137c44d0076078c0368583012a5db40e681df00c202b440441eb83ae074491e8590820707ac13c803d013e16b422686150116039409181a704de0c2431c890f2352470438e842d0e2e452c3328f45044a12bc12681032f450c26226809f0c2a24b40628f3b1e8a45142ab87b084df022c01e80e503d6113401d81e3013e187c137874105162bd4a72428b807616ac2d68097016e1164af3851707d2007402e81dc84df09e404581a7024600f407281eb0216113401d81e3013e16b4a1392c70fae46d47e48779018a539404b80b708ca23220f5c2790216113401e803b03c6027c2d68615045a074431e863b0b0624b40a580e5031a069c0f5914504221c5468485ab1b46113430a8763085209bca724211908a14520f5c5830b5616b42c092c70fae1f6c3bc87090532539404b80b7004e119446488e1051608a40f5868f04224eb41718e8c83d707ac4784279813e16b401e844d007616ac13c8309228a50cc072856f071e0edc31c91a9085a451c00d80b8876f185484188cd125a2eb428a438f8c2a075c0e8863b0b0624b427943098b5616b4515943284f300f404f85ab0b5a368c2268615061250cc62880e5064218ec31c8367125a277c5d682791e450c863ed83b70fa90c2604f85ad007a032c226803b03c616ac6d186150c3e0c24a7591f5064218e43a08367125a2eb479d804929ca025c89f808a86cf113401d81e300da5db444c4321889a078ca1391b5056a1e0438487d4861316ac2d6844d0c7650cc62880e500b61f6c3ea8ba30cba4b0a180d7fb2ffd0bf6b0982bb8172100c05983eb22c6077400b88da84df122c29540fb891e034a01ec26f01f60bf430a844d1b32421401e809f008e137c18496a50602077400b801d05750c26137803d0c2a113407d804709be0c3c6cc8ceb013e509c20c88c304de00f430a844d01f6011c26f830f1b324214675809f0b5a368c184430f814a584a184c1dd016e005c48e42fd834a023a147cb7910d503ee044826f01f60a1405580b1013e16ac2d6870906cd03f61348aea81f700f40238089089a1854675809f0b56368c07d8639113224b4181809f01f618e401e8047011209bc2d58da3089a185479181090a2e16d4216861301f9042647d826b11d503f66d1809f0b56113430a8ceb0c7222640a5810b0b5a145c2da842d051e3cf446494e508ca117405b818b03461e5c3c08ad881f700f4137844d0c2a03f406280fb024624b207dc03d01fa0314a138419210609bc30a80fb029503f601e94270832420c023826f089a185405f80df125a509c20c90830c2a03ee04a80fd0211037e085844d0c2a33ac04f85ad01f64b1c464846505fa2a1405b81a301be20a207dcf3b0216113430a8ceb013e16ac2d695f1029624ac07d8a85061223242b48465112631441c74309a3aa0cd215dc44d0c2a33ac2d585ad1b4618e428b85b5085a184c48c80b6807b09bc085844d0c2a33ac04f85ab0b5a16046d1861f045a07440ed863d0c76251444c814b125a0aec0d281a11b320c2418e93750ec60c3c2268d9919d6009c542803d04a246dc25a431d91ee23cc183891a8613113418484290ec6232423280b7061f184c390886a8613221495b42bb8c2a11346d1809f0b5633ac30f85810b5a08b44a2863d113224b431d81db011203fc0448615089a368c04f85ab19d6187c2c085ad045a251431e8899125a18ec0ed81d71e4616743b18f231e761a3c29641218576048458d832115f10aee55a8ab1063a2b2213ccbd7156109be044826f089a185404f804704f20c3c15d892d06030a1430a844d1b320e947cf85ab05fe2ddc49d84a885ff18542268d9919d6509c8418419050a18549c483a709420bf604b938529c90aee04f830f03b209bc023827901120c048e682bb05fa0bfc18a830916390bfe57d82ff15f90bf655b8ab105fa2ae2180c09f061e0764137804704f202242268615125a) (ReplayFast.packedGroup 6 0x18e421c8581008e4c8401e82450432546c14082d7073e0e7416a856b14725814b6a9289021611948a386e901d20e3c79a40e995ee23f413d82690a65038601e80e10ace3aa42b440e18b5603a401e80470e1218e422682450c2a1f6c07081d9042609bc1a940e18a8216ac074803d008e1c2431c87db007646d421c844d03c6091430a8551050e0384a758353056a20acaa44551808e00ec465454181d200f402384190076113430a822b0816260c1f483ef00ba017c49981ba84570394a0b40e98c72011c01d803d048a0a041ad80e90ad2069cb3a40e9808e00f431c824505020d4c14d829d053e00ec8da844d03c608ac0744533924a40e2074c047007a0a0410c914501d20b7a115c7d710521c8cb0282f682db33346588c4701e317940b64047807a091430a80470c8a03c401e80470862100c1f5822a84ef185467586430eb62eaa115c2210ded03c601e80470d8603c42b7803d008e0a742a091630f41011e023803d04561c4413b80890b5a11342018d4b11fe13449ba44d58ec6042447d8835122d08ae2d680f1008e00f422686150c7209dc67584d51b32154411585328aa300f4078839d073e15ba26ac44d0c2a33ac01e82770c7210542d680f1008e1354115852d0a674e24468452d92561e24299422b889a185467585ad0a32122c115866529ca0de438a44d5889a011c26a877f0536185443544d589aa15bc07844a7954a2c142538b008a2f2cb459984a7154d13ee27d87b30f722d8a27dcb330f562cd226ac03d0c72091414083e582720d6a078c03d048a18540788645007a03c4023871104ee0f941a0c5ab048a368c226861509be191c3b1834112150f9601e824501e248e402382771b4602241f244d189964cea1f2c5ab0c2a1d8c1f281091e6912a61698540865b56dc0b340f1807a09140788277008e47f420a8da3089a1854321875b0e921aec245852b12560cb40f486f6865b011c22691fd007a09dc07882450c861d6c6d187490d76122c218832c84571244115440da31e453c0f2432d850250fc468425f9606097c58740f1807a09dc02391fd0862105420c8245089a18542d5863901e2366426f832d17ce14ac29484610f0a584ca7284630806570c46d432d8c2a113401e82771b3216ac02384912bce122c20194e507d61c5435a832d05aa1c62078c43901e2023c31c803d04ee011c8fe8431082a1064122844d0c2a10345f3852b0a5224ac3c296f308c30a040e9875c881b1854245840329ca1c5439187d7228a36bc79a8b2b04d62bfa078c03d04ee011c8fe8415089a030c3c4878529ca122c5f3852b02be0ad41ce803d008e09dc061878923fa1e14a72848b17ce113420a852b02be0ad4140945d0c720914b7840c3889a185441789391699011e061803d048a011c91c844d0c2a09dc20686490e920d0437480f103c9103601e82770186091402392391b46113430a85ad0b5613443a483410dd233ac26f81dd0cbe1aec00b801d0402234215dc245284d03c61698336818700f412280472472159c023803d048a1854322803d048a011c91c80f1081a113430a85ad0b5612a4268874909aa5c8c23084590b8a1c4479a8287057602dc09c91630186134e16090eb2025134601e8245008e509a254c03d048a011c91c8f350c2a4adc00e806b011223ec47594ef0df623ba078c03d048a368c30a806d26ea03c426884d304ee4ccca7288b684ef091413b8299054a0884a77440d807a091402386150c8a00f412280472472113430a840d07ca4dd4254972289e7152429d900c896b09b464144a9848a185438884a9237e0a6c257d5b510d512a604485c9284a197461482fd1e5e0c24064440d8b5a00f412297a1050e0d6c09c808f08062d1459e87b516550f96a14914a876f15748118545202909ee345827a871f22ec3e6909e866f30a452b8221224a07c43344309861214ec2a89054861f0224968427384e62b8a184d05d0a8a414a17fc7790f0253949c480270136117c40b42fd95d209a457142ef94721ec2149c93d0a8e58ca145c1eb04c109e659787a716b907ae3db87a516c903265ac85e515d9011e01e81eb02720a1c21882451b46113430a8ceb008e1d6c3a486390dee57cca1f86bb1142115c62c86da808f10c4201803d048a113430a8ceb050e0fac02380c91b32137ca77801707d209e494482d5018e0ad213cc44d007a091430a84310c86011c06484df29de005c1f485ab2bcd09ce134825f15c9098642d8b5a819300f40f58139048a190c1f58287089a0d4c0648a570f36458c1308015012e5a1a130c419089a185420585690fb620ac1f2865e819300f4143824506a607ac09c8419082a10c4064864307d6113430a830f29de005c1f48261288615a43ed826f90560d2433242618b5610c421c95e7081907ae130843103d5098601e8287086209143ad86391042008415d41eb889a185401e8287048a5764321835b0b56137c17e40c9850e113404a812d2dee4ef454284032bae03246a588bd257a335a01ec03d03d64564bba843900d6091c3fe9427089a00ec0f19375085a0284a7281d30516117402d910c83d700f49bb813703d5096614d870883d71b1c01e4155990231c417d8c7881bf314401d916f00c10286226803b03c65db4013833726e9027e226803b03c6019c88681cd01a258b201ec03d0076))) (q (ReplayFast.packedGroup 6 0x245c47b88fb11e631b417d891b1e8a50942e4410980a6032c01e861500c610d434c80e10eb2190207dc089163e2cac5a28c6d16850386123803d1b464a4c38193950112245c47389cb11f5032e9ad803c818f209c1d340a18b3a3c8a029c0470b5616b42c0803d1b46187c03180a100a64a4a050c403007a4e5403587d080c7113430a8cea80a734546a88d331289011e6bb803d889a185401e8245008e0284361810900c6103402984a902f9014e361856f048a57cc226803b03c6368c063878901c2014c35d848b2a1d014e12282890eb60d4c1bd8052818f031cac186c30ade1bdc10c82452be605ec226803b03c64c846d182b509220fa402f86430eb61d2435d84cb01364e6423282872866042c3f180cb1e6a145c13584a6819715542ab91e90ab63a82063c0c70ded018e084803d01421b0c122856b02da018c25480cb0dee46c41d68b0f06e22c0c1118b228197185401e80a100c6032c084808a81974ddc1a38e9480c700f405086c3021205b42b580470322018c1558197018e2d6407d805f2a86125422b80ca81f700f405086c3021205b42b58047032e2cf4063c24500ba016401d86150c8a10e49c64063832200f405086c3021205b42b58047048a57cc0bd844d0076078c9908da30c3e19340cb962d0336560c03183e900be190c3ad87492b6a1aec04d80fb257e13dc0e5941f08c611946d7960528663cd4085838e80c700ec063806307be09445ab8b5916aa2c3c0f685d50d8259120cdc2452be6113401d81e32c5a368c02e910d091e09da0cbc03d01421bda0c8c03d048a0284361840c8213011c01e80a10725038630a874905d21c52065cb5910262aaa061cb2f0f722d62050c44d008e00ec0f1803d048a030c91c80cb014245142b78197043203841d682a306ee0dd4268852e81c3091491c85ab089a00ec0f18da30c2a042426892b700d6022c26a40a18196011c061803d048a48e422686150142038410c817d9b320eb2070c0a1089a18546cc80e082db134c1db84f321b6403a0a9d7131e2d038601e8245008e5bbc06192390b5602845ca80cb0ad6113401d81e3264247e41d6951b05aa00749ba80e129ca117422c88ac81c31acc8a39472814300f412280c32472032c2b58047007603840ec81cd2382054c0b680a1003601ac95f808b2a5a238c47d891702fa1eec160901282db1d24174835282a70734226861505761d24ada82b901410426bba8d512eda022c08440e1807a09140619239019615ac6d18047089a00ec0f182f90c2a5bbc8a28a3901c2054c3a494e522fe05b48a58daf26ea08041c0845907d222b402d82fd01923cba0b6c44d0076078cb7794e5228a3cd40b68a2704d627220b6cda326ea0284100845903a62dfc136816c82a700f412280c3284d03862268615095e054a065cda3008e16ac0618367007a091491c93210066187c06580e103360e640c881a300922b745938ddb1b02379c2a694ba8347113401d81e30c2a038c268962d256e057c00d930683230e640c8419b848a113401d81e30336065c0d182752c05068e109844d0076078c30a84d1256e006c15d874929ca122c29682c70a4221aa0cdc44d0076078c6d185ab06ce09140cb81cd0c2a191c3a480a108520f6417b9602832f091430a96ef09a24adc00e94ee81c300f406180e1089a0e640c34191889a00ec0f182452dde038ca0b4187848a1854257864681c300f412280c32472159c07041539b4616ac1b38287048a07741a9801d05ee1c9c9ba40e9889a00ec0f183eb2256019a070c03d048a030c91c8047147216ac06587050c2a191c3a480e1039a02844e48a2722960e42070c03d0456011a065d14501c1030e2d5844d008e00ec0f1803d0c2a106420a8639236a032c06180e9174615bc3bf882f02a61c241908d991716027c8ea88ec82a7032c02380c3007a106420a8639007646d4074856f0efe091430a829f05360a041cf832105ba027c19688ec81d316ac226803b03c609146d186150b8e451407080e91b32038c0d8819d00c60184476840b2c5a1e141ca40e9889a00ec0f180e903b2102c1a9835b034606440d3806311da082c0a9917a81d3113401d81e301d20194030820b032e44ac476851917cd03a6226803b03c6069c0d6819b06b60d5c03388ed094245ec10585190136205a070c21905020e7407582de8187011c06586390b5600f422686150186038438480e91b322a7c1d640e9807646d431c8415083211340f182450c2a03a40c381d908160d4c04b809329ca0ba4b164187889a00ec0f1806500c2082cadc8491298103a621c808a81c300f402380cb018600ec8da8639087211340f19321048a0a7414d82192a360a0407082d5119503861a9835b101204b4b4740c3807646d420a8419089a078c2e383d9018645143c294e509162f9c295912b08c2057cb1682b5073a0b7a065c03d01c2032c37c8568819716ac07480470e12185422680e11b320e1401d91b50c7210e420a84190b02078c9908261075a1f4c17f8779004207140e994e5056a123c231846501965894085814d030e337c4928ff70a86425a0c3c187124a3fdc84a909710fa4c22130c5ab01d200f402387090c2a11340708d99007646d431c841903c609141d08a3901c6505c04f821300ba0944130826984be3cd2071c0e3009a53ac89540e981c2) (q (ReplayFast.packedGroup 6 0x9ac8239037209638ec35e8fda85133aa411142818cba02249a8427b85a209d604b92a9094109be66f817e84cf411c2a2904a84c346ac6e94223806600f4111422fa31e0fe48a78c530a39088e063818d03fb1a3434890bc834707f40d1888a83db031c0c381ed10de088c1c4820b0e622cd45ad83ab03520674564811f022e052474542299d661fec8244223a08e3accb1b90368443047c105c68f21710806766811f211107f664d8c830f3a32620f6c9271a623b5485d9087245a42e20d1cc3701b106460c88f2304623b120cdc3f90d9d065e1fc8196831f46340c74197a8de019c1669266832308bc11a8eb2831f185420884e6831b411c364904c8317185420893a8830f3b5c86290cb211a48b483f417d9c964234103903682db3b148f1907082d7159c0c7401f968a2c5c5a38b2b0e1e1e7400f415190de41fa081d0c12192396484993ed219d03b669c8db91b9e37440238dd481c342f472b90c521964fb484640df86a6031402940d181122d145a187ab018f1ffc86040af81a2126a050d18f172a0312029cf3b1d8a41f479e9071008f00b44a6403d8c2a113401e85bd22fe011c02982a518ed014e22685bd1e361c5c30a917f19d616846d1805313da1dfc94c85fd26861b4c9c88bed0d75014e22686150b7a45fc78d8ceb0b424d1c6d194250aee2e6c3e1969301da086c94c848f1f5d011e01e86150b42217c6b3861f072e190421a804700922c9c69d92591bb5011e01e86150b42190420c844d0b7a3c6c8bf8ceb1b46011c4f6877f0f0a4a642fe934329424e441f7848b150a1bfa023c03d0c2a16843208419089a16f42738be713062a1201ec61f15ea00f402384a500a6028422687470eb2006c261803b03c6368c35d84772731028630f8af5007a011ca2a80af014221241858b7d0669028601e8047094a01ac057808b12361854050942911f6245c3d786bf058a3cd406383cd0b161b2481440c789ae187c17c824501f2464c47588f304ce076447340af807a10d402384a5003a006c029803b28aa368c30a95652d3244d48b68715018e59d405781fd03162122057d6992aca0e9c05740c78986158427c91352d32113401d81e3033e063440c92a72c5a51040ff81e0808f187c57a844d00a600ec0f1803d1b46011c06f87590ea61d1c3af86bb0756031c0d281ab247d037e0238053007600f4226861501be02846a48d99048e091404581028143028401e40df808e1134029803b03c600f421a8da301be1a646a485ab03ae4a4c07882f326cd037e029844d0076078c01e8047086a037c9ca801b01c203c4063d675018d03c60d281b109fd0386122839901c60dba06fc44d00a600ec0f1803d086a18540654047807a515402380f100d6037c3a9917302a2022c0704151889a014c01d81e3007a037c3ac8da30e8e1aec078801b090d037e078806b008e014c01e9455089a18540a886991a9224b42d581d703b605ac95f808b11c6037c47d80ff122e239c47988f706d20cca0b5c03d02a203c421486e482a300f421a86150c8216ac0788047007a515422686150e0605440ed892d14623cd47a282292f461a3c9354151807a10d4a1340f1889a014c01d81e3007a10d46d1861524fa4adc065c4c7098a53943204063851a11fc37340538c3e2bd4065803d00a61294226801303c6007400d8da30c2a018c07891910e2a21dc2d586990e5e0eacb4c83a681e310d430a834101f1032e01e8053094a032c03196e5007a014c252806b011203c41e8888481e303c401e8053094a01ac04480cb00c6113400981e3003a006ca2a8da30c2a21dc38a916d185222140b68d5a81e300f402984a500d6022430a80f90b5a2212057c4a52aca1584b4c890d22da02bc47b40cb80d6022414c82a51aa208842ce40af91f6246c96388a280c7113401e8053094a004c0f1801b1b461d643a3887680a700f430a805300c602bc14c82a31aae0e92057c03d00a6018ca2a84351b46113430a80af0f2a1a646a4875319d6366426f808d030e16ac0ed929322da0e949ca82d7122e239c18e80f111e502be01e805300c6028630a8d570755018e029803d28aa187c03182a705320a8c1528d15009235446868ddd1b0236340b58221011e377c103814f1599018e029803d28aa368c226861500c61a646a4875324aa02342d5824503ae076c496929301fe02849ca406380a600f4a2a84351b46113430a80cb00c602bc93e806b011645cc070c8fb11ee162caab40af807a5154065806300a6368c30a80e11d2a023c0a89293069a0f442b68403015e0a3407f4151a8aa4e5448d88fb0b163bf48e88f1102260c4c46e88f3231e02ac05884ac81c3018c6d185ab25264e54035808b123623ec2c58f1106260c5c47981db11d5032e029803d1b46185407c875f2a2e16b42d5808f01964a4c442939481971bbc37881511bd2207c70140538196014c01e86150d321134070874702131ba498e40e180a6185401e84350c81032e02980cb007a018c34c8109054630a40be875901c105f6084829b007a014c34c870b18520a8c06582470c2a03e40b994550c3e05b435283d105ea100c07d416d80c60382084c05307c6014c0658247007a515430a80f900c610d434c81731b46113408481d5229e05b4214929323b649f4373833709da0c3a0b6d45522da091c30f93950112) (ReplayFast.packedGroup 6 0xc5406f4285a17a432c8468ed7218a12e40168539023e533213ac3fd01122bfa040d38100f23134a728097010109b6358919884070ff42c080e1008e07d464b40d9986e036462341fda31e46fc9c882dd00c1074e3b285670e2e36ba0e6d20908ca02249578311032f431485e87e72195064e21c976482f718549898645267e49a420c817b100e139a0aac19102aa05420c6cdb91b3a36d40c68d38831f0734a72418d84761f72060d38100f20a7413a4065812e5392023cb430bb22d02022c615008e113c02280650efe4c72032c61500ca0304320418ba72259d20becec51f52045483e40c180ca0114023844f007a030207dc3f918ca5782060c6150c8e09148aa862480cb00f4023844f008a106403286151b32190c7d08245245605f2032c431083201940228047007a062c31e86f10f121e14a72818f039a074c060819680cb03ec01e8401008a4544023844f006601940c640fb807a011402380330b3216b42d583fd172a064c06840658c2a137a022c047089e00f430a80450efe1f5c3ea93a9105e197c2af953b28fa19042e584190d4e080c6288b8129450116019803d0c2a011432084310c86011c227806519d6106407d878907f20a04117818d9896063207dc6150c821054227803d105e197c43585cb055614b435b921c808b00f42d683f90b5616640328047089e00f430a8ceb275201143c294e5032603ec0eb81cd0832509a0c9c61500d610e43b140fb8326011c227803d0c2a01149d48ceb00ca022c07d824503b62de440a4193808e113c30a8ceb007a4ea43c294e5008a01940c98219042658b4bce92a92256123404d80d2832700cc01e8065008e113c30a8ceb09a2064c31e8409018e45145184193889e185467593a90f0a53942688045284e063c07d8419050a4aa4a3784a1035a064c22f852a83df09c4802418da1aa07f48264065807a1004032803d008e113c0198615031a3a5432181d518520344472879a831b019401e803303ae4704a13843901a1019601e80330c2a019474a807e80cb16ac2cc8047007a00cc30a8065048e18f40c680890b3a1d8a032d145284e10e401e803301a1011e30a80650c8210c401e83f9008d05f69c894a103c2201c0e284e6808f09b41118615008e019432084111b3210c4675841902fa0a04122824703de3f54917851c84db00cc01e8047048a088c30a80650c8210c40a884110d3205f413683f9051a1e04ba9428d848e022c30a8ceb048a0a3c07f81d5272509b601e82230c2a0194320843108220a341fc826c85335a8c9d7428d85361e0499787d50d4e1c22136c033007a011c123822d048a088c30a80650c8210c40a8841119d610640be828f04da0a0610c92a9083509b6146828104da03fa146c7db189614d485e8ed7211a0a262728a7e85030b4413ac0e528dd09b628e819f061901a6154837706e61fba032c5ad007a011c122817d03b6075c019824702a20194136808b07f201a45a28b17245e0c1c1b88b1e84db088c023824702fa16b40eb8065007a0fe40f7c03d006607bc9c08dd683df0e8c1cd803d255251bc49895e080cb00cc01e8047048e09142d6815103b6187c032808b01fe2de41fc801e80cb16b401e83f900c907a60f7846280cb00cc01e804704464954122815103ae076c0be861f03d248ec03280ff003e0df495441e9806600f402382470446495411682450b5a054431e81d703b616ac2cc858102fa18540f487d70f021de45bc94e5061a042c0cf80df28de019c9f0829f053a4a2c273841d1eb21264231868f08ca3b5484396b71cea22ec8f1908683d315940d381ad286505f60238245048e088c01e80330c2a05f40eb8c2903aa190420884df03d2054416d87d50fb62de4136808f01fd09b601e86150c8210c41fe830d034e03fa0bec047048e18540be8641086200f41fe803301122bac59f85e11eb105f601e8047048a091c01985810b5a076c0a883fd01122bac5a28b1702fa0c7c9bc80df1c223b5a03fc089167e2cac57585e104da4132023c223007a185432194272b5633ac022807f0502011c13a83a5059a063a13ac41903161de4a7283a304ea063a135c0970941011e1118643284e106430a95ab19d600f4022818b0ef2539403f81cd25fa09ac1118643284e106430a95ab19d600f4022818b0ef2539403f81cd0872160497e8d490066011c0c7827b0fb60fe407d8079035a0a74a37418fa9d6063a140c2230c86509c20c86152b5633ac01e804503161de4a72807f039a0a02023d0bd1dae431486580472119073610c81cd0e8a58b2140c615007a4bf4144826b87f201fc30a95ab19d6190c01e9427008a10e404580fb80ca0b3c95440df9d664de481b407f807a088c3219427031610e42c095ab0c2a4bf46a4803307fa0384135807f0f8e137c0c8938680ff09ac019803d0446190c2c08d490c2a4bf407083fd2b5633aca13818b0ef2539421c841901be076407d808f00fe325a07dc17304d600cc01e82230c8616046a4861525fa03841fe95ab19d6509c0c5877929ca10e420c861f00fe2de407d407f8c2a56ac321803d0502025c331808100fd037e01e803316f2037a135c033007a088c32185811a92185497e80e107fa509c0c584392b5609ac3e384df0742023c64b426b8c2a4bf401e83fd284e10e4321858100660a240478b2b15fe))))) (q (q (q (ReplayFast.packedGroup 6 0x6405581551156025c0ad93b32666041c058934082b73a140b4814b19c9055645482ab06f6126456c40ab87f6229c85d4019802e433430f8033007a2afc37780650da6217c027834f01c21d0435d87cb1e7216841fd85ff0b7e022403c861502aa22ac0e780970156107421084db00324d0402080b12d8502ae30a93d710d64754a9f80ab0089055645488a522e6056c23740e1811228e47af80df8ace09e2032c0170b4200f41fd85ff0b7e00cc42f8089009e01e430f8abf0c2a190420884351e72037c380808101fe073c032856904de24fa032c6150c82106420886ef01c21f1443582ab00ca010427540e18fae1e0407382b509ee06ea06fc089268628e47af856701fe20ac13c40c184f234c4133838915d202be1318b0a814f1dcc59540998f7a1e9459b40658c2a190420882ab055224ac02081b300ca103a040c28f125a0aac1764079802e168442f803d006653449869313086a0d3c78d85ed03222bfa027c017006600f486685a10c3e2afc30a8245072e03e4361875b0e92507c9898ceb04ee0fec02780692102086c10a8287010215bc03c835101324a6449588b88133123403f80ad16e501e6675833b00f250cc460925e8103580c9fe807880ff026c9ce407985ee0d241824069a68629ec10d81e4809f005c2d086c30c2a03e442f8089006600f402780579ebe159c51c80c2809f005c1cb85a10d86091498980570bde013a02bc6150661013e36f8016808b06ccad881b8802f013c98f8615044616b490484650c3e00cc01e8abf008a1d4c97e80170f861cac98e8421089e015c03c8069032d01e630a80170c3e00cc01e8abf008a088c3a9804f0f864c7422792090b5a015c8e78421083a10f40c996a5263e119497e87cf0eaa1cac8e2805d06520a041ba839b15b257c408290bb21862b3c0aa40699b360db418880a900a2006202bc615002e187c019803d157e0114111804f0f864c7422785ad0326366c39581cd05a6295c61491c5224a1982027c61f006600f455f804504461d543a98615009e064c02b908d209a431483f96471dad015e019803d0446187c55f80450ea61d5400b8d9b0f9e0fe4027861503261f0c3a680792e564714498808b03220cd40d2807f015e50ca027c033007a0fe4111861f157e011400b87c31b361d043aa87530e56185418d8069275210840278057010242f484690c5219611b43f34079806600f430a82230326187c55f8045002e366c3aa87530622022cb5281a50332094c197807902a1015e2c0861f157e0b4c0c783a51bb20632027c5810c3e2afc06083fd01c2067c04040178c3e00cc01e8abf008a088c3aa8017009e037c0bd861503261d043a98795013210c4904931f25fa017402b81d502fa029c2b1844f0962277c0a588a51269029e232872b032e072436683ff04ae029c4378079158e177c561417d83aa5b1c3ec878116f20a043668dcb20fd0266019803d0c2a088c00b819302f6187c55f80450e9a1d4c04c844f0efe241c435932f01160aac35b921d09060fe424f4099806600f430f8abf008a088c3aa8615002e064c0c8817b009e037c3a687530e560544142809907f215a4645972b034e075402c9432813300cc01e861f157e011411187530c2a005c0c9875503221cac0a8828502f6037c02796c70fb21e04b1683f9252e3044645857d238e196c31f80990c0d05ee027861f006600f455f804504461d345c040af8c2a07540e5864526261064435932f12561adc0578c2c81bf187c019803d157e0114111804f01be185400b81932e8e02241fe972b1eb1037e6148a570f7e0b6c3cd912503e21982027c0df0c2a088c00b81930c3e00cc01e8abf008a1d543a9872b009e05ec0ee9209263e11940cb8c6106220db42be80510b0602c4197822902fa1a3c161417b8c3e00cc01e8abf008a088c00b804f02f618fc06f861503261d543a984b1120e277c0a5808b065e2e7482641dd8c3e00cc01e8abf008a088c00b86150326037c3aa87530e56054414283f91895037e00b861f006600f455f804504461efc3a680de81fb5abc78140dfaa761c240f0829d053615f430b407f911242ea03cc2290442082c08b8e8a80cb0294a50404f806600f430a80170326100403f40178c3e00cc01e8abf008a088c3a08615063601e40359159002e037c07e819f009e019420540fd81fa375a0cfd37722b216b41fe8a57011a53840cf958881bf45bc00bc07900d600f4111861f00662afc02285ad0e8216dc00b80df07f202020aad3eb04e103f66ce868f1b9d037e019803d1eb1005e2d6803d07f200f4111861f00662afc02287410dde5394035863b0e9a0964377827b03ba1c2400b91ec80f300f403c81f503b21854111831b0c3e00cc55f80450c7616b42c087410eaa1d4c076805322de030410980df0842063c3c087d90cc20de4181867f1759037e30a84e6818316b4044820280f300f42d683f9006600f430f8abf008a1cac11187530b5a185418d85810eaa014c14280df0e8203f404080790bd20aa406040fd806600f430f8abf008a1cac11187530b5a185418d85810eaa014c142874101da539406f863b0f7e4ea421080fd055246340c88c350bb6323207ec63b0c3e2afc13d88a902a9037e30a803d04460c6c30f8033157e011431d85ad0b021d543a983fd011209d40298b2b01fa) (q (ReplayFast.packedGroup 6 0x15e019803d002e006442f804f0c2a168434c821d27f6433402b85fd0b7e187c55f84350c821d643a386bb252603e40c88f471cea478c23280810f1e019403c4081855612649a0407981161724860900b106201e2032c4350c821d6430f8abf2256137202bc0170b42185421a86410d32019434b9372809f005c2d08019043a4fec866885f0c3e00cc01e8abf0c2a013c36181910102113c3bf8335105e21ac8ea83490162241c3ea86a10826022c3a684cb00ae0d84af889df0c7e23742c440b186ba0cd422780170b421b0c9fd90cd0c3e00cc01e8abf0c2a1bf407087150162015c35d40e18f961d0489e966e8163005c2d086c310be4b1c04589df02962abc5618ab9156e2e742518ac8810300cc01e801710be168402786c30322020439580e1014b02c40c880a51cea20ec85c853f2185020600b85a1009e1b0c040885f006600f43ed8535018702c40528f46816313947aa40a5832239d453f8f548103005c2d08019043a013c9fd90cd0c3e00cc01e8abf0c2a1c0437e80810bda02c43c087790f7e1aec32084110832029433140b1802e1bf43808033007a217c2d086c3032208749fd90cd0c3e2afc30a8f1b0cc2104420e84210c82142c39586bb01c20294155849926821194055d1e31ce9029612892a9055e025c0fb4081809e005c37e87010b42006410e86c327f6433442f861f006600f455f85ff0b7e030c1558781093202043a086bb014a4ccc04e846326fa02b4058851c814b00cc01e801710be39d4019803d002e217c00c821d0b42013c361861f157e4fec38085ff0b7e030c3c082ab093202043e580ab03221cac0708615014a107449593d7049a0394a4487ed036e042c07e8f38814b00cc01e801710be006410e85a1009e1b0c30f8abf27f61c042ff85bf01861e04155849901021f2c05581910e56038486686fd0e821aec07280a48157022c4ef80ab029605a450d40a5807a0aac24c8017043a0292070d08721123b34838908b04020d2c03a40c3843a51bc954912b011644b2040c615002e168402786c300321c043208411010251f437e8033007a217c0c8821d27f6433430f8abf10d61f5c39482ab0ad21aec24c8f4701ca39d4052d3e12ad6118a02bc09d03bd013e019803d002e217c2d08019043a4fec866861f157e013c30285fd0b7e015c0c880c302aa02948dd80e110461c5c3c4919910120782070d1bb089e00f400b85a1043a181430a886b0b920aac02d921d0a5a133497f919929450296019803d002e217c00c821d0b42013c30280570322055406185fd0b7e4fec30a80e10f1202920aad0c91db620ec84940a5832213ec028805b02aa39d48f1846529461c64052840e82ab421c348903681c300cc01e88d51ebd030e51c856700f2030c6d787b100b61c5ca1281d325fe0aac354947280f3430476d82892125015e00b85a10e6e0062027c0170b42006410e93fb10be187c019803d157e18540278057069e2de43208411082a4d0c9c881e1038a139c2f6851d225a022c0d6912b07b2211405f4057802e00642d0805700cb1b4c10e9343235a480c14e829b0a3a09442f6866080af005c00c821d0b42185432084111e3621ac2f6829b00ae5744b7d40578536005c00c885f043a022c9a18d2f2e325bea027c5a1048a01a41cb4019802e217c01e80890032013c19184a4809f005c00c8057007a0fec2d086050436113c027803310be18540c8808102aa038202bc019089e185400b80570efe20bc19a8ceb009e217c0448033007a433430f8abf0e021bf4435808123aa01943a087cb0ae21aea032c44f002e1dfc78d85ef0b42217c963947d2be24ef40324057809e006400b8033007a217c044844f00ae3d7c0ad878500f213ec8cc819116f222ac070415b9e3617bc2e44057809e005c42f8089007a168402b971100f3005c42f8033007a01e41a7822d16f24d0c07f80e19d8a41c441d907c80af005c42f8089006600f402b85c91ebd015e00c844f002e185401e85a110d60a6c02b8eae8183167479a405785360aac22784150a5a125c8d64019802e217c0448033007a168430a801900ae10d434c86411ebe1724a1282ab0552010400b90cd0c3e00cc01e8abf0b42185421a86410eb21d1c37886bb261a03040e48699284a0aac1fd84990bf6196c99e801b229613c40f44057809e00cc01e8f3900ae03840aac01710be022401e815503aa22aa0aac017042a00cc01e804f10be064404485a10c2a4c4c27385f115fd041e1568251065102ae742814b173a2b04149904680af02ac02b8019009e005c019803d219a168430f8abf01c208543a0861511522de4452917305560ab420984212626027402083fe81c30064060c0170b4200f4b884057806600f400b885f0032022402b40ab806600f400b885f009e3ce400c80890b42534427d8f5f0faa2de407f81d52e2101960a586ca8033005c2d086150032086c10a85ef09ce10443209373002e168430a8033007a217c044804f00f2006410a85ef09ce104432081d50bf20d3c79c86610cce348a00cc033007a005c42f8089009e1bbc86685a10c3e2afc1fd85ff0b7e019436980190d321d1c949937326861aec14f829b29421264a1288a904a2118c27880c111563d1200cc0650da600cc01e801710be022402786ef219a187c55f834f1e7203843a087cb0d76) (ReplayFast.packedGroup 6 0x22d2054c1a50362066403cc12300f1029600c803d00be016c990803b0b56076c51c8567017e0294b3a8260814b06940d5943280bf016c990803b002e006401e95ab0c8616ac052936b247a564c0ec805f016d029601d81a50356455498b83ef1306579c05a405b802e006401e915122ae0224052805b062102960449669014a01fc02a8bb5033a048c193405b80b6022401e801922ae455400b825522a259a42d681db262e02a42018c4d161a2d0432a9106815301fc4018055176a06bc21f96ff064d01e67f7869f0d160c9a02dc03d0032455c00b8019007a4544b349155011256841398f351e46015418089e5024100f600b803d0dde1bc446a8de91c0619d4703403d8032005c01e8079010a016c05481c903aa086410980c90ace0844068837b2581032610981c90102005c01d805d25860fa4baa86410832136a054c017010a159c990803b01ca136406481cf01c2260c05488ac81c3138420740c98ace0844a51914705e9016e00b803d00f20214990804304aa00640b981d10c7a18d42cc85ab03ae076c51c85670f62016c5878b2f15da03245ba405b8ace084401d825500b61084013898301ca019c16f83dd004603441bd8843036d034632b916c80b700ec068805b01a60aa498b80b787de260caf380b681a722cc8b6806d0811034601d9518810b4514040914f231e00ec0f083af0e061c2c1f786a90fd501e601e8019011201e40ea8c2914ae02fc07f834322d901e6044801700f2021427d8311014b3cd4a9c90ee810b005c30f8093010a026e3c8878b05361a943824093aa7a4822042d18f008d0206208841e80f300f404480170032187c2d681db017e019607f878d008f100c00f403d8032005cad586430b3216ac01e803b008e445c8fd81d907de22bc0b540478e0628e42b387b11e6a095406c8c8304ca31aa01ec6430b56006404480bf007a47ec0ec84fb128500f632180890b5600f438184fa807b022400b8f3504aa09ca00cc2452106006401e86ad0dde1bc40328435028213fc0238359035e5812032cd01048a190c2d685810c3e00cc07680f71ac9011e12286430b5a0fe400b913906b623540ec8c4d1f0100f600c8d01048a00cc01e839901c6011cb16805781260dba02ac1a503520a2a023c03d073a0914680801900660e6495486430b5a03ea01ec2450c8600f40ec83e48083069c177403d848a340400c822b0067190c00b91390b5616b41fe808904ea2d140198b2b172a59a40688047162a00d487640338f660e4200ccd01048a190c2d695ab0032352c0f1803b08050066122816d002e00cc12286430b564d7421585990b5a56ac51c8567003200ec115911717e2102a019c2450c8e106432185990b5a56ac00b8a390ace006401d822b222e59dc20540198112100c59e4017807a187c0198abf002e433430a80412412341436e80650f52005c30a80411a0a482400c803d0c3e00cc55f90cd00aa113c98e847902a9015600b8615008234140329209007a187c0198abf219a01543a0941080ab005c42f804126de00cc30a8d05007a48248e780192d4a557c044827f0c4e0eac0be8a390ace1c6c5ac807f2e36550c7a290cf116a06840ca80548083006400b85a10c2a015c2f1932307560104b4c84a5074e00743974041807a187c0198abf00ae185400b85a1086a19043ac8747219a191403286bb0bc60064991915502fa4c742108079043a48ac1558041012e0ffa03cc615002e168402b84350c8a0064991864102fa4c74210803d0c3e00cc55f87590e8e433403286bb2526178c42f822d00f2119404083a71f420a7c9c894a109320a6203fc1eb16ba1e7c5ac4057802e185403f844f00323664019803d0c3e2afc2d0931d0efe02148d783a705a60b3416a90812722015a042c77f0c2a113c6758d99219a16840988245072e12a413b841501c20eb40f2943f2532123404d815f0a5606bc069407f810a006400b885f0b42029401e803300fd05f61bb942482f71c944964175ac3e41aa0a4d7690a19048e091814882030654080416daede0afa0add145081905563788822826316840e14109af060ea2083c6f503fd03f6169817481f3112c4f640e1859a2dda060c3c725f102c603681308157152cbc540a58c2a0914361874926260422042c017006600f442f839700ff02947a3407981563d1a02bc3fb25f647dcb664019802e433430f8033007a2afc30a80192412341436e805708ea1d1c35d80658562041a02bc0170c2a006468292090dba217c9b78089006600f413f8431077a43342d085d10c3e2afc32680570a0a113c25885b919d645cc04288fb11ee163423c941106be2234411870d240e1dc448f4057802e0064904885f26de0224019803d0862433430f8abf00ae142c0328215020e5042032c033007a005c904843100ae142c86685a10c3e2afc9fd941080af005c30a8d05077a16842e8861f0c9a189c51c85670e1a1c5c5978b5d16aa09e41b283db0b1a013e41f88d28033005c86685a110be187c019803d157e185400c821d27f6013c21a869901f219040c887590e8e4a4c35d8057089e12949c188a5003a07849a185fd0b7e01943c48f4700f2478c0b68edb1d663a2c1c482e3140101e6232807f2485019600b85a1003218540278057094a1a6410e801d03c24d0c227885f10d65a6404585c90181))) (q (ReplayFast.packedGroup 6 0x3c8c993813b0eb21d1c00b91b900ca366cb5280850542455c02793a529ca58a4188857f2fe608b482b96ab1d75019638185c8808f3bec88096ab216d011600b8005237202242e486ef0c6e168400f80610b2a124c04c827909ea29ec4c98044803f02240028017012601fc122863f003e48242b38e0525fe28e44868078803f005c0238089002e46e4019822d002e1cac36987650e3a1c6cb8d801f2abe025a00fcf4900ca3e9c77290e1003e57bc7e24097802e02248dc86910612037a03fc093002e095404480050b42005c8dc8567147201a403f82688127022400b80052372025c11682452c9e18fc31d809b2412024c2b392ff00fe28e438e871b16aa2d64591971b0bbe5e8a04dc017011246e4023809b1b36455c1888f2f095602a40bc409bab02172204bc017011200148dc8047012e366c019409782b61722042c13b247e025c23b8f9f017101e6228842c80cb3cec1618e7700ca01c43f68079046a0f4a03ccfc1299a14ec7b14065805200b4726404d809a06a40ce81b1020a1a7c027cac70f3e2b2a026c07f03320694082869f11f21edc3d28c2680870a1cb0180b301765bfc17b845b055a539200fd0e10a7643a200cc5671b5d001600285a1009a48cc027805f000a013c79a83971e8a168402684350c82109ca68801704aa091c1168081007e0064044801f00861194032867d1ed5019677d91e3216d007e213801f0436075407f872502521daa027c017000a168402684350c821c7c21394d1048e08b4040804f00320154030c73f1e4d013e027804308ca0184348867b1dca478c84e406180c219e481c91e31d69018682191e31d7d013e044825509f6013c00f85f9014d013e794867920863afcb559068809b0014a68801704aa091c2d085d10c3e01341de936f1a0a159c0448a390e3e2c3c5ad8b5516ba1c3c2c68799009e2552026c00529a2005c123822d072e0134a688017048e08b42d08081072e006402380610d2219ec79d8ee521c2427491690e880c30224791825d00c219e475f9063245a41a2030c2552b8e40ec3988b10809b013402fc0a51ebd013602680558d2219ec7b4404d9e46097401a9049206e3acc916904a808f3cd47b5803d8cfa3e1a00fcae9243602ba00cc3f50076517c10e8067210203acacf9110800b001400c813f26ed006600284350032005c00f85ad2412024c23a83d10c824d7438f82a111aa3cd46f4867d1c0d007e00f8005086a0064150804100863eb40788017007a02fcb34819a808310d421380ca807b006400f80172cd200148a8803d045a0104026804700b501368aa8435007659d41d382ab00aa01840d081af009a13f427f92f122e210741f7405583ae0724040864109c25d54b3b404788061b3a020c43501e2022420e8427098e131401d864103c6539201ed155002e568421a95ab0c86420c3238599262e03c430c803d0086041c1f7803b22ae01041398f34808713e40d48500808301541808040803f010c05f801f0032010c7a2800500be011c7a2801700f201940ed81d506223e02032c0170c3e019203cc43502e6187c3278647007a236202fc04300323d140028089008f011c116805b9ed61b2477b90ff2d5642c2023c03b086a56ac321864703c616ac215803d26ba09ac0624043800a007c21a801711aa193c38f86410b0208b405480b727ee1f7484c40419b3e3cea00fc0170c3e463c04d8041228a007c11780888083005c04d80850112463c30f8046807b1864178837b2b1e1c92002c005007a45640d29376807b005c0029669007a006402180410ace01fc05f4053a4ce59d2020c043002e2e5404985ab0c8608b40f68041006a09740bc86770d1a43c2021c1b1011206640d29151002e59a403c805a8067159c03f4005807a006400b803308724ddca708dd9048e193c32380f3024a190c30c82f50b0216b42d5825507fa010c6d785150206031400281d9189a43ba019c03d0032005c019805f0142014c2d684310c821c7c46a80bf818e029601a8f6a80a708b40f6801709f6014c01a8f351cba43c487787e51dcd028605280a0816f19cc346905a81531a44364867920d90286049918f002e187c050878d003f08bc1fe801e814b463c00b84510c7a18d42d587050536034c050c0ff0081017e019803d0032005c02f87910e3e1e2c154829b0d4a1c842e68705014216b442a40a1811208b400b84510c3e016c51884090c7a0284630805d18210286020818701ee05e202fc089007a017c044803d0126451411740419e7600d40a84033807a056c019804100a713ec02d4041807a0064019815b0c8616b42c080170c3e014c02081d9018a1e3402f4041807a0064019815b002e190c89c85ab0b3216b40b9861f01421e4498c83832a9a016c07286ed008206dc29a80c301ee1a7c526892904b63cba029c05301ee3cea050c03d0066056c02fc8d500b7187c06380f71ed500f600c8173002e187c01e843922b24ddca7082470c9e191c0d281250c861c942d582550086235428a8f35018a076451c891301b212d2021d1c101423d147918d31034500f600c803d00b600ec02f80a5008659d451c8567074e02fc1558371015207546e940a980c201346e940438102455400b8255264200ec8a89669008648ac07e82ab25860fa49a69116808706c405f81a5008628e447a80a909b2) (q (ReplayFast.packedGroup 6 0x2405c80be8183169c96940bf8cfa0fc42d383cf00b63e0a05ec0bd001202e402784410d1e3bd425f8e68817b002429f804e81731a2400440b782564ccc30040278076116c22b8d19004d02d62b28141074201b4a429529037900260048f66814b260ca6f80b8811f047ca73829080db15943ab820e8013002402bc6831ec9002602b800907e2530c02d809a8013015c052804f2e963d5421985a724a611940368e2500123ceca3388592442029c7b0406d8b4e5d2c0368433011e42e40f780db19c23cec1c39284811f10cc929846528ce122442c885d244221e46708f3b011e4034053c4b90a6e1cd4271408f81b6150c259406d8866494c8e784651caa0ecc22284892e9638dc2a185691cb612e4053405780da0fc433880571ed101b604780a5009e01b405a8ed507661114a3388592e962dc476e40b58b4e48cc02780a5011e01b488787f3103a1fb489487f50fbe08fc05a90c11b9a373c85c817f09720a4479d8139050e0e8405b889f219a161c7de81152bd65a54b8b40b78fe620741488f3b0c160a1c6e78dcd0fea1f7c3fb823f044e21a41278011217e514486682e10b0e0d547de872b2bd502d642b9467009d01b62d38e131caa01b49198e5a80db08fc6868d0f097214dc05a87ed10f601d414881151e7638c4143806d012a161cb029587038e5a8c07381f303c102d63059532811f0294027808f016a169cba585690a862d5431586210c5202dc25c80bf2f6602f476a40bf9c261e8c72a40bd8052533a05bcedd2172485472d40b59c6e3a840f7942b221d029605280af918a026a052c0a523660fdc052804f015e530c26b85690a6e473c0548cd8815f49847b040a989123d52053d45919d902961fb85a7043a11aa050c8c51ed1026e3388f688133564c072979a812f492c6714093810601fe1fa978080f311fc23b850880d31194a428f4080cb08740728bfc80bf260cb48405b87e216f422693710eed015e2de844d0eee0fac6a586b90b46139a029c0352095013e796804f1ef1014606091f0809f1a247b1401f811a4d7a00dc3eb09cd0036218958d018251d2002c005002e006c7b14005800a007c0298057009e0144006805582664dda006cf3b0a92005ca09822d00aa1dbc224867b1f3a2d4c087814f2cc600344434055a0b61fe47e240518f2a0142027c05500ae014c2a4801f000a1e54027876f00b6017c79d83ab0b16019433d8eb5045a1e542c583ab099207e400b807880cb10d43ca80170c9e321c33d887080bf07e4b24405b803e0014029805700aa013c30784490ede0ec42a4805b0cf63e72027c5490f2a005c82d8de31bca3b941c680651f8a017c027806880f3334438f91b9078901a621a80170c9e01a479d83ab0476321a02fc01720b601947e2838d1bca378c2a4879500f2013e11694890fe6202c027805f1e7501e61c6879500d23cec1d581190476320c5d884f50f323212034c4350ebe0f5c09a95310c862a04370935c80cb58348ce94b080bf576cafa405b897a053c289405780a6152400f80050f2a005c2b580571e760e2c1d5805b0e62333c8dc8cd10ede3da202dd0e10cf6414a02bd7a100aa014c00f801d0ce639dc1d88f611eca046c1cb872b2e75015600f8f4880a7001400f8f1680a315b421a8248809f15b4b24404d802e3d42023c0171e65010e0968ac080674ec4acc4005806619ec0024033803a007e33c80170d223cca00ec0171ed1006e33c8f7a803300b4ae740059aa21e54bb38019000a007c00d821d1ed600d47af83f517fa480c840401b8032001400d875f044a00cc00f401b8032007c00d8043044a011c9b7801c808f3dac02d8035043a54047af4043802e09541228f351472159c12f401b8032007c00280e50036010c10e8bfd00bd010e112803380b6007699080be8037039402780428033007c00b80052372006400d80e5003a1d1c3af8759027648fc01986bb29ca071cb1486e309e24ab4397891480670a842e4401d800a007c00c801b002e46e4019401b8036007410e8a7b2686062a00ed18703f9006e2d0863b238246fc8c780528033007c00c821d008d006600c801d0276007c072923f000a1d643af8747086a005c8dc801b036245541508a9b26ba539435d93cd2d9a595c7d082ab00aa4204028804c80ab2a6c07285cd0076013646796a28037006400e813b003e039491f80050eb210d400b91b91b5e13c427780b50036011c2d093fb17fa4d742fa401d8276007c072923f000a1d643a386ef26ba539435d9657017a4d0c00e4047802e011605480b71ec90076377801f000a005c02385a100d2078431b801d038e011499840478eb21c0a00cc01f000a005c00c81b1034a06ac023804f00aa087410296a52372013202ad155002e011c02a85a117fa17f4b66826d0b9d01568dd96a5002e46e402a96cd2332013638d80a9009901562d685ab090658bca39404f8356069414387a1282e015c1cc80bb0b5a55fa023cd9b0f82011a00cc01f002e00148dc80e500860064023c6d30eca29ec3819343043616849b791472945010e09c82450e92010c3d0404588a2480c5fe401f800a005c00f875f264e011479a82251ed619f40234045802e015400f80050eb21d7c3a38089009e011404282a126ba1aec2ca8060808b0014044801f009e168400b91b90b920114034404f8ebe) (ReplayFast.packedGroup 6 0xfe437192fb08ca1a8c00a8039006e206c95d91b7056a21ec0d98867029a24ac33785110912414202fc083026e0394977807a8013000c0048e6e8033588c759400980be013c0688009000601b40638019017202f4065912318463bfa065c68123de390205ec6c507e2229a05cc53f0882038c71a40198a7e110400c80b9296621b493f96c51c7252c40428e1a81733f642298a7f10da18ac165401980323caa036c04f00060024068805f00da14fc04580c7276a0fccb9840b5806a4984052406d8882022c063806d018e051c04788c52c8202140b480d9029e0434556408f8d021aaa036c66f0d02032c79788c52aee410a02fc0031cde02e404780090006354479a805f00da521436b8757074215943eb92550282022405e80b503725b0c17382eb274a1c0423b879326224e2466e917a80bf02e404780d1009e002400180e10882017c0758e3c80bf354404485390882017c01486c507e2523c4c4890110da188ca32405f8272342c3408e4107e219bc722844d0b4616f41f5805f22fe039a070c0191c7a40ec01496ab291e08b4436884d02723fc200cc0191e4902e6068800301c2023c02780d1000602e2075c53f01c700a4be2408f809e034400480031e6a038c047962281c7013c0018f350012034404780e1806a3aca047cd51011e15941d087570fae495402b806d290a038436b814101ca06dc1c180e327c6033ca2f40e3aa761c24b7f899281c3521401a8465088211f4a299036814b1a04826408f811e039409c80c72f36029406fc8c5038103663378fa4814b00ec1f98287042602941f4910d07da104498b927a811f023c792868100320362047c035088240dcabb904880af104420e8ae08013000c0278057011e002479480df01c200d4759868123de3aea070c0b923de08e4220853f0d025f4472040b9847200d405c8e3a81bf3ac471c82390171023e7948009011e4ed406340d38de60fb2063c0351e4d023e7948035206e1a0481f88c52f95002604780d3018e3adc7588009006a3acc1f884b908820224a31886d12024f1a004c03500123aca063c08f01be08e479180c7017238f206fc0d3011e17447918035018e412406cc66f0195034e04796191e46031cb42408f9d6a08e47919053097214dc04740d180063ca2063c239018d032e82f88c520c5031e25c8539011d015e02780031e5239bc11c96aa8013231432540038012000c02b8f4e817b05042b28757074206e4b6187d7070605c2053d0cd029101a695d96c080af1a2405e80038006013c02b80c701a238a4034808d1e3a029c8a98e7e814f527c436884d29ba11942a38441224629fc785823b019501a602b80c701a238a40158d711f0a35b402784410762000c034868f2a2e029c785853f08a612f44368861109a53741e1847108d21842034c4411cfe14fcb5580691f2d03460638057017f00d47ad868f017e3df2065d5d31e8101a611d8068819317cca1d40c78d12015e02b8f66810b132409a80c72b1d015e001804f010a015c04691531c4a00ac78b808d1cee08fc03987f31016032492d8f04819339dc264958f01923c5c79d9277070e04640978ab8819304d4063d3bd2b4a581202bc04f0006021478b805702d2054c78280c72a2e033479d40c79e2e022c73b823f005a01cc08687f3155a202c0a38f3b0143150cb08405783f6022c02b812f014102a610e8bfc81435d74264821d2402335c9de816f0566500a042cf6b00ae02841d88003009e1594712808500d610dc09f95171e76029c3058f05097a02a47aa80c71ed2112496e8dea818f43342de844d018e4adc27384c51135031e6b28d6100f25062054c44527910216712802b1aca35842b280891cee08fc03991e30fda119442b9467027653247aa92b128321d3c3a188950b2a19c494986bb1ed202149a085bd22fe20cc0dc40a7827e10dc2b284c9216902867b580a7000601f40278e770ce2028411f821d005a01cc3f688570aca3d547b480a9088a1f748f183d50b0211942d9813b29924ac4a0c971c814f000c03e8e77117e3d92001c009014e000c7a740c5a11e1a3c85688c52a21000e0538f71014e013c06284410192031c02780c50882029c0048f1d289611b4001802d180e4b8473f810b023a3c2c3758f40818f013c0628441014e031c064d5591c51031e02780c5014e0024063808329e63d042368c0709b2045c78540c7814e013c06284412aee39fa062cf67014f1a240048f491ec2029c062804f018e023478b80c905f21cd4afb811d0c5a054a064d6311e75031e02784b9014e03147128f6b0056182c11986831eca5ed47aa93db08da14dc429884b28ae21fc3ef93b102161cac39a8f691e76090c1d0950306ae105c170924722b9017e1f38ce900bd029e00480a71e9102be341867121ba231487040a7814e1a0c0578f64814f3d847aa804f09720ec40628445014e3c5c29e80c71e76090c2b480a908da0a1c0a180a51926188c3158862818f3c5c29e84b9047a1cd42f5811d070e57dc440814d02a620f419282e12bf1029e02784b9018a020ca798f3b0e6a11b429b80a710fe4d6443d40c58d1239dc7b08865017b00247a440b99ab247fa004c0bd01720024061c0351eb502fe4628602817b02f405c8009017e0fc4a61805b0c05006e2de801a817b02f497380bf801202e424240bd817a)))) (q (q (ReplayFast.packedGroup 6 0x1d5c02b93e3258e05d204dc035003203942b18139074206dc0b0815f2d8e026c6a8844b27c60394673962d0a35016679884d701ca158c09c83a1036e05840af96c71aa2031c225805927c6241cb0f409981023cc404c80330102008c79a80350032039411c809b0152339a04dc035209216c4b33409981023cc4040803300464ff43d68e6f1e4608e403a87f3103a152c41d88111f31020601180330136020404c80350d12436401d867d0d1e44244489104813303942b18139074206dc0b0815f2d8e281c34480c3012700ec22583f32f364f8c1f4852528710206011803501021a2404e40818046026c01980810d12158c1d096c70126039409c81b702c2281c0af844b27c602643ab92c72c3902662b196c701ca06dc0b08a0702be112c9f1880e812700d404940818066026c011808109ae03942b18139074206dc0b0815f2d8e281c061844b00b2026204dc09b0046020401a809da1b21a3c88288c52931026e011809b006602046f080e5018600ec22583f323a65e6c1f481e3092202dcac9958d082a549410f961c8137026c01197890046020401a809d2c2a3b6204ec035047620ec062409b804600cc040803501260394054848481334f8c483961c8127431c2d8867d21ad020634480239ed600cc011807d8ac6020c8b080e5026e257c208841523fa06f40da952507465e7496f402380463ca201bc3f528be00dc96140778b7617bc065405381aa02a2011c0231ced00b622591d301325632011c053006600b408580232aca130c79d93670135008e01680530066008c87181150125008e05a810b0ac61d541d087d70fb61dec3c1802326de02e40644023816a1d542b183a10fae1e0c3ed810b12ee5fb40118059889603940db815f27c654ec05d86d72865008e3aa856307421f5c3c187db021625dcbf6801700ee5614267815d00da0564010809d2d4e095490e912b00b2008ca2e80810bce44e203bcf05022a3d82016c053006600b47b5805d89861b92016cf6b006600b402987550ac60e843eb87830ef61f6c00b80e527fa04e403e81b70a4a149c02e807726de0326a9d8c1a80bb00ec1f483ef00ba549c49740779e923d848f08f54806f124424585bb0b8246dc13e8cc4805b00cc79d8053002e03949fe802d086200dc22591d32f36564cac640379e763c1400e8f61019208ec01b402d9e9208ec3be802d00ee1fd43ef80171bd620ec87040cba36e1e0c20940c9888e3d52029c0531e5102f621792d7293502e62b1815d01ca5a9a05bc0e5015d014e0298e76816b4ff434f40af918a1dfc01d856307e65e6c88683eb287212448db409b8226024e9fe8fc680a73dac7b38053013501b60ae81270371014e0198563089e17743bf805300da378486f884906165a6426185b10916024c84d979d01d20f7c32f842b082e541c60690352d6d024e1f988bd043203a2036c053006601b404983a1258e1d5c05740938066014c03688c5047e4b242b185dd1e7635847b08f051eca2124b4c811302be01847a483f32c5a03a2036c5b11ec101862c293ac80a700cc7b3805307424b1c395823f25923c1425d811500c23d24036807480fb0394a7a406d8c161fd43f9889d103a18c427486830b0211947b283f7079d0186236882480a73cec39a84d725921a7c11f844f1e0a12ec125817b0c160b8c400888301ca06045b64039a49621aa019c0091bb200ca01bc60f049e0d8a019c03300124c9c0048033007201849908053001200cc00b9321113e00e4030936f006e01b433a905080db00d401c4037a0da417c826853f006d01869b7801726421a3c01a867d21a500e60048033264e0024019803920aa414c25c853720aa005c82d844926de415c9909047076612249b2885910ba19444304039801200cc00e936f0cee3d92019c033007239ba01bc489080e00da01cc033001200e40198e7680bf3aec33a8ebe8073005c33e8e80806f0ecc25c946510b2221c1ea86530a1d00ce004861f0066012401c80371e6a15942b980170082005c02f84410411017eb848208807300cc0048017006e00e402f9069207a572482e405f9e4a03940168441006a512c0549048807300dc0198009002e00e4834867520c900e601b80330012005c01c8041a07e19d482140398882005c799802d289619d482f40378066002400b80370cfa3dea01bc0330012005c01b80390cfa17442c74039802e19f43194037ad5a00ce0048f6b1e5200cc2b284350ea65fb47a48d61008208c4b5b4033802e00dc7b08f4900663d8a01bd0e121d242742368537176613647e2401580d602da004c00900063cc2004c009006e005400180391e520b949da80b48073000c00a80d1006e031c01c80bc809f0fc479740398d02037c797403780063c9402780030012005401b8f291e1e3cac1d88441293e21b40fd967b1dfd00de027800300c23ca4792866f0d023ccc79788c5006d005600180091e520054030803907e2530c02d81c080731b147944015809e000c79a8009002a3c9479480610072017c7948441291a11041d8886d109a53742328f2b0aca032202fce3d0a7e342c1d8844108a621b444a967b1c5d00e6b3f8f24806f1104aac8e1e802b013c00180091e52020ca79801501261b1200ac07d1e563cd479187350a7212e403e808308823544975813701ca017c208841700f6) (q (ReplayFast.packedGroup 6 0x140368033007e002202dc035014a413a01fc13f086e15946a884c32f223034054805b089605d4a92806b098610dc225840923e601e42bd857904aa03e494c803f2ca900ce3ca8005001200140368d51006602bc01cc30b08ae130c2b2844f23e61dfc424969900fa1d3c01c407d88ae4b243bf844f258e1f4c1d186d72496148a019c06d0112354403e80328157113c24585bd251d01f6424815f0aca17743bf9699089e564409d8417105e039cb46403380da0014b59805b0e861d3c2b28d512b22105c8fe803302e9016e01a805a80674e6c2ca86ba800b004c01980d500da001417280171aa204fc2b283e105b23cba002c017006603640368013077a39bc06980051e6900ce03e801300da00cc172409b828a1964a0940338986005c09f979126ce11940198f3529ba213ca6d407d802e3ccc03680131cde2f3c6c1406d81be01b4009809b011a3cac055829300fa114c43680e5005621341e1807d07623c3c0718efe81cb01ac095950900f610540c140ab806a02ac78785531e4e3ccc79880cb0d023cbc2de802e81c748842a984bb02224f9ca278f308157193405540df9e56037c009802b00fa512a070cf2d041a3cca06fc01301be00ac0559559080a3cc43b3854b10fe1a1439587351e6a251c96340df802e004c055c02b0066512a036c06d002639bc795802b290e0daa03ec4411e5901b6055806d1e6a004c01583bd00fa3adc75c846d27a200142eb407d8156004c015807d20ba523cb55886d109a0f0c06f862b20c1037e00980ab00da035606a8f3480fb02ac00980df2cba01f206fc013005602ac00b80d9289502ae737806d129e3cd400980ab01be1a1483040df80da3cd400b867920c502ae0159559080a02ac00b8f310ece1cb443f40d98886110483440ab88864ff492b81151f4901b6036809b8026005c019802b0ed101b602080c7002602242b1809b074201b47958e6f1dfe1d9c08a91e881373c8c009802b0136418475e811f0155026e9fe8013011231fc1de8f230cde3ccc3bf824b0896158c21d8d5111d61a0404d88b10b7a177416492f725b2198432f83a30c5e4714245924b2d720c0206ac3bd0009034e3a982090a6a114c67a8a7e81a30b8c11b97168197113c2258f5c815310dc09f91352f221584261806b089e47cc28380a912b5032635d924b111d019630580648177573c7bc402fa7b64ae405d8f8f005e53fa062c02b015502ee0158874816f2ca439e40a9886e01ac212861b089a04fcbc88561226a265c283848b0615004e0098f2480b702a4828404f885e1302009cd51006a013c05d8f27016e10bc448877707e2004c37a83cb1ade016a05dc04f1e6619bc79885f71e6600d47938d551aa2167c1e4847b2646360a027c04f1e55026e1a68725256d025e04d8096817319d47ac40b58d023dfa04ec6f501a5013e02780b51c72005c7218d0b1aa200d471d844d013a1a143408f351c821dfc2de85a30cbd027604e8e42816b013c722849d009e38e401a8e3b1c8a359c33a8e40815319bc827404f809e031a032c111097608dc032404f809e3c9204bcc8f0b5e120404b941080fb55c405a404f9aa2013c05480171e621a0403e8f2e816f005c3628f3081533ccc3998d670bed017e33c8008809f35440278017089a3cc46aa86851e6a1a0479785bd0b46197c3bf8008809f02bc737804f1ace00cca0483ba809f022402f801701523cc479686851e6a152c2b18681009e2cf205ac09d20cd017e02f80af83823cc2054c5051e620276342800880bf359c02f854b006616b4014931b1312047c791822d2626042414385ad287e078a04dc4792735019603285ea81333c3400b8f0a81273d74041c0171eb5020678e80171e3d01f61f8911f0b26530c219806b0eee016c239810680ef133c211406585c6059202bc237068900861218143050e58c441081e5004255ba020c795001100f62679420806f10bc606403388863cca011c4412e11007611990351afd006600e8023002e00643ca80650089007600e8023002e006401980350cf24142019cf29003b00643488019004619ec00e402380663cc40118685003100ce01186910031008e7948f670d0e006600c802300663cd40419161087255ea019c03300fa0062016c68f0d123df200cc023003200b400b803d1e6900b601180330032005c01b802d077a015c01a90510cea210201bc0570046006430f8049002e00cc063803700be01dc5e7804080ef3ccc2218675207e55dc82f402d886200b201bc03b0896078c2b1803680af015c01d80330896078c01180190c3e012400b80e500b20fd4a2f8bfd146a4b0c248848b042e01dc89240598cfa1ce202bc0230032005c01a867d1eb90066011803301ca020479a8d5100ae48d400c90611b4200d4824803b08960fcc8e9979b015e0fa4ac984912b1a1054a9293e32d090066011803300ae020479a801901ca158c1d08139036e05840af96c71aa2024c063401980ae02046a88f350066039401180191b5200d4827803b08960fcc8e9979b015e0fa4ac984912b1a1054a92962c80330204019802300ae3cd49fe87ad01ca00d400c80351e46354411c80750fe6207433780590076112c0f180af0e0e3e9202cc7071f35015e01980811e6a158c6a880e50046026409c83a12d8e06dc0af8161006a016404d9061209e) (ReplayFast.packedGroup 6 0x461188029089212e49ab9339002244ba054c433003d0296068805681470e1c39a83248133113c3bf8751013233f204fd517015100263438008806704741c38881110620f44068325006653c2040c4c9025e02549de8081156102761d58f91109101d604a812d18120534b708074813704ac04a833d065602cc08095f8813320bc8ea401d8496007457e4093870e466a047cbeb0e95020e267857480eb467c03a4077905e0ad202ac54f02560154bd0843900c604745e68569281a147c03b4013802607ea040d22f1faa02ca009c145086e545c261940d012a02c49be851f002501debd0807680ff036c2a7925080fb4c149744025888a0092036cdeb00c50146028958c800b011c0268005002a04fc036803f00b6008c5c180798cf6009a036c02300d319c4016400380061a4a033c0031f4d018e0018f3a80bf000c6b1405b8006359202cc0031e91014e0018f04809f000c7b4404d80063c5a025c0031ec501260018f64808f000c7b0403f8006358201cc0031abd00d60018f54805f000c712402d80063d9a013c0031ed5008e0018f28800b000c0028f64802b000c73b40058cee3ca2001c027004600b401c8559007e005400b861f000600147a88e81005e3dcc236803501265e847a1811d070e2a5c4068053031100e60168015002e187c0028e811bb20202011c023004f00540168005006a187c049803f00de00640134023805a005400b8e81005a005400b800527ca3d0c01780190c3e02042ac803900463dec2298873101a015403e4039802a187c0168017006a01ac6bc84350092032c02d402f805a011c00a402d805a01bc01f80050032022c03f804c805b00e4016802f0cfa005400b80e11e5500be016804b00721b64221867d0ab2114c4369221006a005430f8049000a3cac3b38f272c1e00bc77f402d809600b436c8015000a4f9401f804d07ea19f40b98f2d1e4607ec0a28eff02d22e1a026c0350cfa3c9a016c04b006a19f42618015086a187c0248e6f1aaa05dc0168f26809719f400280191e1d00e633e8038807f005400b86d50ba500e60018f2480670534af6402d889600fa00ac02d002a02fc002402f8076112c0f1806b0256503404a84cf277a058c034402d802a3cc2013c08b00fd004e21b84c900250056344808f000a031c46280ae802704cc27f4003800600b4002803b07e6004c037801901164e3411880268007000c00a80171e61004e01a8012805b00d400180150105004e00a80050032012c00180170c9a39fc0098092804f001401d83f3258a23fc57f81d707fe028c1e740158d12001400a8003118a1b1200dc147009d005634480c6802711348e985c300760fcc88688c500d610cc88f94c3020e009c23991712a46027a001c013002a00d400d93270005006e00d801321a1006e00292610005004e00293b50007000c009861f005a000c0098035000a4dbc05c40138026000c00ac0351eb9004e33780c30007000c002936f002600542819062802b001400d800280270014009803326de00bc15e8005002600cc9b7802f0cfa0cfa009c003000a0fcc218927b0b52165ca3a8465001a4dbc0178013009600ec04e808b007201340888014809b01646039068802b042c08e8a8d002a3ec201cc00500374dbc36a4003805e004c00d8039000641ba01cc05f002700bc00d80131f0600bc00d869b00270014017801301160032019c02f00363c72017c0190009006e00d866f000a4b9c05a401b800a00ec00986890c3e022c1da817480270fcc01d844b23a601ac88f94c32b26019c056845503a214c2002c01b000a1a24009401b803600cc016c0350125006e0028013007200bc01683f11c0a104420b867d00363e0a01cc0050026005c0178d6700b100be0028f4f000a00cc026400580f20c64002868900f20014001806d00f2001401c802f1f0600d4049804b0d1e3df46b986911f0a0c2c3bf80ab292e169437e8062805f3e0c01a8093010200bc7b8407dac220262017c553089a00bc2de802c807300e43448004807301e4002803900071a44001403980f20014036803501263e0c04d8f710ac211346b98de10d223e1401c884906161dfca42848b00f9026e015809b27fa02ea04dcf83006a024c0158099017612ec0158d731bc21a440168f850b7a1dfc2b192d9015611b42a586fd2e9221fa036c66f00f201b47144079802e01e471580338cfa00ca03cc07901360b9403c809b027e01b400280170d223e1c30f8049002e15941f0805880f301b403c80171d01026e03c809b00da5e840158017016d026e00b806d1ee601e400b809b011a3a0421c915f0216031204dc0172ab20adc01180c5022e4ff46c34079800a01e4118867d002e187c8ff927f10da026c040949f1ef62f3c34a409ba3c6119433e8435002e5aacac88f7a80f3001433e80170ec101b633e800480b7130c01fc09b081100ce70f8005800a00cc79a86851e6100ce0368033011a454c00287950012004c002803f08ca39bcaba8f30807f01b401f88490986157c22791f30efe0c2c0028033006a01e402d848b2906354403ec07d0e9e1d0c064407d89fa1f4c3eb82d70c5d01e61858849019e1dfc2af80792bfa1d5c0b383750fad01e6261855f089e47cc3bf830b1092354403c874f01563c9a03cc4fd0fa61f5c380862e807f001405740338f2a))) (q (ReplayFast.packedGroup 6 0xfc02d93db273e016404b80348017001c0178027002e00b4011800b006a01542de82948017002400a801b00724e7c02640098072002401780270002001c00b802d007e016c0a1801f082a105c208800b2746502c9de8023011a1a0c03d80e50092026c19c877f02c649bc03b400b80320164026800b0035007e000801e8033002400080a8801300bc0138007002e0104006803b09ae0064004814a803300f4024802100b2169c0178027000e005c0208019004600ec0858063005a006cad784650a9e036c049403d8046001c00b8683005900860178027000e005c010804d001a0102010c01b000e005c016802100c500ee0038017005a018c00d8039009a00ec01080588077018c01c804d023a00040038017005a008c046823d15624b6c1254039801a00de0038033802e00c6019802c805f001c012c01700c1002e9e780528007013c01280030015004601491ff00e2090400880628007013c0038005002a00340218047004a003402685d10036036c993805908062f3c554800320ed009600d804f000e001400a800d009a011c011802500b200bc016910f047e1fd43f887df0fd244dc7c7402f80b2008c5e78078804b013c0038049008e01449a9802c80330134006c001005e00fc01c805b00be00dc26b8505004a00540148023011208c403987f50fda1f7c894800d005a182c34380270ac64ff402981150976029403183a10062013c3bf8139037200640de8ab9159605340b0971701ce0d7c3ba80f503ce0a1c469809127722ad2006c03709ae0032012c03d005a008c01d8563004900ee011803d005a0094002804f0076105420b809880770014027806b08e600ec09e95028077001402792c900a61dfc01e802d004608cc227803709ae018c08b80570e6a0b8c91b8385263a346c41b4037808e0194011805d008e00ec016823f00ce521401b846523c60162033c05d005a000411f806f0112011c03193fd0276014c08988c680bb011c02e803b808e00ec032c015007a00fc002809f009d00ee01d802d00ca4ff40294065a46a0164ab28063046a158426181130f92209201dc03b0cda009a01dc0270076018601686870045010e0008086807b001401dc017009d001603780010076011c8a980050119008608e854f1791006e000802e800f135c003401980e2237c9aa40018036011c0118001002a00640268007002e00b404580090a9e014ca5d805907720152004c04d008e153c00380170012005408d808b004215a40214021802a008c016823f0236153c03a4009808e00540268023005a08fca8e87f3103a202c3fa883d0236018ca7880a3102200240a682e1007a014a00dc0190002022c00a804d0046006c0318387047604640108053008b04bc0408ab8804300640268001002a006c031811900460e1c04580ef00420164a2487f3101602840258045005a0144027801d813a0072022c0630046013408c94490fea1f7c00b8deb009d008600c80010036013400a806302324ed401a8a6f0096008c930847d00921a0c016801724220114013401b803200040458015009a0084029810d028e2374011805b007e08c4558801b00b2522412287f1005a213c0308049043a484c9d684650b022e3a00dc14708fa48cc2cd801b011e2b4a010c001002a008c02d803f099204d461193a5012a4ef402c82e1050608c4a4492a90fea160c3ef81bf287a514401040338c3e002401140258d0e009a010c04f002e00b2000c001008e0064009c04d004600fca8b8063028a4ddc016801300a61a1c01380cd0096157c34e8051009d000626b8007002e00b401180550046135c0038017005a08cc3058019009a153c462920b006a01642368067259e0efc0008581004a008402580630e6a0194b9e803300a5019e00c804d09ae001c00b802d24160164462803508da008c119860b0a9e016c01f8853109621443ef9533103a012cb07808300a50156341804880a319c4011403b89ae00c63268006802304346118052801b005c003400582e60012005c66b0059001e003800b0046013c03480230b6e4dbc0248677009d002e02380070046013c005804d001a014c034806704aa0152006c059009e001c005802300d2011c026854f08da583c44087df0046013cbd0806c801701640118047003200bc9ed884b001a002c029400da7fa4ec4025400b80b2011c9ed88530fbe04dc0348a8d00d9001e0118047009e0054003803501560164005808b009a0034008802f006201a2006c04f008e001c01a800b009a005401180530976003401686090fda5182006c04f008e008c00a8007006a02ac02c8053001a00bc018d36f0cee0122005c01500460064017800b001b111c1d984bb26ad001e00a8023008e02ac02c8007011601340068053002200bc01d83f300a2160c20883b529ed004604a811b0a9e036ca02807f0fe60e1c4058063030a04b40a687e0801b12ec008802f07e601440068411005a4dac11f86d1079d00462a780db280a1fc43f987e9103a4a0cb07804908ca0302003c0470156016400a8023009e006401780070017014c9fe80110095001e0b9805f0072001c0248d6700d1001e0148d430fe620743f887e90fda44a408a82072506211c8eb80dd01ae0604003800b00624c2c1b48713105a0a5c40281571d1201f43068466815711b400a95a30045) (q (ReplayFast.packedGroup 4 0x5c016800d009a001c0238009002a008ca6a87f31016003c0298011021a157ca5c8026801f003c0058059003600040028003002e00b40158009002a008ca6a87f1109e450c0248007008e016c0534011802600040028003089e001c02384c30a5e14a4067800f028e002400a800d0046010c026805302ce04341bf83751566099455c400f8012005400080050006005c0168023047e0034021804d000e011c0318119070e011400e4009800a0034004400b80020014001844f001a001c023800f00164a82007c007008e11f400080050006005c01684c30c160034026801b002a004411c800f0fea009c44e855f0179004e000800500061dfc013800f800200140128002800b00642328031001e006c019804f000a0054014804b0892001c023847d027601641d883c11096004c9b384b726590066018800f000e011c39d8013804600cc03c804e801f001c023800f00c6004c04280528027003c03180ef0025003e019804f0096001400a801900a6013408c801b0052183c0074019800e011c0268033009e001400a81190086006c5ff812f22ea036c55140138066013c0028043009a00540258007008e014c0b4814f021a20e2005c007008e10dc00f4009800e004c0234007800e00dc005861d082e002400a801b00720134a0287f1109e) (ReplayFast.packedGroup 0 0xd800b00b200ac00080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40915 : (runProg 6 (evenMask 217) (s40915,get4 s40915 0) p40915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h82 h85 h88 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s40915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,Z7451,(R u1 Z3 1)⟩,⟨Z985,Z4470,Z985,Z985⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5154 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2697,Z6698,Z2697,Z2697⟩⟩,⟨⟨(R Z298 u66 66),Z3747,Z7719,(R Z298 u66 66)⟩,⟨(R u82 Z1344 82),Z4672,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u74 Z2163 74),(R Z5454 u36 36),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u56 Z2871 56),(R (R Z6899 u7 7) u71 71),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z665,(R (R Z4011 u8 8) u36 36),Z7848,Z665⟩,⟨Z1504,(R Z4805 u8 8),Z1504,Z1504⟩,⟨Z2380,(R (R Z5958 u7 7) u71 71),Z2380,Z2380⟩,⟨Z3096,(R (R Z7057 u7 7) u71 71),Z3096,Z3096⟩⟩,⟨⟨Z793,Z4204,Z793,Z793⟩,⟨(R u91 Z1597 91),Z5033,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,(R Z6262 u104 104),Z2541,Z2541⟩,⟨Z3246,(R (R Z7169 u7 7) u71 71),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,Z7481,(R u65 Z31 65)⟩,⟨(R Z1040 u88 88),(R Z4516 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1897 101),Z5182,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2754 56),(R (R Z6737 u7 7) u71 71),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u74 Z488 74),Z3826,Z7754,(R u74 Z488 74)⟩,⟨(R u91 Z1382 91),Z4732,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2227 44),Z5519,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2929 57),(R Z6938 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4048 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1520,(R Z4840 u8 8),Z1520,Z1520⟩,⟨Z2418,(R (R Z6029 u7 7) u71 71),Z2418,Z2418⟩,⟨(R u121 Z3143 121),(R (R Z7081 u7 7) u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z815,Z4272,Z815,Z815⟩,⟨Z1648,Z5082,Z1648,Z1648⟩,⟨(R u82 Z2580 82),(R Z6472 u88 88),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3270,(R Z7338 u88 88),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3614,(R Z7649 u88 88),(R Z139 u71 71)⟩,⟨Z1115,(R Z4564 u36 36),Z1115,Z1115⟩,⟨(R u37 Z1960 37),Z5354,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2800 u120 120),(R Z6825 u88 88),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3868,(R Z7775 u104 104),(R u91 Z541 91)⟩,⟨(R u27 Z1399 27),(R Z4761 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2296 37),(R Z5665 u36 36),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2948 57),(R Z6981 u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z713,Z4102,Z713,Z713⟩,⟨Z1539,(R (R Z4863 u8 8) u36 36),Z1539,Z1539⟩,⟨(R u44 Z2441 44),Z6084,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3186,(R (R Z7125 u7 7) u71 71),Z3186,Z3186⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4326,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5101,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2630,Z6556,Z2630,Z2630⟩,⟨Z3293,(R Z7372 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3663,(R Z7675 u88 88),(R Z188 u66 66)⟩,⟨Z1206,Z4620,Z1206,Z1206⟩,⟨(R u121 Z2109 121),Z5403,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2854 u120 120),Z6870,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u74 Z593 74),(R Z3980 u8 8),(R Z7806 u104 104),(R u74 Z593 74)⟩,⟨Z1447,(R Z4783 u8 8),Z1447,Z1447⟩,⟨Z2348,(R Z5774 u36 36),Z2348,Z2348⟩,⟨(R u121 Z2980 121),(R Z7012 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z760,(R Z4152 u36 36),Z760,Z760⟩,⟨(R u27 Z1558 27),(R Z4895 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2465,(R (R (R Z6138 u7 7) u71 71) u104 104),Z2465,Z2465⟩,⟨Z3205,(R (R (R Z7146 u7 7) u71 71) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4404,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1800,Z5125,Z1800,Z1800⟩,⟨(R u56 Z2660 56),(R Z6618 u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3339,(R Z7429 u88 88),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3470,Z7459,(R u1 Z10 1)⟩,⟨(R Z1011 u18 18),Z4480,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 Z1882 37),Z5162,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2703 37),(R (R Z6713 u7 7) u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),Z3754,Z7735,(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨(R u82 Z1351 82),Z4686,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u44 Z2175 44),(R Z5466 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u56 Z2875 56),Z6921,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z670,(R Z4018 u8 8),Z7852,Z670⟩,⟨Z1508,(R Z4814 u8 8),Z1508,Z1508⟩,⟨Z2389,(R Z5982 u88 88),Z2389,Z2389⟩,⟨(R Z3102 u108 108),(R (R Z7064 u7 7) u71 71),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z803 u8 8),Z4226,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1621,Z5064,Z1621,Z1621⟩,⟨Z2562,Z6286,Z2562,Z2562⟩,⟨Z3257,(R Z7295 u88 88),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,Z7485,(R u1 Z36 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4528,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1902 101),Z5192,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2764 56),(R (R Z6745 u7 7) u71 71),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u74 Z495 74),Z3830,Z7760,(R u74 Z495 74)⟩,⟨(R u91 Z1387 91),(R (R Z4741 u8 8) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2235 44),Z5587,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2933 121),Z6943,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z701,Z4060,Z701,Z701⟩,⟨Z1527,(R Z4848 u8 8),Z1527,Z1527⟩,⟨Z2429,Z6038,Z2429,Z2429⟩,⟨Z3155,(R (R (R (R Z7110 u7 7) u71 71) u88 88) u104 104),Z3155,Z3155⟩⟩,⟨⟨Z819,Z4286,Z819,Z819⟩,⟨Z1655,Z5087,Z1655,Z1655⟩,⟨Z2584,(R Z6484 u88 88),Z2584,Z2584⟩,⟨Z3274,Z7344,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3620,(R Z7654 u88 88),(R (R Z166 u8 8) u36 36)⟩,⟨Z1141,(R Z4578 u36 36),Z1141,Z1141⟩,⟨(R u37 Z1972 37),Z5371,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2804,Z6833,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z550 91),Z3876,Z7786,(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),(R Z4766 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2311 101),Z5691,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2952 57),Z6988,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z717,Z4116,Z717,Z717⟩,⟨Z1543,(R Z4869 u8 8),Z1543,Z1543⟩,⟨Z2445,Z6098,Z2445,Z2445⟩,⟨Z3193,(R (R (R Z7129 u7 7) u71 71) u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u82 Z910 82),Z4342,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1759,Z5106,Z1759,Z1759⟩,⟨Z2642,Z6564,Z2642,Z2642⟩,⟨Z3300,Z7383,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3670,(R Z7680 u88 88),(R Z193 u66 66)⟩,⟨(R u56 Z1214 56),Z4640,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u44 Z2119 44),Z5417,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2858,Z6878,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z605 74),(R Z3988 u8 8),(R Z7810 u104 104),(R u74 Z605 74)⟩,⟨Z1477,(R Z4788 u8 8),Z1477,Z1477⟩,⟨(R Z2354 u38 38),Z5793,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7022,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z772 u71 71),Z4160,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1565 27),(R Z4911 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6148 u7 7) u71 71),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3209,(R (R (R Z7150 u7 7) u71 71) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u27 Z941 27),Z4422,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1813,Z5131,Z1813,Z1813⟩,⟨Z2676,(R Z6628 u104 104),Z2676,Z2676⟩,⟨Z3353,Z7434,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3509,(R Z7464 u104 104),(R u1 Z17 1)⟩,⟨(R Z1015 u18 18),Z4490,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u101 Z1889 101),Z5171,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6722,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3778,Z7739,(R u1 Z417 1)⟩,⟨(R u27 Z1364 27),Z4700,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2214,Z5478,Z2214,Z2214⟩,⟨(R u56 Z2879 56),Z6927,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z675,(R Z4026 u8 8),Z675,Z675⟩,⟨Z1512,(R Z4824 u8 8),Z1512,Z1512⟩,⟨Z2404,Z6006,Z2404,Z2404⟩,⟨(R u57 Z3110 57),(R (R Z7071 u7 7) u71 71),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z807,Z4244,Z807,Z807⟩,⟨Z1629,Z5070,Z1629,Z1629⟩,⟨Z2568,Z6336,Z2568,Z2568⟩,⟨Z3262,Z7303,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R Z7637 u88 88),(R u1 Z91 1)⟩,⟨(R u21 Z1098 21),Z4542,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1937 101),Z5221,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2778 u38 38),(R Z6771 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z504 74),Z3854,Z7765,(R u74 Z504 74)⟩,⟨(R u91 Z1391 91),(R Z4753 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5601,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2939 121),(R Z6972 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z705,Z4080,Z705,Z705⟩,⟨Z1531,(R Z4853 u8 8),Z1531,Z1531⟩,⟨Z2433,(R Z6056 u88 88),Z2433,Z2433⟩,⟨Z3174,(R (R (R Z7115 u7 7) u71 71) u88 88),Z3174,Z3174⟩⟩,⟨⟨Z823,Z4296,Z823,Z823⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5091,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2588,Z6494,Z2588,Z2588⟩,⟨(R u56 Z3278 56),Z7351,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨Z174,Z3637,(R Z7658 u88 88),Z174⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z4588 u36 36),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R (R Z2009 u71 71) u104 104),Z5382,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u56 Z2808 56),Z6845,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3882,Z7791,(R u91 Z558 91)⟩,⟨(R u91 Z1424 91),(R Z4770 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z5737,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2956 57),Z6997,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z731,Z4128,Z731,Z731⟩,⟨Z1547,(R Z4880 u8 8),Z1547,Z1547⟩,⟨Z2449,(R (R (R Z6122 u7 7) u71 71) u88 88),Z2449,Z2449⟩,⟨Z3197,(R (R Z7135 u7 7) u71 71),Z3197,Z3197⟩⟩,⟨⟨(R u82 Z916 82),Z4362,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1763 u66 66),Z5110,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2647,Z6580,Z2647,Z2647⟩,⟨Z3309,Z7387,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3692,Z7688,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4652,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2131 44),(R Z5433 u36 36),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u56 Z2863 56),(R (R Z6890 u7 7) u71 71),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z621,(R Z3996 u8 8),(R Z7817 u104 104),Z621⟩,⟨(R Z1495 u85 85),(R Z4796 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2367,Z5850,Z2367,Z2367⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7027,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4172,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1580 91),Z4963,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2488,(R (R Z6159 u7 7) u71 71),Z2488,Z2488⟩,⟨Z3233,(R (R Z7160 u7 7) u71 71),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z967 91),Z4436,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1847,Z5137,Z1847,Z1847⟩,⟨Z2683,Z6663,Z2683,Z2683⟩,⟨Z3375,Z7441,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,Z7476,(R u65 Z27 65)⟩,⟨(R u82 Z1029 82),Z4504,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1893 101),Z5177,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2734 101),Z6727,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3786,(R Z7744 u104 104),(R u65 Z443 65)⟩,⟨(R u91 Z1378 91),Z4724,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2221 u108 108),Z5492,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u56 Z2885 56),Z6931,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z685,(R Z4040 u8 8),Z685,Z685⟩,⟨Z1516,(R Z4831 u8 8),Z1516,Z1516⟩,⟨Z2414,Z6016,Z2414,Z2414⟩,⟨(R u121 Z3136 121),(R (R Z7076 u7 7) u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z811,Z4256,Z811,Z811⟩,⟨Z1635,Z5077,Z1635,Z1635⟩,⟨(R u82 Z2574 82),(R Z6454 u88 88),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨(R u56 Z3266 56),(R Z7333 u88 88),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3599,(R (R Z7644 u88 88) u104 104),(R u65 Z117 65)⟩,⟨(R u21 Z1105 21),Z4550,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1941 101),Z5340,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2796,(R Z6819 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3861,(R Z7770 u104 104),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1395 27),(R Z4757 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2278 37),Z5636,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2944 121),(R Z6977 u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4094,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1535,(R (R Z4859 u8 8) u36 36),Z1535,Z1535⟩,⟨Z2437,Z6068,Z2437,Z2437⟩,⟨Z3180,(R (R Z7119 u7 7) u71 71),Z3180,Z3180⟩⟩,⟨⟨Z827,Z4316,Z827,Z827⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5096,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2621,Z6536,Z2621,Z2621⟩,⟨(R u56 Z3282 56),Z7359,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z184,Z3644,(R (R Z7664 u88 88) u104 104),Z184⟩,⟨(R (R Z1199 u71 71) u88 88),Z4600,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u121 Z2096 121),Z5394,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2824,Z6855,Z2824,Z2824⟩⟩,⟨⟨Z582,(R Z3974 u8 8),Z7795,Z582⟩,⟨(R u91 Z1428 91),(R Z4776 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2333,(R Z5761 u36 36),Z2333,Z2333⟩,⟨(R u121 Z2976 121),Z7006,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z751,Z4140,Z751,Z751⟩,⟨Z1551,(R Z4886 u8 8),Z1551,Z1551⟩,⟨(R u44 Z2453 44),(R (R Z6128 u7 7) u71 71),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3201,(R (R Z7141 u7 7) u71 71),Z3201,Z3201⟩⟩,⟨⟨(R u82 Z924 82),Z4380,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1788 u36 36),Z5115,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2652 56),Z6598,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨(R Z3315 u120 120),(R Z7424 u88 88),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨Z287,Z3729,Z7695,Z287⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4664,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u74 Z2152 74),(R Z5444 u36 36),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u56 Z2867 56),(R (R Z6895 u7 7) u71 71),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4004 u8 8),Z7837,(R Z643 u5 5)⟩,⟨Z1500,(R Z4800 u8 8),Z1500,Z1500⟩,⟨Z2376,Z5872,Z2376,Z2376⟩,⟨(R u44 Z3069 44),Z7034,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z783,Z4184,Z783,Z783⟩,⟨(R u91 Z1590 91),Z5021,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2519 121),(R (R Z6164 u7 7) u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3239,(R (R Z7164 u7 7) u71 71),Z3239,Z3239⟩⟩,⟨⟨(R u91 Z977 91),Z4452,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5149 u36 36),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2693,Z6677,Z2693,Z2693⟩,⟨Z3441,Z7447,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7452,(R u1 Z5 1)⟩,⟨Z989,Z4472,Z989,Z989⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5155 u36 36),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2698 u120 120),Z6700,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z390,Z3749,Z7721,Z390⟩,⟨(R u74 Z1345 74),Z4676,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2164 u108 108),Z5457,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u56 Z2872 56),(R (R Z6900 u7 7) u71 71),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z666,(R (R Z4012 u8 8) u36 36),Z7849,Z666⟩,⟨Z1505,(R Z4806 u8 8),Z1505,Z1505⟩,⟨Z2381,(R (R Z5960 u7 7) u71 71),Z2381,Z2381⟩,⟨(R Z3099 u108 108),(R (R Z7059 u7 7) u71 71),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z796,Z4210,Z796,Z796⟩,⟨(R u91 Z1598 91),Z5039,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2552,Z6270,Z2552,Z2552⟩,⟨Z3247,(R (R Z7170 u7 7) u71 71),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,Z7482,(R u65 Z32 65)⟩,⟨(R u21 Z1044 21),Z4520,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1898 101),Z5184,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2757 56),(R (R Z6738 u7 7) u71 71),(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨(R u74 Z489 74),Z3827,Z7755,(R u74 Z489 74)⟩,⟨(R u91 Z1383 91),(R Z4733 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2229 44),Z5530,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2930 121),Z6940,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4050,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1521,(R Z4842 u8 8),Z1521,Z1521⟩,⟨Z2421,(R (R Z6030 u7 7) u71 71),Z2421,Z2421⟩,⟨(R u121 Z3144 121),(R (R (R Z7107 u7 7) u71 71) u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z816,(R Z4276 u36 36),Z816,Z816⟩,⟨Z1651,Z5083,Z1651,Z1651⟩,⟨Z2581,(R Z6474 u88 88),Z2581,Z2581⟩,⟨Z3271,(R Z7339 u88 88),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z141,Z3615,(R Z7650 u88 88),Z141⟩,⟨(R u82 Z1138 82),(R Z4566 u36 36),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z1961 37),Z5356,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2801 u120 120),(R Z6826 u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3873,Z7782,(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),(R Z4762 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),(R Z5670 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2949 57),Z6982,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4104,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1540,(R (R Z4865 u8 8) u36 36),Z1540,Z1540⟩,⟨(R u44 Z2442 44),Z6086,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3187,(R (R Z7126 u7 7) u71 71),Z3187,Z3187⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4328,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5103,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2632,Z6558,Z2632,Z2632⟩,⟨Z3294,(R Z7373 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3665,(R Z7676 u88 88),(R Z189 u66 66)⟩,⟨(R u56 Z1208 56),Z4624,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2112,Z5405,Z2112,Z2112⟩,⟨(R Z2855 u120 120),Z6871,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z596,(R Z3982 u8 8),(R Z7807 u104 104),Z596⟩,⟨(R u21 Z1455 21),(R Z4784 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2350 u38 38),(R Z5776 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2981 121),(R Z7013 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z763,Z4154,Z763,Z763⟩,⟨(R u27 Z1559 27),(R Z4901 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2471,(R (R (R Z6139 u7 7) u71 71) u104 104),Z2471,Z2471⟩,⟨Z3206,(R (R (R Z7147 u7 7) u71 71) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z4412,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z1801,Z5127,Z1801,Z1801⟩,⟨Z2662,(R Z6622 u104 104),Z2662,Z2662⟩,⟨Z3341,(R Z7430 u88 88),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,Z7460,(R u1 Z11 1)⟩,⟨(R Z1012 u18 18),Z4484,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u37 Z1883 37),Z5163,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6715,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R (R Z403 u71 71) u88 88) u104 104),Z3756,Z7736,(R (R (R Z403 u71 71) u88 88) u104 104)⟩,⟨(R u74 Z1352 74),Z4688,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2207,(R Z5467 u36 36),Z2207,Z2207⟩,⟨(R u56 Z2876 56),Z6923,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z671,(R Z4020 u8 8),Z671,Z671⟩,⟨Z1509,(R Z4815 u8 8),Z1509,Z1509⟩,⟨Z2392,(R Z5984 u88 88),Z2392,Z2392⟩,⟨(R Z3103 u108 108),(R (R Z7065 u7 7) u71 71),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z804,Z4228,Z804,Z804⟩,⟨Z1622,Z5065,Z1622,Z1622⟩,⟨(R Z2563 u18 18),(R Z6304 u88 88),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3258,Z7296,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z7486,(R u1 Z39 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4530,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1903 101),Z5199,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2766 56),(R (R Z6746 u7 7) u71 71),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u74 Z497 74),Z3835,Z7761,(R u74 Z497 74)⟩,⟨(R u91 Z1388 91),(R Z4744 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2236 44),(R Z5588 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2934 121),Z6944,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4064,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1528,(R (R Z4849 u8 8) u36 36),Z1528,Z1528⟩,⟨Z2430,Z6040,Z2430,Z2430⟩,⟨Z3158,(R (R (R Z7112 u7 7) u71 71) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z820,Z4288,Z820,Z820⟩,⟨(R Z1656 u88 88),Z5088,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u82 Z2585 82),(R Z6486 u88 88),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨(R u56 Z3275 56),Z7347,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3632,(R Z7655 u88 88),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z4580 u36 36),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1995 101),(R Z5376 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2805 u120 120),Z6839,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3879,Z7787,(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),(R Z4767 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2313 101),Z5729,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2953 57),Z6990,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z721,Z4120,Z721,Z721⟩,⟨Z1544,(R Z4874 u8 8),Z1544,Z1544⟩,⟨(R u44 Z2446 44),(R (R Z6110 u7 7) u71 71),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3194,(R (R Z7131 u7 7) u71 71),Z3194,Z3194⟩⟩,⟨⟨(R u82 Z911 82),Z4346,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1760 u66 66),Z5107,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2644,Z6566,Z2644,Z2644⟩,⟨Z3302,Z7384,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3689,(R Z7682 u88 88),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u56 Z1216 56),Z4644,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2122,Z5424,Z2122,Z2122⟩,⟨(R u56 Z2860 56),(R (R Z6885 u7 7) u71 71),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z608,(R Z3990 u8 8),(R Z7811 u104 104),Z608⟩,⟨Z1483,(R (R Z4789 u8 8) u36 36),Z1483,Z1483⟩,⟨(R Z2355 u38 38),Z5799,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7023,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z773,Z4162,Z773,Z773⟩,⟨(R u27 Z1566 27),Z4914,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2485 u104 104),(R (R Z6154 u7 7) u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3210,(R (R (R Z7151 u7 7) u71 71) u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u27 Z945 27),Z4424,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1814,Z5132,Z1814,Z1814⟩,⟨Z2677,Z6656,Z2677,Z2677⟩,⟨Z3359,Z7435,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,(R Z7467 u104 104),(R u65 Z24 65)⟩,⟨(R u82 Z1018 82),Z4492,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1890 101),Z5172,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6723 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3780,Z7740,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1368 27),Z4704,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2217 u108 108),Z5481,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u56 Z2880 56),Z6928,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z679,(R Z4028 u8 8),Z679,Z679⟩,⟨Z1513,(R Z4826 u8 8),Z1513,Z1513⟩,⟨Z2406,Z6008,Z2406,Z2406⟩,⟨(R u57 Z3112 57),(R (R Z7072 u7 7) u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z808,Z4246,Z808,Z808⟩,⟨Z1630,Z5072,Z1630,Z1630⟩,⟨Z2570,Z6344,Z2570,Z2570⟩,⟨Z3263,Z7304,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R Z7638 u88 88),(R u1 Z92 1)⟩,⟨(R u21 Z1099 21),Z4544,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1938 101),Z5282,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2784,Z6773,Z2784,Z2784⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3858,Z7766,(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1392 91),(R Z4754 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5602,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2940 121),(R Z6973 u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z706,(R Z4084 u36 36),Z706,Z706⟩,⟨Z1532,(R Z4856 u8 8),Z1532,Z1532⟩,⟨Z2434,Z6058,Z2434,Z2434⟩,⟨Z3176,(R (R (R Z7116 u7 7) u71 71) u88 88),Z3176,Z3176⟩⟩,⟨⟨Z824,Z4304,Z824,Z824⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5092 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,Z6496,Z2594,Z2594⟩,⟨(R u56 Z3279 56),(R Z7354 u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z175,Z3639,(R (R Z7661 u88 88) u104 104),Z175⟩,⟨(R (R Z1196 u85 85) u88 88),Z4592,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5383,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2811 56),Z6847,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z560,Z3883,Z7792,Z560⟩,⟨(R u91 Z1425 91),(R Z4772 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z5750,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2973 121),Z6998,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z737,Z4130,Z737,Z737⟩,⟨Z1548,(R Z4882 u8 8),Z1548,Z1548⟩,⟨Z2450,(R (R (R Z6123 u7 7) u71 71) u88 88),Z2450,Z2450⟩,⟨Z3198,(R (R Z7136 u7 7) u71 71),Z3198,Z3198⟩⟩,⟨⟨(R u82 Z918 82),Z4364,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1765,Z5112,Z1765,Z1765⟩,⟨(R u56 Z2648 56),Z6582,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨(R Z3311 u120 120),Z7392,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3696,Z7691,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4654,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2134,Z5436,Z2134,Z2134⟩,⟨(R u56 Z2864 56),(R (R Z6891 u7 7) u71 71),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z639 u5 5),(R Z3998 u8 8),Z7833,(R Z639 u5 5)⟩,⟨Z1496,(R Z4797 u8 8),Z1496,Z1496⟩,⟨Z2368,Z5851,Z2368,Z2368⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7028,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z777,Z4178,Z777,Z777⟩,⟨(R u91 Z1584 91),(R Z5013 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),(R (R Z6160 u7 7) u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3234,(R (R Z7161 u7 7) u71 71),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z970 91),Z4440,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1848,Z5141,Z1848,Z1848⟩,⟨Z2687,Z6666,Z2687,Z2687⟩,⟨Z3376,Z7442,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3519,Z7477,(R u65 Z28 65)⟩,⟨(R u82 Z1030 82),Z4506,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1894 101),Z5178,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2738 101),(R (R Z6732 u7 7) u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3787,(R Z7745 u104 104),(R u65 Z447 65)⟩,⟨(R u91 Z1379 91),Z4726,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2222,Z5493,Z2222,Z2222⟩,⟨(R u57 Z2915 57),(R Z6934 u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z686,(R Z4042 u8 8),Z686,Z686⟩,⟨Z1517,(R Z4836 u8 8),Z1517,Z1517⟩,⟨Z2415,Z6022,Z2415,Z2415⟩,⟨(R u121 Z3137 121),(R (R Z7078 u7 7) u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z812,Z4260,Z812,Z812⟩,⟨Z1642,(R Z5078 u36 36),Z1642,Z1642⟩,⟨(R u82 Z2577 82),(R Z6456 u88 88),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3267,(R Z7334 u88 88),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3602,(R Z7646 u88 88),(R u65 Z118 65)⟩,⟨Z1109,Z4552,Z1109,Z1109⟩,⟨(R Z1957 u104 104),Z5341,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2797,(R Z6820 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3862,(R Z7771 u104 104),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1396 27),(R (R Z4758 u8 8) u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2285 37),Z5656,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2945 121),(R Z6978 u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4096,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1536,(R (R Z4860 u8 8) u36 36),Z1536,Z1536⟩,⟨Z2438,(R Z6070 u104 104),Z2438,Z2438⟩,⟨Z3181,(R (R (R Z7120 u7 7) u71 71) u104 104),Z3181,Z3181⟩⟩,⟨⟨Z828,Z4320,Z828,Z828⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5097,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2623,(R Z6538 u104 104),Z2623,Z2623⟩,⟨Z3283,Z7360,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z185,Z3645,(R (R Z7665 u88 88) u104 104),Z185⟩,⟨Z1202,Z4604,Z1202,Z1202⟩,⟨(R u121 Z2100 121),Z5400,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2849,(R Z6857 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u44 Z583 44),(R Z3976 u8 8),(R Z7803 u104 104),(R u44 Z583 44)⟩,⟨(R u91 Z1429 91),(R Z4777 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2341,(R Z5765 u36 36),Z2341,Z2341⟩,⟨(R u121 Z2977 121),Z7008,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z753,Z4142,Z753,Z753⟩,⟨Z1552,(R Z4887 u8 8),Z1552,Z1552⟩,⟨(R u44 Z2454 44),(R (R Z6130 u7 7) u71 71),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3202,(R (R Z7142 u7 7) u71 71),Z3202,Z3202⟩⟩,⟨⟨(R u82 Z927 82),(R Z4384 u36 36),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1789 u36 36),Z5116,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u56 Z2654 56),(R Z6606 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨(R Z3316 u120 120),(R Z7425 u88 88),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3742,Z7696,(R Z294 u66 66)⟩,⟨Z1307,Z4666,Z1307,Z1307⟩,⟨Z2160,Z5447,Z2160,Z2160⟩,⟨(R u56 Z2868 56),(R (R Z6896 u7 7) u71 71),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z645,(R Z4006 u8 8),Z7838,Z645⟩,⟨Z1501,(R Z4801 u8 8),Z1501,Z1501⟩,⟨Z2377,Z5953,Z2377,Z2377⟩,⟨Z3074,Z7036,Z3074,Z3074⟩⟩,⟨⟨Z784,Z4186,Z784,Z784⟩,⟨(R u91 Z1591 91),Z5022,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2525 121),(R (R Z6166 u7 7) u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3240,(R (R Z7165 u7 7) u71 71),Z3240,Z3240⟩⟩,⟨⟨(R u91 Z979 91),Z4460,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5150 u36 36),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2694 u120 120),Z6678,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3443,Z7448,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3463,(R Z7453 u104 104),(R u1 Z6 1)⟩,⟨Z995,(R Z4476 u36 36),Z995,Z995⟩,⟨(R u37 Z1879 37),Z5158,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2699 u120 120),Z6710,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R (R Z400 u71 71) u88 88),Z3750,Z7728,(R (R Z400 u71 71) u88 88)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z4682,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2170,Z5462,Z2170,Z2170⟩,⟨(R u56 Z2873 56),Z6917,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z668,(R Z4014 u8 8),Z7850,Z668⟩,⟨Z1506,(R Z4810 u8 8),Z1506,Z1506⟩,⟨Z2382,Z5966,Z2382,Z2382⟩,⟨Z3100,(R (R (R Z7060 u7 7) u71 71) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R Z799 u8 8),(R Z4216 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,Z5059,Z1606,Z1606⟩,⟨Z2553,Z6276,Z2553,Z2553⟩,⟨Z3251,(R (R Z7171 u7 7) u71 71),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,Z7483,(R u65 Z33 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4524,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1899 101),Z5190,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2758,(R (R (R Z6740 u7 7) u71 71) u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u74 Z491 74),Z3828,Z7756,(R u74 Z491 74)⟩,⟨(R u91 Z1384 91),(R Z4736 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2230 44),Z5535,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2931 121),Z6941,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z699,Z4052,Z699,Z699⟩,⟨Z1524,(R Z4846 u8 8),Z1524,Z1524⟩,⟨Z2427,(R (R Z6031 u7 7) u71 71),Z2427,Z2427⟩,⟨(R u121 Z3149 121),(R (R (R Z7108 u7 7) u71 71) u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z817,Z4280,Z817,Z817⟩,⟨(R Z1653 u88 88),Z5085,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u82 Z2582 82),(R Z6478 u88 88),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨(R u56 Z3272 56),(R Z7341 u88 88),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3616,(R Z7651 u88 88),(R (R Z163 u8 8) u36 36)⟩,⟨(R u82 Z1139 82),(R Z4568 u36 36),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 Z1969 37),Z5361,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2802 u120 120),(R Z6827 u88 88),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3874,Z7783,(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),(R Z4763 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),Z5675,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2950 57),Z6983,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4112,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1541,(R (R Z4866 u8 8) u36 36),Z1541,Z1541⟩,⟨Z2443,Z6092,Z2443,Z2443⟩,⟨Z3188,(R (R Z7127 u7 7) u71 71),Z3188,Z3188⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4332 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1737 u38 38),Z5104,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2639,Z6560,Z2639,Z2639⟩,⟨Z3296,(R Z7375 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3666,(R Z7678 u88 88),(R Z190 u66 66)⟩,⟨(R u56 Z1210 56),Z4628,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2117,Z5409,Z2117,Z2117⟩,⟨(R Z2856 u120 120),Z6872,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u74 Z602 74),(R Z3984 u8 8),(R Z7808 u104 104),(R u74 Z602 74)⟩,⟨Z1470,(R Z4785 u8 8),Z1470,Z1470⟩,⟨(R Z2351 u38 38),(R Z5780 u36 36),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2982 121),(R Z7014 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z766,Z4156,Z766,Z766⟩,⟨(R u27 Z1560 27),(R Z4902 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2477,(R (R (R Z6140 u7 7) u71 71) u104 104),Z2477,Z2477⟩,⟨Z3207,(R (R (R Z7148 u7 7) u71 71) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4416,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1811,(R Z5128 u36 36),Z1811,Z1811⟩,⟨(R u56 Z2665 56),(R Z6624 u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3351,(R Z7431 u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3475,(R Z7462 u104 104),(R u1 Z15 1)⟩,⟨(R Z1013 u18 18),Z4486,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u37 Z1885 37),Z5164,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2712 37),Z6720,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u88 88) u104 104),Z3775,Z7737,(R (R (R Z404 u71 71) u88 88) u104 104)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z4690,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2209,(R Z5468 u36 36),Z2209,Z2209⟩,⟨(R u56 Z2877 56),(R Z6924 u104 104),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z673,(R Z4022 u8 8),Z673,Z673⟩,⟨Z1510,(R (R Z4816 u8 8) u36 36),Z1510,Z1510⟩,⟨Z2401,(R Z5998 u104 104),Z2401,Z2401⟩,⟨Z3105,(R (R Z7066 u7 7) u71 71),Z3105,Z3105⟩⟩,⟨⟨Z805,Z4230,Z805,Z805⟩,⟨Z1626,Z5066,Z1626,Z1626⟩,⟨(R Z2564 u18 18),(R Z6318 u104 104),(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3259,(R Z7299 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,Z7488,(R u1 Z42 1)⟩,⟨Z1095,Z4532,Z1095,Z1095⟩,⟨(R u101 Z1904 101),Z5214,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 Z2768 56),(R (R Z6747 u7 7) u71 71),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u74 Z498 74),Z3837,Z7763,(R u74 Z498 74)⟩,⟨(R u91 Z1389 91),(R Z4751 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2239 44),Z5591,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2935 121),Z6945,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4072,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1529,(R Z4851 u8 8),Z1529,Z1529⟩,⟨Z2431,Z6044,Z2431,Z2431⟩,⟨Z3172,(R (R (R Z7113 u7 7) u71 71) u88 88),Z3172,Z3172⟩⟩,⟨⟨Z821,Z4290,Z821,Z821⟩,⟨(R Z1657 u88 88),Z5089,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u82 Z2586 82),(R Z6488 u88 88),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3276,Z7349,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z172,Z3633,(R Z7656 u88 88),Z172⟩,⟨Z1148,(R Z4582 u36 36),Z1148,Z1148⟩,⟨(R u101 Z1996 101),(R Z5377 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2806,(R Z6840 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z555 91),Z3880,Z7789,(R u91 Z555 91)⟩,⟨(R u91 Z1421 91),(R Z4768 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2316 101),Z5735,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2954 57),Z6992,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z724,Z4122,Z724,Z724⟩,⟨Z1545,(R Z4875 u8 8),Z1545,Z1545⟩,⟨(R u44 Z2447 44),(R (R Z6112 u7 7) u71 71),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3195,(R (R Z7133 u7 7) u71 71),Z3195,Z3195⟩⟩,⟨⟨(R u82 Z913 82),Z4348,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1761 u66 66),Z5108,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2645,(R Z6570 u104 104),Z2645,Z2645⟩,⟨Z3303,Z7385,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3690,(R Z7683 u88 88),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u56 Z1219 56),Z4648,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 Z2128 44),Z5431,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u56 Z2861 56),(R (R Z6886 u7 7) u71 71),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R Z616 u108 108),(R Z3992 u8 8),(R Z7813 u104 104),(R Z616 u108 108)⟩,⟨Z1489,(R Z4792 u8 8),Z1489,Z1489⟩,⟨Z2356,Z5817,Z2356,Z2356⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7025,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z774 u71 71),Z4164,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1571 27),Z4954,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6157 u7 7) u71 71),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3211,(R (R Z7158 u7 7) u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u27 Z954 27),Z4428,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1815,Z5135,Z1815,Z1815⟩,⟨Z2681,Z6661,Z2681,Z2681⟩,⟨Z3372,Z7438,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,Z7474,(R u65 Z25 65)⟩,⟨(R u82 Z1019 82),Z4496,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1891 101),Z5175,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2729 101),Z6725,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3783,(R Z7742 u104 104),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1371 27),Z4708,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2219 u108 108),Z5487,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u56 Z2881 56),Z6929,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z680,(R Z4032 u8 8),Z680,Z680⟩,⟨Z1514,(R Z4827 u8 8),Z1514,Z1514⟩,⟨Z2409,Z6010,Z2409,Z2409⟩,⟨(R u57 Z3118 57),(R (R Z7073 u7 7) u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z809,Z4250,Z809,Z809⟩,⟨Z1631,Z5073,Z1631,Z1631⟩,⟨(R u82 Z2571 82),Z6348,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3264,Z7305,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R Z7640 u88 88),(R u1 Z104 1)⟩,⟨(R u21 Z1103 21),Z4546,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1939 101),(R Z5317 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2786,(R Z6781 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3859,Z7767,(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1393 91),(R Z4755 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5606,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2941 121),(R (R Z6974 u88 88) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z707,Z4088,Z707,Z707⟩,⟨Z1533,(R Z4857 u8 8),Z1533,Z1533⟩,⟨Z2435,Z6064,Z2435,Z2435⟩,⟨Z3178,(R (R (R Z7117 u7 7) u71 71) u88 88),Z3178,Z3178⟩⟩,⟨⟨Z825,Z4308,Z825,Z825⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5093,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2600,Z6500,Z2600,Z2600⟩,⟨Z3280,Z7356,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z176,Z3641,(R (R Z7662 u88 88) u104 104),Z176⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z4594,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u57 Z2067 57),Z5387,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2813 56),(R Z6848 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z565,Z3884,Z7793,Z565⟩,⟨(R u91 Z1426 91),(R (R Z4774 u8 8) u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,Z5751,Z2325,Z2325⟩,⟨(R u121 Z2974 121),(R Z7001 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z740,Z4132,Z740,Z740⟩,⟨Z1549,(R Z4883 u8 8),Z1549,Z1549⟩,⟨Z2451,(R (R (R Z6124 u7 7) u71 71) u88 88),Z2451,Z2451⟩,⟨Z3199,(R (R (R Z7137 u7 7) u71 71) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u82 Z920 82),Z4368,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1786 u36 36),Z5113,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2649,Z6584,Z2649,Z2649⟩,⟨(R Z3312 u120 120),Z7393,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3726,Z7693,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4656,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2148,Z5441,Z2148,Z2148⟩,⟨(R u56 Z2865 56),(R (R Z6892 u7 7) u71 71),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4000 u8 8),Z7834,(R Z640 u5 5)⟩,⟨(R Z1498 u85 85),(R Z4798 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2371,Z5852,Z2371,Z2371⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7031,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z780,Z4180,Z780,Z780⟩,⟨(R u91 Z1585 91),(R Z5014 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2493 57),(R (R Z6161 u7 7) u71 71),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3236,(R (R Z7162 u7 7) u71 71),Z3236,Z3236⟩⟩,⟨⟨(R u91 Z971 91),Z4446,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1854,Z5146,Z1854,Z1854⟩,⟨Z2688,Z6670,Z2688,Z2688⟩,⟨Z3378,Z7444,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3524,Z7478,(R u65 Z29 65)⟩,⟨(R u82 Z1031 82),Z4508,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1895 101),Z5180,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2740 101),(R (R Z6733 u7 7) u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R Z7746 u104 104),(R u65 Z450 65)⟩,⟨(R u91 Z1380 91),Z4728,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2224 44),Z5507,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2916 57),Z6935,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z687,(R Z4044 u8 8),Z687,Z687⟩,⟨Z1518,(R Z4838 u8 8),Z1518,Z1518⟩,⟨Z2416,Z6024,Z2416,Z2416⟩,⟨(R u121 Z3138 121),(R (R Z7079 u7 7) u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z813,Z4264,Z813,Z813⟩,⟨Z1644,Z5079,Z1644,Z1644⟩,⟨Z2578,(R Z6460 u88 88),Z2578,Z2578⟩,⟨Z3268,(R (R Z7335 u88 88) u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3603,(R Z7647 u88 88),(R u65 Z129 65)⟩,⟨Z1110,(R Z4556 u36 36),Z1110,Z1110⟩,⟨Z1958,Z5350,Z1958,Z1958⟩,⟨Z2798,(R Z6823 u88 88),Z2798,Z2798⟩⟩,⟨⟨(R u27 Z518 27),Z3864,(R Z7772 u104 104),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),(R Z4759 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),Z5657,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2946,(R Z6979 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z711,Z4098,Z711,Z711⟩,⟨Z1537,(R (R Z4861 u8 8) u36 36),Z1537,Z1537⟩,⟨Z2439,Z6078,Z2439,Z2439⟩,⟨Z3182,(R (R Z7123 u7 7) u71 71),Z3182,Z3182⟩⟩,⟨⟨Z829,Z4322,Z829,Z829⟩,⟨Z1712,Z5099,Z1712,Z1712⟩,⟨Z2626,Z6552,Z2626,Z2626⟩,⟨(R u56 Z3284 56),(R Z7362 u104 104),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨Z186,Z3647,(R Z7673 u88 88),Z186⟩,⟨Z1203,Z4612,Z1203,Z1203⟩,⟨(R u121 Z2102 121),Z5401,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2850,(R Z6862 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u44 Z585 44),(R Z3978 u8 8),(R Z7804 u104 104),(R u44 Z585 44)⟩,⟨(R u91 Z1430 91),(R Z4781 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2342,(R Z5771 u36 36),Z2342,Z2342⟩,⟨(R u121 Z2978 121),(R Z7010 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z754,Z4148,Z754,Z754⟩,⟨Z1553,(R Z4888 u8 8),Z1553,Z1553⟩,⟨Z2455,(R (R Z6134 u7 7) u71 71),Z2455,Z2455⟩,⟨Z3203,(R (R Z7143 u7 7) u71 71),Z3203,Z3203⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4394,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨Z1797,(R Z5117 u36 36),Z1797,Z1797⟩,⟨Z2656,(R Z6610 u104 104),Z2656,Z2656⟩,⟨Z3322,(R (R Z7426 u88 88) u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3743,Z7699,(R Z295 u66 66)⟩,⟨(R Z1330 u10 10),Z4668,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2161 74),Z5451,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u56 Z2869 56),(R (R Z6897 u7 7) u71 71),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z647,(R Z4008 u8 8),Z7839,Z647⟩,⟨Z1502,(R Z4802 u8 8),Z1502,Z1502⟩,⟨Z2378,Z5954,Z2378,Z2378⟩,⟨Z3089,(R (R Z7053 u7 7) u71 71),Z3089,Z3089⟩⟩,⟨⟨Z787,Z4188,Z787,Z787⟩,⟨(R u91 Z1592 91),Z5026,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),(R (R Z6168 u7 7) u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3241,(R (R Z7167 u7 7) u71 71),Z3241,Z3241⟩⟩,⟨⟨(R u91 Z980 91),Z4464,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1867 u104 104),(R Z5151 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2695 u120 120),Z6682,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3446,Z7449,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3469,Z7455,(R u1 Z9 1)⟩,⟨Z1008,Z4478,Z1008,Z1008⟩,⟨(R u37 Z1880 37),Z5159,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2700,Z6712,Z2700,Z2700⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3752,(R Z7733 u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z4684,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u44 Z2172 44),Z5463,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u56 Z2874 56),(R Z6920 u88 88),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z669,(R Z4016 u8 8),Z7851,Z669⟩,⟨Z1507,(R Z4811 u8 8),Z1507,Z1507⟩,⟨Z2388,Z5968,Z2388,Z2388⟩,⟨(R Z3101 u108 108),(R (R Z7063 u7 7) u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z801 u8 8),Z4224,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1620,(R Z5063 u36 36),Z1620,Z1620⟩,⟨Z2558,Z6280,Z2558,Z2558⟩,⟨Z3252,(R (R Z7172 u7 7) u71 71),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3568,Z7484,(R (R u65 Z34 65) u66 66)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4526,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1901 101),Z5191,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2762,(R (R Z6742 u7 7) u71 71),Z2762,Z2762⟩⟩,⟨⟨(R u74 Z492 74),Z3829,Z7759,(R u74 Z492 74)⟩,⟨(R u91 Z1385 91),(R Z4740 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2233 44),Z5540,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2932 121),Z6942,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z700,Z4056,Z700,Z700⟩,⟨Z1525,(R Z4847 u8 8),Z1525,Z1525⟩,⟨Z2428,(R (R Z6032 u7 7) u71 71),Z2428,Z2428⟩,⟨(R u121 Z3150 121),(R (R (R Z7109 u7 7) u71 71) u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z818,Z4284,Z818,Z818⟩,⟨(R Z1654 u88 88),Z5086,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u82 Z2583 82),(R Z6480 u88 88),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨(R u56 Z3273 56),Z7343,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3619,(R (R Z7652 u88 88) u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨(R u82 Z1140 82),(R Z4572 u36 36),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z1970 37),Z5366,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2803 u120 120),Z6829,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3875,Z7784,(R u91 Z548 91)⟩,⟨(R u27 Z1402 27),(R Z4765 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),Z5677,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2951 57),Z6986,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4114,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1542,(R (R Z4867 u8 8) u36 36),Z1542,Z1542⟩,⟨Z2444,Z6094,Z2444,Z2444⟩,⟨Z3192,(R (R Z7128 u7 7) u71 71),Z3192,Z3192⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4336,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1752,(R Z5105 u36 36),Z1752,Z1752⟩,⟨Z2641,Z6562,Z2641,Z2641⟩,⟨Z3297,(R Z7376 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3668,(R Z7679 u88 88),(R Z191 u66 66)⟩,⟨Z1212,Z4632,Z1212,Z1212⟩,⟨(R u44 Z2118 44),Z5415,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2857 u120 120),Z6873,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u74 Z603 74),(R Z3986 u8 8),(R Z7809 u104 104),(R u74 Z603 74)⟩,⟨Z1476,(R Z4787 u8 8),Z1476,Z1476⟩,⟨(R Z2353 u38 38),Z5789,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z2998,(R Z7015 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z771 u71 71),Z4158,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1564 27),(R Z4903 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6146 u7 7) u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3208,(R (R (R Z7149 u7 7) u71 71) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z936,Z4420,Z936,Z936⟩,⟨Z1812,Z5129,Z1812,Z1812⟩,⟨Z2675,(R Z6626 u104 104),Z2675,Z2675⟩,⟨Z3352,(R Z7432 u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3508,(R Z7463 u104 104),(R u1 Z16 1)⟩,⟨Z1014,Z4488,Z1014,Z1014⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5165,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6721,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3776,Z7738,(R (R Z405 u88 88) u104 104)⟩,⟨(R u27 Z1363 27),Z4692,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2211,(R Z5470 u36 36),Z2211,Z2211⟩,⟨(R u56 Z2878 56),Z6926,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z674,(R Z4024 u8 8),Z674,Z674⟩,⟨Z1511,(R Z4819 u8 8),Z1511,Z1511⟩,⟨Z2403,(R Z6000 u104 104),Z2403,Z2403⟩,⟨(R u57 Z3106 57),(R (R (R Z7070 u7 7) u71 71) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z806,Z4242,Z806,Z806⟩,⟨Z1628,Z5067,Z1628,Z1628⟩,⟨(R Z2567 u18 18),Z6332,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3260,Z7301,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R Z7633 u88 88),Z88⟩,⟨(R u21 Z1097 21),Z4536,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1936 101),Z5215,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2771,(R Z6767 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u74 Z501 74),Z3839,Z7764,(R u74 Z501 74)⟩,⟨(R u91 Z1390 91),(R Z4752 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2242 44),Z5596,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2937 121),(R Z6971 u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4076,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1530,(R Z4852 u8 8),Z1530,Z1530⟩,⟨Z2432,(R Z6054 u88 88),Z2432,Z2432⟩,⟨Z3173,(R (R (R Z7114 u7 7) u71 71) u88 88),Z3173,Z3173⟩⟩,⟨⟨Z822,Z4292,Z822,Z822⟩,⟨(R Z1658 u88 88),Z5090,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u82 Z2587 82),(R Z6490 u88 88),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3277,Z7350,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z173,Z3635,(R Z7657 u88 88),Z173⟩,⟨(R u21 Z1152 21),(R Z4584 u36 36),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1998 101),(R Z5379 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2807 56),Z6842,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3881,Z7790,(R u91 Z557 91)⟩,⟨(R u91 Z1423 91),(R Z4769 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z5736,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2955 57),(R Z6993 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z728,Z4126,Z728,Z728⟩,⟨Z1546,(R Z4876 u8 8),Z1546,Z1546⟩,⟨(R u44 Z2448 44),(R (R (R Z6121 u7 7) u71 71) u88 88),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3196,(R (R Z7134 u7 7) u71 71),Z3196,Z3196⟩⟩,⟨⟨(R u82 Z914 82),Z4360,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1762 u66 66),Z5109,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2646,(R Z6572 u104 104),Z2646,Z2646⟩,⟨Z3306,Z7386,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z247,Z3691,(R Z7685 u88 88),Z247⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4650,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2129 44),Z5432,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u56 Z2862 56),(R (R (R Z6889 u7 7) u71 71) u88 88),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z618,(R Z3994 u8 8),(R Z7814 u104 104),Z618⟩,⟨(R Z1494 u85 85),(R Z4793 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2358,Z5820,Z2358,Z2358⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7026,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4166,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1572 27),Z4957,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6158 u7 7) u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3219,(R (R Z7159 u7 7) u71 71),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z964 91),(R Z4432 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1817,Z5136,Z1817,Z1817⟩,⟨Z2682,Z6662,Z2682,Z2682⟩,⟨Z3373,Z7440,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3515,Z7475,(R u65 Z26 65)⟩,⟨Z1025,Z4502,Z1025,Z1025⟩,⟨(R u101 Z1892 101),Z5176,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2732 101),Z6726,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3784,(R Z7743 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1377 27),Z4722,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2220 u108 108),Z5491,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u56 Z2884 56),Z6930,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z681,(R Z4038 u8 8),Z681,Z681⟩,⟨Z1515,(R (R Z4828 u8 8) u36 36),Z1515,Z1515⟩,⟨Z2411,Z6014,Z2411,Z2411⟩,⟨(R u121 Z3132 121),(R (R (R Z7074 u7 7) u71 71) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z810,Z4252,Z810,Z810⟩,⟨Z1632,Z5074,Z1632,Z1632⟩,⟨Z2573,(R Z6450 u88 88),Z2573,Z2573⟩,⟨Z3265,(R Z7332 u88 88),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3598,(R Z7643 u88 88),(R u65 Z116 65)⟩,⟨(R u21 Z1104 21),Z4548,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1940 101),Z5333,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2788,(R Z6785 u104 104),Z2788,Z2788⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3860,Z7768,(R u74 (R Z509 u66 66) 74)⟩,⟨Z1394,(R Z4756 u8 8),Z1394,Z1394⟩,⟨Z2276,(R Z5615 u36 36),Z2276,Z2276⟩,⟨(R u121 Z2942 121),(R Z6976 u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4092,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1534,(R Z4858 u8 8),Z1534,Z1534⟩,⟨(R u44 Z2436 44),Z6066,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3179,(R (R Z7118 u7 7) u71 71),Z3179,Z3179⟩⟩,⟨⟨Z826,Z4312,Z826,Z826⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5095,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2616,Z6520,Z2616,Z2616⟩,⟨(R u56 Z3281 56),Z7358,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨Z177,Z3642,(R (R Z7663 u88 88) u104 104),Z177⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z4596,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z5390,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2815 56),Z6852,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u44 Z574 44),Z3886,Z7794,(R u44 Z574 44)⟩,⟨(R u91 Z1427 91),(R Z4775 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z5752,Z2329,Z2329⟩,⟨(R u121 Z2975 121),Z7005,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z749 u7 7),Z4136,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1550,(R Z4884 u8 8),Z1550,Z1550⟩,⟨(R u44 Z2452 44),(R (R Z6126 u7 7) u71 71),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3200,(R (R Z7140 u7 7) u71 71),Z3200,Z3200⟩⟩,⟨⟨(R u82 Z922 82),Z4372,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1787 u36 36),Z5114,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2651,Z6588,Z2651,Z2651⟩,⟨(R Z3314 u120 120),Z7394,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3727,Z7694,(R (R Z272 u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4662,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u74 Z2150 74),Z5443,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u56 Z2866 56),(R (R (R Z6893 u7 7) u71 71) u104 104),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4002 u8 8),Z7836,(R Z642 u5 5)⟩,⟨(R Z1499 u85 85),(R Z4799 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2374,Z5854,Z2374,Z2374⟩,⟨Z3052,Z7033,Z3052,Z3052⟩⟩,⟨⟨Z781,Z4182,Z781,Z781⟩,⟨(R u91 Z1586 91),(R Z5018 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),(R (R Z6162 u7 7) u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3237,(R (R Z7163 u7 7) u71 71),Z3237,Z3237⟩⟩,⟨⟨(R u91 Z973 91),Z4448,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1860,(R Z5148 u36 36),Z1860,Z1860⟩,⟨Z2689,Z6674,Z2689,Z2689⟩,⟨Z3380,(R Z7445 u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3525,Z7480,(R u65 Z30 65)⟩,⟨Z1035,Z4512,Z1035,Z1035⟩,⟨(R u101 Z1896 101),Z5181,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2753,(R (R (R Z6736 u7 7) u71 71) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u74 Z486 74),Z3823,(R Z7747 u104 104),(R u74 Z486 74)⟩,⟨(R u91 Z1381 91),Z4730,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2226 44),Z5509,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2923 57),Z6936,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z691,(R Z4046 u8 8),Z691,Z691⟩,⟨Z1519,(R (R Z4839 u8 8) u36 36),Z1519,Z1519⟩,⟨Z2417,Z6026,Z2417,Z2417⟩,⟨(R u121 Z3142 121),(R (R Z7080 u7 7) u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z814,Z4268,Z814,Z814⟩,⟨Z1645,Z5081,Z1645,Z1645⟩,⟨Z2579,(R Z6470 u88 88),Z2579,Z2579⟩,⟨(R u56 Z3269 56),(R Z7337 u88 88),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R Z7648 u88 88),(R u65 Z130 65)⟩,⟨Z1111,(R Z4560 u36 36),Z1111,Z1111⟩,⟨(R u37 Z1959 37),Z5352,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2799,(R Z6824 u88 88),Z2799,Z2799⟩⟩,⟨⟨(R u27 Z531 27),Z3866,(R Z7774 u104 104),(R u27 Z531 27)⟩,⟨(R u27 Z1398 27),(R Z4760 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2294 37),Z5661,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2947 57),(R Z6980 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z712,Z4100,Z712,Z712⟩,⟨Z1538,(R (R Z4862 u8 8) u36 36),Z1538,Z1538⟩,⟨(R u44 Z2440 44),Z6082,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3184,(R (R Z7124 u7 7) u71 71),Z3184,Z3184⟩⟩,⟨⟨Z830,Z4324,Z830,Z830⟩,⟨(R (R Z1733 u36 36) u38 38),Z5100,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2627,Z6554,Z2627,Z2627⟩,⟨Z3291,(R Z7371 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z187,Z3661,(R Z7674 u88 88),Z187⟩,⟨(R u56 Z1205 56),Z4616,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u121 Z2106 121),Z5402,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2853 u120 120),Z6869,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u74 Z592 74),(R Z3979 u8 8),(R Z7805 u104 104),(R u74 Z592 74)⟩,⟨Z1446,(R Z4782 u8 8),Z1446,Z1446⟩,⟨Z2345,(R Z5772 u36 36),Z2345,Z2345⟩,⟨(R u121 Z2979 121),(R Z7011 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z757,(R Z4150 u36 36),Z757,Z757⟩,⟨(R u27 Z1554 27),(R Z4891 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2464,(R (R (R Z6137 u7 7) u71 71) u104 104),Z2464,Z2464⟩,⟨Z3204,(R (R Z7144 u7 7) u71 71),Z3204,Z3204⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4398,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨Z1799,Z5124,Z1799,Z1799⟩,⟨(R u56 Z2658 56),(R Z6614 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3326,(R Z7428 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3746,Z7701,(R Z296 u66 66)⟩,⟨(R (R Z1331 u10 10) u18 18),Z4670,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u74 Z2162 74),Z5452,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u56 Z2870 56),(R (R Z6898 u7 7) u71 71),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z648,(R (R Z4010 u8 8) u36 36),Z7845,Z648⟩,⟨Z1503,(R (R Z4803 u8 8) u36 36),Z1503,Z1503⟩,⟨Z2379,Z5955,Z2379,Z2379⟩,⟨Z3093,(R (R (R Z7056 u7 7) u71 71) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z789,Z4192,Z789,Z789⟩,⟨(R u91 Z1596 91),Z5029,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2537,(R Z6248 u88 88),Z2537,Z2537⟩,⟨Z3245,(R (R Z7168 u7 7) u71 71),Z3245,Z3245⟩⟩,⟨⟨(R u91 Z982 91),Z4468,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1868 u108 108),(R Z5152 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2696 u120 120),Z6696,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3447,Z7450,Z3447,Z3447⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40915 ok40915)
