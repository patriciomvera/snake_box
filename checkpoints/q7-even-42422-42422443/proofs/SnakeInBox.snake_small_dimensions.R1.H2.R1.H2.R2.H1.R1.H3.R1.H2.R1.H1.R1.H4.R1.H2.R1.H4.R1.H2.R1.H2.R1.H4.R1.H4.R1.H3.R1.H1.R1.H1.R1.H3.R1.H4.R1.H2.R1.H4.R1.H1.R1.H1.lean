import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s27101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342685) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 1080958479038808108) (lf 15503515811) (lf 15503515811)) (node (lf 1794243) (lf 1112519959777230868) (lf 1794243) (lf 1794243)) (node (lf 70926084202545) (lf 9445795893325266255886) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1171597) (lf 1144021517937393688) (lf 1171597) (lf 1171597)) (node (lf 12819226767) (lf 7896071241543333707806) (lf 12819226767) (lf 12819226767)) (node (lf 6376104027) (lf 140753059078272) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 1044925284241145888) (lf 2023655) (lf 2023655))) (node (node (lf 101715631349897) (lf 954870335869190202) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361316282518) (lf 9298276001523035996206) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161129118) (lf 12617580604) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358887615) (lf 130856648556636) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8191210140627843072142) (lf 7084261376612771282968) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103915996946589) (lf 84671523119130) (lf 103915996946589) (lf 103915996946589)) (node (lf 132506789388457) (lf 8781496932788888633356) (lf 132506789388457) (lf 132506789388457)) (lf 3211535))) (node (node (node (lf 106501) (lf 3342701) (lf 106501) (lf 106501)) (node (lf 128105521160329) (lf 864790094971142196) (lf 128105521160329) (lf 128105521160329)) (node (lf 1974479) (lf 12013797408) (lf 1974479) (lf 1974479)) (node (lf 1007733) (lf 127553281327124) (lf 1007733) (lf 1007733))) (node (node (lf 14161240211) (lf 1008913529518686238) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678124) (lf 6862999535715749363752) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698569883) (lf 666610819303374862) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 8707854082677108604960) (lf 8523833403) (lf 8523833403))) (node (node (lf 120409073901723) (lf 963886881576763476) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526425) (lf 8855446063959214129210) (lf 12953526425) (lf 12953526425)) (node (lf 17248821471) (lf 1062971566977810526) (lf 17248821471) (lf 17248821471)) (node (lf 70927023743073) (lf 9445804943405474496604) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 123708011454623) (lf 8412526029114077249560) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 2023560) (lf 8523341883) (lf 8523341883)) (node (lf 16846282987) (lf 9445804899425009385484) (lf 16846282987) (lf 16846282987)) (lf 3178785))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 128655344107682) (lf 1116998271174115392) (lf 128655344107682) (lf 128655344107682)) (node (lf 134155184283858) (lf 999889283538378788) (lf 134155184283858) (lf 134155184283858)) (node (lf 1859795) (lf 8781713109969049321492) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190661) (lf 1144021519011135528) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 6862999537914772619308) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218653) (lf 999880490264281108) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419772) (lf 130852890460196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506840682645) (lf 1035951072684589152) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227824150620029082) (lf 9298276011418640646208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778806309) (lf 8781316788803793485836) (lf 6778806309) (lf 6778806309)) (lf 141304359002337)) (node (node (lf 1351717) (lf 8855446045267516456984) (lf 1351717) (lf 1351717)) (node (lf 70922862583857) (lf 1112479277309526028) (lf 70922862583857) (lf 70922862583857)) (node (lf 132507057823917) (lf 87970459942926) (lf 132507057823917) (lf 132507057823917)) (lf 3391797))) (node (node (node (lf 147335430619140) (lf 3506559) (lf 147335430619140) (lf 147335430619140)) (node (lf 12684992653) (lf 1080989265364385892) (lf 12684992653) (lf 12684992653)) (node (lf 8120967255) (lf 1071960077420576828) (lf 8120967255) (lf 8120967255)) (node (lf 16712114405) (lf 130852219371546) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893319) (lf 1026927929101942830) (lf 10268893319) (lf 10268893319)) (node (lf 319511) (lf 7084360467899201519662) (lf 319511) (lf 319511)) (node (lf 69825364451359) (lf 10738532384) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104664527037) (lf 1062970465587003440) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 34636831121423) (lf 1135043458626453624) (lf 34636831121423) (lf 34636831121423)) (node (lf 11658900734477227950124) (lf 9150666049822886068324) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1099008067021611172) (lf 6936714439023520940044) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 9482770506747171700960)) (node (node (lf 125906229436549) (lf 864783497901375528) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118368) (lf 9530433550) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 110621361578709332567638062) (lf 120955809267726) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 837765198671986734) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 84665818284058) (lf 1695823) (lf 1695823)) (node (lf 1657395039200722992) (lf 8191048004439824875540) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 1319053) (lf 107214867234874) (lf 1319053) (lf 1319053)) (node (lf 26941189365801) (lf 9371810767442782191646) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376087635) (lf 666609719791747084) (lf 6376087635) (lf 6376087635)) (node (lf 136905641238713) (lf 990879885126139936) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 828746454143238280) (lf 1116999922454822970) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639449) (lf 9150449850652492824628) (lf 3825639449) (lf 3825639449)) (node (lf 6510338141) (lf 14765064284) (lf 6510338141) (lf 6510338141)) (node (lf 9445881521099734106302) (lf 130856782774366) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53330676293663) (lf 8855148807692109463576) (lf 53330676293663) (lf 53330676293663)) (node (lf 7084401006900703232156) (lf 90169080700964) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1080992019110461608) (lf 129751768203276) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468488) (lf 1135006072613863476) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14698586323) (lf 990879886938439712) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 122055723565076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182836929063844724740) (lf 1144021518340046878) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 483379) (lf 9297996775047603634216) (lf 483379) (lf 483379)) (node (lf 68725987057749) (lf 9530572814) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 1153049058694135840) (lf 16980598971) (lf 16980598971))) (node (node (lf 981886983818403986) (lf 1080980471888609364) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622809) (lf 9150539929242110165056) (lf 16711622809) (lf 16711622809)) (node (lf 15101304993) (lf 130857454076014) (lf 15101304993) (lf 15101304993)) (node (lf 70926889590881) (lf 9445804952201567518828) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15100813469) (lf 9150422813661565763608) (lf 15100813469) (lf 15100813469)) (node (lf 12953575611) (lf 122054918258739) (lf 12953575611) (lf 12953575611)) (node (lf 1941613) (lf 8191020979543525720078) (lf 1941613) (lf 1941613)) (lf 3326241))) (node (node (node (lf 10268778631) (lf 3219847) (lf 10268778631) (lf 10268778631)) (node (lf 26941055082509) (lf 1026937273742819412) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653364884) (lf 417840) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 6936714446720102334490) (lf 2007157) (lf 2007157))) (node (node (lf 6641530511650192507012) (lf 954870334929666092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460773) (lf 7084387488397454164012) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135030266232520860) (lf 1153002877595156500) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224768237) (lf 8781650068370359042084) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121506572181645) (lf 1144037463741677664) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311931) (lf 9150548947436481200212) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604257418382426148) (lf 84671790792716) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 141304358969537)) (node (node (lf 55528894341157) (lf 9372026936926361485336) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567457) (lf 1062947927746248716) (lf 70922862567457) (lf 70922862567457)) (node (lf 1080994218402152620) (lf 9445453619753585475598) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3522869))) (node (node (node (lf 11610988677) (lf 107212853936152) (lf 11610988677) (lf 11610988677)) (node (lf 130304812884133) (lf 1117019161895043174) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120885273) (lf 16577691740) (lf 8120885273) (lf 8120885273)) (node (lf 16980549845) (lf 1044957169676173338) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546503) (lf 1135014320159031342) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 9150422825756193669166) (lf 1515687) (lf 1515687)) (node (lf 123710025195735) (lf 846766899026427940) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345000124) (lf 129757942218800) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 52228882882575) (lf 756690509506084888) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472891) (lf 9372081028500401651824) (lf 139101174472891) (lf 139101174472891)) (node (lf 128108608643239) (lf 1044925282898968588) (lf 128108608643239) (lf 128108608643239)) (lf 9482770504547611443392)) (node (node (lf 8412526037914533249156) (lf 1080956280015552552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231119008) (lf 1112518859862933518) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 140203907735783) (lf 130851414065166) (lf 140203907735783) (lf 140203907735783)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145828) (lf 1008901984512376878) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1827023) (lf 127553684004890) (lf 1827023) (lf 1827023)) (node (lf 141303419363561) (lf 87970862596116) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1543675923) (lf 123158389817440) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 8855446048566051340318) (lf 62125695688745) (lf 62125695688745)) (node (lf 8255135771) (lf 846753704886894604) (lf 8255135771) (lf 8255135771)) (node (lf 1153058410315284664) (lf 1044938478380875808) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404224882845061103626) (lf 963877535526600768) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120705081) (lf 8855401024664405458996) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329633) (lf 15973023854) (lf 70925010329633) (lf 70925010329633)) (node (lf 2105473) (lf 17181769856) (lf 2105473) (lf 2105473))) (node (node (lf 1297089473536073758) (lf 7084324427007554584600) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 9298023808193998979228) (lf 12013600816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925227) (lf 8781641047976964751372) (lf 1925227) (lf 1925227)) (lf 3326229))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 15772016813) (lf 1026922980091658298) (lf 15772016813) (lf 15772016813)) (node (lf 8043744303020015894674) (lf 1112518861070893088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 1044956069761875988) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645284720644) (lf 878307491728326696) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1532083) (lf 9298023796645367906344) (lf 1532083) (lf 1532083)) (node (lf 1567320846287716436) (lf 1071934785767456782) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16846119099) (lf 999889283538354212) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682651) (lf 1008923977362178134) (lf 121506840682651) (lf 121506840682651)) (node (lf 11585104751532957909018) (lf 9150593972437638709312) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 1153052355618406510) (lf 6913040483) (lf 6913040483)) (lf 70926889394241)) (node (node (lf 15101075617) (lf 8265096191712208519192) (lf 15101075617) (lf 15101075617)) (node (lf 12819325103) (lf 16577790088) (lf 12819325103) (lf 12819325103)) (node (lf 68727060930605) (lf 84671925010446) (lf 68727060930605) (lf 68727060930605)) (lf 3457321))) (node (node (node (lf 11342520453) (lf 3441021) (lf 11342520453) (lf 11342520453)) (node (lf 59926672416781) (lf 1135024764311535702) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108007568553951382) (lf 15569674288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131061) (lf 999883785980215322) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957683957892) (lf 1080971124496269356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 9298023798844391161900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690034775) (lf 10335879194) (lf 53332690034775) (lf 53332690034775)) (node (lf 139105067049149) (lf 1062952873400696880) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117288054694580748428) (lf 1135032463510175844) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977645) (lf 9150666041026793046100) (lf 35738221977645) (lf 35738221977645)) (node (lf 134706081112293) (lf 8707556834106585333772) (lf 134706081112293) (lf 134706081112293)) (lf 141304224751841)) (node (node (lf 99517145063587) (lf 963857192145567774) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228421268288241696) (lf 666610813599121422) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1957999) (lf 9445471634152094990350) (lf 1957999) (lf 1957999)) (lf 3522871))) (node (node (node (lf 9961448981879698046982) (lf 878307490654584856) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1433647) (lf 1135043456009207928) (lf 1433647) (lf 1433647)) (node (lf 991317) (lf 2023656) (lf 991317) (lf 991317)) (node (lf 16443416757) (lf 1071984264998666266) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 8486367060699206123566) (lf 1466535) (lf 1466535)) (node (lf 140202833862863) (lf 1062939681140604964) (lf 140202833862863) (lf 140202833862863)) (node (lf 2089087) (lf 129754989428796) (lf 2089087) (lf 2089087))) (node (node (lf 87421577519247) (lf 864776900563173400) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 98415687041036) (lf 139100906021037) (lf 139100906021037)) (node (lf 1108013067185963174) (lf 9395634188) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3383707)) (node (node (lf 3154452519) (lf 783720903631814700) (lf 3154452519) (lf 3154452519)) (node (lf 827477) (lf 1152999578523328526) (lf 827477) (lf 827477)) (node (lf 140203773452463) (lf 1044957168870866958) (lf 140203773452463) (lf 140203773452463)) (lf 3162443)))) (node (node (node (node (lf 1597603) (lf 3195245) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 1116988375569465390) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972559) (lf 87964353167392) (lf 14966972559) (lf 14966972559)) (node (lf 16175177961) (lf 8781388850795878055956) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403094675) (lf 138551552606332) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 7084333443002902364200) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832853147) (lf 127552745177100) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 129753110380576) (lf 8523849851) (lf 8523849851))) (node (node (lf 87421711769747) (lf 1080971125838446656) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622761) (lf 9298023806540972556346) (lf 12416622761) (lf 12416622761)) (node (lf 8657838113) (lf 1062970467466182748) (lf 8657838113) (lf 8657838113)) (node (lf 70927023841345) (lf 8707863122861712195676) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10805829785) (lf 7822203197156533583896) (lf 10805829785) (lf 10805829785)) (node (lf 4362592287) (lf 103363220791356) (lf 4362592287) (lf 4362592287)) (node (lf 15906726115) (lf 1071984264059142156) (lf 15906726115) (lf 15906726115)) (lf 3244315))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 15772115107) (lf 954868684588482624) (lf 15772115107) (lf 15772115107)) (node (lf 696341) (lf 846766893926080548) (lf 696341) (lf 696341)) (node (lf 2023603) (lf 8781650059574266019860) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283283) (lf 1026927928699289640) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661720085) (lf 7084333445201925619756) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890977949) (lf 81372987654164) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889492541) (lf 8781496945983028166692) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 103914386186381) (lf 1117010368419266646) (lf 103914386186381) (lf 103914386186381)) (node (lf 16845873339) (lf 9371981922920320254016) (lf 16845873339) (lf 16845873339)) (node (lf 15504007331) (lf 8117206980551277395980) (lf 15504007331) (lf 15504007331)) (lf 70926084087873)) (node (node (lf 15235063971) (lf 9371900836136794882072) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 135805659054190) (lf 17114325167) (lf 17114325167)) (node (lf 13429788191944845590572) (lf 9445426598155821203470) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211569))) (node (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 59927477723149) (lf 1117015863360159840) (lf 59927477723149) (lf 59927477723149)) (node (lf 712789) (lf 140746078707760) (lf 712789) (lf 712789)) (node (lf 7852564565) (lf 120956614574106) (lf 7852564565) (lf 7852564565))) (node (node (lf 5838675991) (lf 878304193596047406) (lf 5838675991) (lf 5838675991)) (node (lf 466995) (lf 9298167914032467279916) (lf 466995) (lf 466995)) (node (lf 53332690001951) (lf 1062934183582466074) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653533) (lf 15838576688) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1302559) (lf 1135033563021803622) (lf 1302559) (lf 1302559)) (node (lf 11658630518499585720364) (lf 9150666047623862812768) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1099008067021611234) (lf 8117288045344570212364) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141303956250849)) (node (node (lf 95119098552453) (lf 1134993977985957918) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744801) (lf 78068748517390) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826572574767) (lf 1071934784022118414) (lf 69826572574767) (lf 69826572574767)) (lf 3277117))) (node (node (node (lf 81605370723245044522893318) (lf 1026927927625547800) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61027123585039) (lf 7084324430306089467934) (lf 61027123585039) (lf 61027123585039)) (node (lf 794649) (lf 127558113525811) (lf 794649) (lf 794649)) (node (lf 974951) (lf 6936714450018637217824) (lf 974951) (lf 974951))) (node (node (lf 84122774184073) (lf 1116999922052169780) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023615) (lf 8855446057362144362542) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 122054918258736) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457101795695841518534718) (lf 1071984267280367676) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7010483411371519295630) (lf 1035913686403563544) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 98416223911956) (lf 139101174472885) (lf 139101174472885)) (node (lf 136905372803303) (lf 1062926485121531916) (lf 136905372803303) (lf 136905372803303)) (lf 3260685)) (node (node (lf 11745435815) (lf 954857689472204844) (lf 11745435815) (lf 11745435815)) (node (lf 1486246157188972554) (lf 81367283400724) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 9372022478413690945710) (lf 1062977064938602510) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3178845))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (node (lf 11745419399) (lf 1116987276057837612) (lf 11745419399) (lf 11745419399)) (node (lf 1925315) (lf 1153019920830693396) (lf 1925315) (lf 1925315)) (node (lf 70926084186161) (lf 9445804900524521013262) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1171593) (lf 107213659275304) (lf 1171593) (lf 1171593)) (node (lf 16040583343) (lf 8265006123018195828766) (lf 16040583343) (lf 16040583343)) (node (lf 6241869907) (lf 1071986465699643500) (lf 6241869907) (lf 6241869907)) (node (lf 2023639) (lf 8707601881097975398432) (lf 2023639) (lf 2023639))) (node (node (lf 6789122479188201341064) (lf 1008913531397734458) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515577) (lf 7084387492795500675124) (lf 1515577) (lf 1515577)) (node (lf 9371954918370892693662) (lf 990895281242079292) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358756543) (lf 140752253354076) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8191210140077751713934) (lf 7822131139562495524888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905971885) (lf 135800021909530) (lf 139100905971885) (lf 139100905971885)) (node (lf 136904835899561) (lf 120955675049996) (lf 136904835899561) (lf 136904835899561)) (lf 3260687))) (node (node (node (lf 2483200005) (lf 3162479) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 963869286773473332) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1974497) (lf 10738393120) (lf 1974497) (lf 1974497)) (node (lf 958515) (lf 103364025614356) (lf 958515) (lf 958515))) (node (node (lf 7748434236364146507923) (lf 1026927928028200990) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333661736) (lf 7084360464600666636328) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16846119067) (lf 693632417067646990) (lf 16846119067) (lf 16846119067)) (node (lf 17114833147) (lf 1044957170078826528) (lf 17114833147) (lf 17114833147))) (node (node (lf 837756402579759250) (lf 1008922877850550356) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711688377) (lf 9150593969139103825978) (lf 16711688377) (lf 16711688377)) (node (lf 15101321377) (lf 1071978766232567902) (lf 15101321377) (lf 15101321377)) (node (lf 70927023743041) (lf 8781713150650979549278) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10805813401) (lf 8855247886883911794712) (lf 10805813401) (lf 10805813401)) (node (lf 4228243487) (lf 120955406614579) (lf 4228243487) (lf 4228243487)) (node (lf 1958123) (lf 5903624714399380570126) (lf 1958123) (lf 1958123)) (lf 3211553))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 128655344124066) (lf 1135012669683630144) (lf 128655344124066) (lf 128655344124066)) (node (lf 120960574963860) (lf 999889285216452644) (lf 120960574963860) (lf 120960574963860)) (node (lf 1859763) (lf 9445804903823055896596) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235077) (lf 878300894926897196) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447573) (lf 7084360466799689891884) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103053717661) (lf 127553282048020) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658288700) (lf 140748495257636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 1080987068958376032) (lf 121506840682637) (lf 121506840682637)) (node (lf 1548349) (lf 9372062987713613070400) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 6051225687487578062860) (lf 7852630117) (lf 7852630117)) (lf 141304359002305)) (node (node (lf 29140078370853) (lf 9150593950447406153752) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222010401) (lf 98415686320140) (lf 35738222010401) (lf 35738222010401)) (node (lf 139104396091565) (lf 1044923084009897998) (lf 139104396091565) (lf 139104396091565)) (lf 3424565))) (node (node (node (lf 1206988890263601156) (lf 3539327) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15906349229) (lf 1117018062383415396) (lf 15906349229) (lf 15906349229)) (node (lf 6510272537) (lf 14764703795) (lf 6510272537) (lf 6510272537)) (node (lf 16712114389) (lf 140747824168986) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429659287) (lf 1035935128356700206) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 9150395804158429397038) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 1062937482117349408) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664395965) (lf 1071977664975962160) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52229017165839) (lf 1144050657881211000) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187765) (lf 9150666050922397696102) (lf 106115557187765) (lf 106115557187765)) (node (lf 13208400242012121219110) (lf 90169349013516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9482770506747171700928)) (node (node (lf 6641602578041397330052) (lf 954855490448949288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151800) (lf 16577052686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110621361578709332299202606) (lf 122055320911886) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 864786796436258862) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 846761396367941658) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107241) (lf 8781343814799604269076) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1319049) (lf 107215269888064) (lf 1319049) (lf 1319049)) (node (lf 35737416622125) (lf 8855392005370522796062) (lf 35737416622125) (lf 35737416622125)) (node (lf 8255168603) (lf 693631317556019212) (lf 8255168603) (lf 8255168603)) (node (lf 141303956185273) (lf 127554086633504) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 828750302635278472) (lf 1135014320964337722) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639541) (lf 9298023803242437673012) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329693) (lf 14899282014) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099733975230) (lf 140752387571806) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 53330676293657) (lf 9150296712871999160344) (lf 53330676293657) (lf 53330676293657)) (node (lf 9298023808194401697964) (lf 98417297653796) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1117020816129425576) (lf 130851279847436) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195157))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962452104) (lf 864793393506025530) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14698602707) (lf 127554086658080) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 129752305074196) (lf 2023669) (lf 2023669))) (node (node (lf 10182981044251920580612) (lf 878296496611885096) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 417827) (lf 7822284270745919422504) (lf 417827) (lf 417827)) (node (lf 12839492374438441861204) (lf 999877191729397774) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816747) (lf 846766893926055972) (lf 17114816747) (lf 17114816747))) (node (node (lf 981886983952621714) (lf 1117009268907638868) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1531963) (lf 8265105220901695832128) (lf 1531963) (lf 1531963)) (node (lf 141302345474209) (lf 140753058726016) (lf 141302345474209) (lf 141302345474209)) (lf 70926889590849)) (node (node (lf 12953329817) (lf 7822284261949826400280) (lf 12953329817) (lf 12953329817)) (node (lf 12953575599) (lf 122054918463582) (lf 12953575599) (lf 12953575599)) (node (lf 68726792478821) (lf 1044916486940033038) (lf 68726792478821) (lf 68726792478821)) (lf 3309861))) (node (node (node (lf 11342520455) (lf 3375485) (lf 11342520455) (lf 11342520455)) (node (lf 59926672416805) (lf 1080980469271363668) (lf 59926672416805) (lf 59926672416805)) (node (lf 134155184283796) (lf 1466416) (lf 134155184283796) (lf 134155184283796)) (node (lf 8389599349) (lf 8707601877799440515098) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822122132367603810436) (lf 963877534184423468) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460757) (lf 9297996777246626889772) (lf 134702859460757) (lf 134702859460757)) (node (lf 1135028616763703452) (lf 738675010411200538) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224768189) (lf 8781713118765142343716) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121508719730837) (lf 1035953271707844708) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064504365) (lf 8855446078252865290324) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307766132963) (lf 8117261023746805940236) (lf 130307766132963) (lf 130307766132963)) (lf 141304358904001)) (node (node (lf 88253503491431971867082756) (lf 783713207050420254) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862469153) (lf 1112518859728715788) (lf 70922862469153) (lf 70922862469153)) (node (lf 1135039063399415980) (lf 90169483231246) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3359031))) (node (node (node (lf 11611119757) (lf 878288798956634136) (lf 11611119757) (lf 11611119757)) (node (lf 130303739076749) (lf 1117024659453182064) (lf 130303739076749) (lf 130303739076749)) (node (lf 794709) (lf 14898937907) (lf 794709) (lf 794709)) (node (lf 16980549813) (lf 8781650062872800903194) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429708439) (lf 878304193998700596) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 9297996778346138517550) (lf 1515671) (lf 1515671)) (node (lf 140202833862875) (lf 11006967844) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513899808129212) (lf 130857453862960) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614550765582) (lf 783712107270357016) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103916399665325) (lf 9372081032898448162936) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407277777063) (lf 8707601870102859120652) (lf 131407277777063) (lf 131407277777063)) (lf 9482761497348356702400)) (node (node (lf 8412526040113556504708) (lf 1116985077034582056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620096901280) (lf 1071955127135223822) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 132507192058031) (lf 140747018862606) (lf 132507192058031) (lf 132507192058031)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 1333096278779019300) (lf 1026916383021891630) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1958095) (lf 738678303241830432) (lf 1958095) (lf 1958095)) (node (lf 16175194345) (lf 8707583860102396117012) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812111379) (lf 125357413072996) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446959) (lf 9150666011339979096094) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967087323) (lf 9396355084) (lf 14967087323) (lf 14967087323)) (node (lf 1121531563521933496) (lf 120957017227296) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10404368998033136959498) (lf 1008913531800387648) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8120639529) (lf 9298167918430513791028) (lf 8120639529) (lf 8120639529)) (node (lf 8657838173) (lf 17180983424) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841401) (lf 130857722298476) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10625756967207516225560) (lf 7822194189957278826520) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1564735) (lf 16577003568) (lf 1564735) (lf 1564735)) (node (lf 7449976939) (lf 8707863078881247084556) (lf 7449976939) (lf 7449976939)) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (node (lf 12550774947) (lf 1080966175620202554) (lf 12550774947) (lf 12550774947)) (node (lf 1744981) (lf 1153009474127421472) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 8707854076080038838292) (lf 2007219) (lf 2007219))) (node (node (lf 86321931657363) (lf 954870334661230632) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466531) (lf 9371810772940340330536) (lf 1466531) (lf 1466531)) (node (lf 1567320846489067604) (lf 1152999579060273166) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 9372081034554964132026) (lf 1062939679261065252) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86322065875085) (lf 1026938375871692886) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819341499) (lf 9298167925027583557696) (lf 12819341499) (lf 12819341499)) (node (lf 7181492323) (lf 5903597691702104670220) (lf 7181492323) (lf 7181492323)) (lf 70926621089889)) (node (node (lf 8265006124671624773784) (lf 8855392002071987912728) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325087) (lf 129754385678444) (lf 12819325087) (lf 12819325087)) (node (lf 68726792429613) (lf 1044919785474965518) (lf 68726792429613) (lf 68726792429613)) (lf 3522857))) (node (node (node (lf 92919001325701) (lf 3473789) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538124849165) (lf 1026943870812586080) (lf 33538124849165) (lf 33538124849165)) (node (lf 135254360342678) (lf 15570722864) (lf 135254360342678) (lf 135254360342678)) (node (lf 8389566565) (lf 127553683980314) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230220957885309060) (lf 1116999921515298860) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 8265096202707324796972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825498701915) (lf 990876589544407066) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224719085) (lf 14764703792) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414157133615939732) (lf 1144039662764933220) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311925) (lf 8855446079352376918102) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307766132901) (lf 8781343810401557757964) (lf 130307766132901) (lf 130307766132901)) (lf 141304224751809)) (node (node (lf 99517413499043) (lf 1008893188419354654) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268019740704) (lf 693632411363393550) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129856929839) (lf 9529851918) (lf 62129856929839) (lf 62129856929839)) (lf 3359035))) (node (node (node (lf 9961593097067773902854) (lf 954870333587488792) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 61026184060967) (lf 1144050655263965304) (lf 61026184060967) (lf 61026184060967)) (node (lf 696345) (lf 17180917811) (lf 696345) (lf 696345)) (node (lf 9298276040562678857908) (lf 8781713113267584204826) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2214797333) (lf 1026927929504596020) (lf 2214797333) (lf 2214797333)) (node (lf 1466519) (lf 9298023799943902789678) (lf 1466519) (lf 1466519)) (node (lf 140202833862815) (lf 1153011673688178724) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023726687) (lf 130854501072956) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 105014032031887) (lf 954848893110747160) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021021) (lf 135799082385420) (lf 139100906021021) (lf 139100906021021)) (node (lf 1108016365720846502) (lf 990868890009862156) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178765)) (node (node (lf 6912548903) (lf 810742501396086828) (lf 6912548903) (lf 6912548903)) (node (lf 178127595274244) (lf 693635709898276884) (lf 178127595274244) (lf 178127595274244)) (node (lf 9372026984762366017742) (lf 8707863079980758712334) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3260747)))) (node (node (node (node (lf 873787397950718084) (lf 3244397) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716168319113) (lf 1135002774078980142) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714383) (lf 846764694902824992) (lf 16040714383) (lf 16040714383)) (node (lf 17248952557) (lf 9932505108) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161191059) (lf 139651064234110) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446953) (lf 8264925063722461151272) (lf 62126769446953) (lf 62126769446953)) (node (lf 14967070931) (lf 1062926487001071628) (lf 14967070931) (lf 14967070931)) (node (lf 8389615723) (lf 130852622024736) (lf 8389615723) (lf 8389615723))) (node (node (lf 102815008792731) (lf 1116999922857476160) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 9371810782835944980538) (lf 12416622745) (lf 12416622745)) (node (lf 15101321437) (lf 1071977666720940124) (lf 15101321437) (lf 15101321437)) (node (lf 70927023808625) (lf 8781650099156684619868) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 106113677910169) (lf 7822230218754297856024) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 1114163) (lf 8523358271) (lf 8523358271)) (node (lf 16846266603) (lf 1153049057351958540) (lf 16846266603) (lf 16846266603)) (lf 3277083))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 102266259734690) (lf 963875883843240000) (lf 102266259734690) (lf 102266259734690)) (node (lf 6241820693) (lf 846766897885577252) (lf 6241820693) (lf 6241820693)) (node (lf 2056419) (lf 1062977065341255700) (lf 2056419) (lf 2056419))) (node (node (lf 86321931657349) (lf 1080971124227833896) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 7822203208151649861676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053766813) (lf 846758102933405716) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889361469) (lf 120957285662756) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121506572230797) (lf 1135024766928781398) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001394393243) (lf 9150666030031676768320) (lf 138001394393243) (lf 138001394393243)) (node (lf 8634112179769926238370) (lf 666609713886167052) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 116061638510497148122693696)) (node (node (lf 1368227) (lf 8265105198911463276568) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 140749501956224) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091627) (lf 6051252710184853962766) (lf 139104396091627) (lf 139104396091627)) (lf 3309873))) (node (node (node (lf 122891) (lf 3408255) (lf 122891) (lf 122891)) (node (lf 12684992677) (lf 1135030261869674592) (lf 12684992677) (lf 12684992677)) (node (lf 8120885333) (lf 12616958003) (lf 8120885333) (lf 8120885333)) (node (lf 7852564533) (lf 122056126218266) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838725143) (lf 878307492130979886) (lf 5838725143) (lf 5838725143)) (node (lf 516153) (lf 9298185928430976794668) (lf 516153) (lf 516153)) (node (lf 69825498701903) (lf 1071941382837223450) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304224653501) (lf 15972810800) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 18144022454287) (lf 1117024662070427760) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899919687724) (lf 9298240000213807661152) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1062977070778040484) (lf 1044923083875680268) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141303956250817)) (node (node (lf 125905692598437) (lf 1144001177240715294) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728441) (lf 846754799298174990) (lf 141300197728441) (lf 141300197728441)) (node (lf 69826438291503) (lf 103363622961166) (lf 69826438291503) (lf 69826438291503)) (lf 3309885))) (node (node (node (lf 11745353871) (lf 1080971123154092056) (lf 11745353871) (lf 11745353871)) (node (lf 11142328850567662002214) (lf 8264916051025648255006) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8120967193) (lf 1071977669606621276) (lf 8120967193) (lf 8120967193)) (node (lf 974935) (lf 90170691190816) (lf 974935) (lf 974935))) (node (node (lf 88520954929289) (lf 1135014320561684532) (lf 88520954929289) (lf 88520954929289)) (node (lf 1368215) (lf 9150620984139798331438) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194702) (lf 15570370608) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985967) (lf 122060555403356) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8191075032088930599054) (lf 1080949682677350424) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557073053) (lf 135799619256340) (lf 106115557073053) (lf 106115557073053)) (node (lf 132506789404841) (lf 1071933684510490636) (lf 132506789404841) (lf 132506789404841)) (lf 3293453)) (node (node (lf 11342766215) (lf 1008900885000749100) (lf 11342766215) (lf 11342766215)) (node (lf 1695939) (lf 9932529684) (lf 1695939) (lf 1695939)) (node (lf 1974385) (lf 1071984264193359886) (lf 1974385) (lf 1974385)) (lf 3195229))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 1135001674567352364) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 738675004706947098) (lf 1925339) (lf 1925339)) (node (lf 1657395039200723052) (lf 693635709696950292) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1319055) (lf 107213927710764) (lf 1319055) (lf 1319055)) (node (lf 16040452239) (lf 8412580075608140677150) (lf 16040452239) (lf 16040452239)) (node (lf 8255152219) (lf 1112519965682810988) (lf 8255152219) (lf 8255152219)) (node (lf 13872528070710259515448) (lf 9445471644047699640352) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 720660063086346376) (lf 1026927929907249210) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362543157) (lf 9297996781644673400884) (lf 4362543157) (lf 4362543157)) (node (lf 9371950412022486253726) (lf 127555966402620) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578824415) (lf 15571075166) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1318945) (lf 7895918115857467949080) (lf 1318945) (lf 1318945)) (node (lf 139100905971869) (lf 87970057445408) (lf 139100905971869) (lf 139100905971869)) (node (lf 136905372803241) (lf 122055186694156) (lf 136905372803241) (lf 136905372803241)) (lf 3293455))) (node (node (node (lf 172037) (lf 3211631) (lf 172037) (lf 172037)) (node (lf 1044936279962468516) (lf 1008905283047260212) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16107962574) (lf 16577200160) (lf 16107962574) (lf 16107962574)) (node (lf 1007715) (lf 8781496937186935144468) (lf 1007715) (lf 1007715))) (node (node (lf 1220629) (lf 1080971123556745246) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 9297969753449839362088) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 78074452770830) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 8707863089876363362336) (lf 16980599019) (lf 16980599019))) (node (node (lf 981871590655615122) (lf 1026937276360065108) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416524441) (lf 8265096213702441074752) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490593) (lf 1153043559525384286) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023611969) (lf 9445804944504986124382) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 106113677893785) (lf 9150395792063801491480) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341871) (lf 120958292656220) (lf 8523341871) (lf 8523341871)) (node (lf 1925347) (lf 6936642382528994508814) (lf 1925347) (lf 1925347)) (lf 3244321))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 1144019868938387520) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364884) (lf 1062947929356861476) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1728691) (lf 87971265249306) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 878304193461829676) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 8264952087519248678956) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135030266232520916) (lf 1062930885047582740) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672121417788) (lf 8707854084876131860516) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719763613) (lf 1117015865977405536) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 9372081002112122585152) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 693631311650439180) (lf 7315693605) (lf 7315693605)) (lf 141304358969585)) (node (node (lf 55528357437477) (lf 9150666008041444212760) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221944865) (lf 12013633548) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104127590573) (lf 8707583856803861233678) (lf 139104127590573) (lf 139104127590573)) (lf 3473717))) (node (node (node (lf 147337511018506) (lf 3277185) (lf 147337511018506) (lf 147337511018506)) (node (lf 15906218125) (lf 1135032460892930148) (lf 15906218125) (lf 15906218125)) (node (lf 991319) (lf 14765416540) (lf 991319) (lf 991319)) (node (lf 16712114357) (lf 8191345245313766752282) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546515) (lf 1080971124630487086) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 9297969756748374245422) (lf 1515699) (lf 1515699)) (node (lf 105784551419033653416149022) (lf 1153009474664923168) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104127525053) (lf 127558247759920) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 52228882915351) (lf 1144052856904466556) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115557187757) (lf 9298276037806919712880) (lf 106115557187757) (lf 106115557187757)) (node (lf 1612353544697692198) (lf 8117306059743079727116) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 9482770506747171569856)) (node (node (lf 8412526040113757855906) (lf 1008898685977493544) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933595545760) (lf 990869989521514510) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507192090855) (lf 15570419726) (lf 132507192090855) (lf 132507192090855)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 954858788983832622) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989263) (lf 846761400327438362) (lf 6375989263) (lf 6375989263)) (node (lf 141303419363565) (lf 9445426601454356086804) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87970460827784) (lf 116561320050772) (lf 87970460827784) (lf 87970460827784)) (node (lf 62125695688749) (lf 9150539910550412492830) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376087579) (lf 738667313829806092) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284712) (lf 1062937480237809696) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 828750302635262088) (lf 1144021520219095098) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4362543145) (lf 9371810779537410097204) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051105) (lf 1900680) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881518900173848766) (lf 15839592556) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1297071879269629976) (lf 7822176175558769311768) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 9298023808194401697948) (lf 90169081258020) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1117024664621465768) (lf 140746884644876) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3227925))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 11745468579) (lf 954865386053599290) (lf 11745468579) (lf 11745468579)) (node (lf 14430134419) (lf 127555362619424) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 130851816718356) (lf 2056437) (lf 2056437))) (node (node (lf 10182981059645284720658) (lf 878297596123529256) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 417811) (lf 8265006128515753967656) (lf 417811) (lf 417811)) (node (lf 1567305453124927572) (lf 127552879394830) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 17114816731) (lf 11006246948) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521223397525) (lf 1135023667417153620) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751533025091634) (lf 9150548936441364922432) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 17248821409) (lf 1071986462813962348) (lf 17248821409) (lf 17248821409)) (lf 70926889525345)) (node (node (lf 15100813465) (lf 8265006119719660945432) (lf 15100813465) (lf 15100813465)) (node (lf 12953575583) (lf 135804585312350) (lf 12953575583) (lf 12953575583)) (node (lf 68727060930661) (lf 8781316789903305113614) (lf 68727060930661) (lf 68727060930661)) (lf 3375401))) (node (node (node (lf 92919001325703) (lf 3391869) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538393350157) (lf 1117009266290393172) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761367) (lf 120952453488688) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 10335158298) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822230220957885309074) (lf 1008913530458210348) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 8265006130714777223212) (lf 134702322458773) (lf 134702322458773)) (node (lf 1135030266232471708) (lf 84671522537498) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067180253) (lf 9445804912619148918820) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730829) (lf 1080989267981631588) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860085) (lf 9150593983432754987092) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108474425509) (lf 8191048000041778364428) (lf 128108474425509) (lf 128108474425509)) (lf 141304358772929)) (node (node (lf 88255274414894044026257412) (lf 864778000343236638) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96716463925156082222497824) (lf 1071955127001006092) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1135037413930598572) (lf 1044925283033186318) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3424567))) (node (node (node (lf 94568470126724) (lf 878296495538143256) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304812884109) (lf 1135039057962696816) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120967253) (lf 1900595) (lf 8120967253) (lf 8120967253)) (node (lf 16443547861) (lf 9445732849527552720922) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642887) (lf 878307492533633076) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 7822284274044454305838) (lf 2023609) (lf 2023609)) (node (lf 140202833862871) (lf 990882087102545956) (lf 140202833862871) (lf 140202833862871)) (node (lf 9335178535360133824700) (lf 120958896275516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521357615247) (lf 810733705034629144) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021045) (lf 135800423866400) (lf 139100906021045) (lf 139100906021045)) (node (lf 1108016365787996386) (lf 9445471633052583362572) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3514795)) (node (node (lf 8412526040113757855876) (lf 1134999475544096808) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1728707) (lf 1152999578522771470) (lf 1728707) (lf 1728707)) (node (lf 140203907735759) (lf 1044956069359222798) (lf 140203907735759) (lf 140203907735759)) (lf 3260741)))) (node (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (node (lf 1333096279248805926) (lf 1035923582276649006) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1695887) (lf 738678307805233184) (lf 1695887) (lf 1695887)) (node (lf 17248952559) (lf 738671705970737172) (lf 17248952559) (lf 17248952559))) (node (node (lf 5570207763) (lf 131954482839664) (lf 5570207763) (lf 5570207763)) (node (lf 35737416605737) (lf 8264916056523206393896) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853203) (lf 990868892963012620) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315186360) (lf 122056528871456) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10404369013426501148682) (lf 1026927930309902400) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8120639513) (lf 9150666023434607001652) (lf 8120639513) (lf 8120639513)) (node (lf 6510321697) (lf 999920072682881116) (lf 6510321697) (lf 6510321697)) (node (lf 70927023841393) (lf 140753327095916) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1297089473536073752) (lf 8264916047727113371672) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 4362592315) (lf 103363220308019) (lf 4362592315) (lf 4362592315)) (node (lf 8255299691) (lf 8781650055176219508748) (lf 8255299691) (lf 8255299691)) (lf 3162395))) (node (node (node (lf 738671712145571973) (lf 3473779) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 15772000419) (lf 1116994972639232058) (lf 15772000419) (lf 15772000419)) (node (lf 761941) (lf 90163376422948) (lf 761941) (lf 761941)) (node (lf 2023651) (lf 8781641052375011262484) (lf 2023651) (lf 2023651))) (node (node (lf 99516071190675) (lf 963877533915988008) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466515) (lf 8265096200508301541416) (lf 1466515) (lf 1466515)) (node (lf 123709890978005) (lf 693635715602530324) (lf 123709890978005) (lf 123709890978005)) (node (lf 2072701) (lf 103365099356196) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186389) (lf 1035945575126450262) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559963) (lf 9371954901322555981888) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504023779) (lf 6936615359831718608908) (lf 15504023779) (lf 15504023779)) (lf 70926621089857)) (node (node (lf 11208532131) (lf 9150539907251877609496) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 135805524836460) (lf 17114325179) (lf 17114325179)) (node (lf 13429734148749317144620) (lf 8707556835206096961550) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359023))) (node (node (node (lf 11342651529) (lf 3539325) (lf 11342651529) (lf 11342651529)) (node (lf 59927477723173) (lf 1035951070067343456) (lf 59927477723173) (lf 59927477723173)) (node (lf 135254830145686) (lf 129754385449008) (lf 135254830145686) (lf 135254830145686)) (node (lf 8389566549) (lf 1071941381091885082) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 1135014320024813612) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 8855392013067104190508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690034719) (lf 999883788799164442) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224719069) (lf 14898937904) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615939724) (lf 1080990367493259366) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311917) (lf 9150593984532266614870) (lf 68723839311917) (lf 68723839311917)) (node (lf 134705812644005) (lf 6051252709085342334988) (lf 134705812644005) (lf 134705812644005)) (lf 141304224686273)) (node (node (lf 125906229436579) (lf 1080950782457413662) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421857) (lf 720654009127665678) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826572574823) (lf 127552878673934) (lf 69826572574823) (lf 69826572574823)) (lf 3440955))) (node (node (node (lf 9961593105863866925062) (lf 963877532842246168) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61027123601455) (lf 1144052854287220860) (lf 61027123601455) (lf 61027123601455)) (node (lf 8120868889) (lf 17181335680) (lf 8120868889) (lf 8120868889)) (node (lf 991351) (lf 9445804907121590779930) (lf 991351) (lf 991351))) (node (node (lf 3825475609) (lf 1035935128759353396) (lf 3825475609) (lf 3825475609)) (node (lf 1564839) (lf 8265096203806836424750) (lf 1564839) (lf 1564839)) (node (lf 140202699612375) (lf 1114160) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711704186634747966) (lf 140750105870396) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606218076303) (lf 963856092365504536) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138605) (lf 78074452795406) (lf 106115557138605) (lf 106115557138605)) (node (lf 136904835916005) (lf 999876089398820876) (lf 136904835916005) (lf 136904835916005)) (lf 3195149)) (node (node (lf 6912598055) (lf 837764099160358956) (lf 6912598055) (lf 6912598055)) (node (lf 745551) (lf 738671706172063764) (lf 745551) (lf 745551)) (node (lf 8855513644349823500462) (lf 8781650056275731136526) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293515)))) (node (node (node (node (lf 1409392645) (lf 3260781) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160357) (lf 1144009973333737518) (lf 128105521160357) (lf 128105521160357)) (node (lf 16175079631) (lf 1112492472791433248) (lf 16175079631) (lf 16175079631)) (node (lf 17248952553) (lf 990873288056373268) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403111059) (lf 954870333990141982) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681343016) (lf 9150368779262130241576) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16846151899) (lf 1071933686255829004) (lf 16846151899) (lf 16846151899)) (node (lf 8389615707) (lf 140748226822176) (lf 8389615707) (lf 8389615707))) (node (node (lf 102814874558611) (lf 1135014321366990912) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622837) (lf 8265096210403906191418) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490653) (lf 1153042460013756508) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808609) (lf 1071984269427851356) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12953329823) (lf 7896017195049270280216) (lf 12953329823) (lf 12953329823)) (node (lf 4228341807) (lf 1466504) (lf 4228341807) (lf 4228341807)) (node (lf 1941739) (lf 8781713105571002810380) (lf 1941739) (lf 1941739)) (lf 3326235))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 128654538801314) (lf 1008911880117026880) (lf 128654538801314) (lf 128654538801314)) (node (lf 121510330785941) (lf 11006271524) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056403) (lf 1071984264596013076) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 1116999921246863400) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 8264925065921484406828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103322218709) (lf 9933226004) (lf 139103322218709) (lf 139103322218709)) (node (lf 68726792364093) (lf 122056797306916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730843) (lf 1144031966183538774) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325083) (lf 9298239982621621616704) (lf 12819325083) (lf 12819325083)) (node (lf 1876069) (lf 81373255860236) (lf 1876069) (lf 1876069)) (lf 141304359002361)) (node (node (lf 15235080355) (lf 8855401009271242670104) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 1112470481216372748) (lf 1581121) (lf 1581121)) (node (lf 139104127639781) (lf 720654008926339086) (lf 139104127639781) (lf 139104127639781)) (lf 3326257))) (node (node (node (lf 221195) (lf 3441023) (lf 221195) (lf 221195)) (node (lf 11611185293) (lf 1144037461124431968) (lf 11611185293) (lf 11611185293)) (node (lf 5839167513) (lf 990895278289027123) (lf 5839167513) (lf 5839167513)) (node (lf 7852433461) (lf 15570518042) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893331) (lf 954870335063883822) (lf 10268893331) (lf 10268893331)) (node (lf 417831) (lf 9150666019036560490540) (lf 417831) (lf 417831)) (node (lf 69825498701855) (lf 1153006176130039834) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224522429) (lf 17180917808) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 52229017165851) (lf 1135039060579942512) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658900736126696767540) (lf 9372026976508780085344) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1099005867797004452) (lf 8707583855704349605900) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141303956119745)) (node (node (lf 125906229469349) (lf 774711505353801768) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728417) (lf 846775145766289422) (lf 141300197728417) (lf 141300197728417)) (node (lf 110621361578709332567834702) (lf 1044938477172916238) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3350935))) (node (node (node (lf 113811198828687) (lf 1116999920173121560) (lf 113811198828687) (lf 113811198828687)) (node (lf 11745419407) (lf 8412490003615593103390) (lf 11745419407) (lf 11745419407)) (node (lf 991257) (lf 1112519964609069148) (lf 991257) (lf 991257)) (node (lf 2040055) (lf 8117306070738196004896) (lf 2040055) (lf 2040055))) (node (node (lf 88520954912905) (lf 1144021519816441908) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023591) (lf 9298194936729743179822) (lf 2023591) (lf 2023591)) (node (lf 8265145767599913156766) (lf 129751499767856) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985951) (lf 15571058780) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8191210140627843104918) (lf 1116978479696379928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472877) (lf 84671522562074) (lf 139101174472877) (lf 139101174472877)) (node (lf 136904835915945) (lf 103363488743436) (lf 136904835915945) (lf 136904835915945)) (lf 3326221)) (node (node (lf 15503532199) (lf 1026915283510263852) (lf 15503532199) (lf 15503532199)) (node (lf 1794255) (lf 990890334245060628) (lf 1794255) (lf 1794255)) (node (lf 70926084202605) (lf 1153049057486176270) (lf 70926084202605) (lf 70926084202605)) (lf 3277149))))) (node (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 1144008873822109740) (lf 15503515783) (lf 15503515783)) (node (lf 128657491869890) (lf 738675009270349850) (lf 128657491869890) (lf 128657491869890)) (node (lf 13577380161132323242032) (lf 84672327663636) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1155209) (lf 107214464581684) (lf 1155209) (lf 1155209)) (node (lf 1071961176664227982) (lf 8855301933377975222302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869851) (lf 1153052358504087662) (lf 6241869851) (lf 6241869851)) (node (lf 141303956283625) (lf 10737811488) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 828750302635278484) (lf 1080971125435793466) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825639465) (lf 8265006135112823734324) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 1071960074534895676) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 129757271130206) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 35736342749209) (lf 8264852997332330070040) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100905906333) (lf 98417029218336) (lf 139100905906333) (lf 139100905906333)) (node (lf 1117024664621465828) (lf 15570403340) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326223))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 1044928033423917192) (lf 1080962877085319220) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430150867) (lf 990879885126164512) (lf 14430150867) (lf 14430150867)) (node (lf 1007667) (lf 120956211920916) (lf 1007667) (lf 1007667))) (node (node (lf 46732801155093) (lf 1116999920575774750) (lf 46732801155093) (lf 46732801155093)) (node (lf 434227) (lf 7084387486198430908456) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 846754804398522382) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 1062977066146562080) (lf 16980599003) (lf 16980599003))) (node (node (lf 981886983952629915) (lf 1035944475614822484) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622825) (lf 8855392024062220468288) (lf 16711622825) (lf 16711622825)) (node (lf 17248821469) (lf 129757942448236) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590897) (lf 1071986469256413292) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 12953329821) (lf 7822257240352062128152) (lf 12953329821) (lf 12953329821)) (node (lf 8523341855) (lf 120955406835804) (lf 8523341855) (lf 8523341855)) (node (lf 2056427) (lf 81373390077966) (lf 2056427) (lf 2056427)) (lf 3277089))) (node (node (node (lf 747680011046158471) (lf 3187075) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 33538393350181) (lf 1008922875233304660) (lf 33538393350181) (lf 33538393350181)) (node (lf 134154714497172) (lf 103358119960624) (lf 134154714497172) (lf 134154714497172)) (node (lf 9224480056518695862450) (lf 738675004505620506) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136348821) (lf 878307491996762156) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996881045) (lf 9297969755648862617644) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008927827197329564) (lf 1071938084302340116) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792886373586534460) (lf 8781641061171104284708) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386137229) (lf 1135030264486920288) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026797) (lf 8265105231896812109908) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564517) (lf 6936669403027247153164) (lf 7852564517) (lf 7852564517)) (lf 141304358969569)) (node (node (lf 55528894308389) (lf 9298239960631389061144) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862567473) (lf 127555362455564) (lf 70922862567473) (lf 70922862567473)) (node (lf 1135039063399416036) (lf 8781370833098833657870) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506485))) (node (node (node (lf 1206988890263601156) (lf 3309953) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103915460010125) (lf 1144039660147687524) (lf 103915460010125) (lf 103915460010125)) (node (lf 712729) (lf 14764925020) (lf 712729) (lf 712729)) (node (lf 16980549861) (lf 8781641055673546145818) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 7084387489496965791790) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 90169080676388) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131196) (lf 1071978764487606320) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52228882915343) (lf 711654513232298008) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187741) (lf 9372063014101892137072) (lf 106115557187741) (lf 106115557187741)) (node (lf 131407277777123) (lf 8191093036038052151308) (lf 131407277777123) (lf 131407277777123)) (lf 9482770506746634698944)) (node (node (lf 8412490009117514285188) (lf 1026913084487008296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151776) (lf 999877188910473230) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 140203907735787) (lf 129751902421006) (lf 140203907735787) (lf 140203907735787)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 963865988238589998) (lf 31339370061861) (lf 31339370061861)) (node (lf 7449731087) (lf 10335182874) (lf 7449731087) (lf 7449731087)) (node (lf 16175194349) (lf 6051252713483388846100) (lf 16175194349) (lf 16175194349))) (node (node (lf 1204243) (lf 117660831678550) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 8855401012569777553438) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107586587) (lf 76974941143052) (lf 6107586587) (lf 6107586587)) (node (lf 9445854497302812360888) (lf 103364830920736) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 954870336271843392) (lf 1269787) (lf 1269787)) (node (lf 4362543129) (lf 8265096207105371308084) (lf 4362543129) (lf 4362543129)) (node (lf 6510338081) (lf 15838806124) (lf 6510338081) (lf 6510338081)) (node (lf 9408965512754617893054) (lf 15973810286) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1297089471455674392) (lf 6420241640352802766872) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 9298010295745849426076) (lf 9127223344) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1117024664621449384) (lf 8707854071681992327180) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 12550791341) (lf 1008908581582143546) (lf 12550791341) (lf 12550791341)) (node (lf 14698569875) (lf 1062947929088426016) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 140747421515796) (lf 2007267) (lf 2007267))) (node (node (lf 10182981059645083369476) (lf 878300894658461736) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1482931) (lf 9150449844055423057960) (lf 1482931) (lf 1482931)) (node (lf 1567320846489067610) (lf 1062927586512699406) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17114816699) (lf 990882084149395492) (lf 17114816699) (lf 17114816699))) (node (node (lf 103914654638235) (lf 1144030866671910996) (lf 103914654638235) (lf 103914654638235)) (node (lf 94905178124558541550665754) (lf 8855446067257749012544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 1153051256106778732) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889525313)) (node (node (lf 123708011454617) (lf 7896161310237346398232) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114341567) (lf 15570722952) (lf 17114341567) (lf 17114341567)) (node (lf 62129722662957) (lf 693632411162066958) (lf 62129722662957) (lf 62129722662957)) (lf 3424553))) (node (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (node (lf 59927477755949) (lf 1135023664799907924) (lf 59927477755949) (lf 59927477755949)) (node (lf 135254830145746) (lf 122052099334192) (lf 135254830145746) (lf 135254830145746)) (node (lf 8121131093) (lf 990876586591256602) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230218758660702340) (lf 1026927928967725100) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 8855301941074556616748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826911) (lf 846761401468289050) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 12616958000) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6936696433977169445004) (lf 1117018065000661092) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860077) (lf 9298167936022699835476) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307497681061) (lf 1044919785340747788) (lf 130307497681061) (lf 130307497681061)) (lf 141304224751857)) (node (node (lf 95119098552483) (lf 954849992890810398) (lf 95119098552483) (lf 95119098552483)) (node (lf 96718788228421268288241712) (lf 1112519959240359948) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1135039063399366828) (lf 8707601871202370748430) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3473719))) (node (node (node (lf 1171471) (lf 878300893584719896) (lf 1171471) (lf 1171471)) (node (lf 1062952877763625100) (lf 1144046257217454192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510256153) (lf 1900723) (lf 6510256153) (lf 6510256153)) (node (lf 16443547829) (lf 1062977065743908890) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 954870335466537012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 8265006131814288850990) (lf 1564851) (lf 1564851)) (node (lf 123710025162911) (lf 999889286357303332) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872510601273245884) (lf 122058407919676) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 122606352326811) (lf 837755302798901272) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399599773) (lf 135802302988339) (lf 103916399599773) (lf 103916399599773)) (node (lf 9076870068535266394278) (lf 846753699786522636) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3547567)) (node (node (lf 1368103) (lf 1144006674798854184) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 1153019920428040206) (lf 1859779) (lf 1859779)) (node (lf 140203907735727) (lf 9445723835731228196878) (lf 140203907735727) (lf 140203907735727)) (lf 3342661)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 1080959578550435886) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040845519) (lf 1112479278651703328) (lf 16040845519) (lf 16040845519)) (node (lf 141303419347177) (lf 8707601874500905631764) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 136352529350776) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 6641611585233067819048) (lf 62125695672361) (lf 62125695672361)) (node (lf 16846135515) (lf 999876092217769996) (lf 16846135515) (lf 16846135515)) (node (lf 2056315) (lf 15570567200) (lf 2056315) (lf 2056315))) (node (node (lf 10404369013426299748362) (lf 1035935129564659776) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12953526453) (lf 9150449853951027707962) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313249) (lf 127558113886300) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841377) (lf 140753461313646) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10805829789) (lf 8855211858086892765208) (lf 10805829789) (lf 10805829789)) (node (lf 4362592303) (lf 103366106611772) (lf 4362592303) (lf 4362592303)) (node (lf 16040960235) (lf 1062977064804384780) (lf 16040960235) (lf 16040960235)) (lf 3195163))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 15772115117) (lf 1135009371148746810) (lf 15772115117) (lf 15772115117)) (node (lf 6241820693) (lf 98417296932900) (lf 6241820693) (lf 6241820693)) (node (lf 2023635) (lf 1044957169273520148) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235091) (lf 1008913530189774888) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 8265105207707556298792) (lf 1482805) (lf 1482805)) (node (lf 139103322218715) (lf 738671711876317204) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492573) (lf 8707709969688055742500) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506572230805) (lf 1080981571400237142) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107355) (lf 9298194946625347829824) (lf 12685107355) (lf 12685107355)) (node (lf 15369789603) (lf 78074720927756) (lf 15369789603) (lf 15369789603)) (lf 70926620958785)) (node (node (lf 1351843) (lf 9298113859841822457880) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 130853897306222) (lf 12819226783) (lf 12819226783)) (node (lf 13429788193594314407980) (lf 8781343811501069385742) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178801))) (node (node (node (lf 756688309476966532) (lf 3359103) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926403915789) (lf 1080987066341130336) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510272597) (lf 130849266098224) (lf 6510272597) (lf 6510272597)) (node (lf 8389566517) (lf 8781496940485470027802) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080579607) (lf 878300895061114926) (lf 2080579607) (lf 2080579607)) (node (lf 9002857884217955877012) (lf 8412724198492798189612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825498701911) (lf 127553684701210) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719037) (lf 1900592) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615890572) (lf 1117019164512288870) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570810925) (lf 9150666042126304673878) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081079461) (lf 87970325725196) (lf 134706081079461) (lf 134706081079461)) (lf 141304224555201)) (node (node (lf 99517413531813) (lf 1116979579476443166) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744829) (lf 738668407637180430) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129856897071) (lf 1062927584633159694) (lf 62129856897071) (lf 62129856897071)) (lf 3522875))) (node (node (node (lf 9961593105864873598986) (lf 1008913529116033048) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026184060943) (lf 6420241643651337650206) (lf 61026184060943) (lf 61026184060943)) (node (lf 991329) (lf 17181892736) (lf 991329) (lf 991329)) (node (lf 1040503) (lf 738678303040503840) (lf 1040503) (lf 1040503))) (node (node (lf 10330428900450345598996) (lf 1080971125033140276) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564823) (lf 8855392014166615818286) (lf 1564823) (lf 1564823)) (node (lf 140202699612319) (lf 120955406614576) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634616894) (lf 8781641074365243818044) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122608365592731) (lf 1008892088639291416) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138589) (lf 98415821258766) (lf 106115557138589) (lf 106115557138589)) (node (lf 128108608659625) (lf 127552744456204) (lf 128108608659625) (lf 128108608659625)) (lf 3244301)) (node (node (lf 11342766243) (lf 864785696924631084) (lf 11342766243) (lf 11342766243)) (node (lf 876635) (lf 738671710735466516) (lf 876635) (lf 876635)) (node (lf 9372026984762365821102) (lf 9445732842930482954254) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3342667)))) (node (node (node (node (lf 2483134469) (lf 3309933) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 837768497206870068) (lf 128104447385737) (lf 128104447385737)) (node (lf 1843407) (lf 10737836064) (lf 1843407) (lf 1843407)) (node (lf 1153054011731837160) (lf 999880487445331988) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 963877533244899358) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795126824) (lf 9297942731852075089960) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967070875) (lf 1152998479548645388) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 1044956070567182368) (lf 8389615675) (lf 8389615675))) (node (node (lf 120409073885339) (lf 1144021520621748288) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526441) (lf 8855401027962940342330) (lf 12953526441) (lf 12953526441)) (node (lf 123710025212065) (lf 127558248104030) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023808577) (lf 8781713149551467921500) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15100813471) (lf 8264952076524132401176) (lf 15100813471) (lf 15100813471)) (node (lf 4228341791) (lf 1114231) (lf 4228341791) (lf 4228341791)) (node (lf 16040943843) (lf 9445795892225754628108) (lf 16040943843) (lf 16040943843)) (lf 3490079))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 128655344124076) (lf 1080969474155085888) (lf 128655344124076) (lf 128655344124076)) (node (lf 134705007206549) (lf 990882084149420068) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056371) (lf 1153049057888829460) (lf 2056371) (lf 2056371))) (node (node (lf 117108525703317) (lf 1135014319756378152) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568007182266614972436) (lf 9150368781461153497132) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709890928797) (lf 990873291009523732) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419804) (lf 15570599972) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103914654638229) (lf 1026943873429831776) (lf 103914654638229) (lf 103914654638229)) (node (lf 16845856923) (lf 9372026958916594040896) (lf 16845856923) (lf 16845856923)) (node (lf 7315693667) (lf 8707529812508821061644) (lf 7315693667) (lf 7315693667)) (lf 141304359002353)) (node (node (lf 1859747) (lf 9150548914451132366872) (lf 1859747) (lf 1859747)) (node (lf 35738356162593) (lf 806234502648332300) (lf 35738356162593) (lf 35738356162593)) (node (lf 139104396091621) (lf 6936696425724523053070) (lf 139104396091621) (lf 139104396091621)) (lf 3375413))) (node (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 15906218149) (lf 1035953269090599012) (lf 15906218149) (lf 15906218149)) (node (lf 794711) (lf 127555965780019) (lf 794711) (lf 794711)) (node (lf 16980582645) (lf 129752707727386) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671562903) (lf 1008913530592428078) (lf 10671562903) (lf 10671562903)) (node (lf 516135) (lf 6862999539014284247086) (lf 516135) (lf 516135)) (node (lf 69825364451415) (lf 846764700003172384) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104664527069) (lf 999920069864292400) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18144022421519) (lf 1144046259834699888) (lf 18144022421519) (lf 18144022421519)) (node (lf 11658900736126696767532) (lf 9372063005305799114848) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1099008066820260004) (lf 738667307924226060) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141303419248833)) (node (node (lf 125906229502117) (lf 783718704608559144) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695649) (lf 9529876494) (lf 141300197695649) (lf 141300197695649)) (node (lf 110620845065368920025317422) (lf 8781496933888400261134) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375425))) (node (node (node (lf 927837191354310790) (lf 1135014318682636312) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040452263) (lf 7822284265248361283614) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 129757942800492) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 8191093047033168429088) (lf 2089207) (lf 2089207))) (node (node (lf 101715094446217) (lf 878307492936286266) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023575) (lf 9150666020136072118318) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194654) (lf 130851011412016) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358887647) (lf 129757136912476) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8191210140627843104910) (lf 1134992878205894680) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472861) (lf 98416626565146) (lf 139101174472861) (lf 139101174472861)) (node (lf 136905372803301) (lf 8707709956493916209164) (lf 136905372803301) (lf 136905372803301)) (lf 3162383)) (node (node (lf 11745419427) (lf 1035922482765021228) (lf 11745419427) (lf 11745419427)) (node (lf 1925327) (lf 999880487445356564) (lf 1925327) (lf 1925327)) (node (lf 62129856946225) (lf 8781713106670514438158) (lf 62129856946225) (lf 62129856946225)) (lf 3293533))))))
set_option maxRecDepth 524288 in
private def p27101 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x421e2c985e083db1af425741e583da002c0f2417182e20c02817c4950c8d40ae11083008fa30b8c3f387d090931d9c81587688f2f21243cb45a58b4a40ba7cec1950ff73e743fd50858b1e163429a85728eeb21243ba422783b6089a79dc2b11e75420e489891f0e3a246a3fec7fd104e1fb2840c493098d41fe2f7885ca0fb1ab4385507b8d7a16da83cc43701553d867b082a085030a04180505d8992131c354866920b941b61d6906d03010d0615883b3068141de1428f38a0eb1ad41af50738a2e12ba838c2b1068141be14285a3047941b617583e088a71a0c22950378c8e40dc1f78406a0d71e9c0c65069878a0a82833c5a70c8d41961e3835ea01b06dc120451d8a3a40323dec7dd0f79418e2138646a0c309bc14285a31fe140068008a42a0670a142d1903290131d7c500479f90121e7a82fc4691475417621e905ba07a191a82cc18d08f2064282bc5150959415628c8190a0a7004c203500582ea40123c5c8490f15414617b83e0a09f184c788504d8ef21e9c0ca504b8c2a1092824c0f30155411e3098424a08b13ec821c68301d6114a820c77510921e8c8204839815e1e3641c878ca083063423c9034a07f06dc0f4503d87de1694203503b8b4e169432350398c3a10923cac795108e1e8280ac28520291ea63ee87a89f7f1a0c7df50378b42167c3235035878a0642819c243002201fa818c49f024d40be0df82429fdf14947f7502d8d52090a815c65f0dd940660189018a0530fbc3235027836e08ea812c08719c1408e0db81e2955314842124aa595520d14552502186420f82285c50b095d407e0048128a03b143c0c85011806206dc80847d9904e1f6280dc24f049a36223bec7dd0ef9406612e806c8f4f209c3d350178b463fce1218ff3047d40562d185f690bb168c1218019080d2046408884110b9404e2d18406a02309740f1451d89261bfc28e8500a01f0a142d18f84a01b147c0a184930a02131c2648705201719a4373500981321bba803c5a30485401604c9003893e0492800c06b15a13ffe341867f0a093ff6341867f09f53fee0db801a9ff3086c02b4ff7866e049a7facfe301263f0a3cdc8270f353fce0db826e9fe306dc1214fef8dfe140236bc6cb0dae191a7f6c25b036e079a7f4cfe900c50f7e2db881f0ffd0f661ec83df06013fae15a82b300353fa679f85b69fcf1dac2f787648f7720143dd4fe5844203fc02b4fe380b2007403041d983e6076240fc805103d140e192810a89ff140c1fe84fe9fc30ffc20284fc9fbf17b42f384069fbb039c2284f938cfe0ed47c9470b8cfe1c2a7edc6990cee1c542ec86f48fef1fdc1fc46958cfa1a5242bc4330989210e42188569fb31e0440cc84910313d2e33e8f4a9faf0ca47a54fd58b0a3f327e9c3af0e960fa2197c2a9065d3f4617582e702f13f3e42c88569f2b3e541e74fcd8cfa0c9c3474fcb891a059c0894fc985ee0fa27e3c1a707cd3f167de80629f87044c7e0cf410ee53efe21384529f7b1df43ee87ee9f770bec0bc47c390821f0a7dcc0a705791f4e42c87d29f6f15ec7dac1fd0ae13ece2a586469f6305fc15e4faf8cfa160c3474fad8cfa0c9c32f85850d1d3eae31e86e89f530ee42fa4fa7863e1f261d783e28edf1dbc3e442bd854e0af2421c859107520be42182148f6320bc3d84fa58fc620fe420883e9f47199c37442d7855e0b5a421c7b1105e210a0bfc7c1107905ee0bd82f702fd3e860c78f9f8eea3e7642487a29f3719ac37447e58ede1f92409c82f10253e6633e86611f2e0ba434748318cfa199418e868e8ee31dc441886289f2f14d42b84f958fc21f0642787c09f271abc38547cb8ee21f2c17147af90821eba406c859101920b6417882c9f2319bc16a43cd8fbe0f323c9c1e30abd1db63b687929f1f0ac433f86af0c8d3e3633c85310ac90b4615782d085ab0abc16a4f8b873a1a7c196c2a906593e2635187089f0f16747c2c1b704793e0e07181089f031fb43c7c8270f1d3dfe21384468ddf126409242cf855e0b3a375c6ef0c5a1baa7b5c68301c6109c22845618cfa19847b4455b8cfa3dfa1f5c67d1ed504362ad862f0ac1041608682eb02090f9e1f582e707cd3dfe19386630d253df659a8b5d0e6a2d7a7bdcb3b16ca1c645b34f7982de3dde04c81249eeb19b42ac4f738e9a0ebc3854f71864a08a240dc81b0fd720e43f54f6f86461a52225c67d064e1a52221c4430c62112a115c62d0c7a1102113c22705d208aa7b4c3270d2526d67b489b5137e115c4e14f6d86521a527b5c3290d253da64d789bb08b626c24d7c46108da26ba7b3c6610d193d9600f824900c63d8e14f8f618eea21243dc4f5f8ef23d7641387fc9eb708040ff85f49eb316742034f5784ca17223d5c8050f553d5624d86469ea7183c2cb85c89ea309dc03a4f4f893e101a031c05900c53d3630c85c89e97197c348407580b601d27a4c32107d13d1e2ff85b49e8b0b8c3df88590f953d0e3b9877f908e1dfa07dc0fb06013d0642387949e7f207c402877a817712a432a86c2816702cc05d801a9e7b1a040fe83009e770ed435783409e73106c03f4f37864206ac0854f358cfe17c4799c2050ae5175e2eb81f504f5068e03581a302ad3cc6035826e9e5f0c1415381c906a20aea796c0e308a13cae1828345079d07662988562839f100c0e781d90035) (q (ReplayFast.packedGroup 6 0x468e5a4846f16a91a1623a868508d22d1a8d0d08900ad412e209904aa33710dc8cd519f84a217fc2db5147a28e1de28cec479015526be4d78112a3373f8c8cccf5f0959465e7ae84b2a32b1bcc2735193893e05bc27e50a7890e429a8c8c265231f1674120518d886e42823cec79d10010b0e07f82c30191462e0949189802a09028c3c099230b0cdc094518383c6079c2bf8830a3031c3438382e70c5a1a427b9c4ed1ee618f479646a780363fac0ff83008d4b1a943538406a2ff066403d8180a2fb0ea4838517b8d321bd28bcc655061e0d4c7dc51778e7e0ee42f78f88a2eb19ac354907105ce0ec42c182d0a2e70e641e851719fbe1c228b7c62b0c6e111a1a0c11b068145b62cb85caa2d71a8c38551698c321092285c4810a15459e2498417080d459600f825700c5458e3d78850a2c3131c266847f0d6a3f863e788170b6d1f161ff8fe109f60eec38447b18f621f1289bd1371eed457e20285c8a2bb1014263515b805e05240365159893e04cc7bb4f79825a3de2897d0a1090244ba295c6d90a5613248abc4050b8d45560ad8072a2a71dfc3db4ff981fe3fe28a8c00f00ad453e24f8180a29b165c2fb51458cde4512862c5a32189452e3549070a24f127489347f1903e1fc28a4c0270a8a0fca8a3cf5d20ad44163b89104a28b077c168514384ee01da7a8c40f1ea1450635b8517096544fe18586748f5f1ebc10a513d8992131c33486a50c8d44ee0498172a2731abc1da8708a26f0ecc094513590661b02899c159031d44c60b1850d21ed44be7ae83f8a25b1e0440c8f46a257040487791298f0e2002893c5a7080d44962439057886a415a891c5451e8d448607584549e8f164c7a3502b843240aa88fc77d1fc544760108060a237102c3e751198126430e00e90c31fc5445e18d82d2a22b1e44400511387e22452888c11b0485430e3bb878d21e50a060db90c284fb09f4140510f88ba063a216c42d08a504062868100a21b0a3c54a510b826e442604c8128a20f124c262510590961b02881c1d5003544063eb862882e70574022c48d0225010e0218045060105c60b981708f2b121c0ad81130f2a063a87fc01103d11eb63e587ad0429412621b9048a1fb11ac239818ea1f7056403950f982c6143c87bd0ef031e43d63d38782a1e710e482450ef881a43ba878c093015543be0b180729e9f165c7a750ed8636042a875c5a31e9d43a611e824103f20ec4143426b84d600c403650e784ca01b27decfbd202943963c78778a1c70924031508d8cca4232870c31f0449437e206816700ed437604c80c921b7074400d50d9819219c406550d78a56132286ac59b0b32191a869c0c90196434633882d0a19f19bc16b50cd837e1572865c6d90b9543263be87f6a18f0bdc7c450c5850a090a846c31d0d21034e84682d2819b034c00480cca187097c0f350c1892e1264838480f8942191a405c2850b051526407880b0a9142fe3ba8062a17b1b4c32350bb8db2171a85cc77300c542de1da86af0e1d3ece2a88fb285c7204c17150b5884e1142859c79b07f142c624381168203120425640fb820203ea850c481214142be3f790ad8efa0182855c3b120e142a633486e8a14f024c08950a58d620d02851c30101cb0394074801a9e9f105c7a750a18a1212b284fc6b70c0616da28ec4170a3942763c888208a7706e429d509b886a0fca82ec4810fed218e3eb8862a06700740314837893e20da80ac43b07e53fd621b84ac9fdf121c3e74fe5891a019a7eec25100c914ee2a685670a753f6e3c08fcb8eea0192795c167106a26be002807290cf164c13b85e090cb10e41f94859901e20cc361484f883640ca426c2b120b9211e02e8ff480cf0074033484180563f9241bc4171fdd20d602e8fca83b319e40ec468588f626ba2b2c6790ac9158e33c856286630aa419846758cea1a1237bc6770ded1be633b86f88deb19dc37a411180ba044208bc05d022d045602e811482270174089407780b601da15dc2a705750afe15382be80e3016c038407980b601e2039c05b00e51fd61ca8f2a80c30164030406580b201923f3c41b20291f5e3f387d68f671f9c3d947dd90821fd23e6c8410f991e763ee879c8f231f743c847878fba1e1a419c84f1099202e427880a8f6b21643da4805900a219a3edc8050fb5209e41388648f9f211c3e74823908e208a401c847100518a641b86288feb20cc31447f3906a18a21fcc7f307f11fc63fa83f88f9f1fc41fc42e38f9e0b8a3e6c7cd05c53f5e33e8fd69f870e947ed4fb58d023ed27dbc6811f6d3ebe2168fdc9f1319fc7c44fad864e3eba7ccc5751f313e5e3408f969f4f1d2c7d34f738cfe3dca7b6c67d1ed93d9e33e8f669edf19f47b74f698cfa3da2383c67f0e0d1c3e33f870e8e1319fc384443187da10c2349c67d0d251a3e33e868e8d1b19f4346470d8cfe1c32051c2b501451a4633e869085a70abc16945718d0215c2799c6811e6515ce34085728adb1a042b64f2f8cb63cba2b7c6810add14ee1f7853a9e5b1a0c796444f8d06113a228c68308a1115634184549f0f1d3c7d6458384be3e1a2b0c5830ac1019e02c80931f86019a84cc015046604a2817c497205d425e7de83f2a12b00b47fd50938a6e006a848c3fd098d20a64028828a11f1bcc2f0508d8066079a845c6a90481422601f80410601) (ReplayFast.packedGroup 6 0x3eb2155c3ff0b95072e63681cb04c6167495c86e50c32172a0e6c02121c5072e63681cb1735034e06981e48397167495c8c5b0a3e16a4952802118e6091412f80630ef61eac3ed81cb048a303c6248c3d183e04c40e6853d0c320aa415385c70a560d6a0e5c2d90c4e0b7431182a905560a9c94a836106b230d41e481cb22c61afa639d28d0b3a316c01092bb00c61dec3d587db25760aa41538c49187a073429e85c90b9a185c1adc6b518e60f1c1ad52bb849a094c61a52b9a54a318a955c02104a64aac0314c6b81be060228fc2ad055244743b98f41022e11fc08881591e561dec3ed92bb254a0a9c62d8c63173631ac28f92b917f603f40a081b309920ef435a835ca5730ab4154911d0ee63d0408b847f0ef61f6c15392b90866131435a8361049a312295dc2ad0552307c0ad8fc1a23a3f0408852b980420ab4153883922394ade1e582a0a56b0eac14352b38dca4a4a958c59d255f1b942e652ad8bfe177a871d0e304924aae3bd87ab03994a9e24084e4a54b2e6c952808b183d4a968588c0f228e11fc88e877b0fb64a949538c48a55305640955147a28e4472953d295230e316a952d29d17f54a8e19b91890245426e29e909aa52b093494a52a18cde1562858d11d1f820ab415490b09f533ea42f9529f813248ba94ec021055a0a9c7f1843b1071484601992109f7b00847de8fe2839b0aac153801f039920e641c8776a537186c2e552998f1a1e92804c13720114a5615482a725294a5e3a88fd6a52b0f141ac51238496448a949c499027a132a948c59d066608fa055c0050f461e2c055484d8822146c426528f88724522946c02d043e06dc2a981e69ecb09dc7b2528b8c5e19842b98588a5130ca43485287803208f2942c43521414a0e05a801aa50312dc203527f8b3a172293ed08d0b1d49ee24084ae8ee31dc442586c2a4f3101c814c3ed2051411e2099046a4ef198c34650a589e61c2a7bcc49f1ef1048609090a4a42f058c206850d0902485a93ac02f00d949ce28d8424a4e3109c227525d8902446a87bc16321ed218e1d086a1065a218c37a417fa4ba05fc89f526f8132048a936c69f0d8549ae329869f0b5a1b02934c65b057949863299260a4cf19c40629116a4cb0c4c33a526386ae072415d52618b661a7c1a786c0a4bf192c33a421183e20842225c5850895497632882baa4b719ac16852598ea60c8c7a55257817a053a92ac0df02f1494e1dc870ca4a31a6437b4fc580423f12927c3190cde077416a524b8cca492a926c31d05a5492e18e8692a4930c7433282d0a48f018c1b087d98fb21de2922c6e50b95490e1f691caa4831cf47a5523f86461d243e4523d8cc60faa90bd21709c9201e3c38806a4770dec1f3515380ee454c15042c1805a0b0410d81e2853f0a7c18682a0a36f09848db5239848e41a291bc14d244548d609d806ca467007c871518589324612918c6e30c8d48b6249841124593fde24c813d1fed48be19b8122a30f04d48c3522d8a361402915d153053d488e0189222a4530534913c02f04c201b2912c4030bf1488e133806ca4270f1c9095221864a088a90fc2fb04450b3e18d82cea43b168c2fc521b81e6063a7fcc02d1ff14866078819482bf100c00d40738072057c0395217900e1e1c0395215802a04a2909c6bb06bd01c60ad81910f461e843cb877f00ee01c41fa8113800a044a908c2c703c5483e12d8f84a41b085c0da81e2a41712bc904cf5f00c9481e134859d23dd48162ab854f0c8d480e35e85931fd14806154839f0fa147fe18d80c5021147f60f98f8ca3f70df437551f9866e08fa8fbc25f201947d60f381e503720b2432351f3890e044a8f8c50d090207b28f7c1b7066e09028f6c25100c5473e1e591cea3d71aac8b851e98ffa12aa8f3c54500c61ddc3f5909aa3cb12bc8f1d0ad10013f1612b8fc5229147860508430a3bf14848eec61b0849476e8cc8062a3b31ad428384aaa3af466403249c3938606028eac055064a040a594cb2908e211ac5984b29964a11dc59451d38f461dd488e51d1836e07aa8e7c519032947363d882be92db0ae44b651cb81c6114a8e4c2f705ce042a8e3c43912e5471600a81e8a38710e405751c192e228840538a38a37f094c03151bd829603328ddc4f307761c326e6cdcd0a8a37e28dbc14d00d9030e17a83e8816f030c05b801a9aff11443424ad1836a1004016804100352b2e4fa89f3068a27da3cdc093003a1e6c08b4ac9a36e35fa563ceb31af12b0e5618ad1158e0d145654ac3a3762b241a68ac2a3770d241a98ac09da33cec2fb40e1818a3b4206ec0e101ba006a13fc27f05060c028dcc6dd099946de1288eb2a12b100484a4f2b9e821dfc2068f2a8c1b18348b651b58a9640ba8d9c0e70035469615981bf205d1e6e3cd877900c53b4633882d49d6f46946b74eab84b2095c7554eb39d6e3b441298eb29d6f09341248eb69aff46bc6bf82471ad535a66b485451b2d1b5636a866d0999270e1db83b3200d26fe33186929377270c8d989bb08ee26fa8d9c47d08f22d524e1c45f08ca119c4e151b193ae274c23d8966a35f0944125824f1ac144fe328913e905720fc41551ad93ca11ec4b451ab880a0ff48d4c6810cfe17ca8d3c40500da002c12051a584aa357a8d1c033019126d620082f3008e3faa342c9b50d0a468c231845d1699))) (q (q (ReplayFast.packedGroup 6 0x157a962c52720954b0e0ae8bfca0e71adc83952c18cee19e42ee52bf893204f42644bd3858e2f4a95ec52720712fce09b8bf2a0cf090c2d29066a20f146c88350b982e642e2887c457221d49ee286927aa57714f461f51b9829646e295cc3dd025e06ca95bc007019d4ac635b8fe8a5570f2c0ca41b987de06e400d52a5855e033a951c33704dd4a7630192b68b2b165424587cea52b1264095529190861bd27b1cf6323d94a368078ce6a14f169c11e416d82da429a931c317060105ce2058172a4bb026c220521d903e3d1a60cc40b1831429e3138337025e1014093479da4261e748535213890e3fd28f9c7431f1147be2c9925c98371af460d4f9d8a1a3e748f851df8c061ae439d51d18cda11028d3c3390c8d468e21c90f0a32f1d7c1f3516381e6065288dc3af0e19442e8cb87eca2130cac1af51038b2616da2d5c5ab095542ce09991088a9314c42a48562a163106c33f8681050a487262fc0ff18bd426e1c081e89d031514740507b86a605fa834c09d0035407e15782b303d1401600191f29fc30abc15986330c8615640f44fc1805603e404b80ca8437086c10b830098f304d40944a9b852a0a2c54d4c5f858a468a62ec24f20d131460db8c5084fb006c04b827c98b303e404b80ee98a3096c9084c4f82ba40d2626c14b098d311e12d900e987f096c8e84c35858e46f2619c24f20f530ae24384ac983706543fd84b29833164c2ff8fe09823052480c4c09827640625ffc0df013a1bba5fec3cb0a2206425f3c1b717cd2fe609d8bf38932132a5f3c33704b608ea5f2c15d091a13925edc05d091a42cc89d43dfa3e21af41ef4bd984c20cdc09c91a7203e01b25ebc8190f712f563798b3e97a7026409a91a282e701740b94bd1893e458a5c7c5550c8d2e162a2824b0b692dd61d683e096df14348f887fb20692db624c910a9583145c4f9c3c903211fbe0f09102839b055c8b18154839710d421c8bfc82e712343e74117856a0ac409440af822e072c057817317a902be0e68117015e072c560826317b50d862ce85c6822f02140e68117170a2b040418b94839b045c05782450042018c3bd87db05520a9c2ce8c4706c21ad461a8c510c32171a08bc263015f072c08b80af02e7022c5ba40af8396045c5ec82ad054e00845ea8ac117b607345f286e50fde2f4c7e0806102ba1dcc3bb8be71e821e3428d849302e602bc264814b17a11fbe0e5811717aa2f645608bdb039a2f9437287ef23ed07360e5811717b22f545608bdb054e42c494e8bd317a204d45b6926313e60b1c5eb81cd0a7a47da5b6c249240e2f5a560c02123bd215e24c91868fb3018c3ec8358895f06dc906435d8ef23d7494242a58cda111a08bc085054a0aa41538021095e2b041ae81170a7a0734030877b0eee1f6c3f5885707e6155c2a7843316de093494a835906c22db41e386b5205e30cc29384c496df14f40e68c5e822f0d7456084af082a0aa4153802124fe186c030877b0fb6045c126929506b20f1c6194117804201843b98f41055a0a941548b6f0b3a173436686df2052101c23f8499022e302a560c4af004231741ae80610eee1fac84d802100c21dec3ed82a91582306c12691ef24261ad4619861b0b9d2b0601080610ef23d743bd87db252a16742e485cd0c361ad477a851722fd215e61c929518250d762578c47183244743bd87db0b3a30d415482a70b92173430d86b506ba3162257c021095e14f456086e5171e07343f788570aa601843b987771e821fac1f98c11185605ce21982ad055205cc08b847f099613140a5851b08722ffa42bc021182630147e0806102ba1ddc62087eb0a36124c42b83f28fdf14f40e686e500421264949843307e61fbc3be92071fc6461c5fa4b8f81062e3a560c4af0a7a2b040e68c79095e14f456081cd187e481c94e84af0a7a07345fa81350b3a47e403d9202958331346048bf9223a04d43bc90051eba4a1462744afa5622b04257911b21624a745f98c04895f2b0488e87791eba30fc903929d18262fd409a90051882120428684af0d6a47da62bc099026a315a61fd207187d315e01982c701a12b0662b82a9054e09248fb926306e60e14560526385520a9c4f9836d13e92e160418b84a237020c5d14c5798324ac402c8c4d18122fe488e8135200a1dcc3bc8c4f1eba120428684af0d6a173c2e6860f0b22446c62b52478946203a63ccc11216231e262fcc390aa6317a608cc050aa6304261ac53d188e314495585531869483612090ab0479480e2ce92a297f32fe494e8c4c981330248588c4ca3ef16742e651ef85520a9c010824d248d31760108c5d189a309c8efc24d252a1f640314bf397e6474601982c723a145fe21a84b2a2eb003400c81e29f830ab41548fc0a2c7026409542d18cde0b42879c62d0c761572871c68301d60c021aec3c906b943362ce82410a764332847c40b211d31e661f855318f1437606f8106a02b14f435a85ce9fdf09649014faf806643727d6c05d1fdd3aae01290f290cf17fc433417f861605fa639c65324c531b6393925e98b7094475542c380560b0a4dac2f1136931261db917e987b009480a4c0f84be4a3241bc26325211eae016920c8d7f10448ef462784b647ba311c36d22e9167e0b788368a7716748fb40e18636038228fc0e31f7d0d6e2cf853a85bb1a0c7d742d98cc2) (ReplayFast.packedGroup 6 0x1b120fbc1f700354f1e3268674a78b29242388a62a7871aac38353c183f20a1a977c651227e44d689a883ca41b167411f50d5a41a435436985510b9d48362e485cb0aa2152c97751218d624832277c4ef22414efe320863b09492076258881c9d033a0475353bd8c5a18ec2af53bb8c8218bc2204e6982c6056c734482b905619d29dcc57d1f6918262ea8608a76f0b7400d80ed08a94ed62ec86098dea18249d9c82d10bd4ec60e38ebea4eb051c93a53af85ea0b9c11153ad8266406293cc6cd0b761b7c93c53ab8bee17cc1028570a7533cac9cc53a782ba3e8488e53a58fa60e8297ec15925f94e8e0b1921aa7431044212539f8cd23dfa9cec1391de94dde07990f0895f1674257527584da49d2415c82b0c111b1e31d863d08a20bec2b946c58632496a310c6c50c421b1a0d0c3ad03420602581c357069e2c0a7d8c1b107c13dee20a84249adf19447d8913e960b0d1c1aa835116092da699d8f7b16d22cfa62dcef1235e316c6b7535d8a8a3afa99dc6f126ed48ae38f922aa4070d3499d5173861e45ca89bc2632405219e2078866a16b026489b43a187424d7262cc03f18b131b61898c6c9893037c624442d81d642d2073c0e708592136249884ca3eb407c8fa513d880a44f29cdc6ab080d494e57c925316b94e663b9911ca72f199c88353958a2a475a7fdc099226e3fea9c9c4d91ddd4e46206805b0f9d4e3e2908eeea71b05dc19e8bd08fe3164c3f88f46a71717cc7d4907ca71314b4825538787963bd29c2c5932599467e2c9919ea64f10d488e8515264d479e12b801f23cd450e2079142a0d741ac3c150b589de42d29c1c6b70d7a3bd25a8c9b308fa2d42806c25b20194e0621d919920654b4e00f8062a1372d545a34eb3a136079a5aac46b08b211c45aa4b498bde0ee43844b47968e117c23b8b4898b7316c7594ec588724b4a5a6c24904a23b125a3cb4708ca2d329bfc45513754df61248ebea6f72da47bd8b6b96d22daa9bbd37b1ef62da49bb537b8e361c8c38a8b40a6f30edc1434b6b8e5e2daa5b4c7350e3e2da29bbc71b0e262cf25b4c72b16d148ae389871d1665425e010909700c542be01090af07e501d69158074a437143c90d5375a276024c3cc878d1d5546368c68fe2a6e7126409b84c6a15b04048958801000242b219dc4a30675435e36c90d6a6e309948b6536f8c1e10929b6c1cd20614dae01790e6a6d31dfc7a84c4d8a363132619c5930bfe30ca9b3c26d0db6183284fc25100ca1dec3bc881f1eba427c1fb9072a6cb14848254bd797ae4a72627c50f189d4d8e09c92228a73080429c857084fb06dc13e5361864619843ae8690a0f71cac83d5173830e45ca976c2bb0f62084a7fdc4430132317c5658645045600b48448ffb018a03e4180821b036a07a400d866d20513fee22180991596191411590d920523fea565c62b25d919163228633088128ae5658a2b143e0d1c5104a2b86a20d2c5154b5fa6c24d8c598872316bd4d8e390873916854d8639a87330e362cd29afc033058e07aa084c2fb05d2042287fc02d21fe015a9aec6a1065913c627884eb080d4d6e01681e70632086c8449068a557145c95553598cc61a42829c3af07521aca79cc41b20a63ce29abc6330c8a0abc15a844101a14d562cb9166a6a70acc15890c480a7014c026801aa6a30ac41578a4314414d3e122918ea69b098c8c7c2b30562463a9a5c21f0ab14d262e2855ea68f0f14463534580d6272a9a1c2f105de0acc158823b0482168c143519185660ac48c8514f9e86447208bc2ef05e60ac415a8123229e045a9a0c271200d4cfe09d93349487290c1a68a2aa67b04f499a533b8cae49b299cc6570d3e1f8c3ef87c30fa60af419780a5021f043c0a853378216032299ac499022d4cce065831b01a131e63d0818e8677026419d8c78a6631ad47f4532f84b2440a996c2570b714cae85a84caa65319bc32353279ebe12ca992c32b039946d62a891b4904f0ff4265473b8d72440c39d88271039447e35b85170966447c4005323865604aa7f2c15d1fc94c8604c8c78a63f121c839531d8d7a12ca8c6cf5f231946fe00f91be9f5b3eb43fc531b9186071c4674ad78c7a1b9a54acac5152a071c56b531981c611525edc40b17b54c5e06f90d2a62b12fc0674fab8c623eaa1c5cf9107154c4e0498110a6231b9495f52318dba4afa368c6d124612ffe09e8bfea61f19f4340862b0c6a4b52986c321020d4c2e21e809b01954c261e49054a60f453c0945305887210d4719530386ce04aa980c2fb05d2041a97fc6a704060c0297ec33702554bee845920ca5f3197c37452f786562f4297ac40509954bce35d84b2a103146c84052f1893e461a977c6c90c8d4bb631b8440a32b103c246816723294bae84686910cc207a2974c3af0bed4a9615a92a4a5cf04d47bb52e58d0219f42c652e3855e0acc0f15185827a4612970d2bd0d22163a90ac33723f208ec2029214a4c70abc9315273882249ca96fc49910994b768c3840523f11bde7e786f6a5b71c4c0bf52d985620acc12151038d72440a96bc2f50ae54b562af858a87f30fe4258cf5d09612ec61b68240975f2ec45d7830087130abc1588388a5a710d471352d18bfa164c967c6b91fd14b360108fe8a59714f47f651038bfa440a923d24702554b2696386670b1d4b1e2c7858d0a6a)) (q (ReplayFast.packedGroup 6 0x1a4408383d70eb61d2402a8049047e1622302c2cb24c5176677082571fda3aba165c2cb0376080c11d41fb844607ec165457b93da279425489e28adf2d346c7824b1ac910c6990833b101d0b2e0dd815f048108fe05182cb016a03041b18379055e1a04931820100a6057c359902927b1014e200801a809b028c1bb831b055e10c40d78393009a15bc16593ed00a61d7c1eb81bd8b1e3cf42c34053863610c40d783930af615bc051837705964fb405a81bd080201341ba837925ea0d8c11f805307d20be48d2456f86364fdc218423f8b164f7c11f41bd81460de421881af07260ddc265404d81460dd421881af07260de41bb92f506c6462421880a306ee0de4026851b1e5a10ac995404d98e210c40d7804d075e0c6c3a683e8809b028c21881af063601341658106809b028c1bc8377086206bc1c9857b25ea0dd41b1831b055e15bc02682d5018206f41d5823e837b0fbc1579263211206f400d404d8c760fbc320802d009a47d22bdc431035e43b22b7d02f27c510c6051837706f21334070837706f20d8c264840520190f6610b93f4809b00b402690da859f028c0d5837906ea173c18d861b059d0e4e18d80c5020d0b3e1f483ab106d0b3620185cc83a73f8c87280b0837306bc3af83e8834b299452484a914a5028e18d80a305ea4f6a0b2c893003502ee1fd922481470c6c051866b01761d4c34840bb814605941679409034a4f4c1c982f928064f849ea82af0176503c38883d90eaa0c6c085926700aa11dc517929114b905960d780fd8eae0f9a05dc0bb0e22503a05dd3d3059e50240d293e127aa500c0518393146a0c6c92d902714e61a8436281ab07ce1d54a0840a383724f549f0940327a60b3ca0480bb02ca028c79b929503a603f413783e70c361d820e9c2cd03a6499c17c82af0ade090c8338405086115be1d691cb263210ac28083ff1fe106e618d80bb27a60be49f093d524ce0abc332924905a6074c34883d9021601240dc4165863602ec8a282cf281206949e983ad0726500c9f093d524ce06bc8cb83e70e221d740e88165141a272c50e8a191426285c32c85d913be499441d8fcf24a245ec26784e30ba217545078a151e5a19042c7856e82cb0c6c9339145278a499c1c981d10ca615ec5358a3313aa29bc0b285d913d1059634f82a902c915ee93381d10ca615ec53985d913de07c41899265052220ba2ecc1d700aa4eba2bdc5ad0bb23f0c42f882d0c090746527847114e102ee1679409034a500c9f093d50af614f405d8a0903a219540d7919707ce173c3888809140a29b42d789e6901320242d989e7a04e2b1a404ca07140217647e185ad2766181a32ad26727de1334a0086550952202423689e7140520262d9920d1dc1195623689e714e107469ea9403059e50240d293e10af602ec504926727de0744127824d051a0a2432a9197099a500440484a913da06ac02a83e70c3a3dc2404d20d1b1d1956536834f146507462bd926727aa0b3ca0481a527c2500c05d93ef14120c6c0e88a1b08da27ec0d7919714020a444ee854980aa042a05dd26713ce152450289f9140e27d4501869f0e263bd49d2884b017649ac4044549a41a409c62d41d1a492070418d866505a6499c50289f9140e22144f88655146227740e89283009a08a42be858513fe28042ea81f50b5a1522518c29114021d6ca07457b859e50240d2940327c24f549ee857b13cf409c924457b9d9e0c6c9fc8a311426299c53289fd14c60a34144871310c629844f385db00aa08a42bd8a5ea82b28144fc8a0713ea280c4ee86550e264e9441d9264a7bb0b3ca0481a528064f5418d93f927b9286e51a8a71069e280a404c80913f528265048a1b069e27c292bc64f0caa29c20d2c1a524ad504e18981f104254a463508a5d1422291c52c8a5713ca193c2ec929124c950465398a1914d627ac14893b4a8135024a07c1ab07cd19de394871714e505960f886770626499441d87d31f9e1f2c198816524a150260439408a81b1d742c7540b88e228d2a04c2af27a60be41ec90eca80328bca008a5a859f4f4c1d693d506360b3c2028127034a02f40835407802a090a167d40327aa501c05e82cea32f06bc8cb5407a8064f549e983ad24de0b3e7f882ce83730b3405a80c1055e4a0c0dc84010806490c9f1540583560c6c043810aa52b06ac94a540386360eac9ed40a3863602d405153e583364f92a00c34f13f529d638e8a74a7ff296452d871314b94ff69f387270e2629ba9fdd3d927c14fe681382d0a7ef06bc08353f5836a079a9f9c401098d4fc6535847114954fbe4fc8a2d069e293a9f6c69124b21d7426653eb8cfa19fc3b053e98aa6163a9f3ca6d14e21c6c53a53e5875a4c1a9f1c4310d66191a9f0c67f075e498a9efc3ab0d0208149315307824605e294ac31b020d053e0ab9295029d028e16986310145048e9838122a7bb2994518834f13f94f6610093d8a7b706ac1f053d9840e4a0a9ebc88f111a116c44b53d587524f4e0d5831b07c14f4635e843b149d4f3e4fd8a05095227e29e6c7ef05a14a0e060928283ef07ec0fb537983f201ec9bc521f864a475402a921e98f3056c7958c788157058c87c80ab24354cc69989106a797167412f853b036e17242e585570a9e4bec35490290c8e12842034f678d1a3d9c32f85c6a793058c8a146c583ae) (ReplayFast.packedGroup 6 0x6e4051824505660abc0e88581039e07aa0e8c04d0146091415982af03c6073e0188b708373028c12282f105ca08a40dc404d8146091401692e3043e02d463f8251178e021c02641b98c8618cc157855903c9028e05180b58c3231ba051c0a3016a020c5d940a38146187463740a3884607440e780a3037202d42fd82cb0476020c5c3423b80ca1dec0418bb7213e0f2c15982b1103e1eec8cf932f1e8e4a7415186b504e2020c96c823b174a2e5c20284c9098a4cf412d814b08662dfc5c58b7900ca007c0e3809310710b2e05a80831775078628692a683a3021405a41cf839e02d40418b70839f020405a41b9816a020c5c840b5989602d417880a30c8615ca05ac2f105de0b9417980b5037218745d741b985de02d417882e505e62ebc0518b77037209dc5db41b985620acc17882ef01460a1c1218591268618642fd8bb717762ecc0dc826104b62dc45c5801f1fd24b4c3bd87bb10520a8438c886683732ecc5dd863f0c660bbc1728b9707c61b9c0e840b5839e02d463786190c3a190c31992d50c660b9434840b5839e028c01681b925c617040f08fe103820bc417782870c7e18cc17282b1055e18742bf83e30dce02d41658a9915c22b9c5788af3060e195c1ec42cb85620abc165830d088a2b945758b0115fa0d1432883a2888b0c3415882af088a2bec5748ae303e60d2432b92ec888b0ac4157872b20f63bd41a48ade85972a5c54e907b153d02d6165828f016a318413b8bdc85970bbc31f870905620abc1658b43161a2d1458d8b3915660c4c32583d9869a0e8e0f992ec85970b2c1d18b371682108c2ed922b190d0e8e0f882b1055e0e8c5848b17060e195c1a692ec8747192ca0987130f66211493242cb85620abc5518aa7155e2ac41a692da83c3073c016825b25c5073e0e78c6e83a30f1c35c8af280eb09dc2078074839f028c0e8821f05e20bbc14382f3008e0acc15882b52686073c12141d185de0bc414382e505660ad411180510096057c96c41b9805a407a060c02507e502d615882af154a0ac4157834906a62a82051c613009a021c3098c530c26183c30a80a318fe022c15982b1178e3f743bd87bb190230b49a0929c8147184c026c2f105de0b941798bae807b0e8c06b87ca80233cdc0d580a30636078405182cb07ae07440dc804d0cde0dd41b1837906360abc06080b50022010401e908927c218d43b0855d0c220a1c11d40c187de100c2ae855f0c2e0b3a05ac04d06363e4405a80c1003614dc165866f047e15741ec86170abd0f660e881b901460de43b093fb0b190b2e18d80a305960786163810683ab0fb4264844880a707840ea866f055e1fbc0af805307410b2e18d81fb009a19bc05183d90a6e0b2c1f443d98636028c1b1837503f608ea1d0c6b3205107461ec81d0873b0bd41124393a58e0432167c5cb0abd0b2e41b855e83a30c6c0d781d103f60b2c0d7839301460ddc50681b908e22862165c2cb03a206e4051837706f20c6c0d783e9075e108c1678a6b13d24ff41448edc859f0a3476e93fd27ce1c5453942cb83a206bc1c981b901460dd41bb836306f20d0c18d81af07d20ebca0a41fb87560fa20e8c0a306ee1d7c0dc81af07264fc4051837706ea06e40d7839303f60b2c051834306f20d8c1bb81b9035e0e4c38883a103a21a7c2d886c124ae192c52642cb81460d0c1bc836306ee0dd40dc81af07261c443a683a110a2212c429883f0fa620b41ce844505961a7c63682cf14324f7c2bd42cb81461c440d7839303720ddc1bc8a710596293a2bdc29718da16c45348a730baa181a222ca0318da28121cec84b0fa6028c1a1836306ee06e40d783930e9a0e841ce83d9863606bc2a443a1a81628b21cec3a113dd0b3e1ce832c8597193c93241b981464a5405a80c10cfa0dd41b186052119040e1d7870a81f701b404640e1875e1d241f4404d820647fc0518375020603840628671009a0c6c15781b9020e0f5407d8637088906e601683d8834b1dfc3c44103a80a0b2c94a80a3058e040c167837506ee0de418d82af047e15ec0d281b90cb2365c6cd8d771d7e1adc1258ada837306941eb875d037235dc6cb8ebf049627f22bdc2cf0206028c94a82c7018206ac32a85d9063602d411f82cb1ad215ec32c854506ea0ddc1bc93cf0b6620246b6851707e22d3a404c37506c618161eb86048af70b3c0519295058e040c6b4831b047e0b2c1ba837706f235ac2bd86598846503432c457ba79e07142bd4659884649f232acd5d0a8a35522eccbcb0a8a2f02165c1ab0596028c94a82c7016a040c02682cf06ea0ddc1b185d901064f9493780871ab234e46a58d7302b615bc53e45d9820601342ec8081192917660d5940501190b2e94a80c101460b1c081804d059e0dd41bb806d1b1e15146b2423f83561522081c0a3020608fc1ba837703f7280c23889f8820706ac11f82cf01460dd41b1831b02064a5406080b5058e07ec2ec825104ae3afc2c5930f1cee4f7c165911d25ba498c3bc8e4707ae3d7424390731db907ee02a81fa8bb30ddc1bc85d90b1e108c0d283f10cb117669be8ee883a700740e941038356013416780a3063619548ea8103009e017c2ec8fed0add195602f804d059e028c163856f1dc2017c12b8654837306e40de4659948e11dc52646558ade3aba11fcf3703561994051831b2496)))) (q (q (q (ReplayFast.packedGroup 6 0x190c081911b0d5617bc7ef8f390026003402b808c83eb0ebc3a581d902fa0fa4175832303ea13d421189ba83eb07d420191ea83eb108c21084fd04fa0fb4229417d83ea06741d7874b07d20bac0ec80db06f60d940be870b09ee13cc27c8fdf111e21a42318890873f196c0e392ec82fb17bc356870502f907d60ce83af0e960fa419181d901b60df41bd8a5f22361c248dd81f509ee13e43168017001a03240ea868482fb05f40948015200d07d635586ad0e9607d207bc76d01ed07d613e911a807b19e40fa803c83b306ac7a440db875e1d2c1f180db0d5a18f47e383e7033a298417581b103b2446c210845309f9076635685ef0bda217206dc3af0e963f1c1f381ab036248fc4bc83af0e963f1c1f381ab033a29840d8923f01b607644d484791645076623e896e81b70ebc3a58a5f1f4e3f1c1f381ab033a0f8c18181b1247e27ac28e870b14c22d2438491b10bce090c2e085c303e6174400c8fdf09ea076406d839e8a3b1d2c1d7923f1f4e3f1c1f381b103562d24384870b033a29848d8851d13d50e7e1cf89a08a3b07cc2e88417075e1d2c1f18303247e297c80b885d0a3a13d48fd80db073e26744cf846113490e7e51184631449036e1cf82a90cf2036c06b87d10f9a20543ea85630c4a0cb41a68a5b14e2118452840db873e0aa433c897501b61f443e688150faa158c312832d069a25fa0ecc1f30cf2076440a920101ae25dc23b897c93d746b44f549798e1217a4534897908f62952530c6af1f263cec38485a32006127c00b827c94bf0c5c1ba83e294bb3f445ba4a598be608142fb4a53a24e416a527c5390ae20fbc00d4a49872e07c418687ac8c17165c30585f2948b145c9794a35887a10fc81b4a338a1e03cc861800521ed28c630b86c90b8d28be21a9096945b151484b4a278c32335a50ec339240914ae86b8617236a14aa50dc60b22d90f6621983d89433164c3e74a158b3a3d32509c59d04c64912507c5531e9928268f68a079e863d42501c2eb05ce06022dec5bd080d183636d82630c1928060a3922293ff0c5c18f81e893fb0ea41d58242859b1b3c13482cc93f30c2c6b749f5a116191a4f7c22f0d6527b636486d32051279e2ba85f28d9f1b3c370902893971a94805485f875a0602429c36f23ed21262cb860f1ecd20e62409390906f164c5ed482f88222aa240bc2511e8e205c410877f0efa3d4400091ec905b04dc24c9009216a0602407c24b1d9d202e97d85ca901304cc9b546ff863e07e4111427d8822101a053c37b07c9027e5258a27014e25ea022c24904a2093404f8ef11d06011437f802d1fda087c753404584a2027c1268ef104923a0c010853d223a1dcc3bb87eb07e610cc4048e13008a10d4750404598ae39141638c5100663d046178c31029630d484080d1064a3a940078017011e3cac0228dc502b2105413e807e901314f4010911d0eee1fac43246ff84a2027c67146cd98a2025c10d43398b4e0ce480645cf813600cc0a582c7087a0342285c4110936101a0bacf2b0ff1027e1228175049a092404f4391883a132204fc09f1cf50db630c85510dfe172a04fc05f06da16747c2853b0762155c0db918f1016183c209916d23524f2c04686cf058200b49029029211209fc04f801a86db33842ce8f850a760ec42ab81b7231e00b47478c2506720b04041920520524224143801b0f5610bc1b684070842172a0bac2450b3a17341228249049a1b341c88e7d1012167435a86db1d0a05d48fc85ce82eb0e441248245049a1b3440486db1d0a1b8435a8e7d182e463c2ce81751c1e142c2e7ce45090e144c2e4c02123c9142e19b8241037e10c20bac6db1d0a463c60b86e10d6a167400e85c91c8a0cdc1208015037e06ec92383b700c21de47ae850b1cfe05d47a982868b930074243851323c90e461228249049a1b34404859d00be3e140db8c3f0a76481c0a8880f03ca07ac01683910db60da42e491771f0e108c67285cf1482291438e8a3c8b9f173c539872514b1173e38f873714b9172612285c8872307e42e78391063e07ec30b8228901f0914124824d0d9a2024903853b0b3a188c2e648098b3a39e42e681b7101207ac0168cde901316742e4853b0d523e6c30b8e908d9b16748c785cd255e1b3436f8e79183a40a40db853b25f60cf466f802d26b607aa222c59d0a76160c1358553076211142e641ff83fe0a1a2f1c40d04ee1bcc2f147f78c1e17da3f7c61721951e5606e81068f131af48f246ff8d9e191a13ec03304f9196615383991e8a18da0cdc19b21b91956191868e8ca30c8c3ae93588c870ebc83e463f876e428a31bc65706a60aea31ac663251118460c583d08c0f487c0e0817e8c0b06a42fec06b02ad1766332924c8af7046c03d817a81db03b48d945378cc63dfa109c65b038e4734109444586e6452a1ecc53d212d0b2e25f84408567024c3ca423ba4e611020e8c593081e1fda0e7c6ff109106e61438242816b4cec9bd8b44814717f476e404d8146091402680b518aa06e461b8257039e2f0a0dcc04d18a6028c12282af0372079410f8b908373013462980a3048a0acc157858103c600b45c8404d814609148c781b9009a028c12281d10496073c5df41d18372028c1228bc9039f02049a141b9809a028c1288249269e3112026c0a3048a463c02680a3037209445d941b9809a) (ReplayFast.packedGroup 6 0x4a247c7830d03e20a3c43d8907030e0aa41a482bb079917062e08b7e96370fb425f8b1a979323841f888dc9147228c1f8889c978f0b3455483bd1787108c4324bc1877642925dfc2cd0e72248c2bf8bbb87e224fa5d9c2d90b0a2ec64a683f112512ebe1f68ba58ce211225cbcadf123e247438b891296f3034431a80c88e732de44ae8739128d2de6397873112852ace5bc908284c3098479d472b95661cac38f8964972319a41f68440970f0fbc9504b7f87de19842bf85588f8f2dfc3e3894296ff1ce439b895a96f32de44a4871f12892de639b872512c52dde1728f4a96eb24dc22c8928916b22cc22c88b496e316040864b4f927e1cdc4a74b4d88b224ca5a2c47112592d06238890e967311c448d4b37803200342bf85851d652a861f68aa0964719bc2af4b1b8cc6110258bc3ef0cc2157a586c2cd080200341f680171132132c39588970c6a42343318b098192111a580c45d126d2bf638e895a95f719a422341d58802198c0ea4af3859a003400b80c901a206bc31a8a6c95e3100c1fd83ab25d12bae46a88d30e4e2342574c403250d2b9e2798f9295470fbc5514ae5917e25449d888fa95c725342d9895c85930fbc00c800d021a156416481e28bdf0b342018019047a09040fd85ef06d20c8c2f54ae18806006413182408bd717ac57089490e26251a570c71d0e5225922f5c96112c61c5c4a241c587de17ac79941c3a636070c0e288f295bf2b7c4b28725128d2b7e398871912912b6e84688fa95532aa44b08737128d2b5e1c18bb0958f116c4984ab392c61c644b04ab187763e22557c37d04812a965578aa5117d2abe45d831f12312aa6395873112892a9e1d48242954b1c9c45e4aa38bd215b2550c4ed089d2a7e33f86a3205118de1828636953b0fbc00c800d230619842ae48cf919e257c4ad871f12312a6620184010646414c1f2486590ca25744ad872b123129b65368945128e1c9c4a14a6d94da2574399896094db1cb4394895a919f233c391873512c5295652a87230e5e259252ac95f0e322572467c91f0e36246a432c865123a1c9c48d48658e6a1cbc4b047c78e6a2512166cd130f8e29b452a840307de00646c68e9d1dba2a641a182cd1d86092491987731e82219478a80830a8a37ac467855f048219bc330832b066e230c4698e63061635bc0ad931290cb29b46c68a551d3a2a6463b8c750f8e100c36785cb0c323c42166ca551d3a29b46c68a9918ee31d41f68865059a3c52432cf110f8e29b46c68a551d3a3b7401091ed0eee1fac54c8019001a087c90881e71c5e14f44324a9990ba3b743e38a551dea0f9c9a34a97863e07ea534c47708be24e23e3ca6d1b1a2a5c76e824500ca1dec40f87c71e2229a430986191e2e3c54891825b1d8529a654e8a69048a01943bc8f5d0f8e2a6478592731e0610d482b8487112a24a4731813508852a763e38a9d04c63c5254ec5fb14d2091454c8f0b24e63c0c99384350b5a425a54ccdeb14d21f1c2008a33275238bc8c38e628ce715dc2be8672943b3ecc2e347c79dea09145368a551b1a3a7401080630ef61eec3e38edd078a2874150904f1e2e09dc54b8dea8f8f09145368d8d0042295474e8ef500c61dcc3bf8401002e3b741f383c5152e37ac3e38f1704ee450c46d815902b608bc0958e628f8f29541228a6d1b1a008474e8ef500c60f9c76e83c5152e02342fd87790f4e1dec3ed87bb08060fbc00c83fb153222c414e82710bea3ed42bb8243043e1f1c19590749533295474e800d0026082c788904700ae141c90c4a978106344a53ec1fd0ae529ce1b9824094db021c6894a6994aa3a72533c8ed069a23fa532d113121d298e25f80bf08850d1e531834706922352531c8c7069e2472530ca61118e0d2c4764a61868e0d1446149a9880626a252dca5b118a0d5c4854a5b86960d3446a4a1d94aa3bd41f383c512310b3650e82cc94ab022c6894a51924624ac521c3ed08f6118443991cb12411f2e15787cb234e4f3201fc03f08a528de1758fc8944b290c1a28353146d288e1da83b9048527ae3188ad69353006412049a5866e098c8c549a1825e05bc81847f78b2e104c3fb40c1887203024cfc7a30f163aac00290f8933b43d481a497f819a4974064497985d20b4c3d5496f8826223e52c8f970be51d4e3a9865490d712749024869805a154c686485d9dea093476e47cd8cce43323e5c3ef2125106ea0381288087106c142804280eb17fc128807504ee00047b147c786c209ba281c0550a051cf6351865f0e7a1b9a3d8c31f1fa51db67d285e683570eac0d59020858306dc12d82c08ddb1aa437647058e7e3e22362c03f20d10b863ed835e857f10a422040f78612196c0e382bf04261f1c17080f68577035c1cc87ca8423195c0e182bb0f620842321c75b1fa918f6397829b079d18961c186c48bdb0c7c1f0410f830a043a2f3c397079d15260e1817e86eb0c5c1ba83e08333037c0cc854884230a2410844f789261322210c3af0e9607640be80db0c8613d435687090362184c7b789ba81b71d2c06d817d075e297c1b2837b06fa13dc2108563a73645c2021c04300fd0e8e0e383a289ef06c41d7874b03b2005c00680c909ee1c2431681d50a3b2244434846f111913de1fd907e82fb036c130817c83eb227c453846910d505f61d7874b07d20c7c0be81d903ea)) (q (ReplayFast.packedGroup 6 0x17ac0ea80f7080600641f385ef227209020bec1d5059a03840e485eb14da03dc0be41c981c2075407b80bb059a0fbc0068013084607241d7821507d20c7c19080570422239c79a858d1a19084607081d5059a02ec0e483af01ee0fa418b88f901ae0c7c552830307ce0d0c1088aeb2476225a10ac1d5059a02ec070842303921c9c10a8f7308ca24da10ac2cd0e4e11f443d41c992c61c9c4af41c3838622e445781c91155038610a831d03aa02ec07093610575038607b81d50646038210ac1d5064603dc05d82cd042a0384398439f9776248a10ac1d5064608541cf83cd009a19f40ea80f70176100c20082bb11fa198c1b183a0873f075407b8fd2842b075419180f7079a02ec10a8433073d08560ea832301ee0f3405d82150c6a0e7e7e982ba842b075419180f701760e7c10a8fd311010e7e1e683230cc61cac492421583aa0c8c07b81fb079a013433e80bb0caa190c814857915320d0c1cf82151fa6254a1cfcfd311810856184839f03e207cc47141d58176035c16683ef07da247c10a88ed03aa0e8c489872d12320f342e083d5122a245c438830907e2243c3318f8f1faa23fc458834d03e60e7a1d1c1d501ae02ec48f8aa112220c7422c890e83ab035c0ea42d988ca246a0b3c1671c89085606b908d03ab246c16687291786244a098c3ed018e12fc5d240f781ae0b34200818507ca075416c89130e5a24641ea81310992423407b413181ae07541f282cd05b2244c3968919079a24540988215074504c606b83e503aa0b3416c89130e5a24641ea818511da04c407b43d5879a245431a83a387e2243a07bc8ed059a1cb448c887101ee11bc48740f7879a24541f6866308923f5405280f7116104c606b81d507ca0b3416c89130e5a24641e689150ca602ec48f85c1122e10042628145026218d43318f3b10e23f5447f830911620d341d142d983aa035c1f2831d0176247c5508911035a243c22e887083ab06c41f280bb08020fb41fd81d505ee0bbc1d783ad075217a41ea8949121a22a4280866508a223f449e834d272507561f2832307c6003400b851d05b20dec52f8b7906f60f940ea83cd0176108415d42d98176100c00c824106ce0b6444d451d87ca0c8c1f18403003214741208367059a224439688948a3b0f9419183e306f6297c57981d503b21472398c95f0e5a25221f2c0d70e620b341f28729122606a406b888a8e630b341f287290362069c448471787520c5c38b4719894e11221f2c0d71236069c44b42d9880600643578365169208f205dc0d7059a1bc405d85eb05b21c4c48d81b1059a1c4c1f283e706ce225a1f2c2cd0e260f9c4d4837b112d0d8e18b83a906c60f9238bc36307c5014e1b180528bd3100c20082f907520e8216cc5e9125a02ec16c89608cf706c41f445e9817606be238896081770b3438c80bb035e0c7433d871726c217a238bc2cd017606bc18e87150e324d845d8467b925a1c5449441af835e1c5438b8942835f2574390894681770f3405d89510e320c8c1f89359125902ee1e682cd0e2e02ec49f831d124a06bc225d243169906be1e6831d0cf502ee16687170e320c8c1f880bb26b2248a05dc71906461bc400c800d063a42344778731035e3db40fd844b25d615e405d88dd1166249c2ed81c71d811cc618e832311de1cae00c800d0026112c97588b300ae071c67547198de2035c166891d172e1c5418e8919121e0f3488940d7859a0ef406b86f10e322e5c3958a55063a0f34397c92d0bd30fc44a842d988fa0b6443f40d989da0b5206bc0d901ae258423e846510fe490c49d42d98a3e0b56232893a81b3035c4b282cd07de0fb416a82d90cc23e641e688bf1f1e256439c895d061a0a6c0f9890b0cf22a8494482a9072a24ec43f80d90f590b5606b82cd12a20b5439c831d07e224b218ec00d07da005c31a866326b22c6c18e8b0885ab035c4b285c112b225441f783ed0bd2161445f83f1125a198c7c782d5121517a606b883112a2006400683f1125a198c7ea81e915c917062bc8aa285ab18d443f830f15b607cc1a2839e842b198c16a883081af0b341f78731178e035c10a889115be1ce479a8b49079a250431686af127e3f5448188b70b820d2418681f3177e0e7c47882d5863a031c1698b3705a9085606b8bc7120e08542f482bb15422d2431692890e5e21cc3d9c46712411cbe1f8887908ba24ca2f4c215059a1cbc5d84215859a1cbc3309289079a2954494887b15422c0206bcbc7059a1cbc06b8215120e1ecc2f48a55079a0aea2f4c2cd0e5e100c1fd8aa115ce46ec5e0862d251217a47cc83cd0be917a65d885e9129a0fc447088b9129621e449988151209253646e88b3124e21cc4908901102b0a3c33c80d914911ece16c82bb178218b45d98fcc8577254c1f8892e842b0b34398873911be112c1668739116e170418681f1051e15e42bf8941127e3e3440a87b30429035e5e382cd0e620aec39c88df1142112c45b80d70b83253449f83cd8b820f3206bc28f059a1ce456f83ef07da15e44a08679177e18d433188771f1e035c4818a49855229224a6c53d116e0064006883103d24ec447842bb88460aea483c3ed0cc62c6c58684408cf724942398878879b0b642bf8a9c85772f1c166872f07de0fb444a8a5511ca229458d8aa1072e24a449b867b07e2253416c86611176) (ReplayFast.packedGroup 6 0x162c0f58e8081bf100c00c83d1061e06140c4887d114e037c524410f860a0e5434f8449129e1a7436186c124da49842a284a711a618dc03587bf0f821f4c3f0832f021e0f42361c30510a221543e187e50c6e0f4418781c1038e061443e921f11791a7618280a5017e49a443e87c10fc20c3a224c395059a01341f783ed0cda191c06281c10c6e1f043b787e110aa0c3c936887d094e02fc224469b817a01341e9880d0d3644fc254469b86261cb405e88e3009a0f4c40682cd0cfe0fbc1f6883d108a1f0441987e50d3619b47c786470d2e031436181c1094e18dc22488f111d602fc1ca830f10dd1a6e41e83d3062610cc39680bd11c6013440682df0d3611dc41987c1127e23c47978637119a151403586c10d3e1a7448191d706de35f234dc8330f82238c026880d0bf61b0c310869b102a18dc23b88f0902b452440d8b8486272944189839f08ee2a8a189c3d30e5a02f452888e3062621443e184a9060a10e415e44a991e211dc47c4313809a0f4c406872d017a0b7c52884a90c4216a4189881508d623c240ad07b08d62512254c4a9087625144fc88f0862707044718b71062623c445784a9052a0a3c93688c311ae08bc47543138caa251445e84a9052a0a3c9018adb11a503168798617277902f605e80c506260e7c2358a508c2324041f8890486270fb4063c671018d0c3e1878610818b225c02683d3101a0b3439f8815080213240628654831722341f88892817b01341e9880d059a19fc1f689150dfa02f444b88151e5a11dc0c540c5818a2eba0c5c465126102f602683d3101a19fc48a86af0cde1cb416f8313031602f488b924f070222f414a88d2831724241ca894510fa0c3c0c583d10fbe1f4c44d4313809a2034189881588fa11dc43b43138cfe245434b80bd249e2054428883f08ee0c4c45b48158c961b0c2538baf0ca91cb602683d3101a0b3439f888085bf0b7c1e9c91308ee246a063c0c7088d0b7e02683ef07da0b7c0c2880d059a1cfc40a8945128e0c4432583d3127e19d41f8883d108a248c3e087e50e5a240c7c7867111e20d4c63985e714aa23321e9c945059a1cfc4a3864b0622013433f83d30cea248c41e88450f821f9439689030d5e0ed448a88f106a645e41e785e7112221dc1cc88df114201ec08d9254902b0b7c0c48477102a229a406caa9153e290c3338b4f07e2248c39b892a85bf0134534894505be0f4c32a464d8cce2a7a1e9c94506220fbc1f68a430cda2aa44a38f8f0c96240c33a8fa50e590b7e4a28311009a24fc1f8864d1246290c55483d30cea0b7c1cb883b11be20340e28f8d12812b7e33f83ef07da1abc7c789150ce22a9256dc8e7045e2422534c47708f229a4921887c902b20545344a4982360d040bc836f00f608f23a2c04d0e8a292406b4ac78ea23d2a1c9c25d07250b2e1f6866d05952a964958aa387e2253a550c3f110f12a7654f82e524812a660ed934894fb0abc335864694cf0d444624a5f87de16fc2af4a55845e237a3e3c7c71226246c39989188cab1954528924308da2b1a527c2ed05f20f82390ca4f0e421c6c4a24a4f95fa250a524c65f153d290e3348a9e94631c6c399894892a30fbc4a8856c934b349c68286bd1a2d25961f686710881256649685ad125125560ef891e922f110449047c98f9202ea38cc0e10e22100c1f685a90b8e154438c86208c7b245c47a895506a618f237bc6f712b9254e20185cb05912546201800d00260fec00b8a59149e17ca479c0e10e2225442d6894f02fe23ca4a8c8f702fe256a4a6c8c302fe234a234c54508d1247e1f78b22922b0fbc1f682af2651231e463835311851ce639c8a6685b30b64488490d8cfa19fc3b14469929e21e423489328f8b1f1448c895b20f623da3e2c7c50b5a3c32483c3ef14f921d623e846712711956528865508ea11bc4a2465590ee195443e4457920e21d422b8872920f241c22b84631245241e498846f124123863ad874b062a241c470893108f624e2483c87710fa118443a431588020fb41fd844f08a603ac280430f862a0c3c48d48e38cae192c47c48e188d2118c4a2445788ba115c43b48d1876214ea452c1f92569226e48d8843121122064b08477128d059600c800d0026005c0b248718c3a035a421c69f072a0d2419643d386220f4c3f1883f0cea192c3268950902b0fb482147c592a224544a7907b11e5035e06b80e1123902ee07080bb12c916be57185b10b5e25423d6c95d0806172c468810d170e070447b835702fd136606f885e860f136449e4213860e084a37bc0e10e2224dc4ad895f114a192c9328699074e138c37b883a8ea721143f287308e730d4c1a488ea8e630c341ca83490c791cb61ca8349079d18261cd86088e57210c33a43a5874a4ed2394c4050f890e8612c83a08bd30ebc2f4465588da290a321c59d134918d62cd8a308a170fb4285457b832e15ea222c25d08890c4e189925e8bdf0c247dc45eb86aa2c0a108c723042117062498c4c864b00740ea417d81e605f20ccc325033116561948f8283370c840cd434f869e3e2a28ec41326dd0f9632f875287ab0ebc8f940e18d6a03821a6c34d26710e8e00e90b881870ba406143a1803a4b3a181c01d256108569729084842317ec5b541d584b24b420e4c40b0b2905f601291a281ef0fbc9dc40e182fa0b3407081c914da))) (q (q (ReplayFast.packedGroup 6 0x7e41118d091a1607ac240824500d6475c64941f988060064041911102f5071617282ef020606be31983ed0347149c22041038cf6035a06cc0df0346037c3a082cd01b202f401e8bb10e6a2a9206cc0d90205068e0d78a4283170fbc1f68a7c820702f401e83fb154a246c52183af0e860b9433d842481b302f401e80d914862ec45328743059a1ccc1cf81b107ce0dfc0c540d9807a0fec06c82ef05ca0ac401e840300320b340e28aaf07c502f601e80bd0c9a0b941778103034607e448c874303b219ec43d847b128507e605e864d007a1a8c62582ef07f610943a082cd0e160f2c2918c20834700f408180bd07f6068c39a80d90599068e0d1803d020602f432681c5059a1d0423b8912838b0bbc35187110f8e1c2c276891108b6243c0d7c4bd0c89068e05e864d05de0b9401e87430345040e05e864d18960bbc172803d12b6040c0cb891b034719ec06341978cce0fbc14d8299117a2a64469410387f603663a08424817b00f41f783ed017a0adc06f80d9020606bc0cb892b0cda3e3c165838c832f06bc0818343007a02f406f80d910ca0fb44fc8197014a0a944964197807a02f406f80d910ca040c1a181af03f20c2c1f7913f02fe27e441e88450382029441987e5044e068c0e2855f032e19b44944227868614f4201810d0b52172c13686211f7a361a0e2d13f108a1f9441e883310761f4c4fc80a502fe07041f781a30abe19b446e8f350b1a07144399173111a2274279857b108624020d1c3ef07da16a42a8871903463e3c34f890083f30fbc48e890f0cda44fc0bf89f9107a070405288330abe1c642ae41af807a02f406f80d9167200f40d7847112b506be05e803d01be036408181af10ca07e423883050cba0d0c239887d044e1f8c3f087c310660af421d889724da1884484836f03bd089e0cb83cf11ce0e6445384f3189107e6149829b053211c446988e7117a07e40ed822704f70154910422788e621f20e2c1ad0c0d065e14985e6820700f405e80df01b214f41f783ed020609140e28961123a065c1a2890b1f1e19b45a241c581b2035c1f681c50a4e1484227893903e2116449541f187da47420e2c245056e14f41f783ed032e0d4c39c8f8f0cda2d020cbc4711a02425c0438d7c820700f405e80df01b2035c20185cb0206071477881df0a5a065a0efc95b0b62234a0e2c2b706ae231a0cbc03d017a037c06c81030806172c43282b707de0064006819703c604342c68f350479065e20185cb1de20fbc89f817f13f220f40e087c1059e19b440780a50cae23242f7860710d9040e4ae891d11aa0a641a88ece81b31d3407089610e9a03840d883af056e100c0cb85cb038a036408141c587de18b49de855922ea08741f441978e9a03840d8923b1131037e01e80c787f6109205ec3fb007a02f407080c7017a038401e867f032e071447689150d5e1bec47f81df021e0d1c06f41df8cde0fbc0ef41c5832e02f40f888f9017a065c0e281f181c200f433f83ef122a19bc37d822703bf077c8a281f10ab9089e33f89150d5e00f408780df06aa0d2446241f185d20c6410a41c5817a065c01e867f07de0fb411381f1038a1ce444382b10d5e3e3c7d985551e61071647b80e10e220c44325867510761f4c767829311ae08bc0e2422791ee100c2e588c30b620d5477841f181c21c44188864b0cea0fbc0f888af03b61574113866d00aa23bc23a886e83e323dc42287e510761ed41f7829b0e6223ac11788d703e20e5c13d85d70ba215b431e4197807a02f40cb88e311da23e4070871111ee0c4433a883b0fa60fbc1f682d90d3e23ac7c7866d05bf11c447742d98686038438881a30b62230c443836f038b210c4754197868600f433f89150d5e037c0cb41a38c960c4489a867481bf038433f89150df61c441f78f35120e068c48c895b11ca22ec14780de8347038433f89150df6241c1f78f350d5e068c46d88e711b222b43a98c6c8347038433f89150df6241c0d18293052222c20d1c3ef01c219fc48a86fb0ae607bc48386fd0d8e1abc16c80e10e22037c48488bd061a1cc43d787e281bf192c188876d0ce902f601e867f12c223ec48a86af017a035c37e86fb01be065c36382d4832f043c570895481bf19bc1f780df021e077c8a2855d06321632087c66f08060fbc2e582cf0ab207742c640df8cfe245406b86fb123a1abc485895d07de3cd42b988e905d20a4c8a283471d9d02f61d7803d017a0fec063c74d084902f618b82cd0cf629b201ec03d0e9603841d781d9017a21fc23e8960818b10843a5840300321c5c12040bd807a1084201801922ee08f201ec42307a61cb401e8353069202f447c8adf121102f639683d3007a0d4c1a480bd06aa0b7c1a184a9009a203416683ed018a031c06f40c58cfe245435780c503be231206fc04d101a0b341cf861108da232411788dd051e22cc0eb861b1e6102f633f83ef07da221c44486af1f1e2454338818a807b00f4448803d08ee225a01ec72d017a238c02683d3101a19fc1f783ed06261a6c4a288f9054e0c1408789090d5e3e3c1da866d129e065c34e86c301be1f8c3ef87c30c6e3cbc0e3854511a622f4310836f045e3edc253834111ce255c0d188a7007a21f20cbc94f0d5e01341e9880d059a1cfc16f8019001a0e641cb83bf114e239c0cb83411fce0714117885326f2) (ReplayFast.packedGroup 6 0x77c3d6817f0b6223ea0efc1df12c107ae20185cb07de0fec1678559038207742bb894d0be607d40bf896112c6256c4ab81df03d507d61fd84030be623ec47e88f711ea16c40f5c5d51e25014e03f803d013e1d843b180bd08060fbc00681eb00a618cc0d792e3059d06be157871106f606bc0bbc89702ee192c327892c83d70fbc31592e50aba1564134895280a701fc01e809f0ec60f5c3b081b10e2202f4201840107de0fb4029837b06ea0d94359864703af1924336889702ef0b7c1bd8365068627e489f883d106622244468899087649b2029c07f007a027c3b183430e2202f41f6895321aa014c48f89a906ce221444b88830a92221a0b2c3ed08e21194229892081f722fc46088ab115e22ec34c85b125dd014e009801700a645d204fc03d00fe03640c580bd0cce0fbc36d85590abe1b7429e800d07da14b45c880fb013e4b9436b92e3254a091413381cb212e2f1207dc6dd172203ec33383ef0db615642af86cb001a0fb400b850325ca1b5c48a82e525c6041c1c380d081f70fbc1f682f305fe1b5a04fc07f0dba02f433383ef0db615641fd855f007a03640c5821f1a1214846858481080615dc2f981dd03b6141c00c8a730dba2e4400686db0d6a0fbc1f6806d07121b5c2e4800d002e033c5e78bbd1ae22f2c2ff809e81b30fec3ab842480ff02f401e83ef001a004c1fd82cd0176199c06c88cf045606c40b28177152e0c7c33d83e705f20eb41bf837d0d9e01fc07d934b0abd05de01e82cd01b2233c11581b102ca02f405d866707de05dc2ae85590b8a45d41b1853a82ef0b3411588cf036202ec97283e70cce0fbc00c800d06fa0de4367879282cb0b9417783e881bf3f4486e40d9817a00f405d866707de16fc2ac858114be013416684231566037c0fa82ed05f20f8c1be80d881bf1bac8fd80d986f245d205ec03d017a037c13080df03d6022c0438083017a00f400683ed00260fec00b8165084a14845c881af08861104938876302ee163c06c884100aa2bc40de90d91f62316409a817a82ef100c5c885c70a0e10cc77e8d871e1a3c1424085af23ad059606f81eb0116020c05e803d001a0fb400b804d0846185430e861b18e205dc78281d7062a2e44221844102ca1d9450183ad09b20f8409a90d883af100c00c800d07da004c0bd81650a3e114402b82eb05ee0bec9e0822503ae0f843b282430cd21bb20ebc1c10e220fbc1f683430dae0a943b281d706f6221c0bf889682ef186c30a84230116020c20184010032003400983fb09f6140428f80eb00ae4de40bb81790766090a0bbc04d010e100c00c8177043608f4951824281bf07ac05e803d08020fec13d8425044e187415e80df1e090af630d861d0c2a022c04380831e1e3c3476b8e971b0e37941288fdb2791089e1fd803d017a09ec212804d03d6022c16681f515660bb417c83e883d702f401e83fb044e07ac212827b897a149c05d41eb844e00f400c800d009a108c13d82cd01762acc68681f50d020bb417c82fd0b160f8c111837d06f207aa0fac03d059a2acc05d840107de0fb41fd81f50da213ec1f38131833a0594098427b8c3a3432113c0bd007a100c1fd8d0d1a1209ec2c780d9084a17dc130852d0a4233845c8896524e2342c43a87630b8e0ef437f8d0f1f3a07044798226854b0064006935f175e07aa13dc61d04c32e4405d41f5859a07d4115c72112c628c44af41f588020fbc1f683fb009a1b441f3819d0a02114417582f707c5071648d88ff11da29844fc418b8f8e1da4166416582ca252418388a882cb059445084d7113d059626e84e3126102f605e8aa508461952098c08b1a15037e18a84fa817b00f415d8aa508060fec5d8871b017a037c5328311073604c42e891a90bee05941f893c7107620f47e787c10dea1a5c350818b0c2223bc1178f2f119104c601e82bb154a2ec406c895108e2249c2ea8f0e81bf2a9405e803d05762ec438d82cd0eae195206cc58f120e161a05ecaa51762100c2e3872f017a161c0e240bd954a1cbc325803d05761a645d8871b059a1d843b189510b1e0c7c48385d115e23ec41a18471124a16b43608851109620fc7e793c705b645ea01ec03d017a03640988aa501be1cbc5d884030b8e071678685ad02cb11c449240df81be02f40988aa5007a2ec406c867f07de0fb42c785871e6a241c2e881650e221d3437d8a6506222f241498c4b0c8e19244154199954221ca098c03d07f6109406c80bd007a04c40b2c0d7075e19ec06b80e10032003418f831713fe163c572413188060064511803d017a03640e2867f02620bac7df8199010607e46f2852d0a4205940c08e971e0a298c0b181f483f340ac2c7419985d602f4201803d01b2171c6868d0f0b1e0874296850308d233aa098c13102cb1d3405e8403007a03642e3840107de006400683ed00260fec00b852d0a4e14844b284410456110c938870f21b205942c785870ad6015413d81991e6a34240e081eb024a01fc0468a0104c2089c39c81f91de1089e16a896083f31af44794165817a100c01e80d90b8e00640068d0d00aa07a4786935d02c904c63a6803d017a03640e285070866100c2e381a90262298c25f822b0a4249c438781f91dfa34340438d87223a1de47868f5d1f8a1f1425941f9817a00f41f78019001a004c00b858f0b0e06f42b58f3501de)) (q (ReplayFast.packedGroup 6 0x6405dc053013e21c200cc053013e035c01e87590e8a005c2008019001a004c1fd861b062a492c68684fb03d2015c91e82bb073e02ec9ae8f0c817724cc26b8f04802f02ec00b857f0079005e00b80bb00a6027c06b83fb257a07c200bc053013e035c1f6803d0ac2031c290844f116a02ec01e857500a6027c06b80c70e8e1484343890d0e22005c15890290d2e036c085890f124e24bc062860882170fb4227810b08b224d2085c3ed089e014c04f80d70e221164488893d01c30a6c30440db87da113c5ba4017880602ec01e857507f6014c04f80d7018e1d1c2f9852d257a1a1c345890d0802006400680170d66245481482f305de0bc462580c50396033c085808303710316494829b121d02ee0068013007a343433083eb1ed2015a04fc0bb013e03843ad803c817704c4063409f8262014c0b28961018e014c04f8663021e0c8c33e8401009a1d6c81480bb07d21f2435780db034e03141c7416580a604c44a383ed02ee24ec8e5816482ef04c40298461128d059623d887e8263027c328803c813f027c01e410386f617f207dc87b0b5a21e204fc09f00a61d24070892d06460ebc08181d910fe11bc4a3409f80a602ec04f875d0079027e02980bb07f600f43ad842480ff0bac8284053807a496432f8a9d01f60b340b2865f0cfa0fbc1f6869105ca1b445c8807f08460f34029407f81f60fbc0b2867d07da197c34882e50da22e44166813100fe100c04f900d162d059607d865f00fe003400983fb0dd61a347eb8691064e05dc2bf8057084a33d4260816482ef0fb432f869105d6114c8468fd700fe1bac166873d02ee1304261845682ef00341f680170192111c9f98423013d03ee1fd87510e9e109203fc403003201fc211803d0cbe1d4409882cd063a03ec54f81770646027c2e2824082ef01fc563803c81f701fc01e875116ed01fe1fd91dd00fe006400683fb0cfa04c42129169009a170c2df8f8707ca20c43679183038603ec75a413185621aa433e865f205104361be83e681f7298447f8a6711d5014e1cf805314c9036601e865f0cc21cba05ec95d123a0a6c45f409f94ca2ec439182ba80a71c9415d403d87de02f403f8053007a199c2df861d0ab100f6029807f0c3a027c1228053017a14f401e84231a1a0c540438d8716aa425a04fc05300fe00f406c809f00a601fc05e84030ebe0f5c94d904b0c3a03ec5b88d0d042e020c143920e81f7100c94d861d0591027e2018019013e03ec0d5823c81f7014c03f803d01b1027e029807f007a027c06cc4230ec9027e029807f0ebe2382029c07f0e2202f401e840307de00341f6801307f6014c04f810d01b2163409887630ec2172c0d881af02ee15cc02b85f715e233d47d885210a4e0bac18b81f1089e03ec0bf807b034105fe0bf82970ded05fe465886d08ba23220b2c88311160a6c44a4131813e0064201810d01b24b9405e866707de0fb4006813125c627d2098c10d01b24b9404f807f039a4b2206cc10d013e014c03f80bd007a10041f783fb01b2059411082d1032e199c2af86d903e207140bf818b062a0f8427d813082ff067c02a800d002e033c36c817e833f100c2008019002e06a40cf812525f505fe043815702fd071617c82ef13d9065e06c80bd021a0fec201803d0aee17cc04f807f00321d8c0fa823c82cb036405e805300fe00f49d7816507de199c2af8ba1173a27b20bfc00d002e0344762888c82cb1d8c3b0831f1f610366086809f00a601fc38880bd007a07042aa8553043e077410e816501b2062c67a852703e2342437681c502fe065c4ad41c5921e10ec0e2417f83ae05fc1a28a6683af23dc14c88c282cb1d8c3b08fb1021f0bbc2f4410d813e014c03f80bd007a100c1f78019001a25440eb87630ec2172c08781b10ab204347ba81e303be0c7c1f082f70752296c0b288f883af027c03f80bd07de199c2ac8c71039b463c4f640fb8032003445581e3117a22bc08692c9117e0d5c07d409f807a075c0c580bd013e199c1f785c50ab2157c0ed858d25ca014c03f8403080200341f6801307f607ac02b81ad042a17dc11783930a42149c22781f1189207349eb421588060fbc00c83ed042907ae05e809f0cce0fbc2e285590abe076c2c692e5080600641f681eb042b3ccc2b982f1205a191a0f5c03d03ae062c05e809f0b8a199c029807f08060fec2fb822f0a5a07ac040906083d70fbc2af81db072602320ebc09f01b201fa04fc05300fe00f420180190ec61d840d8809f13fa17b204fc053007a01fc3b18761035e027c0d880bd08061004006801307f6005c2c6817700ae08542fb8af11f620dd417581d7019e07ac2658d09086a059449541eb8a4e18120ebcfb105ca06c4527840308020fbc1f6866d13de191a0d7c2e905ea3ec20bbc40307de0fec0d590210bee4b5a04fc03d00fe1d8c3b081b100a602f4686809f063e17b40ed839c813f1d8c3b081b108060064006801300ae06ac553902080a701fc38880bd007a100c20083ef013e1d8c3b081b107ae014c0f581db06f60dd41b281af0d6605dc0eb855c82ef0dec00687110362076c1eb83750436005c1ed83ed1f660bfc11f80c922de05da10dc37b07de075c2af41eb8ec60d0c388840307f6172c0f581df021a15dc2f98ae903eb229404186fe83bf19bc0e085550806172c388894d1e1a) (ReplayFast.packedGroup 6 0x43a021d35300850036337800c86db152c1b643fb80b628621f7c04d24f10fb61828658808742c402141d18c02178a0c1c05b03a10396072818287d718bc31d86e885a32a6c1688aac87d31ac4217864687cb126c43543db804a008464443d980fe4c321ebc97120be29021e9c3d3147e27a41478a1687a70f4c149829113c10f4e4ef829b14150d265128a1f14520d2451043bb8776027a1e8d3ff0cee29d453842d385a642f43b143cf87760edc2fb4357834e3e8a1aacb5f1efa2d6438f8b2e8697259c4e7847513ad08461e78ac30bd62c2c1a58b18816b4cec05a8b6904221c9c5a1435187a20d54589835116650d561ab8355160d0f465628ad906a62b321e7c3bd160a2b0a1e6c09900663fec06843c98dc2191a1dfc6bb15820f240ac932306bd0ed6758824d1ddd0df60b1837c87670ae421b80f303a507863bc8f5d0f4e1dcc4018163081a078408043af8f461e843cb877f135d0eb601583448417082c14e43a982c640d21d2c515073f056c3ce439d87ce29e21cdc2e907c10e2621d83891f79078688781e0873330f43fe8ff4860f09c4183425384a609247674397a37e3d7c8504393a1e60d04385888e871f121c8ed4389a02a12ca1bec51113e50ad615a82af05e60b9499b40fb84ca439c00580fa82cf058c0b343798b8e0f6426243759e960b9c8b543738796145c0c8436586e61f321b1d0f3277e1294318855c868f026c04c84a4868b026400d40f781ee1ba2114c2e505e208a4971434185ea3e5c7d4433384b20944767432f9fda3b3a191c0bb0ae50b0635c906483bf14f461f8ef081df00dc0168099036e006a06ec2c7006606dc2d1825b201a0b0490787ab066609fc0ef90890d9a037407680ee863f1aec778431d890e07b218bc25f24fd002600491c485ab166c16a43138b3a0c4a18acfa9013e17ca189c26323f10c460728180861f11fc8c342d38d921d8a105c20b0536486402b41e7836e0974014821f03ce40442aa82d312f20b9c14390a720e2409a08ec11d00350c36002904881f7167492280fa839f08540e743078656483216fc1b701f50b6e36c93eb0a550b6623f818a85ab12740c542d185122bba167c5a30c4d0b3665a936319750af624c82bc859712640cb42c98b3a098c95742bd827a190a15dc49903710a9620b84931ffa068c2d08149146a457214cc67d0b0a15f47d4902a84fb124c0dc427b8b46068a133c3c522c5098610e8edd07923b3a0eec2e903b909562498419031508fe2d1821b882e067c10d423d97b233a2115c50121c613ea113c00922a108962ce8f56843b0f149c3421b882e46a47aa818a842f1b6c30b85ca842b105c0cf400d801a1f2a104c00d0d89081e00685bc83ff003452941f7801a158a0fac00d139507c6006928083d7003413e40e5801a03920efc00d0c7d077600692fe81db003407641db801a1e520ecc00d03ed037600680dc83af003494141cd801a4f320e5c00d276d07160068f4e8387003427840b7801a02da0dcc00d202506be00690ea835700347f541a7801a1a920d1c00d22cd068600686a6833f00348934199801a3eba0cbc00d1eb1062e006840681670034059401b801a006a0bfc49f2606400a0bbc00d26a9059624d8fb282630edc7dd8286821f4484120410b84820edc0ff41038c2e42ea07dc59d101503de31884a4802303e400840e18b3a090a06dc04500c9036654283f114fd035e3369062818b05248ad84990189031e98e8ece818b003404c802f024a42d40c0909901c902c621a84391c3902b60568b3108be2cb2056c47708ca2caa001c0b1000602b205eca03262e060205dc00d0402081c00d409f801a41f49cd870a80a70034208851b080e40f47fe913c807b01041044019834e040a00bc255101d004e1e2904c801b00340098053013e035c1f6803d0cc6068a006c013001a005c029809f01ae0fb400c8055033211cc233852101c10066009800d0032005c029809f01ae100c1fd803d176203dc3a380db0be60aec2ea8d10801b006406380bb00a6027c06b803d0d0e0fb40d18053013e035c01e8747018a003400c80170e2202f415d88a317621cbc532852105361a641d28c49179102f600b8199001a02f444e84ef0f6502f622e80bc818b005c45c80c507e222ca062c03d00262c6c441400d8032031c062800d0176014c04f80d7007a1a1c3458019002e0fb41fd92e10a420362070c44f12410036029809f01ae00f43a38159001a02ec3438403002e00642e3840107da0fec22685050a4e110415d84e31e0d03662278916818b116400980bd80a6027c06b83ed017a148422740bd802e0fc449940138032031a006c0530032003400980bd07e2256205ec017001a004c2258924802702ec029809f01ae00f4343840107da110422380bf0a4e1322006c01900a602ec04f80d7007a1a1c48683ed001a113c22982f320521bf42908766801b006400b800d01f602f42d68012817b006423389368027119c499400d8032027c02980bd001a004c02b8cf48177006400b8053013e035c388800d07da004c01e80c70e8e14846868951089e015c1f5923d01b222d45d88a6501b60aec34c80e0803300640628053013e035c01e8759002e02ec23c839e81b7005c49383f1129502ee05d855b0079031605d803d0032156c00c80bb002e066402a8d0c8033))))) (q (q (q (ReplayFast.packedGroup 6 0x2a60a4802f236e339c665815b22861e0c3d38ce90d0e40d4078850f2616014c6774023804602a40a68185020a33d42ac8cb502b6175c3028cc48ab309dc0a685d101e6156421c865519b2181630c80fa8ab306140ad8967026225aa054c40f19ce32dc66582770349008e346840f0ba2008c7678cbb199e18140d240238d0603cc0118675078a19bc21c81630caa33542fb8cd880470ae401180f3199a19dc054855919fa098435f8cf88d0732e465a8277048e0f1434180710a321a5e2ce82650fde3322346c6810d0f33a46738675199519ae0b1815b19a90b5e16b866b0ce22fe2341c3c504ee103c0ad867522a603cc2ff8cc48d0303cc65b467f81e625b231dc15b1ca117561a1818502b618ec52e85d48cf311e40384677a51e3e040be4675878a056c337d06b2285198e2878c788c0f021c68640a982b6024c054442182c64f2487a921a8497360c327824b0c0e1082330c1592459158692585612045181e69b8d87181e361c10f802d1ae209dc6c485930bfe181c6c293c90f0a1eec4148c5d211e36346be83c10a4e1b7424692bf1a9118c629392308c0f174420892bd070b146c2088493036e067c0c5872901da114c7df8631220e42043738385070e408a15ec163057910860c2808c857b056c6a6424b8c9e34dc6c3824b1ae218649398661257a45a428382bd0c02363215ecd6304ee36146c693c908421e146a487bb057a181a330c61924e60ff41ff86610c02363430c92730a4e1b6408184c524e236140b193c90a1e1e0c3d38191031e0ef414d876b0ac2119c55b466184ee186420785d10cc236146c6850f0de6107c929466187fe18640c285270fde09146c281630a1e2a448a98af902620f149888d7c849735c46c3866108224af46b18d8904ee092c6c68bd7224519866b18d89049636142a2912d2791197624c851e8a57126429546598a3613da32bc137099106960ad817d034a01da265c43909963462327c64b0c9d07d628d908103ea13da32ac5ff0995193e8128d56887f10fc840464da10213dc3348f7f0c79192e04486458116324a31ec63d09f9190e0a0863fa10210f4029463d956213ea2fbc4930822065a168c2d10bed12160ac92f68907121424191048c774d1453b462d84924614725462189321882054c18d253202a2315c43726390f3609a83cc8c4f46bc75b41e7a46e00a6014825d246a079a310c13b0991185e76a93a31c3518460ad818e8c13388c9d18eee8c0f35c46be8277247116be5d58cab175216bc660449b8efe126a302cca704ee341a2fbc5f7157917f624f818a81a706dc12f859d0592173436f80d28bef443456645ef98ba340a2f6c00f006e43ec80145eb878a05a22bfd11d02b615fa2f4c5fb0b85179e29d8583032e0ec486045cf81e6264a21fc43d087e07fa2cac5950ed5059616a822502ca065a19cc339187e173c5c745598126008c15c88350f321e348e14525a13a000a16ec5250ab1049616e8451094204922f1c7750f2e4014030434d869a1fd2236c25908d91786615911521e1177e24f81968717189c2029186842f098c2ce821684834d34131859d06260cdc1208015037606fc14392b505f20b9c1db92470dc20e2c2e645d7a2463f648a143cd858e0f322eacab900d6282a2e1c59d04ca08942e5853d0d6a442c1f945bf8bfe30cc13b88210f7a31722d8c50d0b6116f624f936c8b63058c4ce93c8807300e46f045af8a0a140a2d4c487233244722d0c24d04a23bc22cdc42709891666128909680733bfc8f687730efe1dec41487bb18c600e477f458584a21414031457f9e86450a2bed01b1de209446be457ba1b20afc06544218842437a282c77b0a0a1dca2b1c545102d157e8ce9212878f0f1c0b444698a2612b214fc29f08ce11a2258c6b720660c0c3bc83f70961156e12d8e188073319c01c455982de4ae201cc0391e01152629e83608a67087c87f44078b463b4480b4281880e0a02295c4330a3f04dc26144dd89ba2752282c7bb10521dfc01c44e1827a1264270450384a240ca279c1b706230c4480444f18b460c52277c50f09b11386270900889c700840b1824d078a018c3bc87a72039138685a8c6b17a50c4624c8033026e42d418844d9881a12341d790348997164c40a44c39eee42d47e08180808f0bcc1788047035512fe21a90ac89573cac3fc928487830f049e4449b89360fea254ccc501e6338a24dc86709c2450a23dc9c108fa2d6223ac267003a42fc3d1444b85ba112c068446da41207b2234c4651389117e0b18b6e88af120428486bd09551136240939488973dac064444994064372171c807254d0a7e4de847d16ad07ce0ad9034807309442ff859304ee103c40b80751ea2219c8a1829f0bbe07cc8fe8039074e0b8a220c01d26ed0f063c38182871344747af838886fb474c961420fa7861c1c356818a841b474c1be41d1a75239820b4c24d088102be13b860108161bcc057824924663d943bd8773041e08343dd88290efe0a840e885e122860f0433c85330aca05a417144419ec20192217cb5d22362cba210c80723290d562cc8572825f2d7c1aa812f0e6e1c945b3412f86aa2d7c59f871d1675049e0978126882f167412f85ca880f160c201c8d1278110061fe938a8583093c16042df84be0b7a029c49300a50fa615883e881af1a0c06b410f880a) (q (ReplayFast.packedGroup 6 0x1ad45f9861102c63942051cc4b00de3ac49d480bd1c8d0066069806f095a110c0588019049634ec6bc8515004a03cc25780af1aea351416d8d5f069a2f9c2e882e31362108c29080a313650d360ab8ecf148e0ec49e842db804a01bc12580af1a8a12bc6ba849f0b2603cc28a8545251e005c3f6878f0f4e412416d818e80333b4c25680b10886034c28a85591db244743bc8f5d096642bc8a0931d0b663b747678521148e2b4c00c836f07022c9458e8b0f060a0d32256cd71095a3b4a2afc521207112b62ab8515086a447485785a90ef23d742af8ed90a2a10d4256847f0966450498e85ad1dba3b3c290856126ba0f3472945618c3a295c09a8e4c8abf10d42acd0ad1da9155e069854f80de02322a6c4231365149600e8fe30ee61ddc3bf878d061b0c347a844af886e03cc89884a3800202ae07980aa872b03cc7cf92aa868b3ab476c8ed5068a45921a6c39506990b8e980828705ee0b9c083416984ee09340b48065006e281a105c51502c64f24856820b0f061e9c887420b881e058c17193c882d30f14126816900ca1dec3bc87bb0f4e082a218c0871a3110767e58824880716fc6488b9517320fee128850500c90fa60ad8c2b2252450a091c099026a0cdc08b843105fe0be409143b59822008a084c59d04be04240db90e9082248441fd4311882217f205ec85720122db404c8137067a18fc05e42b9836e2db409b92df0621005e76780170d7a0ae429285b887631484375434582c61de43d3921a85bf10d4857425984b24b3a16dc08f25f90b5e635857a858b1284251920522bd0a069c78ef480f33d040898078840710442ef419f8822067a0d0cfad1855034e325818500de017c16d83b5083a1744084864b0042034c0d081d7886a05020d0c18500de192c02f80d305b60ed420e859d04be022c6608fbd0a7a3d3468f4141a3c64282084c0330b3a097c29d8583036e0a041d884030a9e154c2ab8561050e31440f182fb05fa0ba410181d7039a0d1404d80b907d20b7c16b8d7e81a70c1c294818500de193c02f82db076a174406981410066167412f853b0b0606dc87483b118a2408c14385e7058a0bec17e8203212202e40d040d3830a01bc327805f05b60ed418b852901160614037864f00be0b6c1da841d0ba2167412f853b0b0606dc87483b1050e0bec174810901a6155c349937e876b061404583b50c9d126e2948424883b022420e446998661af440e441d81161044291841d22d2343218bc6190aa60c5a1fdc59d033e17f41fd443f8b264ab220ec64501160ed6010855886730ce42a68c3e83eb10440fa4241a40e0902129c253076910067b6849a87f7097c257439b880a10021cbc41322990db6209860a866312848f0421786da3d320c1c40f07f502be2c98435081e016c243809303061f3c3c887f90abd007e05782db003e0cc41cd8e93083a11a474a8435072e3a1c7478217087d11a61cd80af05b6007c20e8e9308d21204284843523ce0f1c7464469a3ce3a9220ece931cfe120428484351cee0f1e02291d686630b6c74b401f85b602bc198839b003e3a4c30c8411084a141c21a85a9078d007e20e801f08d2479c74c45638a4218749d04469984e30a475085851d11107660a8c131d0600842c28e7687370b6c6ab4331815e0b6c1988ebf08220e6c74f8e8b086a036c3bc859d1eba1afc0c58ea908fe11a21e3c5df1c890e6e74f91e71d4d0cc66ad82db815e0b6c2b18645060e10d40458ceb24661de47ae90a11a150c1e0458d0885b7148c208854905b6022c183802122d21562183c24b086a323432a916919350b6e2a480af0116323c67b8ce7086a104429191691f8a33f216bc41d0315091e67b8d19174e2e8c2c24115a3d20fca03cc77f1e8201e4183811481db440419840af85ae03b4057864f1cf6091c74380db0ee61dfc8a181592012059c2fb8e94848f0e6c74340af8c9e022c2948141048e18641e38563173a17dc16d80af1a15158e0458cf4878f339c5c5827705b633cc5098601078e33a2123c08b048e007c2acccf51a1e2e7c5cd85848a93022c68642478042091a24dc83124ee033216bc2d7197a193c16b80ed004233ac67a849b1a1e092421c90970a7a17dc2ce8d0b020602be0578d12893747b43bd877310521dfc20788670936450c37886610b5d0b5e16b808b1c21118e70a8e1717ee2fd42c242d78c9e03b40458e7b05ae18649398e87008a10e421f90970db2152221fce95015e3a7216bc2d70737158c74c42d785ae3a32192c3251d9d0b5e12b8439145903b60768d0c848f339c6788b8d17121612076c08b1d2d02a612c80628047193c1258607030a021c011813b093202a406290b30822146c7fe884c8153061408280a901da2f640c2810502760b5c1cd8cbb078a091c21f815902c61bbc66080a10a36420457d84f6887f09dc20785d722a633143008696873704ec33f8d0081db32e45ec813b05ae19fc76740a98d0204ec2e88ce704ee2f64673818519d20f144b8896b256a0eac1cd40238c0e021c0118185005e052415a80a919ea46dc0c2802f02920ad40768b8308c6058c66a8493082210fa231c5d726d63362076c27722b606140178149056a17440ad85d722861e0c3d384630cea03b4078930a88c74dac77840ed82b609140c283c5206a17542318131045a274402980ed08a1) (ReplayFast.packedGroup 6 0x5a40c181dd9a8a056c2438c2b0ff2098c03c4183886a14542d48e4c82d310d428a8017081e00646a2815b090e12ac1d78d7503221afc130412980ea35c488e87791eba0c3c82b4075802e10d428a80191ae100a60b19285225201da00ccecf223a42bc3bc853d1eba12cc52286b51dba186c1b040178ba201bc014805f00ea129c30380231822079c0698017003200a403a84a700be01bc01192371de2304425486751812336203ac029003201d42184111878a145401291630f461e843c5877f061901d60888515003201d49828443002e034c2548105198a03bc4d884af0c0234842908d2e80eb00a400c843100ea0446043802880eb00a400c80170a2a10d41f48cd917b200a40178019002e145421a83e919b204cc0368ef10b62348401cc49f082209e485940298032005c0378029094e092c01c80051c5500e600b806f0052129c1258019007201d42bf8e5e80eb40240ac91430f021dd4032838b0b4100e600b806f0052129c125857f0032397c804809902b2450c3c0877500ca18b42d040298032005c03780290072092c7198005a23a430c3b9800526d100e606980170052110c00c93050a2a09dc2e8806f007234fc07984af1b26044417180f500ea26c2088caf5022201d629086011b3d00e600c80170a4a38aa014c029002e01bc12580210ba200e2014c5570056006400b8515086a0fa401480751aa242bc0b481de80eb00a42ab801901a601bc04c80751de20b1c1e6813518ae0cec5e982c3093e1284568811715964eec32380f90cd20c0419a926f10be0e3203ac5150056006400b81691b1100a600b8515086a0fa400c8e5f0032155c0148ef10056026409a8075230e0cdc24f857b189249ba03ac557003200a47788135086a00648c3921508fe09149ca8d88805310d428a802b0032005c13b85d100de0d0c1e285b104de2b240388029268605a45e58d931aa201ce04c938d050e0bec0ee4029957627c455e8ab9017e19444c7847d157d00662e8806f0032017c03984a70c0e008c91b8c110052005c00c806f00e6129c03a805f0046304491b8277081e32ec0d28c09199d01d62ff859304ee103c1e2824f18ba454c3dc87b702c6058440c877f104616dc8818f471ea210fc433853f00764944408856480e700640438019002e01cc03a84430bfe09dc069840f020a32fc0798439034a132c6698ced26c60974681824f132501d60398019002e021c2ff827700ea175c8a18ced0f0a28043dd85ee80eb05640ad816319a6456468a40738032005c2ff859301a6103c28a84350b7e068432a80730886021c0828075059a03be28a80f301e901d608285150d0203d2039c5bf010e01cc50093ad199d01ce11e8cca8033005c2ff859304ee103c0378019094e092c0108fdd102e094403a85eb1fd210743bd8543087e219c3dd91fd0d324a7442c4019802e174403780730032110c00b85ff04ee034c2e8806f0a2a10d4077811105c603d40798d3c82232bd42118af681eb15344d840ef802e17fc2c9840f0042094420e852525822fec2c24019802e1744037801900e7092c01080388033006400b8593081e145421a85bf0342195403980ef01ea0444628821f1a9d044695d881681eb350c6028c0707f503be6a38c0b181a0fea039c01700e610d432a801901de03d41e6847f093e060c3b9911d1b0903d69788d67188631041fd40ef802e10d432a85bf01ea35f401080ef141103d661c8d6118760fea039c4810781006603780190496008412340198b26005c2078515086a068400c8c8b16fa2e041fd4019802e100c9788403086a19541c58c8d041633ba00bc019002e021c67e40178032017c2e8806f00e6005c25386070046079c00c8073002e129c02f806f004648dc3038cb901e603d467c8411181233340ad817d0f1a1e9495e8261031903d621c80250155005e00c80af081e14542c980730162068400c844301a6016c8978017010e145467c8ccd020a32e49b180f31d9e26c435e85210dd626da00bc40f0162164c28a81a101a6021c0588443199a041465c8ce701e615144b98139002d01ce00c805f00de044400c80f50032021c00c8073082200bc2c9840f19ee14540d08ccd0266026424f806d025209e611b818a80e7017c03780730223129c1da407380e603d621a80af810e33da039c05b081e164c0438cf9225e33da00cced9003202bc208806f094e092c03985570ba203d401681110872388495e821f07090446016911d0ef6207c20890af0a7a3b5c95e821f1dba4cbc19740f580de0064253824b223a1dec40f80af0822164c039802101ea10cc21c910708c61ad42a2932c81eb44743bb878d1f8a385475f90c302fa4af40478e471dba461419240af80de0064253824b00e644743bc87a70c2d028e77293a31c4101ce76c80190146124c208818b0b26155c015806f094e092c88e877b0ee6207c3bf80af00e610cc2e0910706661ad41f885b880e7103c88e87730efe01cc3bc87a70b26016c3e78f410ef620a485785430a7e49cc2fd92c11c9a056c8aa848f092201dc002803b04f2044415487dd0c521f543e8832d01ea0f0c0c640af881e2db409b8099047217b400d40a381a6006403784a70496155c0158593015e028c27982db9daa4ea472640afa23a1de43d3877b103e151412b8fc50b7210cc235847321fa))) (q (q (ReplayFast.packedGroup 6 0x2744233802282c301bc0bd80af1cd204e64e989d10a4e100423289d682531af49934113863a1fec0f941118b462962084c1e100c9040e840939f0cb102f605e904681a7146c2499045245902f625a81b8815f02f465e80af003203cc21c80bd020a034c2218103208e141c0848d19095e0acc69081af19b10426823850701e610e430989b30c06042408893651a3a0acc66e411180de05ec3358982821303cc21c86131366180c823850702124d9468e80c7273a25ca084c0f30872184c4d98603208e009405585071a2a031c4b981390501040e0798d171a4e145425782b3136203d406389731a3e335c29086032739034e05e80d30c2649cc21c80250156342a069d2c5082602f407980191a560f2c28c82bb19ae056c0be92990325031e1e28c1a817b021c057c019014602bc69e80c71c56110c0698e271d8a1454993909f05be184c2d680bd1c5d034e7138435215a38a2063c4431c7638c428a9327086a427c16f90ad1c7e16b471b8615017b14845a540af887203cc0518019015e3f8c8618a330ef2024c3d38f5d239e02f49b281af1cc502f67838efb1cb63f1428a931d1d7a0b3c30440af81e6028c0578d830a2a0acc0d78d48815f360c2578d84814b146c82340a384f600a40518e291a7a4ea470340a3804a10e40558d852186024c72d407982c601e4293826107ce260203cc50f02c6261a03ac98b1306116c4c2401999ea00640438d7080b7001468d403b8d7a1adc14040199db200ec00c805b27523b5c0028ed50a36411c76d405b8076016c00c80051dd6104c15d8e5280b700ec00c805b00ea4b143098edd24e601bc7268ed51466083470d84e11d9d01d60028eda80b700ec00c806f000a3b6c30992731d5a39341a28fc50a56386a00cc019223a1de47ae91251da5006602d81c11c9a3b4c28a911d086a078400c87791daa386c7ae849f079a031a02dced323ce3ab201dc05f0a9d00a620982ba804f0fd44238e2c80473e84032401f81e6331a00cc51501e63f8c21b81d30ef21e9c7ae8195031e18ac8a084b3060a18dc0b08f94802f129c28a8157031e0dbc954400580de174406980050c9e017c00f80270046005c00c802d01b61dcc3bf8f51006e167412f8583036e43a41718056804f0014037864f00be007c2e881090047001432780d3002e036c74c8c23183e141200cc00501a6338200bc0d31d0e001601d8005005209dc00c8027081e005c0438cbf034a334a00bc03b000a017c00c801700de181c22280228077001402f803b002e00a400c80270b3a0c440438d15084232fa002c0290032009c037824b0afe00147038029003201bc1258005004e005c2ce8311229e4f24714403b803201bc1258017004604ec1354029803201bc014824b002e09942ce808719ee181c50780228053009c0148017007602c421c85f71c0a4ea470f403b802e16740148019004e103c88e90af0ee61de429e877f1e821e9c08981dd01460b240818ecf03be3b72014c027002e44743bc87a70b3a0c4430b4019804e005c0698515086a00641f4803b0052129c22184350a2a021c0828cb501de00942f44029802e00ec00c8277004e103c2e8806f0b3a0904188808700523bbc0888cc08077145421a801907d209dc01384a70886034c20785d100de00ec0a88a47141a00a4171842312e6292c07986011c121484706403b802e01bc0698027003209dc28a8435094e110c20785d10b3a09041888157148e2834014852f05c63bbc4b983c508fa28e43ae8a4c8033145401380190076021c65c839f199900ee00b80190b3a009c2538443086a14540698311010e041465c802501e6170c4d8861b0a5d006621a8515002e006403a818302d1006600b859d004e129c221843501a61744037824102ae0c4400c8a0d05c625cc0798d3b215a387a00cc4a701a6009c00b806f0ba2090421a815708861454523859d062214bc30d8a4b081e016c2e9912f003235d2013c027014a005c01d927504ca456c0578277010e334c6818675078a19e2013c4350a2a029400b803b081e1744037826500f2021c0848ccb004e289c2e140a5802e202401dc0bd00de00ec125857f002e04a40f38e59014a284a0f3c129017a01bc01d824b0afe005c2e8810903ce143c0b193c90f021e0c3ba87a7246640d472441e78afe396c2fb8e588253005c2e8806f0216005c2ce806f0076092c05e85d102120c44094914f279104a612980650ee61dfc8a1815920123bea01dc129017a145421a83e91a92005c01d85d100de042e09a859d04c60cdc189810b226d04a601d80bd0a2a10d41f48017223a4c9c85787730ef21ad429e877f1eba450c82b815908fe4b9c094403b807602f428a843507d2352428a843507d2005c99390af0d6a14f4094c59d0b8e029630c8e5c8077029405e8099007604a42d88d7c8253005c2ce83111b0900ee21a8277002e008488e90ad0ef61dcc3bc90af0f761dfc7ae8f512286415c01d815908fe04ac195812904063bba094c3c5049a1f64109829c817b01bc094824b017a005c88e87731e821dfc20782db022710442ce85f71c9e062c0ad915508fe044a0efd11d0ef21e9c106863b2611077672793a91dbd02f603780170ba2042409485570056312c069806f017a3b4a0b4c40f03b901e60ad8487185601e43fc4129886a145400b840f0252) (ReplayFast.packedGroup 6 0x5a20f3c0051b150046015845108960044985418180de00cc00a802701ba05ec0c040dd8296170432c843d0dba124c28d84110c7a034c8638fbe815f009c00a814b00660064002806f02f6025c05783cb01ba06040d741c19ce64ea479141af9cea4ea47924181800a025c0a586dd0a4e13241fe92bd0382274a06ec14b1b2a3684287852713a502be0bd89cc806f36542878a830a4e108c6d08603150d009e42b8015806600640028015077a009c01b81e71c8100de0138033000a02bc01b8d9c815f0014019802701e600541de80dd0031009e00a80330c62009c318813d093202ba013ca3700de217c7fb401580660064002806f002a36747208027006f446473940279c8203cc318803707963ca200ac033000a00540c080271c59019e95e8e3c804f00641e58033000a03cc106825f04a23f8c00e87730eee1dfc3c681af02b6009c03390f100ee0fdc2198293266106be2088005035d097e208803304bb0014123cda104274af46cc420d800a00cc1048a33223239aa104c00501e6354c3318d94830300540198019000a06040f3ce0b1a82056c7ee87790f4e41620c0c0150066006400280f301bb037420881811fc61de43d381cfa39e06340ad81af9cea4af47384181800a03cc6a980fd82b606343d1878b02f9037604b818d0f461e843ba85031aa63cac6ca409782b6058c7354015806600640028499027a005404b83cb0c6236845198f25015f1044029c51b0c99005609e8499267a01bc6008ff7066e461400a809d0142014c0c083b70b4a106c83386d125ea19c41c640978066006403780f3006d01c628d86590dba040c31e4037827a25c40468bff00aa0b8c08383d30652108c01b403b8a2a03cc21b80c6806700cc06e810f012e021c01980dd015e06bc00c81cf043a079c37580fd00762ccc82389a4807703f4375821d099e108c6898d090076400459e828d0c0601c466c403b80760c7a0f3c14903e9073e01786150a42073c0a482b50549025e037808d0066037404b810fa6ca0f9a04bc1e70066037405780190412087404b8ac904de043a04bc2090056104c0d7815526ae168c12f81b7041a003c04b840105323fe4975420d9482097c07384651475082630a8521039d079e13d8032821f06bc0aa89f681fb146428a8d1c806f290423b8a3c806700cc0438d0b0066021c68781630a1e00cc04380dd015e00640378d0108be136468480c519a100ce019801901ba09bc56480fd1e0e037400c806f041a079c014817b006d03f600c80dd04de2b2408782091dde0f146c280650ef61de43ed87a71df6145435e80fd08da40d41af847f02b24c92104c50f02c6084c08482091dd9084e6c1845f1af9043e00c80dd04de2b24209806f005205ec01b8eef078a361403287790f4e3c1430992bd208e0f9c2838acf03e6180c73640378a1e058c53d8527043a0e72019c0dd015e104c08780dd006e3bc400c80331a42138c64d403381ba006401981e71e0e08362be81091b11079e778820d0b42360a019c0af006606dc0e585a30032037477883c5082601bc01481b902f631640f38613208e4af410981f109720f9c9a841e79cde07b40f38d92841b3c646c7850f02c6082681a8f9f00c900de05780dd082600dc087c25d036e40640dc8133021d07b60ad84ee806f00dc2a741618666093c6484037815e00cc06e801900de058425385150afa091c10681b7075a082401b89c304ca01943bd877903c21f6c7ae8eef03da0f1435e847f264a0d7a132c43522563612106c161048e129c10680ae848f00641238174841b104c04c825e83bb01940f08eee82c3058406e80af003215f40ee820d1b0601940db8773075a1dfc01b90ef1df50776209802903ba094e82384b90371077600c80dd0afa361c03287731cba3cac7824161815e00cc06e801900de094c08b935703ba15f40b04253815e00cc06e801900de15f4129820d0132317c77e8613043e4b940db83ad0412270c844833d24dd097e01981b90af6012484a4253805207740b0421386b606e424a84972356101c323828304fe1a242aa81f881fb0f1435e89f7140a03f44fd40dd815e03740a3c147244d037603780dd0119077e28a823c81bb037400c821303be091e28a8435047a42b472f8e5b213e4d9473141df815e4bc405780dd042601bc12386130056077a123d2f1086a42b4782421381ba006412381751b1235240ad821326ca36320bacd49224a05d46c24247815e4bc46c38613015e01bc01580dd03bf129c2098135066e077c937423d886a16a2109d31f03071fec1b940dd80de023406e8eff1b1200a410980a50306397a109c029082609f40f3ce6f03074ea478340dd803202bc0c181e71b0639640ad8c651fba1de43d38c6901ba3aec87e8fc4841b360c77d820ba75239620f3c183015e4bc409a8099058601bc08b802b08263bf430981e724de4b9c19a8405235615ec84480f9075a3d6c18041e780de00ac0efc1350132168c8c383cf05ad060e209818304fa077628390470383143c7824183815e00a40a584130032060c128827d015e00ac037817b03260af46a489d108ce31e46c24183815e00a40a5841304fa0586057802b08260064037817b0326058430992bd030601bc0bd8d4902d206960b18e5a8327113c98c930a8307056c4e889d508ce180c63c8f0a82d3)) (q (ReplayFast.packedGroup 6 0x4ac04790c2806f2f3401b81370c7d00de6c083c50822350407980370a32091a01bcd9d1b02093c28d8411132a25dc4d682132475004e00880330032001400980370b4201240398f1f02123c8a039c005015e01943bc87a71eba40d40b18f1b086a4c72024c00503ba3bda01bcd9d013a3642009c009002201bc009802b013204dc804882d0cba032450180e921a2066402b4013806600140a380110066006400280130b4200dc03280f30ef2389471c87a70751004e0088033003200146a08d811b2a03cc1e2899f22c5002600880330032001403780f10012145402480bb00e6367477885a100260192039c49f0822133c04c802b0a2a03c406385a100ca427c011877902b21e9c5e88fff200606541588073017e0f14140843500aa0602063c5151b0210d406340bb802200cc00c8005017602746ce40bb8a2a004400c85a100ca04243bc8eef0f4e0f140ca409d9b02117c6ca40498a2a129c0088033003201bc17183d902ae0154077400981e200440198019000a01bc004802b013203e407f801b18f6364463e81191dee0f1403287790f4e06540c680af02b201cc5e8833d060206ec0ec80bb0079006e09b882d002b045c31f4009802200cc00c800500de0b8c1ec800902ae01c471a4009803200441ec806f00660b8c002804f0092015400a84110a360c4493985910bf60024168851900361684073811d013a057e79492bd1e4d0276032877b0eee207c3f585b50b6e14f435a910724ce0794108809c823b08e408e409d9c4a4a3c75c401b88220972004c51b093210447fe8311035609bc11a81db00360c6c050800903fe19b49cb4015803200441ec80f1006600140378449002a02740a3c50f1e11027600880330032168401bc005004601940b187791c723bbc3d38266802b00146ce8d811b2a0f140b18036802300540a3809d002200cc00c80051e02057c0ef80051ce6094484f81091cea39ac2b18e7082bf00140198d8a826b001466d4131a24a354a091c5151e0102765ec809c81df0f4c2118a3d14220a3c4f2409d802a04d404c803300de02748c38337080a49bc07785a50486048c00590d881df0edc98382fb050d027600a92f100de02748e48015026a31ac94f409d802a0044019809d25e203ba07acf1f1f8a3642077c433000a079c78090ad1e11027600a92f10139039e4fb89f100aa0a3c4ee409d802a04d40088033000a01bc05784c308fe079c04e82df086a4c9c8eb85b31e2502760028f00802b00cc0028e2d000a00cc0088015013a03cc073808700de110c21c80e300d6264c07789990262260c0ad8cda81df0d0c00c800505160a3414489ab136603d44c683670a321ec44d388631371039e0088015013a021c082409d80660014716803302a2006403780f3013a037c071c443238d037e0a8808d01be0b8c221807108724c3451b80e30a4213fc3a48b46813b00cc12f401597b2005400880330032001404e8e351c82350428a909f04a2390c2908e35088610d47e2855b15a5027604e80110066006403780e701de023208ccf1f04a23642077c0f3088610e44b9837f06ee0d9c1bd89b71336269c4c9811913324ad445287ab131a15bc14b80ee82330a341a780f50fae146428a88552405039e0198011013a005400c806f011a03cc24f8343000a01bc221843912e626ac1e580e713320cdc4d3886313720ee49e0898d052a264c11881ea81cf127c1458293051e264c07a898d031207ac028804b130608d408c815e813b005424f8411002200cc00c800501e2027471a8e411a82145484f82510046390c0ac83370a4204ac07384fc813b001400c803300220054082806f05c6027424f8411088610e4027804900aa06ac0bf8fff02d2141c28c85150a0213f478f8d911e421c0c0718599020e3c7429e83290c3a07e20b4c005087205a41e581810a4236847948fc517ce3b320bfc10500aa110c037803300320b8c00290dd065205fc28385190a2a2d1c79084f90ed2187478e417f82d20f2c0bf818195ea0a3c55a417f8a423c5a04ec19b261a02740bf4071888610e45068a39051e01544f1401597b200cc0088019002a08341bd81c1000a01c407980af00de110c21c81811326229407a829713190836019801100320704106425f800a3c242578f00841b001403880f3015e0d0c0378443087206044d583cb01ea0cdc14d89a7131a218c9e083b9137107060198011003201c403782e3030303cc21c8181094643e20c0c00508723c8c6ca8fc517ce3b220b4caab15da0376592829108462c9a057c50f0a2a3c6a00ac0330022006403880f300de023400a80330022006403880f3088610e44b9819b261a02749174071800a38d47208d411c720944084401580de00440198019002a00cc002844300e2259c057897280e3110c0198019000a01bc171807100aa0f4c21180dd02c6062471c8f1b086e291a06ec9cf08d6274a057c1631c7210dc78d407180de00cc00c82e3088601541e98423147a11ac51c40158892110c4b88973002a108c2358976802b25ec00a829b26f225a200ac96b052625ea008c011245200440a68033002a10442498070802b0054008814d010e04140028033003e01bc013c17b012e259a00acbd9002300cc00c800500de00540a5802701ba05ec04b80af030228dc046801103ce070412881af0a32) (ReplayFast.packedGroup 6 0x46a47d1934d1f65012620990470b2e183c8d485c71f660bcc17282ef0092041c1f1826107ad01fe004851d0012028c00086bf00fe3d4c05d84130c1e165c0e18a590be615c413183ea817f0fac0e193aa81770024000860f0b2e171c03fc60f0b2e147420980718386223a000c0a300120004008c52f0a390006037808d001202ec36486b500e201fc037800d02f6028c22181510c1e411c3a887570e820e5c85580010022163c10f921f0696056c0b182bd264e3992008c5530b8a433c515400181463bbc00084811dd9000605180091dde00440008d7c817700242cb860f0b8e14f40518077002101c600680a30012104c2cb8071031602be209860f0b2e4efc9d587410a3902ae734834b12ce273c3a8846f13a501c6004860f0b2e171c20b807080ff18340044077801a0b7c0ba4071801a028c00484130b2e0d8c0c5406d911e0d048b540678b2e104c30791a90316011c8da406183e2147202dc4970826183c2cb80390b8e12dc28e40398072223a024c2af05620b94177867b071900fe26484cd0daa10a422340398e160e6c17a8f968067183c509401b886a38d2006c0330036021c0064037800a3662006c033001a006e0028d10801b0024101800d0066006c0f38005015e008488e87790f4e00dc21a81411e1100de77183a91e35006e00d800d0066002401b800900660014037810b00423bdc0eb8eee806f0014037810b1b01006e00680330012006c1a1820302ae001401b8443000a01bc079843901c611244e782e307b2058c0388ee680370024019800d0406001400d80379c6a350425f8e38803701bc21c802501560904777400d806601bc24c800d068600dc01c8099026e402401590b50822006c5018c6b05fe0ae4869403b803a001421c80ab1e11003624c803300120014037803707fe00e404c813716da402401590b50822147c4168a0318d610f417f80e901920034779836b255d00e6002841103ce3c240028a331c5900de24c8197001100ce01980090b2e104c0c5849908fe07144048039010e342c28a85970826062c23f8036807300240438d150a1e058c00c87a1243632fa019c009038a165c209818b08fe00cc8a380090072361201bc163006d00060b18515215a078400c80610f42000488792168073058c28a8037a0ae00643fc4033801207142cb8413031611fc24c8efb0012143c0b18d8327320066206860f0efe200c03b84e704e21bc41cb40158c1a14ba008cefb1c4e03cc28790f700023b140554009800a006401980110012005401c803b006e016c6968515000a044c66d403b800a021c6834039801200ec017813300da00e401b8019007e0054019800500b634b4002845f1a4500ee01b8033000a331c0198037000a34b401f80190066005401b80050076346a00ac009006e019c00a802f02920ad431f4015803200cc01b8049002200541e28005003e001466d80fd198d019e02480370066006401f800519b607b46914049806e002400880330032001409d80490cb207d4033801f020a00541e289710eaa49ca033c13b267e18fa024c037001200440198019000a01bc062801f020a00fc1e2813b12e20f9c03f906d0a4e0494310897712ea4964230897c807f001401b80330022341a01bc087001301bc004808c802b00146834009802200cc00c80050012005401b803f00923c7c739851502b6178c3d181f28093006400280330022002400a80370b4200fc03287790f4e048c00281f30252399a01fcef703be395a01bc0051b3a36446a98d810a2a044a00ac009002200cc00c8005002a10440f385a1006e3c4c1e28411007e11e403287790f4e1dec40283c5082200140f981911ce2056495e922d1cea1bc48ef403f80ca1de43d38005039d00de0028e571de2056c7ee87791df21e9c95e821d20aa3bd200ac009002200cc00c8005012e00542d08037078a410403240379cae4ea47774015800a354c6c081ed1b29004e00282091a81002600880330032001400480130822127c00a80370056026402485a100ce3c7c6428c831de2145403283c50ef61de43ed87a7077e40d479481590a422f4427e832b271a0cfc1af83590d6a0adc0678427007e0eb40dd81b7046606fc765835101ae2a5403f902b21c1019e00280490b4201943bd87790fb61e9c03383c501760564091819081770264015849f082200145e8832b05820d7c1ac86bd056e3c840678521086613f4213803f075a06dc07a8ec680cf001477940499b3a36446c085150d7a093c8bf83c50ffe20043ed87a906be121481a4037806e16840248f1f1c823bc428a84748093055c26780650ef61de43ed87a70092019c28a8e35013b03cc0714067878a099c81a8e3502b21af488485bc80933bdc7128515213e03cc1408976806f36746c88d810076350200ac01300de00dc09b8014806f006400880050066002400980370b4210440248e4101e6007403187790f4e473c0af4049800a004401980190012004c01b85a10622127c0248519082202740338e42813b104404e83c500ca1de43d3851b01e606340ac84fd020601943bc87a701e606340ac922d2186023c939814f22721d2c11b8990813b3bd495e8ef8809300142d080650ef21e9c1888591082201241e29163004238f495e8e4300e7180c12c4049893e146c1888e2501e6008c4ca8159046e)))) (q (q (q (ReplayFast.packedGroup 6 0x2474d40138932062a004c0290826004c0049169014a141c00880011c8a3a1c00a8e948013004c014800902ee0004722851d1d463a2c283801582ce123406d80190ee5004e0148413001a184c05292bd208e0044283806f02f600047228e871d2a3a6474e80db081a059c24686030ee6200c0dc84e5096a116454540118002355a006c0011d2d00266ad80018002002400280110026104400680150c322edc5dc8164802b00146944013810e00360088001001a002420880130c3245a435f92730a0e005400280271cce451c2ce82d8804f44743bc87a7000a056c11e81911dc60f2c7904015800a354c6bd8d911b42056c0c18130802700340008013000a00dc88e87791eba39c48928f1c802700242fb80118002001400880871a210046000800d03ce00140e88f088003002428e801500120044209860f0b2e00040378013005e062c10a850b038626d411285970826183c8d48fb312dd007e307826322d90056004851d0012104c2cb80130316000400880150a5e01bc00680270eae183c8d4802f008e1d449df874105a610ac214850708fe05ec034801f01e2063c3d080191a15009e3079370803f01d4239847d151900562098597031600bc30791a90292149c0f88495092e0ad42e38fb30071004e2a78011810e00440098001005600242cb84130c1e46a400686bf002a411c00f8155021e09849ab82150a16062c7d984e90b8e28ec85484591471007e013801f0a9615443078597269a086a013c02b0c1e165c0138f530b8e1b841c1897f251201542c7402780564d5c307854b0aa208fa00ac0090a3a002400980110d7e0054209860f0b2e02fc03885c6802b002428e8009002a006e1318f52802b002400884130c1e165c03840118012004c006801502aa0044000802b0c1e165c01390470a0e006c7a985c70ea21b4c2c7862500aa25fa00dc00d02aa01bc0bd80090826165c000853d0aa2006c0ad818b006231e477d82df1b0900c6078847312fe15ec05c89ce803700346a480770035009e2cb860f082600ac9ab91a903164efc9d586fb0e0212941a38429266603440579089039a171a00ac0130012005428e401f8c1e165c7a983870b8d006e1058e64802700242cb81a30826006c12980090826165c962801280370024037800d02f6104c019801b257a0f9c130801f02b6273200fc06f001a05ec0d289cc80370004015800d001201bc0bd81930036056c09c85070a39006e0068e5c8027016c0c54001801a00040138013000a04d46638005074a346a009c0090bee006c009814d001a00040138005003e0414037817b00f2348a013c08700270024006801b02a217dc000800d000a004c0138e0b275238e2013c001001a00ec009401b8002001401f8087020a007c0138443013a006c4b94027800a0004004803f001a021c00f810500de00c4013403f800200340048005007e00c402485151cce364488c8e3480930024000800d007e00c4002806f00920144079809d01be3b8c1598e5480a338d411e8e0a809300146a98d41074a3642018c411092600c4029403f801a0004004800500de05ec04b803f0062012437283e704c22732024c04900a20ff41c8405180921864018806124ee0144002818b002612d40d7820f07a1018602484230999014602484050b76108c26440498062001404b859d009201ac02884bd00c2079a035c031000a025c25b801300c306bc28c89d280a3131c20f818a809316742e585c7048a14f40248433212e079a024c031000a025c413820f002606bc4ea89db0e2a276201fc443139e10e400d40318c361b6429384c9007e455a000c0090b2e104c000818b0c1e46a400680610926142c221805102a609b49b38087020a00c48c882168063183c8b680871ea6165c209818b2352212402485f300ce00c411483e480a300242cb84130002062c03084930886014435f806b0b2e142c10a84130316124c30780bb044901ae35f8087020a09ac2cb850b042a104c0c5860f235245b42e3826d0aa23ecc867810f04c20b948e086911806012405a4051810e041413585970826062c24984430c1e1afc4248051009217cc11280678cce14d42ae404989d60122028c0870c1e45b4136810f04c20142030c0090002003403080ab0b2e104c0c5860f00d50186000800900fe01bc030801100de0024000807f0826021c0828061088600340bd85970316019c31a84a5085601a44b389d108ba273a034c1631a15019e004807f0826165c30780670a3a1d1c4f340678a7a01bc004800100fe104c043810500c2110c006817b0b2e062c23f834b0a3a056c0b185071cca0e6470440618b2e104c03080870c1e165c8b685c700d2019a03fc0090002003403f80a30157054c9b38010814701fc221806f001a05ec0048597082600040c5860f04d6021c1b181051ea6171c13681a7094a02ac7d5407f8012165c20980010316183c03f806b897601ac8b6407f80120004307800d01f50146082897101e6330a024c4f50d0900060378009014600340a880010d7e01fc024808c80970d2477a40498c1e165c024804b0b8e3d2c32f82e5044216242b3821a8097183c2a585510d220b9411f40498826411c2cb860f2352062c10a850b038613a42f98567009202ec7a9858f021a0144025821f243e0f5c0d583c904c102ee2cb84130c1e) (ReplayFast.packedGroup 6 0x2f8a074c001194d039e0008dc881cb00046de40e3800236d2070c0011bdd037e0008daa81b700046d640d7800237d206ac0011bb103460008e02819f00046e340cd8002376a065c0011bb903260008dbe818f00046f140c5800237c205fc0011be502ee0008df6817300046f240b180023702057c0011bfd02ae0008ca0814f00046fd40a3800232b204ec0011bf9025e0008dc280ff00046e74079800236ea03bc0011ba101d60008dca80e30004700406f800232ca036c00117e101ae0008bee80d300045f6406780022faa030c24d0a1e11d2008c40b0021016e21b85e080a744cc3774043a1624d4c0b88042801f11fc8a34007801e001c0644049853e01447df80eb00b649c4030847b0092014a030c47708f2271202dca9308fa2622024c051053e49c427680490ce219a4336862f0c92133c7df82fb05ee0bac06a83a700b64cec030847d162a2d845b2869900ce1be42e885730b0e2d8c2ed8aff00d2148c74b4069830a07ea033c0010612216c43087c10f3e31cc0b58add030a029c5354061938e1c4c4e2405b874e016c4d189c7138a4944185872a80b700041d3847d162a2d845b2830924a2216c43087c10f3e31cc0b58add030a061c53580a71675014e213823a80a32d442388473138901265b3847d1391011e0009273094e00f401f8049008e012c6f540478092129c2128087008e00ec125404b8ba20f2c3798511085d011e253803f007a1c442938046809300049398de2808f021c02580510496000421283fd098a49cc0458087081201242e88059008e164c12880650ef61dcc40f88291e8e4b043298a1909121234245805324e22d4c26f908716ba177413a90b70a622c845ef80ec80a713442c9842508124b041fe84c5011649cc244848d0916135426990870bba09d4298805324e22a3a029c17b023604f409b906d0ed6176429b8b11163e0a9c0764047808e1092028c0010116021c0258b5b0496007c2878dc4803f094400f404b810e1ad436e824b084a168400f80468093132436e86b50ba2295c0248a3f0002012c69983c51a69012e2d0850f00024e146e2404987aa41b426e8a6e807f00d401e85fb007e109404385ff0c02092c023c001008a379c01dc6d9007501160008dea807f180400085271bd500f6041803880770ffc1fe82ab048a0de201cc0011ba500de0008dec806b3424041803380023782017c02f031500c63798511166900be39484fb093a1aac0c540278c022f5200fc0651e7e467a00ac61d0029006e00e9078803300046fc40118a1e44749d387731006119c5f2400d82fa4454892400b84a2095c673400584a20012004c56b0079001630184b08003000400280091a2100060008089001a000400d800d0a3a0034209801f034e165c0c58001002214a42968019068e009c0d680cd01963e6c0058ad6804f04b409f80f6803f003428e800d0c1e165c2e380010a5214f48b682450116324c5178d088037148c30793a0803319a415f4011801a183c0008011002b148c9d04011801a183c2cb8011094e009c00a80190036007c1ba85c6803f183c2098f9909e1006e209860f0b2e0db42ba8f530b8e197c0d382630dd10066000800d002a022c01385970c1e00442538413003214740d885070352007c7a985c7048a1ad400d401f8b2e183c209853d062a17c42bb83d3016242bc6474019801a165c30780190b8e004400086b51ea60914045851d0a0e003420985970037062c23f920b1925006600a800d0fee009c3078011094e104c00085530a3a06c40d4801900360d5c50d401ba19e171411780328033005400680010a3a165c2098263031611fc50d86b50a0e022c00885c919250056013800d0826183c2cb80190b8e00547c9916b1f520ee401740198826183c2cb839300da105a00ac0270032004425380151f5600343fb80011092110c00d83ab07c60bac19081b11afd006e01380190022003435a860f082600040458849037211fc00d8507003d006e0978d2a802b003400d8019001a183c2cb84130be6000404591a90b8a019c434822927960064333800d0b8a0044000806f006200541b490cc8063003400c85c506c900563078597082646a42f980670b8a022c4348229002a14f435a8a590fee14ec0db81b905060394311847f03c63dc40d9850707b610d408a401f8b92326200cc00d0c1e165c3fb80010116009c4248011094e110c8b685c70032007c01a90cf050608bc11681cb006200cc1f1832103621a12019c0b5009500c60d4851c803f007c006401180220c1c000402f8a720382013d38900010066307841680230034209860f0021003600680890001004624d8000801b00246878009001a000400c8523002100660108cf523da1dcc3bc8f5d004e342c00c8d08804f34340008529208d006621a8509090220e42d585988023411c686400d9926002604580018002001474d8001204a104c00681b908fe168c0008009086a009c8b4850700320f1c0084027886a183c0008d5b1d16011406d90970ef214f47ae851d23b2171a006c00119c2021c0008009086a009c00680111f8a39ea013c0011d3100360168001001210d400c800d0c26087c1ad8d571842036c2cc87790a7a3d7481f8fed0b1e3a3c3328457047e3a52004c00900023a4a00cc0011d0d005616282068013000481280050002)) (q (ReplayFast.packedGroup 6 0x14c9498cd100fa04ec0a1407d805e04d46914053823214a46708507024a00bc00a84c100fa348c09a8c9d198e014c66d407d8d6a00bc037801500fa325c690801f19f101f63718119098214a4092813b19a246140508ba100f904660928415011204bc08c84cd22ba131c35a86dd0dc6004c23f91a5027a05240a28085027633420a2c41501124574009806f002a34b467f8cc719b6051464e4149a0de0dc4862414584a23f94012413d802a0f6c017806f192e348467c8cc119aa349412886030f363fa41958593218a348a08cc125005e00540a2813d19c2334408c8143992e44646604119827a05146708cd1002a04940ae813b026a04646478c8922763d043d08bfd258a327a08cd11d0ee63d048238118826b01bc00a8d2d193a33fc09a8cc68277338403780150276326c41b8c8882771234670815d00de04ec2c98847198904ee0b99398825f0494044802f00de00545b98bb521622ee45d68b9316f601642c985ff081609448b083a3027a2e0a092c08500ce022405e8ce110ae33440178d0b19ea0df4689410d80de00540868c9a817b149c8dc408999ea019c0448ce100de343c05e8d110b2600bc685840b04a217fc0778415173e2e6c02c812508663f742cc877b0ee6150c29f87bb105207243e78d0d09124af43f98d1310261bcc94e85dd04e63e32092c0bd006a33d4219802f00de00540978d2d1a463274128844d19c20214092412f805e01bc0978d21006a005464d802108660502097c4430b2610cc67a8655006a00bc00a813b192e32342408469192204bc3228ce0825f00bc00a8c97081614340d0812e827733d42ff84330caa00d4017802104a2049c7f7909719de4aec777412f8716322a094c02f19f2102c0378cfd0b2600546478059005e44bc67c41278902102c2c98059004241748f783f90efa1fa403185b307e5046689d8cc2817b02246708067022610cc01780bd1a16113468440bd9a1a104c05e411380de0914089812919fa403c1248cf0822709141288257251a0462086c02f00de33f4690837d1a5d00be00a8c93021a00bc1288cf4805f3434208855f000a00540468d0d025e184c2fd810d1a2600bc67f8593022600d435b92cc822701940028ce10a3604342c9877b0eee207c3c685b7265e1ad4767910709ee052c95f843319721104668402f9a1a00146708613009a17ec0868411213e00d428d849304aa00bc0898591024e1dec40f85b70d6a3efc883412f800a33840868d1300ca1de47ae812f086a4502097d2731a11049e7ee810c82270bac17b82fb03ee08aa086c06f1a1d041e284878882070f2c01340a38d76093405140e999a2141c11e40d588462cd2055c35d00c501be0378d0c8147145c9054081882a062a037cb9d0c32028c03780150112023409d80811f6616742854081862e020403785210c3202ac9d780d50d6a03a417d82e91e9606f2074c08100de019c28d841f0a0e186411183270b0e036c0c5847f0b92342206ac619014601bc00a8089011a04ec0a640ab802a18640408089011a01bc09d851b0a42163c06a80aa81b7165c1aa40d584c62852055d2f906c1028e17f82ed05f20bf431c867d25ca06f42a9822280df019c0408089083e028c2938d0b19ea33840378d128147019c0448ce11a163424240914681030204044c08501dd020630c814880df0df41658cd080d70a7c938805080cf00546494025810a3382007c00f031500560408136800b021400285230822022c8b480a2800b0214002808b023100162a48085011203dc06a80151ef20214012806b011602ac033808508760014037406b810a167c0458124804b00841288067010a17442c985ff1fde0094045861d1fd21ad407484110a46464c7bc82dd07ba1652012c523093e10440b785011ef2019c042913900d626841818112802b021400a808b020d0056042808901ee036c1288067004210d41c785130116028c00a806e8037009421b809304a20e3c03184790eee1e3400d406b9dea44e40934067860e019c2088085257a022c0514067810a10442918307092606e40cf864b00ce0b941778633009a01ac3488709025e06749164067821a019c2918411092606e401786430206051404280210666018c3bd881f011601bc88180e8821b17dc06dc08501ab022c09440678822124c0c585910a4606e401785f7010a034405780670c86035407b81430205035604280db01aa180c1d0810d028a040a0a7c9eb0b3502ee69280830175038676e859d026e03dc219815100ee053c35a86e501c1054609b80f704d205442e692af0d6a038699380e082a310cc09b80f70a7a42ba0a7c13701ee092484b853d0b8e186404e414d8b3a142c50e41499ef604dc0464147882a083a09fc509082a1044063413b88320b5209cc50f0a3202ea09bc08701dd04068f18100826b09447f2405381e644748618779011e1e9c029407da66a126419b8ff72076106c03e8012826702dc02b400180023732098c00117d104b60008db8825300046574125800232c2091c0011bcd04760008dd6823700046e241198002329208bc0011b5104560008da2822700046d2410f800237a2086c0011bbd042e0008db6821300046d741078002328a07fc0011b6103f60008db281f700046ea40f7800234da07ac0011b4d03be0008ca881db00045f040eb8002) (ReplayFast.packedGroup 6 0x18642c4858d0aa21a4495e85270075010e01e8123043200c400082e91fba1dec40f80430b323f1429e80750b12162c01681b50c3a4baa021c25107e23d1c08780a500524b1406380ff00830df40224037806602c400280f5001346340634001801201041008001075a01240458043012e03f40ef80368087022c00080490056010410083ad008600240fe82f505d2015c04b80fd01f603c488e87790f4e473c04e8527017a0f8406583c5189e2ca4062804f220d012604380f68003000400482e900921a5434992c50c5e15b2024c00100a2010c00482fb00921a1422a845324e6190428585e50ad901260288001094e0bd4293851b0846107c024809f007e0444087400180a200240fe8041010e015c07b802d011600dc06f8fe30ef21e9c3bb87eb231a30f4062809701f6000435f80f325560272028c08b2601013e32f86928087022c02780432601013e0fe82e9001226fc17a82f105fa0bec8d0802b08863efc4dd851b0a4e108c25e841f0cf6027c05a8044808707f4020804280130024018c08b0161002602081fd0402081400482e9030a00c4027803500a249cc0299301021e00fc023806b0a4e4d62029c04103fa00c4021c2010085014617d8fbf030a08042bc8423137602dc980404f83fa080402084a70886010e01581328063010c0c28087006203da021c1fd030a01042b48201040a002417882fd006a010c980804f00a218742bc8423018602cc19190810326133404d80ad0da20982028c041040206140219301006a014421280b321210146100820503fa002401a927305ea0ba4293867b0e1a043c02e803c8087080410281fd001200d40c282f505d20bec113804308aa014c087803f007a011c02885270cf6460402ec0c702060112029c57908461a12021c2f505fa0bec20891070926146c93992bd0e0a18f41f7850101a605e48c2814e806310d428a81fd040201040f780ed264e447411e82df0eee1de407f878d0f4e0eb498080f5218603cc0018091131a063c0ca81c707d900be76e861d01f50096283813f22d1002e00580ee8037180c1d040119dea4b0c777400b80ce002c0088034801700c400d800b004200bc03187791eba00949428cee804b479c018401b804a311c008803504b600840188043086a006c0b68ce1020a0504044802f19f2330412885ce8037014c67f8cdb0036331a029c435005e049c0948cc100363352021c025002200d40448c57187e3144686858101d23dea018c06f00223464017806f1a421204042914719c100960088043006a00bc03780150062326c64b8c8f1922164c0b085ff07be0092018c011008600d402c80310042014c031802f0ef61dcc40f91ef19f230cc7774053804200c40088035005e01bc0558d208087004420a8089005e01bc00a8043193633f46908d191a5a3bc40898481050a021480b8ce100424474195850d078a028c3bc93810fb234bc3d38cc5056e185481a8195080e05640788099256e41da021c011002a014c02182450226403c3134043802a01bc0428ce1050a405c1958011005e010c64b8c8f192a324435e91f1078a0b843ff404380ba00bc0378015050a405c30987e7082a101c19e85a30bea15ac02182eb0ace0cfc8589353011233d422a83310c8e0bac01785a30c2611540378015202e3e4c34585f5080e022403087410e9a06e408f83d3063219ca030c089213501760108011010a338403187791eba00bc0378d17134a49ec68f4053805e005401a8d231a0e32742408021020d00460428010806301bc2d0833319f9004603e8053082a00bc037801519c200442838527028e09841f3803100ba326c6478c9d193e32440b085ff0de61cea02ec527006201bc010805d1a0e34b467f8d3106fa180c12c8cd10b22004a02ec06f00ba33f476781d51db901761308507011201bc2d080650ef6207c3dd805d1a5e1bcc06a802680bb141c2ff8f4705460a841f880dc806300bc0378015192e0284690401180fa014c20a8089005e01bc00a80110102131435a8031192e348467c801f1a4500c604484c50d6a169c2c88ce1005e01bc02e826107ce1c1c03080210062341c6968cff00e634c2018cce1006201bc697801f1db9018600a8c9d0062327a02ec089098a1ad4670805d19a24dcc030801519123384044810501e6143c21c89b080c301ec03092bd19f50186037801f198a0184778407b9a0e33fc0308cc680bb1644670806f00ba1234054807b0042168403187730ef205cc3d3810c80f701bc00a8c9b193a058460c401180fa014c20a801508fe1264668807b01b202a46498ce100fa014c03780210b42018c3bc87a7002204366278d068023004467040a980ba01bc00a8c8f19fa3b3c67f80210b26102c86480a881b300bc95e8d1e80f7338402983e7093233440868497005e01f4383805304c2017423f840500de005408c815d02423fcc03d82610112005454180d91512144426d853d193e3b74698885d0fe1048624a90c102420bdc2288a831512135c5404119805e005464b80a199f23bbc05d8d230d72007a03ec053082a00bc03780150b460a140dc8029080e405c24a8497010a108c30a86131e7643048be8ce104c217e417b82f505ce15c4228862f0d1e02b2029c415005e0464293805308461f9c1dd8f93109d014e08c852919c20494044802f002a))) (q (q (ReplayFast.packedGroup 5 0x4d6402a8003237a09bc4cb847315a9001e015928b2512015c1139315000d00c6018805500ca163c3bd853d243900c600a803f00d500be00190090cba20b4501842d26b203e414f402d8b2600840018097018a02741be825901fa215c06540238032043c02380b0803b0074087805301610076021801980b600240108059000617ec00e85270c3a006406280a71fba164c20587731fd205cc3e786b501fa11fc32b401d8c3e0134032877b103e03ac00e401f802e016c00484110926146c7fe827b01724af4212804d00ca1dec40f801d8006048c022810f265e448c066833900e90026001824504a21684004934302620ce400c4017806a005602d8031024644743bc8f5d0a2a10d482b9125263a003623f8003019a461c07f4009823a092403f400581a20df408540038076003400480050006025a006c00b0092000c06f80f30012007402880fd093e0074079805101fa145421b8fe303a61ddc3bc878d0f4e3d748248195031e12cc047815906a604ac19b80ca8007002400280f5002a03dc00f80030c3a186408e811b009e01c2001c01f0012000c35f81228007002c0048003001a007c091400d843e00b420891690aa64fa42c4908d03d214cc0da929701b6171a001c00901ea005407b801f000a000c073807100da01a403b802507663ef48cd93270a8e15042414003803e000c08e8009000600bc28b801501ee03d4002800d1fc6466c1c4810901e6430c3bc847f048a008c04787a702b2005c801402f800a0392001c01501ee000c01b801501ee013c07a401f81ea005407b800b00ba10ec7e280610c26187401780d100ee007c016821f1f7a4b2c9c1406180ba0114417800880bb005407b805d01ea10ec88f405d802a03dc00180368013002c024800b0076002408b84810116451c08a4009801200ee0018034806302c400dc08b0015000e005803101ea002c00d8003018e4dd401480fe8007006c00180f3026e03dc01e911d0076430c3bc813901261e9c0ca91cf04c204b407092b28007000c02440538a4e18740234003894e006c05c803d0006149c30e8047021d000e21c911d0eee1e3407980030fd6030432d90c3012a0ab43bc87a7239e1dcc02c807101a204e405d806d003e14fc0e482670ee1006e28d8411000a014c08a813701ee002c072805d208e45a4067801b023501760028053012d006e2c980050872104432a8079012e00b410f92bd01ce006c2cc92cb0191014e029805b802a03da029c0f501723f8c3bc87a701e6002c20892bd007a473c02240518a2a016a027c3951fc5010e9628527012e011c053403b8a4e186c01d84248003000417482190086) (ReplayFast.packedGroup 3 0x2c400180530119000e000813701ee00e400d80b1017218640878003008a18041e585f71426031c02583e706fa009c8dd900901fd0006000803d00150006005808b002e007c000802900b6002496280070c2600140088015008202fc30180ba802b046c30180e68023038c301812c800f025c062809d06fa03f2002c0650ef21e9c06392c5000600a40bd80ff01620574627801102962752000c01f0016005c02d8019003a008c00080af019e035c06880050c0600ba000c023003a006402d8015007e00bc000811b01c601c41be80be8003006400e8023002a00fc02d800900be000c016800100624234003821f0442)) (q (ReplayFast.packedGroup 2 0x400180b9082645a4283808b000a04dc07b80330a5e08f40e280fe800b000405c80030b2e104c09b80f700164af40458033001e02c2001c001026e03dc0018033004210d400d80b1000a1afc08080c6800b0114000813701ee000c019801b016202e40129327047a451c35d800c800704dc05c810f0036) (ReplayFast.packedGroup 1 0x4041800a8003002c002804500720004001860f0b2e104c09b80f7011602c4003801324e603fc1be80c6800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27101 : (runProg 6 (evenMask 217) (s27101,get4 s27101 0) p27101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h34 h36 h38 h44 h72 h85 h88 h98 h99 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s27101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3749,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),(R Z5098 u14 14),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1898 101),Z6228,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2868,Z7171,Z2868,Z2868⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4120,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u85 Z1188 85),Z5260,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2278 37),(R Z6698 u52 52),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7407 u52 52),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z608,Z4480,Z608,Z608⟩,⟨(R u91 Z1393 91),Z5584,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2432,(R (R (R Z6830 u4 4) u35 35) u99 99),Z2432,Z2432⟩,⟨Z3246,(R (R Z7785 u35 35) u99 99),Z3246,Z3246⟩⟩,⟨⟨Z775,Z4926,Z775,Z775⟩,⟨Z1543,(R Z5967 u4 4),Z1543,Z1543⟩,⟨Z2686,Z6990,Z2686,Z2686⟩,Z3384⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3817,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1035,(R Z5116 u14 14),Z1035,Z1035⟩,⟨(R u104 (R u72 Z2047 72) 104),(R (R Z6314 u35 35) u99 99),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨(R u57 Z2915 57),(R (R Z7234 u52 52) u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4228,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1225 u8 8),Z5340,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2320 101),(R Z6731 u4 4),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),Z7476,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z660,Z4592,Z660,Z660⟩,⟨(R u91 Z1426 91),Z5689,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2469 104),(R Z6875 u4 4),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3272,Z7842,Z3272,Z3272⟩⟩,⟨⟨Z813,Z4985,Z813,Z813⟩,⟨(R u27 Z1566 27),(R (R (R Z5996 u4 4) u35 35) u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2740 101),Z7036,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5145 u14 14),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6381,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2942 121),Z7290,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z499,Z4312,Z499,Z499⟩,⟨Z1344,Z5431,Z1344,Z1344⟩,⟨Z2371,(R Z6759 u4 4),Z2371,Z2371⟩,⟨Z3180,(R (R Z7537 u35 35) u99 99),Z3180,Z3180⟩⟩,⟨⟨Z710,Z4656,Z710,Z710⟩,⟨Z1496,Z5750,Z1496,Z1496⟩,⟨(R u34 Z2551 34),Z6915,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3293⟩,⟨⟨Z883,Z5038,Z883,Z883⟩,⟨Z1615,Z6048,Z1615,Z1615⟩,⟨Z2792,(R (R Z7073 u35 35) u99 99),Z2792,Z2792⟩,Z3564⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3885,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u85 Z1129 85),(R Z5179 u14 14),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u44 Z2229 44),Z6526,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2974 121),(R (R Z7368 u35 35) u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4400,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1374 27),Z5510,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2398,(R (R (R Z6784 u4 4) u35 35) u99 99),Z2398,Z2398⟩,⟨Z3202,(R Z7675 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z732,Z4724,Z732,Z732⟩,⟨(R Z1525 u14 14),Z5857,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R Z2593 u98 98),Z6948,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3311⟩,⟨⟨Z929,(R Z5077 u14 14),Z929,Z929⟩,⟨(R Z1653 u88 88),(R (R Z6135 u35 35) u99 99),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2830,(R (R Z7139 u35 35) u99 99),Z2830,Z2830⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R Z5103 u14 14),Z985,Z985⟩,⟨Z1958,(R Z6245 u88 88),Z1958,Z1958⟩,⟨(R (R Z2884 u40 40) u52 52),Z7183,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),(R Z4144 u14 14),(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1202,Z5267,Z1202,Z1202⟩,⟨(R u37 Z2287 37),(R Z6714 u4 4),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3093,(R Z7428 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R Z615 u108 108),Z4504,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1397 27),Z5605,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2436 44),(R (R (R Z6850 u4 4) u35 35) u99 99),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3259,(R (R Z7789 u35 35) u99 99),Z3259,Z3259⟩⟩,⟨⟨Z787,Z4933,Z787,Z787⟩,⟨Z1547,(R Z5973 u4 4),Z1547,Z1547⟩,⟨(R Z2696 u100 100),(R (R Z7006 u35 35) u99 99),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1040 u88 88),(R Z5125 u14 14),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u121 Z2096 121),Z6327,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2929 57),(R (R Z7260 u35 35) u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z480 u14 14),Z4252,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5361,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2341,(R (R (R Z6739 u4 4) u35 35) u99 99),Z2341,Z2341⟩,⟨(R u121 Z3138 121),(R Z7485 u52 52),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4608,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1430 91),Z5722,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u104 Z2476 104),(R (R Z6879 u4 4) u52 52),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3276,Z7852,Z3276,Z3276⟩⟩,⟨⟨(R u72 Z818 72),Z4999,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u91 Z1580 91),(R Z6009 u4 4),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2753,Z7048,Z2753,Z2753⟩,Z3475⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3868,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1107,(R Z5159 u14 14),Z1107,Z1107⟩,⟨(R Z2168 u98 98),(R (R (R Z6457 u35 35) u88 88) u99 99),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2946,Z7309,Z2946,Z2946⟩⟩,⟨⟨Z506,Z4336,Z506,Z506⟩,⟨Z1351,Z5443,Z1351,Z1351⟩,⟨(R Z2379 u102 102),(R Z6763 u4 4),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3186,Z7559,Z3186,Z3186⟩⟩,⟨⟨Z715,Z4672,Z715,Z715⟩,⟨Z1504,Z5793,Z1504,Z1504⟩,⟨(R Z2563 u52 52),(R (R Z6923 u35 35) u99 99),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3297⟩,⟨⟨Z901,Z5053,Z901,Z901⟩,⟨Z1622,Z6090,Z1622,Z1622⟩,⟨(R Z2802 u102 102),Z7081,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3570⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z4052 u14 14),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1139,(R Z5184 u14 14),Z1139,Z1139⟩,⟨(R u44 Z2233 44),(R (R Z6580 u35 35) u99 99),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2978 121),(R Z7388 u52 52),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4416,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),Z5529,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2409,(R Z6795 u4 4),Z2409,Z2409⟩,⟨Z3207,(R (R Z7682 u52 52) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z742,(R Z4905 u14 14),Z742,Z742⟩,⟨Z1530,Z5871,Z1530,Z1530⟩,⟨Z2624,(R Z6955 u52 52),Z2624,Z2624⟩,Z3315⟩,⟨⟨Z933,(R Z5084 u14 14),Z933,Z933⟩,⟨(R Z1657 u88 88),Z6160,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2837,(R (R Z7143 u35 35) u99 99),Z2837,Z2837⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1011 u52 52),(R Z5108 u14 14),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6277 u52 52),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2890,(R (R Z7193 u35 35) u99 99),Z2890,Z2890⟩⟩,⟨⟨(R u1 Z408 1),(R Z4164 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1208,Z5294,Z1208,Z1208⟩,⟨(R u37 Z2296 37),(R Z6720 u4 4),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3101 u108 108),(R Z7440 u52 52),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z639 u14 14),Z4524,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u27 Z1401 27),Z5628,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2445,(R (R (R Z6854 u4 4) u35 35) u99 99),Z2445,Z2445⟩,⟨Z3264,(R (R (R Z7793 u35 35) u52 52) u99 99),Z3264,Z3264⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4955,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1552,(R (R Z5982 u4 4) u88 88),Z1552,Z1552⟩,⟨Z2700,Z7025,Z2700,Z2700⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1072 85),(R Z5132 u14 14),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z2112,Z6340,Z2112,Z2112⟩,⟨(R u121 Z2933 121),(R Z7279 u52 52),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z485 u14 14),Z4272,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5371,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z6746 u4 4),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z3150 121),(R Z7507 u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z701,Z4624,Z701,Z701⟩,⟨(R Z1473 u21 21),Z5735,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u57 Z2490 57),(R Z6883 u4 4),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3280⟩,⟨⟨(R u72 Z823 72),Z5022,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u91 Z1590 91),(R (R Z6016 u4 4) u52 52),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2768,(R (R Z7059 u35 35) u99 99),Z2768,Z2768⟩,Z3512⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3876,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1111,(R Z5170 u14 14),Z1111,Z1111⟩,⟨(R Z2219 u108 108),(R (R Z6477 u52 52) u88 88),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2950 57),(R Z7338 u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z510,Z4356,Z510,Z510⟩,⟨Z1355,Z5462,Z1355,Z1355⟩,⟨Z2383,(R (R (R Z6770 u4 4) u35 35) u99 99),Z2383,Z2383⟩,⟨Z3194,(R Z7640 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z719,Z4688,Z719,Z719⟩,⟨Z1511,Z5811,Z1511,Z1511⟩,⟨Z2578,Z6929,Z2578,Z2578⟩,Z3302⟩,⟨⟨Z911,(R Z5065 u14 14),Z911,Z911⟩,⟨Z1629,Z6101,Z1629,Z1629⟩,⟨Z2806,Z7094,Z2806,Z2806⟩,Z3579⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4080,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1148,(R Z5190 u14 14),Z1148,Z1148⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R (R Z6588 u35 35) u52 52) u99 99),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2982 121),(R Z7393 u52 52),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨(R u91 Z1384 91),Z5537,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2416,(R Z6803 u4 4),Z2416,Z2416⟩,⟨Z3211,(R (R Z7702 u35 35) u99 99),Z3211,Z3211⟩⟩,⟨⟨Z761,(R Z4910 u14 14),Z761,Z761⟩,⟨Z1535,(R Z5954 u4 4),Z1535,Z1535⟩,⟨(R Z2644 u99 99),(R (R (R Z6973 u35 35) u88 88) u99 99),(R Z2644 u99 99),(R Z2644 u99 99)⟩,Z3341⟩,⟨⟨(R u27 Z941 27),(R Z5088 u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 (R u34 Z1726 34) 36),Z6167,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2850,(R Z7163 u52 52),Z2850,Z2850⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3811,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1025,(R Z5112 u14 14),Z1025,Z1025⟩,⟨(R u101 Z1999 101),(R Z6301 u88 88),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u104 Z2897 104),Z7213,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4184 u14 14),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1216,Z5329,Z1216,Z1216⟩,⟨(R u101 Z2311 101),(R (R Z6727 u4 4) u52 52),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),(R (R Z7458 u35 35) u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z645,Z4540,Z645,Z645⟩,⟨(R u91 Z1422 91),Z5661,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2454 44),(R Z6871 u4 4),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3268,Z7834,Z3268,Z3268⟩⟩,⟨⟨(R u72 Z808 72),Z4970,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u27 Z1559 27),(R Z5987 u4 4),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2732 101),(R Z7032 u52 52),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1086 85),(R Z5139 u14 14),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u44 (R u34 Z2132 34) 44),Z6357,(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u121 Z2938 121),Z7285,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z495,Z4292,Z495,Z495⟩,⟨Z1324,Z5420,Z1324,Z1324⟩,⟨Z2359,(R (R Z6752 u4 4) u88 88),Z2359,Z2359⟩,⟨Z3173,Z7520,Z3173,Z3173⟩⟩,⟨⟨Z705,Z4640,Z705,Z705⟩,⟨(R u85 Z1482 85),Z5746,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2529 121),Z6895,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3284⟩,⟨⟨(R u65 Z866 65),Z5028,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),(R Z6024 u4 4),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2778 u38 38),Z7067,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3546⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3881,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1115,(R Z5175 u14 14),Z1115,Z1115⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z6489 u88 88),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u57 Z2954 57),(R (R Z7364 u35 35) u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4376,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1362 27),Z5492,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2389,(R Z6776 u4 4),Z2389,Z2389⟩,⟨Z3198,(R (R (R Z7657 u35 35) u88 88) u99 99),Z3198,Z3198⟩⟩,⟨⟨Z724,Z4704,Z724,Z724⟩,⟨(R Z1521 u14 14),Z5847,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R Z2588 u98 98),Z6940,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3307⟩,⟨⟨Z921,(R Z5071 u14 14),Z921,Z921⟩,⟨Z1642,(R Z6121 u88 88),Z1642,Z1642⟩,⟨Z2815,(R Z7116 u88 88),Z2815,Z2815⟩,Z3602⟩⟩,⟨⟨⟨Z326,Z4100,Z326,Z326⟩,⟨Z1168,Z5211,Z1168,Z1168⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6657 u52 52),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7400,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z593,Z4460,Z593,Z593⟩,⟨(R u91 Z1389 91),Z5568,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R (R Z6824 u4 4) u88 88),Z2427,Z2427⟩,⟨Z3237,(R Z7728 u52 52),Z3237,Z3237⟩⟩,⟨⟨Z771,(R Z4916 u14 14),Z771,Z771⟩,⟨Z1539,(R Z5962 u4 4),Z1539,Z1539⟩,⟨Z2678,(R Z6979 u88 88),Z2678,Z2678⟩,Z3376⟩,⟨⟨(R u91 Z967 91),(R Z5093 u14 14),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6185 u88 88),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2858,(R Z7167 u52 52),Z2858,Z2858⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z979 91),(R Z5099 u14 14),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1899 101),Z6230,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2874,Z7172,Z2874,Z2874⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4128 u14 14),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u85 Z1189 85),Z5261,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z2281 37),Z6702,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7408,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z612,Z4488,Z612,Z612⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨Z2433,(R Z6833 u4 4),Z2433,Z2433⟩,⟨Z3247,(R (R Z7786 u35 35) u99 99),Z3247,Z3247⟩⟩,⟨⟨Z776,Z4928,Z776,Z776⟩,⟨Z1544,(R Z5968 u4 4),Z1544,Z1544⟩,⟨Z2688,(R (R Z7003 u35 35) u99 99),Z2688,Z2688⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),(R Z5119 u14 14),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u72 Z2057 72) 104),(R (R Z6315 u35 35) u99 99),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨(R u57 Z2918 57),(R (R Z7239 u35 35) u99 99),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z455,Z4232,Z455,Z455⟩,⟨(R Z1227 u8 8),Z5341,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2322 101),(R Z6732 u4 4),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3132 121),(R Z7479 u52 52),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4596,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1427 91),Z5690,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u104 Z2470 104),(R Z6876 u4 4),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3273,Z7846,Z3273,Z3273⟩⟩,⟨⟨(R u72 Z814 72),Z4987,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u27 Z1570 27),(R Z6005 u4 4),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7038,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5146 u14 14),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6383,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2943 121),Z7292,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z500,Z4320,Z500,Z500⟩,⟨Z1345,Z5432,Z1345,Z1345⟩,⟨Z2374,(R (R Z6760 u4 4) u52 52),Z2374,Z2374⟩,⟨Z3181,(R (R Z7538 u35 35) u99 99),Z3181,Z3181⟩⟩,⟨⟨Z712,Z4660,Z712,Z712⟩,⟨Z1500,Z5751,Z1500,Z1500⟩,⟨(R u34 Z2558 34),Z6918,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3294⟩,⟨⟨Z894,Z5039,Z894,Z894⟩,⟨Z1618,(R Z6054 u88 88),Z1618,Z1618⟩,⟨Z2794,(R Z7078 u52 52),Z2794,Z2794⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3886,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1130 85),(R Z5180 u14 14),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u44 Z2230 44),(R (R Z6577 u35 35) u99 99),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2975 121),(R (R Z7369 u35 35) u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4404,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),Z5518,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,(R Z6790 u4 4),Z2401,Z2401⟩,⟨Z3203,(R Z7676 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z733,Z4728,Z733,Z733⟩,⟨Z1527,Z5863,Z1527,Z1527⟩,⟨(R Z2616 u52 52),(R (R Z6950 u35 35) u99 99),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3312⟩,⟨⟨Z930,(R Z5079 u14 14),Z930,Z930⟩,⟨(R Z1654 u88 88),(R (R Z6136 u35 35) u99 99),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2831,(R (R Z7140 u35 35) u99 99),Z2831,Z2831⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R Z5104 u14 14),Z989,Z989⟩,⟨(R u37 Z1972 37),Z6249,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2886,Z7186,Z2886,Z2886⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R Z4148 u14 14),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1203,Z5281,Z1203,Z1203⟩,⟨(R u37 Z2290 37),(R Z6715 u4 4),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3096,(R (R Z7430 u52 52) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R Z616 u108 108),Z4508,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1398 27),Z5606,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2438,(R (R (R Z6851 u4 4) u35 35) u99 99),Z2438,Z2438⟩,⟨Z3260,(R (R Z7790 u35 35) u99 99),Z3260,Z3260⟩⟩,⟨⟨Z796,Z4934,Z796,Z796⟩,⟨Z1548,(R Z5974 u4 4),Z1548,Z1548⟩,⟨(R Z2697 u100 100),(R (R Z7007 u35 35) u99 99),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1041 u88 88),(R Z5127 u14 14),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u121 Z2102 121),(R Z6333 u52 52),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2930 121),(R (R Z7262 u35 35) u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z481 u14 14),Z4256,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5364,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2350 u38 38),(R Z6743 u4 4),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3142 121),(R Z7501 u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4612,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1447,Z5725,Z1447,Z1447⟩,⟨Z2477,(R (R Z6880 u4 4) u52 52),Z2477,Z2477⟩,Z3277⟩,⟨⟨(R u72 Z820 72),Z5003,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u91 Z1584 91),(R Z6011 u4 4),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2758,(R Z7049 u52 52),Z2758,Z2758⟩,Z3495⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3873,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1108,(R Z5161 u14 14),Z1108,Z1108⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R (R Z6458 u35 35) u88 88) u99 99),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),Z7317,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z507,Z4340,Z507,Z507⟩,⟨Z1352,Z5452,Z1352,Z1352⟩,⟨(R Z2380 u102 102),(R Z6765 u4 4),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3188,Z7564,Z3188,Z3188⟩⟩,⟨⟨Z716,Z4676,Z716,Z716⟩,⟨Z1505,Z5798,Z1505,Z1505⟩,⟨Z2568,Z6926,Z2568,Z2568⟩,Z3299⟩,⟨⟨Z904,(R Z5059 u14 14),Z904,Z904⟩,⟨Z1626,Z6092,Z1626,Z1626⟩,⟨(R Z2803 u102 102),(R (R Z7086 u35 35) u99 99),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3572⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4056,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1140,(R Z5187 u14 14),Z1140,Z1140⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z6581 u35 35) u99 99),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2979 121),Z7390,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4424,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z5530,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2411,(R (R (R Z6797 u4 4) u35 35) u99 99),Z2411,Z2411⟩,⟨Z3208,(R (R Z7683 u52 52) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z749,(R Z4907 u14 14),Z749,Z749⟩,⟨Z1531,Z5872,Z1531,Z1531⟩,⟨Z2627,Z6956,Z2627,Z2627⟩,Z3316⟩,⟨⟨Z934,(R Z5085 u14 14),Z934,Z934⟩,⟨(R Z1658 u88 88),Z6162,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2839,(R (R Z7144 u35 35) u99 99),Z2839,Z2839⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1013 u4 4) u52 52),(R Z5109 u14 14),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6293,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u104 Z2891 104),Z7199,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4168 u14 14),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1210,Z5307,Z1210,Z1210⟩,⟨(R u101 Z2304 101),(R (R (R Z6722 u4 4) u35 35) u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3102 u108 108),(R (R Z7455 u35 35) u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z640 u14 14),Z4528,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u27 Z1403 27),Z5636,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2447 44),(R (R (R Z6855 u4 4) u35 35) u99 99),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3265,(R (R Z7794 u35 35) u99 99),Z3265,Z3265⟩⟩,⟨⟨(R Z802 u8 8),Z4957,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1553,(R (R Z5984 u4 4) u88 88),Z1553,Z1553⟩,⟨(R u37 Z2703 37),Z7028,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1073 85),(R Z5134 u14 14),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2117,Z6345,Z2117,Z2117⟩,⟨(R u121 Z2934 121),Z7280,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z486,Z4280,Z486,Z486⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5372,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2355 u14 14) u38 38),(R Z6747 u4 4),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3155,(R Z7509 u88 88),Z3155,Z3155⟩⟩,⟨⟨Z702,Z4628,Z702,Z702⟩,⟨(R u85 Z1475 85),Z5736,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u57 Z2499 57),Z6886,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3281⟩,⟨⟨Z826,Z5025,Z826,Z826⟩,⟨(R u91 Z1591 91),(R Z6018 u4 4),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2771,(R Z7064 u52 52),Z2771,Z2771⟩,Z3515⟩⟩,⟨⟨⟨Z181,Z3877,Z181,Z181⟩,⟨Z1112,(R Z5172 u14 14),Z1112,Z1112⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z6478 u52 52) u88 88),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z7339 u52 52) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z511,Z4360,Z511,Z511⟩,⟨Z1356,Z5474,Z1356,Z1356⟩,⟨Z2385,(R Z6773 u4 4),Z2385,Z2385⟩,⟨Z3195,(R (R (R Z7654 u35 35) u88 88) u99 99),Z3195,Z3195⟩⟩,⟨⟨Z720,Z4692,Z720,Z720⟩,⟨Z1513,Z5819,Z1513,Z1513⟩,⟨Z2580,Z6930,Z2580,Z2580⟩,Z3303⟩,⟨⟨Z914,(R Z5066 u14 14),Z914,Z914⟩,⟨Z1631,Z6105,Z1631,Z1631⟩,⟨Z2810,(R (R (R Z7109 u35 35) u88 88) u99 99),Z2810,Z2810⟩,Z3589⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4088,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1155,(R Z5191 u14 14),Z1155,Z1155⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z6597 u35 35) u99 99),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z2998,Z7395,Z2998,Z2998⟩⟩,⟨⟨(R u44 Z578 44),Z4448,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1385 91),Z5540,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2418,(R Z6805 u4 4),Z2418,Z2418⟩,⟨Z3219,(R (R Z7703 u35 35) u99 99),Z3219,Z3219⟩⟩,⟨⟨Z764,(R Z4912 u14 14),Z764,Z764⟩,⟨Z1536,(R Z5956 u4 4),Z1536,Z1536⟩,⟨(R Z2646 u99 99),(R Z6976 u88 88),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3372⟩,⟨⟨(R u27 Z945 27),(R Z5089 u14 14),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6169,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2853,Z7164,Z2853,Z2853⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3813,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1029,(R Z5113 u14 14),Z1029,Z1029⟩,⟨(R u101 Z2000 101),Z6305,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u104 Z2899 104),(R (R (R Z7229 u35 35) u88 88) u99 99),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4188 u14 14),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1219,Z5333,Z1219,Z1219⟩,⟨(R u101 Z2313 101),(R Z6728 u4 4),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3110 57),(R (R Z7459 u35 35) u99 99),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z647,Z4544,Z647,Z647⟩,⟨(R u91 Z1423 91),Z5662,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u104 Z2463 104),(R Z6872 u4 4),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3269,Z7835,Z3269,Z3269⟩⟩,⟨⟨Z809,Z4982,Z809,Z809⟩,⟨(R u27 Z1560 27),(R (R (R Z5993 u4 4) u35 35) u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2734 101),(R Z7033 u52 52),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5140 u14 14),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u34 Z2135 34),Z6359,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2939 121),(R Z7287 u52 52),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z496,Z4300,Z496,Z496⟩,⟨Z1329,Z5422,Z1329,Z1329⟩,⟨Z2365,(R Z6753 u4 4),Z2365,Z2365⟩,⟨Z3174,(R (R Z7533 u35 35) u99 99),Z3174,Z3174⟩⟩,⟨⟨Z706,Z4644,Z706,Z706⟩,⟨Z1483,Z5747,Z1483,Z1483⟩,⟨Z2537,(R Z6905 u88 88),Z2537,Z2537⟩,Z3288⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5029,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1598 91),(R Z6026 u4 4),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2781,Z7068,Z2781,Z2781⟩,Z3550⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3882,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1126 85),(R Z5176 u14 14),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u44 Z2226 44),(R (R Z6497 u35 35) u99 99),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2955 57),(R (R Z7365 u35 35) u99 99),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4380,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1363 27),Z5497,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2390,(R Z6777 u4 4),Z2390,Z2390⟩,⟨Z3199,(R (R (R Z7658 u35 35) u88 88) u99 99),Z3199,Z3199⟩⟩,⟨⟨Z726,Z4712,Z726,Z726⟩,⟨Z1522,Z5848,Z1522,Z1522⟩,⟨(R Z2590 u98 98),(R Z6942 u52 52),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3308⟩,⟨⟨Z922,(R Z5072 u14 14),Z922,Z922⟩,⟨Z1645,Z6125,Z1645,Z1645⟩,⟨Z2824,(R (R Z7119 u35 35) u99 99),Z2824,Z2824⟩,Z3603⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4108,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1170 u21 21),Z5215,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2242 44),Z6666,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7402 u35 35) u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z596,Z4464,Z596,Z596⟩,⟨(R u91 Z1390 91),Z5578,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,(R (R (R Z6825 u4 4) u52 52) u88 88),Z2429,Z2429⟩,⟨Z3239,(R (R Z7782 u35 35) u99 99),Z3239,Z3239⟩⟩,⟨⟨Z772,(R Z4917 u14 14),Z772,Z772⟩,⟨Z1540,(R Z5964 u4 4),Z1540,Z1540⟩,⟨Z2680,(R Z6980 u88 88),Z2680,Z2680⟩,Z3378⟩,⟨⟨(R u91 Z970 91),(R Z5095 u14 14),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1894 101),(R (R Z6197 u35 35) u99 99),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2859,(R Z7168 u52 52),Z2859,Z2859⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z980 91),(R Z5100 u14 14),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),Z6237,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z7176 u88 88),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R Z4132 u14 14),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u85 Z1190 85),Z5262,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z2284 37),Z6704,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3074 u52 52),Z7410,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z613 u108 108),Z4492,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1395 27),Z5596,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2434,(R (R Z6835 u4 4) u52 52),Z2434,Z2434⟩,⟨Z3251,(R (R (R Z7787 u35 35) u52 52) u99 99),Z3251,Z3251⟩⟩,⟨⟨Z777,Z4929,Z777,Z777⟩,⟨Z1545,(R Z5969 u4 4),Z1545,Z1545⟩,⟨Z2691,(R (R Z7004 u35 35) u99 99),Z2691,Z2691⟩,Z3388⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3820,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1037 u88 88),(R Z5120 u14 14),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R (R Z2058 u100 100) u102 102) 104),(R (R Z6316 u35 35) u99 99),(R u104 (R (R Z2058 u100 100) u102 102) 104),(R u104 (R (R Z2058 u100 100) u102 102) 104)⟩,⟨(R u57 Z2923 57),Z7246,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z459,Z4240,Z459,Z459⟩,⟨Z1254,Z5350,Z1254,Z1254⟩,⟨Z2325,(R (R Z6736 u4 4) u88 88),Z2325,Z2325⟩,⟨(R u121 Z3136 121),Z7480,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4600,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1428 91),Z5718,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2471,(R Z6877 u4 4),Z2471,Z2471⟩,⟨Z3274,Z7848,Z3274,Z3274⟩⟩,⟨⟨Z815,Z4988,Z815,Z815⟩,⟨(R u27 Z1571 27),(R Z6006 u4 4),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7042,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R Z5147 u14 14),Z1095,Z1095⟩,⟨(R Z2166 u108 108),Z6390,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2944 121),(R (R Z7298 u35 35) u99 99),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z501,Z4324,Z501,Z501⟩,⟨Z1347,Z5436,Z1347,Z1347⟩,⟨(R Z2376 u102 102),(R Z6761 u4 4),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3182,Z7554,Z3182,Z3182⟩⟩,⟨⟨Z713,Z4664,Z713,Z713⟩,⟨Z1501,Z5752,Z1501,Z1501⟩,⟨(R u34 Z2560 34),(R Z6920 u88 88),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3295⟩,⟨⟨Z896,Z5051,Z896,Z896⟩,⟨Z1620,(R (R Z6066 u35 35) u99 99),Z1620,Z1620⟩,⟨Z2797,Z7079,Z2797,Z2797⟩,Z3568⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3890,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u85 Z1131 85),(R Z5181 u14 14),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6578 u35 35) u99 99),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2976 121),Z7383,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4408,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),Z5519,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2404,(R Z6792 u4 4),Z2404,Z2404⟩,⟨Z3204,(R (R Z7678 u52 52) u88 88),Z3204,Z3204⟩⟩,⟨⟨Z737,Z4732,Z737,Z737⟩,⟨Z1528,Z5869,Z1528,Z1528⟩,⟨(R (R Z2618 u35 35) u52 52),Z6953,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3313⟩,⟨⟨Z931,(R Z5081 u14 14),Z931,Z931⟩,⟨Z1655,Z6145,Z1655,Z1655⟩,⟨Z2833,(R (R (R Z7141 u35 35) u52 52) u99 99),Z2833,Z2833⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,(R Z5106 u14 14),Z990,Z990⟩,⟨(R u37 Z1973 37),Z6251,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2887,Z7187,Z2887,Z2887⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4156 u14 14),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1205,Z5282,Z1205,Z1205⟩,⟨(R u37 Z2291 37),(R Z6717 u4 4),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3099 u108 108),(R Z7431 u88 88),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z617 u108 108),Z4512,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1399 27),Z5607,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2439,(R (R (R (R Z6852 u4 4) u35 35) u52 52) u99 99),Z2439,Z2439⟩,⟨Z3262,(R (R (R Z7791 u35 35) u52 52) u99 99),Z3262,Z3262⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4943,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1549,(R Z5975 u4 4),Z1549,Z1549⟩,⟨(R Z2698 u100 100),(R (R Z7008 u35 35) u99 99),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1069 85),(R Z5129 u14 14),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u121 Z2106 121),(R Z6334 u52 52),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),(R (R Z7263 u35 35) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z482 u14 14),Z4260,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5366,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z6744 u4 4) u52 52),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u121 Z3143 121),(R (R (R Z7503 u35 35) u88 88) u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z698,Z4616,Z698,Z698⟩,⟨(R Z1469 u21 21),Z5729,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u104 Z2481 104),(R Z6881 u4 4),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3278⟩,⟨⟨(R u72 Z821 72),Z5005,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u91 Z1585 91),(R Z6012 u4 4),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2764,Z7051,Z2764,Z2764⟩,Z3508⟩⟩,⟨⟨⟨Z175,Z3874,Z175,Z175⟩,⟨Z1109,(R Z5162 u14 14),Z1109,Z1109⟩,⟨Z2170,(R Z6469 u88 88),Z2170,Z2170⟩,⟨(R u57 Z2948 57),(R (R (R Z7334 u35 35) u88 88) u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z508,Z4344,Z508,Z508⟩,⟨Z1353,Z5457,Z1353,Z1353⟩,⟨(R Z2381 u102 102),(R (R Z6767 u4 4) u88 88),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3192,Z7566,Z3192,Z3192⟩⟩,⟨⟨Z717,Z4680,Z717,Z717⟩,⟨Z1507,Z5799,Z1507,Z1507⟩,⟨Z2571,Z6927,Z2571,Z2571⟩,Z3300⟩,⟨⟨Z908,(R Z5062 u14 14),Z908,Z908⟩,⟨Z1627,Z6094,Z1627,Z1627⟩,⟨(R Z2804 u102 102),(R Z7091 u52 52),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4064,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1141,(R Z5188 u14 14),Z1141,Z1141⟩,⟨(R u44 Z2235 44),(R (R (R Z6585 u35 35) u52 52) u99 99),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2980 121),Z7391,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4428,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),Z5533,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2414,(R Z6800 u4 4),Z2414,Z2414⟩,⟨Z3209,(R (R Z7699 u35 35) u99 99),Z3209,Z3209⟩⟩,⟨⟨Z752,(R Z4908 u14 14),Z752,Z752⟩,⟨Z1533,Z5894,Z1533,Z1533⟩,⟨(R Z2641 u99 99),Z6958,(R Z2641 u99 99),(R Z2641 u99 99)⟩,Z3337⟩,⟨⟨Z935,(R Z5086 u14 14),Z935,Z935⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6165,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2840,(R Z7159 u52 52),Z2840,Z2840⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1014 u4 4) u52 52),(R Z5110 u14 14),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6295,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u104 Z2893 104),(R Z7203 u88 88),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4176 u14 14),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1212,Z5320,Z1212,Z1212⟩,⟨(R u101 Z2307 101),(R Z6725 u4 4),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3103 u108 108),(R (R Z7456 u35 35) u99 99),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z642 u14 14),Z4532,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u27 Z1404 27),Z5647,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2448 44),(R Z6869 u4 4),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3266,(R (R Z7795 u35 35) u99 99),Z3266,Z3266⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4959,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u27 Z1554 27),(R Z5985 u4 4),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2714 37),Z7029,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3441⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3839,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u85 Z1075 85),(R Z5135 u14 14),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R Z6353 u88 88),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2936 121),Z7281,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z488,Z4284,Z488,Z488⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5383,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2356,(R Z6748 u4 4),Z2356,Z2356⟩,⟨Z3158,(R (R Z7513 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z703,Z4632,Z703,Z703⟩,⟨Z1476,Z5737,Z1476,Z1476⟩,⟨(R u121 Z2516 121),Z6890,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3282⟩,⟨⟨(R u65 Z859 65),Z5026,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1592 91),(R Z6020 u4 4),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2776 u38 38),Z7065,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3536⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3879,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1113,(R Z5173 u14 14),Z1113,Z1113⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z6482 u88 88),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u57 Z2952 57),(R Z7341 u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z512,Z4364,Z512,Z512⟩,⟨Z1357,Z5477,Z1357,Z1357⟩,⟨Z2386,(R Z6774 u4 4),Z2386,Z2386⟩,⟨Z3196,(R (R (R Z7655 u35 35) u88 88) u99 99),Z3196,Z3196⟩⟩,⟨⟨Z721,Z4696,Z721,Z721⟩,⟨Z1515,Z5820,Z1515,Z1515⟩,⟨Z2582,Z6932,Z2582,Z2582⟩,Z3305⟩,⟨⟨Z918,(R Z5069 u14 14),Z918,Z918⟩,⟨Z1635,Z6109,Z1635,Z1635⟩,⟨Z2811,(R (R Z7114 u52 52) u88 88),Z2811,Z2811⟩,Z3593⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4092,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1157,(R Z5192 u14 14),Z1157,Z1157⟩,⟨(R u44 Z2239 44),(R (R Z6598 u35 35) u99 99),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7397,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u44 Z584 44),Z4452,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1387 91),Z5552,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2420,(R (R (R (R Z6820 u4 4) u35 35) u88 88) u99 99),Z2420,Z2420⟩,⟨Z3233,(R (R Z7704 u35 35) u99 99),Z3233,Z3233⟩⟩,⟨⟨Z765,(R Z4913 u14 14),Z765,Z765⟩,⟨Z1537,(R Z5957 u4 4),Z1537,Z1537⟩,⟨Z2675,(R Z6977 u88 88),Z2675,Z2675⟩,Z3373⟩,⟨⟨(R u27 Z954 27),(R Z5090 u14 14),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1879 37),Z6177,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2855,Z7165,Z2855,Z2855⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3814,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,(R Z5114 u14 14),Z1030,Z1030⟩,⟨(R u104 Z2045 104),Z6308,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u104 Z2902 104),(R Z7232 u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z443 65),Z4220,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1222 u8 8),Z5337,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2316 101),(R Z6729 u4 4),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3111 57),(R (R Z7460 u35 35) u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z650,Z4548,Z650,Z650⟩,⟨(R u91 Z1424 91),Z5673,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2464,(R Z6873 u4 4),Z2464,Z2464⟩,⟨Z3270,(R Z7838 u52 52),Z3270,Z3270⟩⟩,⟨⟨(R u72 Z811 72),Z4983,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u27 Z1564 27),(R (R (R Z5994 u4 4) u35 35) u99 99),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7034,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5141 u14 14),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2150,(R (R Z6365 u35 35) u99 99),Z2150,Z2150⟩,⟨(R u121 Z2940 121),(R Z7288 u52 52),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z497,Z4304,Z497,Z497⟩,⟨Z1330,Z5424,Z1330,Z1330⟩,⟨Z2367,(R (R (R Z6755 u4 4) u35 35) u99 99),Z2367,Z2367⟩,⟨Z3178,(R (R Z7534 u35 35) u99 99),Z3178,Z3178⟩⟩,⟨⟨Z707,Z4648,Z707,Z707⟩,⟨(R u85 Z1487 85),Z5748,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2541,(R (R Z6908 u35 35) u99 99),Z2541,Z2541⟩,Z3291⟩,⟨⟨(R u65 Z872 65),Z5032,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1606,Z6036,Z1606,Z1606⟩,⟨Z2784,(R Z7070 u88 88),Z2784,Z2784⟩,Z3551⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3883,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1127 85),(R Z5177 u14 14),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2227 44),Z6509,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2956 57),(R (R (R Z7366 u35 35) u52 52) u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4388,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1368 27),Z5503,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2392,(R Z6778 u4 4),Z2392,Z2392⟩,⟨Z3200,(R (R (R Z7659 u35 35) u88 88) u99 99),Z3200,Z3200⟩⟩,⟨⟨Z728,Z4716,Z728,Z728⟩,⟨(R Z1523 u14 14),Z5849,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R Z2591 u98 98),Z6943,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3309⟩,⟨⟨Z924,(R Z5073 u14 14),Z924,Z924⟩,⟨Z1648,Z6126,Z1648,Z1648⟩,⟨Z2827,(R Z7124 u52 52),Z2827,Z2827⟩,Z3613⟩⟩,⟨⟨⟨Z346,Z4112,Z346,Z346⟩,⟨(R u85 Z1186 85),Z5216,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6668,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7405,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z602,Z4468,Z602,Z602⟩,⟨(R u91 Z1391 91),Z5579,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2430,(R (R Z6826 u4 4) u88 88),Z2430,Z2430⟩,⟨Z3240,(R (R (R Z7783 u35 35) u52 52) u99 99),Z3240,Z3240⟩⟩,⟨⟨Z773,(R Z4918 u14 14),Z773,Z773⟩,⟨Z1541,(R Z5965 u4 4),Z1541,Z1541⟩,⟨Z2682,(R (R Z6983 u35 35) u99 99),Z2682,Z2682⟩,Z3380⟩,⟨⟨(R u91 Z971 91),(R Z5096 u14 14),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1895 101),Z6210,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2861,(R Z7169 u52 52),Z2861,Z2861⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z982 91),(R Z5101 u14 14),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6239,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R Z2881 u52 52),(R (R Z7179 u35 35) u99 99),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z4140 u14 14),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R Z1199 u88 88),Z5264,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u37 Z2285 37),Z6710,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3089,(R (R (R Z7425 u35 35) u88 88) u99 99),Z3089,Z3089⟩⟩,⟨⟨(R Z614 u108 108),Z4500,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1396 27),Z5601,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2435,(R Z6837 u4 4),Z2435,Z2435⟩,⟨Z3258,(R (R Z7788 u35 35) u99 99),Z3258,Z3258⟩⟩,⟨⟨Z783,Z4930,Z783,Z783⟩,⟨Z1546,(R Z5970 u4 4),Z1546,Z1546⟩,⟨(R Z2694 u100 100),(R (R (R Z7005 u35 35) u52 52) u99 99),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3390⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3823,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1038 u88 88),(R Z5123 u14 14),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u121 Z2093 121),Z6325,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2925 57),(R (R Z7259 u35 35) u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z475,Z4244,Z475,Z475⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5352,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,(R Z6737 u4 4),Z2329,Z2329⟩,⟨(R u121 Z3137 121),(R Z7483 u52 52),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4604,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1429 91),Z5721,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u104 Z2475 104),(R (R Z6878 u4 4) u52 52),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3275,(R Z7849 u52 52),Z3275,Z3275⟩⟩,⟨⟨(R u72 Z817 72),Z4993,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u27 Z1572 27),(R Z6007 u4 4),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7044 u35 35) u99 99),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3472⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3866,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1106,(R Z5158 u14 14),Z1106,Z1106⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6449 u88 88),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2945 121),(R Z7308 u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z504,Z4328,Z504,Z504⟩,⟨Z1350,Z5441,Z1350,Z1350⟩,⟨(R Z2377 u102 102),(R Z6762 u4 4),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3184,Z7555,Z3184,Z3184⟩⟩,⟨⟨Z714,Z4668,Z714,Z714⟩,⟨Z1502,Z5789,Z1502,Z1502⟩,⟨(R u34 Z2561 34),Z6921,(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3296⟩,⟨⟨Z898,Z5052,Z898,Z898⟩,⟨Z1621,(R Z6086 u52 52),Z1621,Z1621⟩,⟨(R Z2800 u102 102),Z7080,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),Z3891,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1138,(R Z5182 u14 14),Z1138,Z1138⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z6579 u35 35) u99 99),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2977 121),Z7386,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4412,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),Z5521,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2406,(R (R Z6794 u4 4) u88 88),Z2406,Z2406⟩,⟨Z3206,(R Z7680 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z739,(R Z4904 u14 14),Z739,Z739⟩,⟨Z1529,Z5870,Z1529,Z1529⟩,⟨Z2621,Z6954,Z2621,Z2621⟩,Z3314⟩,⟨⟨Z932,(R Z5082 u14 14),Z932,Z932⟩,⟨(R Z1656 u88 88),Z6149,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2834,(R (R Z7142 u35 35) u99 99),Z2834,Z2834⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,(R Z5107 u14 14),Z1000,Z1000⟩,⟨(R u37 Z1974 37),(R (R Z6257 u35 35) u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u104 Z2888 104),Z7188,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z406,(R Z4160 u14 14),Z406,Z406⟩,⟨Z1206,Z5288,Z1206,Z1206⟩,⟨(R u37 Z2294 37),(R (R Z6719 u4 4) u88 88),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3100,(R (R Z7435 u35 35) u99 99),Z3100,Z3100⟩⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨(R u27 Z1400 27),Z5618,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2442 44),(R (R (R Z6853 u4 4) u35 35) u99 99),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3263,(R (R (R Z7792 u35 35) u52 52) u99 99),Z3263,Z3263⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4952,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1551,(R (R Z5981 u4 4) u88 88),Z1551,Z1551⟩,⟨(R Z2699 u100 100),Z7024,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1070 85),(R Z5131 u14 14),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2109 121),Z6338,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2932 121),(R (R Z7264 u35 35) u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z484 u14 14),Z4264,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5370,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z6745 u4 4),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z3144 121),(R Z7506 u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z700,Z4620,Z700,Z700⟩,⟨Z1470,Z5734,Z1470,Z1470⟩,⟨(R Z2484 u108 108),(R Z6882 u4 4),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3279⟩,⟨⟨Z822,Z5021,Z822,Z822⟩,⟨(R u91 Z1586 91),(R (R Z6014 u4 4) u52 52),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2766,(R Z7056 u88 88),Z2766,Z2766⟩,Z3510⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3875,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1110,(R Z5163 u14 14),Z1110,Z1110⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z6473 u88 88),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u57 Z2949 57),(R Z7337 u88 88),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z509,Z4348,Z509,Z509⟩,⟨Z1354,Z5460,Z1354,Z1354⟩,⟨Z2382,(R Z6768 u4 4),Z2382,Z2382⟩,⟨Z3193,(R (R (R Z7634 u35 35) u88 88) u99 99),Z3193,Z3193⟩⟩,⟨⟨Z718,Z4684,Z718,Z718⟩,⟨Z1509,Z5800,Z1509,Z1509⟩,⟨Z2574,(R Z6928 u52 52),Z2574,Z2574⟩,Z3301⟩,⟨⟨Z910,(R Z5064 u14 14),Z910,Z910⟩,⟨Z1628,Z6096,Z1628,Z1628⟩,⟨(R Z2805 u102 102),Z7092,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3577⟩⟩,⟨⟨⟨Z300,Z4072,Z300,Z300⟩,⟨(R Z1147 u88 88),(R Z5189 u14 14),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2236 44),(R (R (R Z6586 u35 35) u52 52) u99 99),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2981 121),(R Z7392 u52 52),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z560,Z4436,Z560,Z560⟩,⟨(R u91 Z1383 91),Z5535,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2415,(R Z6801 u4 4),Z2415,Z2415⟩,⟨Z3210,(R (R Z7700 u35 35) u99 99),Z3210,Z3210⟩⟩,⟨⟨Z754,(R Z4909 u14 14),Z754,Z754⟩,⟨Z1534,Z5910,Z1534,Z1534⟩,⟨Z2642,(R Z6971 u88 88),Z2642,Z2642⟩,Z3339⟩,⟨⟨Z936,(R Z5087 u14 14),Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6166,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2841,Z7162,Z2841,Z2841⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R Z5111 u14 14),Z1018,Z1018⟩,⟨(R u101 Z1998 101),Z6296,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2896,Z7212,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z434 65),(R Z4180 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1214,Z5327,Z1214,Z1214⟩,⟨(R u101 Z2310 101),(R Z6726 u4 4),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3105,(R (R (R Z7457 u35 35) u52 52) u99 99),Z3105,Z3105⟩⟩,⟨⟨(R Z643 u14 14),Z4536,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1421 91),Z5660,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2451,(R (R Z6870 u4 4) u52 52),Z2451,Z2451⟩,⟨Z3267,(R (R Z7796 u35 35) u99 99),Z3267,Z3267⟩⟩,⟨⟨(R u72 Z805 72),Z4962,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u27 Z1558 27),(R Z5986 u4 4),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2729 101),(R Z7031 u52 52),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3443⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨(R u85 Z1077 85),(R Z5136 u14 14),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u44 Z2130 44),(R Z6354 u88 88),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2937 121),(R Z7283 u52 52),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z489,Z4288,Z489,Z489⟩,⟨Z1307,Z5390,Z1307,Z1307⟩,⟨Z2358,(R Z6750 u4 4),Z2358,Z2358⟩,⟨Z3172,Z7519,Z3172,Z3172⟩⟩,⟨⟨Z704,Z4636,Z704,Z704⟩,⟨(R u85 Z1481 85),Z5745,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u121 Z2523 121),(R (R Z6892 u35 35) u99 99),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3283⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5027,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1596 91),(R Z6022 u4 4),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2777 u38 38),Z7066,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3545⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3880,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1114,(R Z5174 u14 14),Z1114,Z1114⟩,⟨(R u44 Z2224 44),(R Z6485 u88 88),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2953 57),Z7351,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4372,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1358,Z5488,Z1358,Z1358⟩,⟨Z2388,(R (R Z6775 u4 4) u52 52),Z2388,Z2388⟩,⟨Z3197,(R (R (R (R Z7656 u35 35) u52 52) u88 88) u99 99),Z3197,Z3197⟩⟩,⟨⟨Z723,Z4700,Z723,Z723⟩,⟨Z1518,Z5832,Z1518,Z1518⟩,⟨Z2585,(R (R Z6937 u35 35) u99 99),Z2585,Z2585⟩,Z3306⟩,⟨⟨Z920,(R Z5070 u14 14),Z920,Z920⟩,⟨Z1636,Z6113,Z1636,Z1636⟩,⟨Z2813,(R Z7115 u88 88),Z2813,Z2813⟩,Z3596⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4096,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1158,Z5208,Z1158,Z1158⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R Z6600 u35 35) u99 99),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7399 u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z586 u4 4),Z4456,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1388 91),Z5555,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2424,(R (R Z6823 u4 4) u88 88),Z2424,Z2424⟩,⟨Z3234,Z7721,Z3234,Z3234⟩⟩,⟨⟨Z766,(R Z4914 u14 14),Z766,Z766⟩,⟨Z1538,(R Z5958 u4 4),Z1538,Z1538⟩,⟨Z2677,(R (R Z6978 u52 52) u88 88),Z2677,Z2677⟩,Z3375⟩,⟨⟨(R u91 Z964 91),(R Z5091 u14 14),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1885 37),Z6179,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2856,Z7166,Z2856,Z2856⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,(R Z5115 u14 14),Z1031,Z1031⟩,⟨(R u104 (R u72 Z2046 72) 104),(R (R Z6313 u35 35) u99 99),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R Z2907 u88 88),(R Z7233 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4224,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1224 u8 8),Z5338,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2317 101),(R Z6730 u4 4),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),(R Z7475 u52 52),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z654,Z4552,Z654,Z654⟩,⟨(R u91 Z1425 91),Z5683,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2465,(R (R Z6874 u4 4) u52 52),Z2465,Z2465⟩,⟨Z3271,Z7840,Z3271,Z3271⟩⟩,⟨⟨(R u72 Z812 72),Z4984,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u27 Z1565 27),(R (R (R Z5995 u4 4) u35 35) u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2738 101),Z7035,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5144 u14 14),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2162,Z6377,Z2162,Z2162⟩,⟨(R u121 Z2941 121),(R Z7289 u52 52),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z498,Z4308,Z498,Z498⟩,⟨Z1331,Z5428,Z1331,Z1331⟩,⟨Z2368,(R Z6758 u4 4),Z2368,Z2368⟩,⟨Z3179,(R (R (R Z7535 u35 35) u52 52) u99 99),Z3179,Z3179⟩⟩,⟨⟨Z709,Z4652,Z709,Z709⟩,⟨(R u85 Z1493 85),Z5749,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u34 Z2547 34),Z6914,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3292⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5033,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1614,Z6046,Z1614,Z1614⟩,⟨Z2790,Z7071,Z2790,Z2790⟩,Z3563⟩⟩,⟨⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u85 Z1128 85),(R Z5178 u14 14),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z6517 u52 52),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2973 121),(R (R Z7367 u35 35) u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4396,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1371 27),Z5509,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2394,(R Z6782 u4 4),Z2394,Z2394⟩,⟨Z3201,(R Z7673 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z729,Z4720,Z729,Z729⟩,⟨(R Z1524 u14 14),Z5851,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R Z2592 u98 98),(R Z6947 u88 88),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3310⟩,⟨⟨Z927,(R Z5074 u14 14),Z927,Z927⟩,⟨Z1651,(R (R Z6133 u35 35) u99 99),Z1651,Z1651⟩,⟨Z2829,Z7126,Z2829,Z2829⟩,Z3614⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4116,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1187 85),Z5259,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2276,(R Z6690 u52 52),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7406,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z605,Z4472,Z605,Z605⟩,⟨(R u91 Z1392 91),Z5581,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2431,(R (R Z6827 u4 4) u88 88),Z2431,Z2431⟩,⟨Z3245,(R (R Z7784 u35 35) u99 99),Z3245,Z3245⟩⟩,⟨⟨Z774,(R Z4919 u14 14),Z774,Z774⟩,⟨Z1542,(R Z5966 u4 4),Z1542,Z1542⟩,⟨Z2684,Z6989,Z2684,Z2684⟩,Z3382⟩,⟨⟨(R u91 Z973 91),(R Z5097 u14 14),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1896 101),Z6213,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2863,Z7170,Z2863,Z2863⟩,Z3747⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27101 ok27101)
