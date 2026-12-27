import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s35565 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 1135039056821846128) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 9298023798844391161900) (lf 6376005711) (lf 6376005711)) (node (lf 7449960491) (lf 129751768203276) (lf 7449960491) (lf 7449960491))) (node (node (lf 13490135177) (lf 3211591) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176664227982) (lf 9150548914451132366872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120885333) (lf 8486511182484352008250) (lf 8120885333) (lf 8120885333)) (node (lf 62129856946281) (lf 114359544709146) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671562903) (lf 3219847) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393243) (lf 9150395794262824747036) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186958) (lf 1112467182413004808) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 974935) (lf 129754989428796) (lf 974935) (lf 974935))) (node (node (lf 12819095707) (lf 1116985075893731368) (lf 12819095707) (lf 12819095707)) (node (lf 17114325179) (lf 9150593953745941037086) (lf 17114325179) (lf 17114325179)) (node (lf 15369789605) (lf 17181892736) (lf 15369789605) (lf 15369789605)) (node (lf 141304358887615) (lf 9445804952201567518828) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335429) (lf 3293461) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 8855139800492854706200) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14966972559) (lf 9150593961442522431532) (lf 14966972559) (lf 14966972559)) (node (lf 13429788193594314358828) (lf 8191345237617185357836) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1206988891270258698) (lf 3342673) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 846777897163571364) (lf 9298275989428408090648) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6241869907) (lf 9298276011418640646208) (lf 6241869907) (lf 6241869907)) (node (lf 141303419363537) (lf 9445669799132769419290) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 50029859676187) (lf 702645114081869848) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860077) (lf 963880281889751068) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918370892693662) (lf 1044933529236733964) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8389615675) (lf 122060555403356) (lf 8389615675) (lf 8389615675))) (node (node (lf 1581213) (lf 109962840268846) (lf 1581213) (lf 1581213)) (node (lf 811075) (lf 8264952085320225423400) (lf 811075) (lf 811075)) (node (lf 108203214782563847118569510) (lf 78074452492296) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 70927023808577))) (node (node (node (lf 11074084997) (lf 3326245) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898341) (lf 900812294651707416) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107619411) (lf 1080973873409556526) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 90169483231246) (lf 1957999) (lf 1957999))) (node (node (lf 1171593) (lf 3318163) (lf 1171593) (lf 1171593)) (node (lf 2023615) (lf 900812294920142876) (lf 2023615) (lf 2023615)) (node (lf 68725987057755) (lf 1135039060915486832) (lf 68725987057755) (lf 68725987057755)) (node (lf 2007251) (lf 129753378816036) (lf 2007251) (lf 2007251))) (node (node (lf 4093878299) (lf 783712106397941788) (lf 4093878299) (lf 4093878299)) (node (lf 139100906021045) (lf 8855446047466539712540) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490641) (lf 2023466) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889361469) (lf 8781541995173441486908) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 55528088969251) (lf 1026926277485690944) (lf 55528088969251) (lf 55528088969251)) (node (lf 127007083520135) (lf 9150539916047970631720) (lf 127007083520135) (lf 127007083520135)) (node (lf 57731273498665) (lf 8560136001704948105224) (lf 57731273498665) (lf 57731273498665)) (lf 141304359002361))) (node (node (node (lf 13355786375) (lf 3473719) (lf 13355786375) (lf 13355786375)) (node (lf 129753983254668) (lf 8264979098121896673304) (lf 129753983254668) (lf 129753983254668)) (node (lf 14832804051) (lf 9298023803242437673012) (lf 14832804051) (lf 14832804051)) (node (lf 132507192058031) (lf 140747018862606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3557007385) (lf 3211631) (lf 3557007385) (lf 3557007385)) (node (lf 12416622761) (lf 9297933718055750565916) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218709) (lf 9298240000213807661152) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389566565) (lf 999902477677985834) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684861581) (lf 810734803673841694) (lf 12684861581) (lf 12684861581)) (node (lf 9298010295745849426076) (lf 8264898036627138740254) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1053968771944571042) (lf 14898937907) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 139104664395965) (lf 8560289163674697580624) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 99517413499013) (lf 1026938372113596502) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476249747592) (lf 8855220876281263800364) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905372803301) (lf 6936669403027247153164) (lf 136905372803301) (lf 136905372803301)) (lf 9482770506746634698944)))) (node (node (node (node (lf 548869) (lf 3244301) (lf 548869) (lf 548869)) (node (lf 31338833158153) (lf 1144052853146370172) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449731143) (lf 1026930677746794540) (lf 7449731143) (lf 7449731143)) (node (lf 16846266603) (lf 8560136003903971360780) (lf 16846266603) (lf 16846266603))) (node (node (lf 1138699) (lf 3342663) (lf 1138699) (lf 1138699)) (node (lf 417827) (lf 8486511163792654336024) (lf 417827) (lf 417827)) (node (lf 8120885273) (lf 9150611983537613340730) (lf 8120885273) (lf 8120885273)) (node (lf 62129856913489) (lf 129752707727386) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546503) (lf 3539325) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150620029082) (lf 900822190524940316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195735) (lf 16577003528) (lf 123710025195735) (lf 123710025195735)) (node (lf 2023639) (lf 120959567364166) (lf 2023639) (lf 2023639))) (node (node (lf 14966579343) (lf 864785695783780396) (lf 14966579343) (lf 14966579343)) (node (lf 1581121) (lf 6641602578033813061672) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1112518865902731368) (lf 16443580645) (lf 16443580645)) (lf 9445881521099734106334))) (node (node (node (lf 1204363) (lf 3244315) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468488) (lf 6420178589958019465240) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1513271053890756686) (lf 8855473077860397006892) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104127639781) (lf 9445723834631716569100) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1171471) (lf 3277145) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574692) (lf 6862900449926877265948) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 104576584825608357357961242) (lf 1008923977697722454) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303419314385) (lf 8707908122574102265882) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 50031738707987) (lf 837753102903230488) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723839311925) (lf 1117002669220626460) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690051153) (lf 891811142040076302) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980599003) (lf 140752253354076) (lf 16980599003) (lf 16980599003))) (node (node (lf 1843393) (lf 1008905281906409524) (lf 1843393) (lf 1843393)) (node (lf 15302557896) (lf 900822191330246696) (lf 15302557896) (lf 15302557896)) (node (lf 131407277777063) (lf 90169080578056) (lf 131407277777063) (lf 131407277777063)) (lf 70926889590897))) (node (node (node (lf 1351813) (lf 3195179) (lf 1351813) (lf 1351813)) (node (lf 59927477723179) (lf 7895981166252251250712) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698586323) (lf 8486529190285791756334) (lf 14698586323) (lf 14698586323)) (node (lf 62129856897071) (lf 9529802766) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14026907785) (lf 3408231) (lf 14026907785) (lf 14026907785)) (node (lf 9076653869361316282518) (lf 8855193845887406506012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 9150548947436481200212) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023603) (lf 8781541981979301953572) (lf 2023603) (lf 2023603))) (node (node (lf 51131384569883) (lf 864776899690758172) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472885) (lf 8486529180390187106332) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101305041) (lf 13288128563) (lf 15101305041) (lf 15101305041)) (node (lf 114852565098911132447113276) (lf 8191291226307494019142) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528894341157) (lf 1135012668542779456) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177416278150) (lf 8855446054063609479208) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66528037642341) (lf 8560226073697495678984) (lf 66528037642341) (lf 66528037642341)) (lf 141304358969585))) (node (node (node (lf 13355901063) (lf 3391803) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 9297996766251510611992) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839151175) (lf 8855446060660679245876) (lf 5839151175) (lf 5839151175)) (node (lf 131407411994799) (lf 9445624756539425865742) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5704687645) (lf 3408241) (lf 5704687645) (lf 5704687645)) (node (lf 16711688377) (lf 8264925057125391384604) (lf 16711688377) (lf 16711688377)) (node (lf 1008927827197329564) (lf 9372081019704308629600) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16712114405) (lf 990906273405468714) (lf 16712114405) (lf 16712114405))) (node (node (lf 990895282651873420) (lf 954849991749959710) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 7896017198347805163550) (lf 4362592287) (lf 4362592287)) (node (lf 59930162520101) (lf 15570722920) (lf 59930162520101) (lf 59930162520101)) (node (lf 9445872513900345000124) (lf 8781695128555888640080) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412526037914533249156) (lf 1080987065200279648) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876611) (lf 8264952087519248678956) (lf 876611) (lf 876611)) (node (lf 136904835899561) (lf 8191048000041778364428) (lf 136904835899561) (lf 136904835899561)) (lf 3195139)))) (node (node (node (node (lf 548871) (lf 3162383) (lf 548871) (lf 548871)) (node (lf 10920940896786378440712) (lf 6420169582758764707864) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7449731087) (lf 1144024268058640428) (lf 7449731087) (lf 7449731087)) (node (lf 1941613) (lf 8560181039900245147660) (lf 1941613) (lf 1941613))) (node (node (lf 352267) (lf 3260747) (lf 352267) (lf 352267)) (node (lf 1466531) (lf 9371954879332323426328) (lf 1466531) (lf 1466531)) (node (lf 8120967193) (lf 1080973874617516096) (lf 8120967193) (lf 8120967193)) (node (lf 70926084186193) (lf 8117414153830718210074) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 8855274910680699322396) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612375) (lf 9395658764) (lf 140202699612375) (lf 140202699612375)) (node (lf 1153058410315284712) (lf 130855172161606) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122608365592719) (lf 1026915282369413164) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575613) (lf 8264916056523206393896) (lf 12953575613) (lf 12953575613)) (node (lf 134706081079461) (lf 76974940848136) (lf 134706081079461) (lf 134706081079461)) (lf 9408965512754617893054))) (node (node (node (lf 1089541) (lf 3359007) (lf 1089541) (lf 1089541)) (node (lf 58827026554915) (lf 8264852997332330070040) (lf 58827026554915) (lf 58827026554915)) (node (lf 1513271053890756686) (lf 9298276000423524368428) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507057823917) (lf 9445732841830971326476) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593097067773902854) (lf 3195229) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515687) (lf 8486213928416270598172) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 1117015866312949856) (lf 14832853147) (lf 14832853147)) (node (lf 1153054011731804368) (lf 846766893926006820) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 120409073885339) (lf 1008889888743620632) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570810925) (lf 8265105201110486532124) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329681) (lf 12013748250) (lf 70925010329681) (lf 70925010329681)) (node (lf 17114816699) (lf 140752387571806) (lf 17114816699) (lf 17114816699))) (node (node (lf 2885984291) (lf 1008908580441292858) (lf 2885984291) (lf 2885984291)) (node (lf 15302557828) (lf 1008916278968844328) (lf 15302557828) (lf 15302557828)) (node (lf 9076870068535266394310) (lf 108860778528776) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 70926889525313))) (node (node (node (lf 2617319431) (lf 3440943) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 9297942723055982067736) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569875) (lf 7084387492795500675124) (lf 14698569875) (lf 14698569875)) (node (lf 69826438291503) (lf 103363622961166) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 3309929) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 6862963500321660567580) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861148) (lf 8855446079352376918102) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1859795) (lf 13959299114) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569869) (lf 1008892087766876188) (lf 51131384569869) (lf 51131384569869)) (node (lf 103915996946589) (lf 9150620974244193681436) (lf 103915996946589) (lf 103915996946589)) (node (lf 6913040483) (lf 13959299123) (lf 6913040483) (lf 6913040483)) (node (lf 139105067180221) (lf 8560280150977884684358) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274414894044026257412) (lf 125357748478052) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638012103) (lf 8486529186987256873000) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960349040680) (lf 8707854069482969071624) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 141304224751841))) (node (node (node (lf 9740061028098481635332) (lf 3350935) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123585039) (lf 1080973871933161496) (lf 61027123585039) (lf 61027123585039)) (node (lf 118211661586583) (lf 9298239976024551850036) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203773255855) (lf 7674584209669826576410) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182981059645284696068) (lf 3506547) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 9150449853405299277976) (lf 6862999529118679597084) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1826911) (lf 9150666050922397696102) (lf 1826911) (lf 1826911)) (node (lf 16980549845) (lf 999920069864292394) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882915343) (lf 1116979578335592478) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 9150395795362336374814) (lf 4228243487) (lf 4228243487)) (node (lf 64328745918501) (lf 16577822828) (lf 64328745918501) (lf 64328745918501)) (node (lf 2089087) (lf 8781650099156684619868) (lf 2089087) (lf 2089087))) (node (node (lf 3154452519) (lf 1144037459983581280) (lf 3154452519) (lf 3154452519)) (node (lf 1925327) (lf 7084387488397454164012) (lf 1925327) (lf 1925327)) (node (lf 136904835670185) (lf 9395585036) (lf 136904835670185) (lf 136904835670185)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 7895909108658213191704) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966972615) (lf 9150548925446248644652) (lf 14966972615) (lf 14966972615)) (node (lf 13429788193594314408036) (lf 8560226075896518934540) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 9150620972045170425880) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549304248956272664) (lf 9371954901322555981888) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 141303419363565) (lf 9445624763136495632410) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12416393353) (lf 85771235647516) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504365) (lf 8265006121918684200988) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161194702) (lf 891811141905858572) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153058410315186360) (lf 127557308317776) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1302681) (lf 1080958476085649452) (lf 1302681) (lf 1302681)) (node (lf 17248559289) (lf 9150359772062875484200) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 8559919828922833928200) (lf 1892455) (lf 1892455)) (lf 70927023841377))) (node (node (node (lf 106501) (lf 3178789) (lf 106501) (lf 106501)) (node (lf 90068884532267570048622602) (lf 9297870665461944008728) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15101206729) (lf 8264979110216524578862) (lf 15101206729) (lf 15101206729)) (node (lf 1080994218402152620) (lf 84671925010446) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745353871) (lf 3342685) (lf 11745353871) (lf 11745353871)) (node (lf 1466535) (lf 6346436651858344083484) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 1117018065336205412) (lf 14698569883) (lf 14698569883)) (node (lf 111830139851395718072385586) (lf 114360215797796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618171440365453450) (lf 1116976279800709144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187757) (lf 9150548916650155622428) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838161) (lf 16577232932) (lf 8657838161) (lf 8657838161)) (node (lf 2072701) (lf 130857722298476) (lf 2072701) (lf 2072701))) (node (node (lf 15235063971) (lf 1135009370007896122) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 1117002670025932840) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 127552476479496) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 70926620958785))) (node (node (node (lf 4764852231) (lf 3424565) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 8486313005409049673752) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820755) (lf 8855274923874838855732) (lf 6241820755) (lf 6241820755)) (node (lf 110621361578709332299202606) (lf 122055320911886) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161240211) (lf 3260781) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 7895981168451274506268) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 8855464099248444571744) (lf 139103322218715) (lf 139103322218715)) (node (lf 2007157) (lf 15838576682) (lf 2007157) (lf 2007157))) (node (node (lf 14832345243) (lf 1116978478823964700) (lf 14832345243) (lf 14832345243)) (node (lf 7084401006900703232156) (lf 9372026939125384740892) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789603) (lf 14764703795) (lf 15369789603) (lf 15369789603)) (node (lf 141304224653501) (lf 9445777909713082318918) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517413531813) (lf 1008922874092453972) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147913) (lf 9150620980841263448104) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608659657) (lf 7305550241306580729868) (lf 128108608659657) (lf 128108608659657)) (lf 141303956250817))) (node (node (node (lf 1188972293469052932) (lf 3506497) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 104465350049934) (lf 8265096191712208519192) (lf 104465350049934) (lf 104465350049934)) (node (lf 1108003719927611542) (lf 9298023806540972556346) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762365821102) (lf 936833390257455130) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1677910035) (lf 3408249) (lf 1677910035) (lf 1677910035)) (node (lf 67623924883483) (lf 8264952078723155656732) (lf 67623924883483) (lf 67623924883483)) (node (lf 69825498701855) (lf 9372081032898448162936) (lf 69825498701855) (lf 69825498701855)) (node (lf 16443416757) (lf 114361826410556) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551960982613777399822) (lf 109962437615656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 1080973872335814686) (lf 12953575599) (lf 12953575599)) (node (lf 15638241507) (lf 16577839214) (lf 15638241507) (lf 15638241507)) (node (lf 115457138711704186634616894) (lf 9445804943405474496604) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503532199) (lf 1144039659006836836) (lf 15503532199) (lf 15503532199)) (node (lf 1925259) (lf 900825490133614636) (lf 1925259) (lf 1925259)) (node (lf 1925227) (lf 114358605185036) (lf 1925227) (lf 1925227)) (lf 3178761))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 1144046256076603504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449747535) (lf 9371810775139363586092) (lf 7449747535) (lf 7449747535)) (node (lf 8255266859) (lf 130851279847436) (lf 8255266859) (lf 8255266859))) (node (node (lf 13490266249) (lf 3227975) (lf 13490266249) (lf 13490266249)) (node (lf 1466419) (lf 9298122867041077215256) (lf 1466419) (lf 1466419)) (node (lf 5839167513) (lf 8855446063959214129210) (lf 5839167513) (lf 5839167513)) (node (lf 70926084202605) (lf 120956614574106) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429659287) (lf 3375485) (lf 14429659287) (lf 14429659287)) (node (lf 138001528610971) (lf 9297969746852769595420) (lf 138001528610971) (lf 138001528610971)) (node (lf 105784551419033653416149022) (lf 9127223304) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2040055) (lf 130854501072956) (lf 2040055) (lf 2040055))) (node (node (lf 14966579355) (lf 783720902490964012) (lf 14966579355) (lf 14966579355)) (node (lf 12819226783) (lf 9150620975343705309214) (lf 12819226783) (lf 12819226783)) (node (lf 134706081112293) (lf 936857586157355078) (lf 134706081112293) (lf 134706081112293)) (lf 141304358756543))) (node (node (node (lf 1138823) (lf 3326229) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468516) (lf 9150287705672744402968) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040714383) (lf 9298167914032467279916) (lf 16040714383) (lf 16040714383)) (node (lf 132507057873125) (lf 8560280119092047478796) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 9887652997285959254020) (lf 3162451) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9002857885867424759972) (lf 6346391615862070296604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8255152219) (lf 9372062987713613070400) (lf 8255152219) (lf 8255152219)) (node (lf 141303419347177) (lf 8191345245313766752282) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 50031738724379) (lf 702645109250031640) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860061) (lf 1008916278163537948) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371950412022486253726) (lf 1112516660705427468) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8523833403) (lf 127558113624156) (lf 8523833403) (lf 8523833403))) (node (node (lf 1843357) (lf 1026916381881040942) (lf 1843357) (lf 1843357)) (node (lf 15369674953) (lf 8412526037910170271784) (lf 15369674953) (lf 15369674953)) (node (lf 131407277777123) (lf 8559928836122088685576) (lf 131407277777123) (lf 131407277777123)) (lf 70927023743073))) (node (node (node (lf 1122437) (lf 3375401) (lf 1122437) (lf 1122437)) (node (lf 24741897609229) (lf 8486258962213521129496) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586579) (lf 1117002670428586030) (lf 6107586579) (lf 6107586579)) (node (lf 62129856929895) (lf 7305649321597894688782) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026924169) (lf 3514795) (lf 14026924169) (lf 14026924169)) (node (lf 1368215) (lf 8264898035527627112476) (lf 1368215) (lf 1368215)) (node (lf 53332555816989) (lf 1144046260170244208) (lf 53332555816989) (lf 53332555816989)) (node (lf 2007219) (lf 130852890460196) (lf 2007219) (lf 2007219))) (node (node (lf 6241361947) (lf 810733704162213916) (lf 6241361947) (lf 6241361947)) (node (lf 103916399599773) (lf 9150593952646429409308) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101321425) (lf 122057803939882) (lf 15101321425) (lf 15101321425)) (node (lf 68726792364093) (lf 8560280145480326545468) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 29140078370853) (lf 1080969473014235200) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044231) (lf 8265105207707556298792) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642343) (lf 8117459179931387346952) (lf 66528037642343) (lf 66528037642343)) (lf 141304359002353))) (node (node (node (lf 10134610055) (lf 3506487) (lf 10134610055) (lf 10134610055)) (node (lf 129754989961356) (lf 8412553050711841521688) (lf 129754989961356) (lf 129754989961356)) (node (lf 16443482325) (lf 1080973873812209716) (lf 16443482325) (lf 16443482325)) (node (lf 140203907735759) (lf 8560136005003482988558) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5704491033) (lf 3285391) (lf 5704491033) (lf 5704491033)) (node (lf 12416622745) (lf 6641611578635998052380) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928797) (lf 9372026976508780085344) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389566517) (lf 1153024867290284074) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832345229) (lf 837756401438113822) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808193998979228) (lf 9150341752166807830558) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 14899634270) (lf 1876069) (lf 1876069)) (node (lf 139104127525053) (lf 8781650092559614853200) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6641602578041397330052) (lf 1080981567642140758) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 745551) (lf 6862999537914772619308) (lf 745551) (lf 745551)) (node (lf 132506789388489) (lf 7305604284502109274124) (lf 132506789388489) (lf 132506789388489)) (lf 9482770504547611443392)))) (node (node (node (node (lf 90119) (lf 3260685) (lf 90119) (lf 90119)) (node (lf 57727112224777) (lf 5829873772398985314328) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302181903) (lf 1035937877001551916) (lf 5302181903) (lf 5302181903)) (node (lf 16040943843) (lf 7674737324360576057356) (lf 16040943843) (lf 16040943843))) (node (node (lf 106507) (lf 3162443) (lf 106507) (lf 106507)) (node (lf 417811) (lf 8855446045267516456984) (lf 417811) (lf 417811)) (node (lf 8120967253) (lf 9150620990736868098106) (lf 8120967253) (lf 8120967253)) (node (lf 70926084202577) (lf 130852219371546) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14429708439) (lf 3383707) (lf 14429708439) (lf 14429708439)) (node (lf 1126003273486450842) (lf 7822257242551085383708) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862875) (lf 936847137911209992) (lf 140202833862875) (lf 140202833862875)) (node (lf 8658034793) (lf 122059079008326) (lf 8658034793) (lf 8658034793))) (node (node (lf 14966841503) (lf 109962706640940) (lf 14966841503) (lf 14966841503)) (node (lf 11806492703664705601592) (lf 6862963506918730334248) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134705812644005) (lf 1071984262045827123) (lf 134705812644005) (lf 134705812644005)) (lf 9445881521099734106302))) (node (node (node (lf 1335435) (lf 3277083) (lf 1335435) (lf 1335435)) (node (lf 1044936279962452104) (lf 6641539518842936737816) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 184724396580942) (lf 9150666019036560490540) (lf 184724396580942) (lf 184724396580942)) (node (lf 130307900350637) (lf 8560289126291302236172) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 25840603750407) (lf 3391835) (lf 25840603750407) (lf 25840603750407)) (node (lf 93696104730989123072213014) (lf 7895918118056491204636) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 1080981571735781462) (lf 14967087323) (lf 14967087323)) (node (lf 1153054011731837160) (lf 9445777885523826507802) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85232590831888008332066826) (lf 864774700667502616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221912093) (lf 7896161312436369653788) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010329693) (lf 1044933529370951694) (lf 70925010329693) (lf 70925010329693)) (node (lf 16980598971) (lf 127558247841886) (lf 16980598971) (lf 16980598971))) (node (node (lf 1008911880251736216) (lf 1026919680415924276) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 14228717700) (lf 8264979106917989695528) (lf 14228717700) (lf 14228717700)) (node (lf 128108608413863) (lf 9127149576) (lf 128108608413863) (lf 128108608413863)) (lf 70926889590881))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 8264916047727113371672) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916691) (lf 8855473078959908634670) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574767) (lf 846754799298101262) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1712269) (lf 3424615) (lf 1712269) (lf 1712269)) (node (lf 1515577) (lf 9150341751067296202780) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 9150593983432754987092) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056419) (lf 8781650068370359042084) (lf 2056419) (lf 2056419))) (node (node (lf 4093878285) (lf 109961632899100) (lf 4093878285) (lf 4093878285)) (node (lf 106115557073053) (lf 8855464061865049227292) (lf 106115557073053) (lf 106115557073053)) (node (lf 17248821469) (lf 13289021510) (lf 17248821469) (lf 17248821469)) (node (lf 141304224768237) (lf 8560226107782356140102) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88253503491431971867082756) (lf 1144019867797536832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575462789254) (lf 9150593959243499175976) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129454227497) (lf 8707800026287440527368) (lf 62129454227497) (lf 62129454227497)) (lf 141304358969537))) (node (node (node (lf 13356032135) (lf 3440955) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585067) (lf 963880281621315608) (lf 61027123585067) (lf 61027123585067)) (node (lf 6376054855) (lf 9298167918430513791028) (lf 6376054855) (lf 6376054855)) (node (lf 140203773485231) (lf 8117504219226196017166) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182836931263069306884) (lf 3482023) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12416524441) (lf 8486285986010308657180) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520860) (lf 8855473108646722584676) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16712114389) (lf 999913472794427434) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 1008893187278503966) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 8264952079822667284510) (lf 4228341807) (lf 4228341807)) (node (lf 64328745951333) (lf 15570231400) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445872513899808129212) (lf 9445777915210640457808) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526040113556504708) (lf 1080987063388209219) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876635) (lf 8855247897879028072492) (lf 876635) (lf 876635)) (node (lf 136905372803273) (lf 8559982881516640485388) (lf 136905372803273) (lf 136905372803273)) (lf 3227907)))) (node (node (node (node (lf 286739) (lf 3211535) (lf 286739) (lf 286739)) (node (lf 92919941079177) (lf 6641530511643681980440) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448519) (lf 7896161321232462676012) (lf 14027448519) (lf 14027448519)) (node (lf 62129722712165) (lf 9445624755439914237964) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1155211) (lf 3293515) (lf 1155211) (lf 1155211)) (node (lf 1466515) (lf 8486529178191163850776) (lf 1466515) (lf 1466515)) (node (lf 1549304248956272724) (lf 8855446067257749012544) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 70926084153425) (lf 8560136011600552755226) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1677910025) (lf 3277185) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026797) (lf 9150422815860589019164) (lf 35738222026797) (lf 35738222026797)) (node (lf 122610245099679) (lf 12013633548) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445854497302812360888) (lf 140750776959046) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8191210140077751713934) (lf 1035922481624170540) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559295) (lf 8412490009113151242280) (lf 17248559295) (lf 17248559295)) (node (lf 15906676901) (lf 7674476113383164837896) (lf 15906676901) (lf 15906676901)) (lf 2105473))) (node (node (node (lf 872488965) (lf 3408159) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 8412426949922274918424) (lf 58827831894059) (lf 58827831894059)) (node (lf 184725470445649) (lf 9372062976718496792620) (lf 184725470445649) (lf 184725470445649)) (node (lf 139104396091565) (lf 8707908114877520871436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105863866925062) (lf 3244381) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1515671) (lf 9150296715071022415900) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 1135030264822464608) (lf 14967070931) (lf 14967070931)) (node (lf 1153054011597586640) (lf 936838887815594020) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 6862900449933387776138) (lf 1026904287253135384) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570810909) (lf 8412679153700431380508) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321745) (lf 16577151002) (lf 6510321745) (lf 6510321745)) (node (lf 16846250171) (lf 129757942218856) (lf 16846250171) (lf 16846250171))) (node (node (lf 6644080675) (lf 1026922978950807610) (lf 6644080675) (lf 6644080675)) (node (lf 1630279) (lf 1026930677478359080) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 114358336749576) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 70926889394241))) (node (node (node (lf 4764803079) (lf 3457327) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723149) (lf 6862999526919656341528) (lf 59927477723149) (lf 59927477723149)) (node (lf 981902380739747986) (lf 900822192135553076) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 110621361578709332567834702) (lf 108861181181966) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 221203) (lf 3178861) (lf 221203) (lf 221203)) (node (lf 8120639541) (lf 7084324429206577840156) (lf 8120639541) (lf 8120639541)) (node (lf 12839492372788973043740) (lf 9150593984532266614870) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1859763) (lf 14764703786) (lf 1859763) (lf 1859763))) (node (node (lf 10478164998020038606860) (lf 1026906486276390940) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 139100905971885) (lf 9298194926834138529820) (lf 139100905971885) (lf 139100905971885)) (node (lf 7181492323) (lf 13960110160) (lf 7181492323) (lf 7181492323)) (node (lf 139105067049149) (lf 8781641079862801956934) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 95119098552483) (lf 131954818244720) (lf 95119098552483) (lf 95119098552483)) (node (lf 13490512009) (lf 8855464068462118993960) (lf 13490512009) (lf 13490512009)) (node (lf 13282196226605860028456) (lf 8707908112678497615880) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 141304224751809))) (node (node (node (lf 1188963496369373188) (lf 3375425) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11142328850567594852390) (lf 1117002668952191000) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 122609976533143) (lf 9298276004821570879540) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372026984762366017742) (lf 10335109146) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182981059645553131524) (lf 3539315) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1531963) (lf 7084360458003596869660) (lf 1531963) (lf 1531963)) (node (lf 53332690034719) (lf 9298276037806919712880) (lf 53332690034719) (lf 53332690034719)) (node (lf 16980549813) (lf 1044956066809085994) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882882575) (lf 1134993976845107230) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 9297969747952281223198) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 15972810803) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023726687) (lf 9445732885811436437596) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6912548903) (lf 1080989264223535204) (lf 6912548903) (lf 6912548903)) (node (lf 1695883) (lf 8264979109117012951084) (lf 1695883) (lf 1695883)) (node (lf 9150666052579048063144) (lf 846753699786473484) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326211)))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 8264843990133075312664) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040714439) (lf 8412724198492798189612) (lf 16040714439) (lf 16040714439)) (node (lf 13429734148749317144620) (lf 8707800028486463782924) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652997285959254020) (lf 3244369) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103916265447589) (lf 9298194924635115274264) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549304248956256280) (lf 9150666030031676768320) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 132507192107217) (lf 8117504225823265783834) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101165338640520) (lf 86870747275294) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064504349) (lf 8855301932278463594524) (lf 33539064504349) (lf 33539064504349)) (node (lf 8265145767599913156766) (lf 1112497969007476748) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2056315) (lf 129756331606096) (lf 2056315) (lf 2056315))) (node (node (lf 1581215) (lf 1135001673426501676) (lf 1581215) (lf 1581215)) (node (lf 1153027620231151800) (lf 6641611585233067819048) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61029942616135) (lf 8707493781512778776584) (lf 61029942616135) (lf 61029942616135)) (lf 70927023841345))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 6346436649659320827928) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16174948553) (lf 9150422825756193669166) (lf 16174948553) (lf 16174948553)) (node (lf 1135039063399415980) (lf 7674539167076483022862) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7600842271574514024582) (lf 3162463) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466519) (lf 6420223628153316507676) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 1080990367828803686) (lf 16846119067) (lf 16846119067)) (node (lf 2023669) (lf 120957285662756) (lf 2023669) (lf 2023669))) (node (node (lf 8043618172539877081226) (lf 1134990678310223896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472891) (lf 9371909845535072895004) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212113) (lf 417834) (lf 123710025212113) (lf 123710025212113)) (node (lf 68727732019293) (lf 140753327095916) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15235080355) (lf 109964048818240) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 1135017068535447592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 129751499767816) (lf 1908841) (lf 1908841)) (lf 70926084087873))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884109) (lf 9297969744653746339864) (lf 130304812884109) (lf 130304812884109)) (node (lf 7852499029) (lf 9150422829054728552500) (lf 7852499029) (lf 7852499029)) (node (lf 132507192090855) (lf 127552879132686) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 945853788618670227) (lf 3309933) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3825541145) (lf 8264916049926136627228) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766869) (lf 8855473106447699329120) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389599349) (lf 15972810794) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914386186381) (lf 1134992877333479452) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697964) (lf 9298275991627431346204) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772475619) (lf 14765416540) (lf 15772475619) (lf 15772475619)) (node (lf 141304224522429) (lf 8191345275000580702288) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 95119098552453) (lf 1026937272601968724) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638077641) (lf 9150666016837537234984) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659625) (lf 8559928838321111941132) (lf 128108608659625) (lf 128108608659625)) (lf 9482770506747171700960))) (node (node (node (lf 11342520455) (lf 3522881) (lf 11342520455) (lf 11342520455)) (node (lf 130854635823270) (lf 9150539907251877609496) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108007568553853078) (lf 1008916280176803898) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372026984762097385646) (lf 999883785980166170) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2080579607) (lf 3424633) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550665770) (lf 8412526031313100505116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451415) (lf 98415686901772) (lf 69825364451415) (lf 69825364451415)) (node (lf 991351) (lf 120958896275516) (lf 991351) (lf 991351))) (node (node (lf 10551960982613777367054) (lf 954855489308098600) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114341567) (lf 8265105202209998159902) (lf 17114341567) (lf 17114341567)) (node (lf 128108474425509) (lf 17180917811) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358985967) (lf 8781713150650979549278) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11745419427) (lf 1080990363735162982) (lf 11745419427) (lf 11745419427)) (node (lf 128657491869834) (lf 8265006130714777223212) (lf 128657491869834) (lf 128657491869834)) (node (lf 7449976939) (lf 120955675049996) (lf 7449976939) (lf 7449976939)) (lf 3211529))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 1135043454868357240) (lf 1384489) (lf 1384489)) (node (lf 5436465167) (lf 963880282963492908) (lf 5436465167) (lf 5436465167)) (node (lf 16040960235) (lf 140746884644876) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261243017) (lf 3260743) (lf 110512261243017) (lf 110512261243017)) (node (lf 434227) (lf 9371909843336049639448) (lf 434227) (lf 434227)) (node (lf 8120967255) (lf 9150593969139103825978) (lf 8120967255) (lf 8120967255)) (node (lf 62129856946257) (lf 122056126218266) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546515) (lf 3391869) (lf 10671546515) (lf 10671546515)) (node (lf 855787295844221082) (lf 9371756723147742019612) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664121374) (lf 12013600776) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2089207) (lf 140750105870396) (lf 2089207) (lf 2089207))) (node (node (lf 10671546511) (lf 810742500255236140) (lf 10671546511) (lf 10671546511)) (node (lf 17114325167) (lf 9298194927933650157598) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 1044949474772582480) (lf 15906709733) (lf 15906709733)) (lf 140204578824415))) (node (node (node (lf 1204359) (lf 3162395) (lf 1204359) (lf 1204359)) (node (lf 1044928033423917192) (lf 9297861658262689251352) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092566125265038) (lf 9371954890327439704108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 8707854071681992327180) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11611119757) (lf 3178841) (lf 11611119757) (lf 11611119757)) (node (lf 1098981675520925874) (lf 6420178592157042720796) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241869851) (lf 9372081002112122585152) (lf 6241869851) (lf 6241869851)) (node (lf 132507057856721) (lf 8560280126788628873242) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 32437673615379) (lf 711652313336627224) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738221977645) (lf 1026930676673052700) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 12013649934) (lf 1843297) (lf 1843297)) (node (lf 17114833147) (lf 129757136912476) (lf 17114833147) (lf 17114833147))) (node (node (lf 1581209) (lf 1080959577409585198) (lf 1581209) (lf 1581209)) (node (lf 14295834757) (lf 8486313014205142695976) (lf 14295834757) (lf 14295834757)) (node (lf 128108608643271) (lf 84671522357256) (lf 128108608643271) (lf 128108608643271)) (lf 70927023743041))) (node (node (node (lf 11074117765) (lf 3424553) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 9150341748868272947224) (lf 59926403964965) (lf 59926403964965)) (node (lf 102157552558725185994768402) (lf 8486466139891008454702) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826572574827) (lf 8191093037137563779086) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1712271) (lf 3391845) (lf 1712271) (lf 1712271)) (node (lf 2023591) (lf 8412471988117571960860) (lf 2023591) (lf 2023591)) (node (lf 68725987057749) (lf 1135043458961997944) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 140748495257636) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025421) (lf 810733699330375708) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021037) (lf 9298167905236374257692) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821471) (lf 12617932860) (lf 17248821471) (lf 17248821471)) (node (lf 114852675792889672658419772) (lf 8781695117560772362300) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 55528357437477) (lf 1080969471201927232) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575865450695) (lf 9150548923247225389096) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 62129454243881) (lf 8560181037701221892104) (lf 62129454243881) (lf 62129454243881)) (lf 141304359002337))) (node (node (node (lf 11208351879) (lf 3522871) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 8486340027006813945880) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134155184283858) (lf 8265105214304626065460) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203907735727) (lf 8191246159524894654478) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3556974597) (lf 3309935) (lf 3556974597) (lf 3556974597)) (node (lf 16711622837) (lf 6862972507520915324956) (lf 16711622837) (lf 16711622837)) (node (lf 139103053717661) (lf 9298276029010826690656) (lf 139103053717661) (lf 139103053717661)) (node (lf 7852564533) (lf 990900775847247914) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832607389) (lf 864777999202385950) (lf 14832607389) (lf 14832607389)) (node (lf 4362592315) (lf 8264916051025648255006) (lf 4362592315) (lf 4362592315)) (node (lf 59930430972003) (lf 16577708126) (lf 59930430972003) (lf 59930430972003)) (node (lf 9445872513900345131228) (lf 9445732879214366670928) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412526040113757855906) (lf 1026943869671735392) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876623) (lf 7084360466799689891884) (lf 876623) (lf 876623)) (node (lf 132506789388457) (lf 7674539165976971395084) (lf 132506789388457) (lf 132506789388457)) (lf 9482761497348356702400)))) (node (node (node (node (lf 155655) (lf 3293453) (lf 155655) (lf 155655)) (node (lf 57728185999369) (lf 6198808653873847435288) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449862223) (lf 1080973873275338796) (lf 7449862223) (lf 7449862223)) (node (lf 16846282987) (lf 8117459182130410602508) (lf 16846282987) (lf 16846282987))) (node (node (lf 122891) (lf 3195211) (lf 122891) (lf 122891)) (node (lf 1482931) (lf 9150593950447406153752) (lf 1482931) (lf 1482931)) (node (lf 6510256153) (lf 9150666026733141884986) (lf 6510256153) (lf 6510256153)) (node (lf 70926084186217) (lf 140747824168986) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429642887) (lf 3408255) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 8264979100320919928860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862871) (lf 1112516660436992008) (lf 140202833862871) (lf 140202833862871)) (node (lf 113643749955258445950943288) (lf 127556637229126) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 105014032031887) (lf 954857688331354156) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806492703664705601592) (lf 900814494748737576) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241445) (lf 5239505895649074839560) (lf 15638241445) (lf 15638241445)) (lf 9445881521099733975230))) (node (node (node (lf 1335443) (lf 3293467) (lf 1335443) (lf 1335443)) (node (lf 25841543503907) (lf 6862900447727854010392) (lf 25841543503907) (lf 25841543503907)) (node (lf 184725470322766) (lf 9298239971626505338924) (lf 184725470322766) (lf 184725470322766)) (node (lf 139104127639725) (lf 8707863078881247084556) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863667727) (lf 3490139) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515699) (lf 8264852999531353325596) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 1117010368754810966) (lf 14832853203) (lf 14832853203)) (node (lf 1085498367919587536) (lf 9445795899922336022554) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85232590957988797898440714) (lf 109961364463640) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311917) (lf 8265096193911231774748) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510338129) (lf 1062947927880466446) (lf 6510338129) (lf 6510338129)) (node (lf 17114816747) (lf 129757271130206) (lf 17114816747) (lf 17114816747))) (node (node (lf 1335331) (lf 1135006071473012788) (lf 1335331) (lf 1335331)) (node (lf 15302459524) (lf 9150422822457658785832) (lf 15302459524) (lf 15302459524)) (node (lf 131407143526599) (lf 990866690986557448) (lf 131407143526599) (lf 131407143526599)) (lf 70926889590849))) (node (node (node (lf 1006706695) (lf 3309867) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 9150359763266782461976) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698602707) (lf 9298194936729743179822) (lf 14698602707) (lf 14698602707)) (node (lf 69826438324327) (lf 936826793187688462) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1712265) (lf 3457383) (lf 1712265) (lf 1712265)) (node (lf 4362543157) (lf 9297915703657241051164) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 9150666041026793046100) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056403) (lf 12616957994) (lf 2056403) (lf 2056403))) (node (node (lf 6241361933) (lf 954848892238331932) (lf 6241361933) (lf 6241361933)) (node (lf 139101174472877) (lf 9150611967044938924060) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821457) (lf 13288529990) (lf 17248821457) (lf 17248821457)) (node (lf 141304224768221) (lf 8781587036667273412678) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88255274378863047984037892) (lf 117661167083606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575865442438) (lf 9298167911833444024360) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500738601) (lf 8781587002582412951560) (lf 66527500738601) (lf 66527500738601)) (lf 141304358904001))) (node (node (node (lf 7305658333200028598407) (lf 3506491) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 1008916277895102488) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609976631495) (lf 9150620987438333214772) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773452495) (lf 8560226076996030562318) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10182981046451145162756) (lf 3391859) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 16711622825) (lf 9150368772665060474908) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616763703452) (lf 9150621013826612281444) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16712114357) (lf 1044949469739221034) (lf 16712114357) (lf 16712114357))) (node (node (lf 17044242358287) (lf 1026907585788018718) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 8412526032412612132894) (lf 4228341791) (lf 4228341791)) (node (lf 59930430971941) (lf 16577790056) (lf 59930430971941) (lf 59930430971941)) (node (lf 9335178535360133824700) (lf 8781713142954398154832) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113757855876) (lf 1117015862219309152) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12175328519692063621130) (lf 9150395803058917769260) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 136905372803241) (lf 9445426597056309575692) (lf 136905372803241) (lf 136905372803241)) (lf 3260675)))) (node (node (node (node (lf 548883) (lf 3244303) (lf 548883) (lf 548883)) (node (lf 128104447402149) (lf 6862891440528599253016) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966989007) (lf 8265096202707324796972) (lf 14966989007) (lf 14966989007)) (node (lf 68726792478765) (lf 8117504218126684389388) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171595) (lf 3342667) (lf 1171595) (lf 1171595)) (node (lf 1482805) (lf 9150611964845915668504) (lf 1482805) (lf 1482805)) (node (lf 1549291054145634328) (lf 9150593972437638709312) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 13577380161132323242064) (lf 7674737332057157451802) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 204809) (lf 3309953) (lf 204809) (lf 204809)) (node (lf 35738222026781) (lf 9297996768450533867548) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699579599) (lf 9396215820) (lf 140202699579599) (lf 140202699579599)) (node (lf 1153058410315284664) (lf 120960238452816) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10671595673) (lf 1080958476085461003) (lf 10671595673) (lf 10671595673)) (node (lf 12953559225) (lf 8486276985408123666472) (lf 12953559225) (lf 12953559225)) (node (lf 16443547813) (lf 8117197971152999383048) (lf 16443547813) (lf 16443547813)) (lf 70927023841401))) (node (node (node (lf 73733) (lf 3440927) (lf 73733) (lf 73733)) (node (lf 90067113590792198824411146) (lf 8486213926217247342616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085573321) (lf 9372080991117006307372) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127590573) (lf 8781695091172493295628) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105864873598986) (lf 3277149) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 2023609) (lf 9297870667660967264284) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 1035953272043389028) (lf 16846151899) (lf 16846151899)) (node (lf 958563) (lf 103365099356196) (lf 958563) (lf 958563))) (node (node (lf 8043492070650799079562) (lf 1080947482781679640) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570745373) (lf 8486466129995403804700) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838173) (lf 936833390257528858) (lf 8657838173) (lf 8657838173)) (node (lf 16846119099) (lf 130857453863016) (lf 16846119099) (lf 16846119099))) (node (node (lf 2886000675) (lf 1080966174479351866) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504854511682) (lf 1035937876733116456) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076843046387410583718) (lf 120955406614536) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 70926621089889))) (node (node (node (lf 1543626759) (lf 3375413) (lf 1543626759) (lf 1543626759)) (node (lf 103915460010125) (lf 7896017195049270280216) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 7822257255745224917044) (lf 1744981) (lf 1744981)) (node (lf 110620845065368920025317422) (lf 114358739402766) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 3195245) (lf 10403111059) (lf 10403111059)) (node (lf 4362543145) (lf 900814493943431196) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441811996) (lf 9150666042126304673878) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1728691) (lf 14898937898) (lf 1728691) (lf 1728691))) (node (node (lf 10537361549) (lf 1035913685531148316) (lf 10537361549) (lf 10537361549)) (node (lf 139100905971869) (lf 9150666010240467468316) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 13959618640) (lf 15504023779) (lf 15504023779)) (node (lf 141304224719085) (lf 8560289158177139441734) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125905424130211) (lf 131954818023491) (lf 125905424130211) (lf 125905424130211)) (node (lf 128107132035271) (lf 9150611973642008690728) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404901) (lf 8781695088973470040072) (lf 132506789404901) (lf 132506789404901)) (lf 141304224555201))) (node (node (node (lf 1188972292462395396) (lf 3408193) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131403384938639) (lf 1135017067461705752) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 8265006138411358617658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372026984762366017710) (lf 846761396367867930) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182981059645553180676) (lf 3252619) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 33539064422427) (lf 900818891990007836) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825498701911) (lf 9372063014101892137072) (lf 69825498701911) (lf 69825498701911)) (node (lf 16443547861) (lf 1153049056546455594) (lf 16443547861) (lf 16443547861))) (node (node (lf 52231030431759) (lf 774711504212951080) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341855) (lf 8264979101420431556638) (lf 8523341855) (lf 8523341855)) (node (lf 13134604255219359170596) (lf 15973376110) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70927023595583) (lf 8781695135152958406748) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 6912598055) (lf 1117018061242564708) (lf 6912598055) (lf 6912598055)) (node (lf 1925339) (lf 8855274919476792344620) (lf 1925339) (lf 1925339)) (node (lf 9150666052579047833768) (lf 103363488743436) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 8412417942723020161048) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165199) (lf 8486511174787770613804) (lf 13893165199) (lf 13893165199)) (node (lf 13429788193594314407980) (lf 8781587004781436207116) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1206980094170578948) (lf 3260753) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134702859493557) (lf 9150666008041444212760) (lf 134702859493557) (lf 134702859493557)) (node (lf 1794139) (lf 9298239982621621616704) (lf 1794139) (lf 1794139)) (node (lf 141303419363561) (lf 8560226083593100328986) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269787) (lf 102263910064186) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 9150449837458353291292) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161194654) (lf 936847138179645452) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8523849851) (lf 130855843250256) (lf 8523849851) (lf 8523849851))) (node (node (lf 1843359) (lf 864786795295408174) (lf 1843359) (lf 1843359)) (node (lf 581699) (lf 8264925063722461151272) (lf 581699) (lf 581699)) (node (lf 57731273252903) (lf 8781280757807751200776) (lf 57731273252903) (lf 57731273252903)) (lf 70927023808625))) (node (node (node (lf 303109) (lf 3227941) (lf 303109) (lf 303109)) (node (lf 90068884532267569981440010) (lf 6641584554839210524696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16175079633) (lf 1026930677881012270) (lf 16175079633) (lf 16175079633)) (node (lf 1135037413930598572) (lf 8117261024846317568014) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171597) (lf 3211615) (lf 1171597) (lf 1171597)) (node (lf 1564839) (lf 6641584557038233780252) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675162) (lf 1117019164847833190) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056437) (lf 122056797306916) (lf 2056437) (lf 2056437))) (node (node (lf 1286173) (lf 711654512359882780) (lf 1286173) (lf 1286173)) (node (lf 103916399665325) (lf 8412724189696705167388) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490653) (lf 1466410) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889492573) (lf 140753461313646) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1017911383462019235) (lf 109964048228416) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127008023060679) (lf 7896161319033439420456) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243941) (lf 130851011411976) (lf 62129454243941) (lf 62129454243941)) (lf 116061638510497148659695712))) (node (node (node (lf 10134560903) (lf 3408183) (lf 10134560903) (lf 10134560903)) (node (lf 103365704188044) (lf 900822190256504856) (lf 103365704188044) (lf 103365704188044)) (node (lf 761941) (lf 9297996781644673400884) (lf 761941) (lf 761941)) (node (lf 140203907735787) (lf 129751902421006) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1946361875) (lf 3342701) (lf 1946361875) (lf 1946361875)) (node (lf 8120639513) (lf 8855211860285916020764) (lf 8120639513) (lf 8120639513)) (node (lf 121510733455517) (lf 9150621011627589025888) (lf 121510733455517) (lf 121510733455517)) (node (lf 8121131109) (lf 17180917802) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572230797) (lf 1144000076588236828) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401697948) (lf 9372062967922403770396) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 14764925020) (lf 15504007331) (lf 15504007331)) (node (lf 139104664527069) (lf 8560280156475442823248) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905692598437) (lf 1117009265149542484) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399305) (lf 9372062974519473537064) (lf 14027399305) (lf 14027399305)) (node (lf 132506789404841) (lf 8781289767206029213708) (lf 132506789404841) (lf 132506789404841)) (lf 9482770506747171700928))) (node (node (node (lf 13490004103) (lf 3547567) (lf 13490004103) (lf 13490004103)) (node (lf 130853629116558) (lf 9298113859841822457880) (lf 130853629116558) (lf 130853629116558)) (node (lf 9076798001593970114710) (lf 1117002671233892410) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372022478413690945710) (lf 103364428267546) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838675991) (lf 3449251) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 8486313007608072929308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909938719) (lf 806221308240166920) (lf 52232909938719) (lf 52232909938719)) (node (lf 1040503) (lf 122058407919676) (lf 1040503) (lf 1040503))) (node (node (lf 10671579287) (lf 1008898684836642856) (lf 10671579287) (lf 10671579287)) (node (lf 12819325103) (lf 8486511167091189219358) (lf 12819325103) (lf 12819325103)) (node (lf 15906676963) (lf 17181335680) (lf 15906676963) (lf 15906676963)) (node (lf 141304358985951) (lf 8781713156148537688168) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15503515811) (lf 1135033559263707238) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 8855301941074556616748) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 122055186694156) (lf 8255283307) (lf 8255283307)) (lf 3227913))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 1144050654123114616) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 1008916279237279788) (lf 6375989319) (lf 6375989319)) (node (lf 15906726115) (lf 8117414146134136815628) (lf 15906726115) (lf 15906726115))) (node (node (lf 7379454317793297612932) (lf 3293511) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 483379) (lf 8412724187497681911832) (lf 483379) (lf 483379)) (node (lf 6510272537) (lf 9298167921729048674362) (lf 6510272537) (lf 6510272537)) (node (lf 70926084202601) (lf 127553684439066) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14429642899) (lf 3416479) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065261234) (lf 7084387479601361141788) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424395685918) (lf 9127780360) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2023655) (lf 114362497499206) (lf 2023655) (lf 2023655))) (node (node (lf 14966579351) (lf 837764098019508268) (lf 14966579351) (lf 14966579351)) (node (lf 17114325151) (lf 9150666011339979096094) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132901) (lf 1062963873282097232) (lf 130307766132901) (lf 130307766132901)) (lf 140203773386943))) (node (node (node (lf 1335431) (lf 3195163) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 6198817661073102192664) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1712209) (lf 8855464070661142249516) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 8781641047976964751372) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774704907278172292) (lf 3227993) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1098979476296319140) (lf 6641539521041959993372) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6376087579) (lf 1080980472224153684) (lf 6376087579) (lf 6376087579)) (node (lf 141303419347153) (lf 9445723842328297963546) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 50031738740763) (lf 774702708119928856) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738221977629) (lf 1080973872201596956) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338141) (lf 16577052686) (lf 6510338141) (lf 6510338141)) (node (lf 16980599019) (lf 130856648556636) (lf 16980599019) (lf 16980599019))) (node (node (lf 1843353) (lf 1135002772938129454) (lf 1843353) (lf 1843353)) (node (lf 15369576581) (lf 9150395800859894513704) (lf 15369576581) (lf 15369576581)) (node (lf 131407277777095) (lf 8559982879317617229832) (lf 131407277777095) (lf 131407277777095)) (lf 70927023611969))) (node (node (node (lf 1155205) (lf 3162411) (lf 1155205) (lf 1155205)) (node (lf 33538124898317) (lf 7822194189957278826520) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430150867) (lf 8486511175887282241582) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574823) (lf 9445471634152094990350) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155209) (lf 3539301) (lf 1155209) (lf 1155209)) (node (lf 2023575) (lf 8486258964412544385052) (lf 2023575) (lf 2023575)) (node (lf 53332555767837) (lf 8265105231896812109908) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023651) (lf 7674737337554715590692) (lf 2023651) (lf 2023651))) (node (node (lf 51129237069837) (lf 837755301926486044) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138605) (lf 9371954881531346681884) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345474257) (lf 16577429564) (lf 141302345474257) (lf 141302345474257)) (node (lf 114852675792889672658288700) (lf 8117504250012521594950) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 55528894308389) (lf 1116998270033264704) (lf 55528894308389) (lf 55528894308389)) (node (lf 963883583378350214) (lf 8486511172588747358248) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66527500754985) (lf 8191291192222633558024) (lf 66527500754985) (lf 66527500754985)) (lf 141304359002305))) (node (node (node (lf 13355835527) (lf 3359035) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 9150422813661565763608) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 9371909858729212428340) (lf 1761367) (lf 1761367)) (node (lf 140203773485287) (lf 8560181040999756775438) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5704687641) (lf 3342703) (lf 5704687641) (lf 5704687641)) (node (lf 12953526441) (lf 7895990175650529263644) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232520916) (lf 9372063005305799114848) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980582645) (lf 1153030364848504874) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719730829) (lf 109961767116830) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592303) (lf 6862999530218191224862) (lf 4362592303) (lf 4362592303)) (node (lf 57731139264549) (lf 15570108467) (lf 57731139264549) (lf 57731139264549)) (node (lf 9445872513900345131196) (lf 8707908152260916215888) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412490009117514285188) (lf 1080987063388209163) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 745539) (lf 900818893063749676) (lf 745539) (lf 745539)) (node (lf 136904835899593) (lf 8117261023746805940236) (lf 136904835899593) (lf 136904835899593)) (lf 3162371)))) (node (node (node (node (lf 286727) (lf 3326221) (lf 286727) (lf 286727)) (node (lf 10920940896786378440740) (lf 6346382606463792283672) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6375989263) (lf 1117002670294368300) (lf 6375989263) (lf 6375989263)) (node (lf 1126030764565946594) (lf 8191246158425383026700) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 221195) (lf 3244363) (lf 221195) (lf 221195)) (node (lf 1532083) (lf 9298167903037351002136) (lf 1532083) (lf 1532083)) (node (lf 8120868889) (lf 9298239979323086733370) (lf 8120868889) (lf 8120868889)) (node (lf 62129722695761) (lf 7305757414586021543962) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548349) (lf 8412553052910864777244) (lf 1548349) (lf 1548349)) (node (lf 140202833862863) (lf 806222408020246540) (lf 140202833862863) (lf 140202833862863)) (node (lf 141303956185273) (lf 129755660517446) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606218076303) (lf 1008900883859898412) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441222253865320504) (lf 7822194198753371848744) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443613413) (lf 630578717441228808) (lf 16443613413) (lf 16443613413)) (lf 9445881518900173848766))) (node (node (node (lf 729663413244969092) (lf 3490077) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 32438747504683) (lf 7822131139562495524888) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513271053890756686) (lf 9372026947921477763116) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104396091621) (lf 8781650055176219508748) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961448981879698046982) (lf 3178845) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564857) (lf 8412426952121298173980) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 1080987069293920352) (lf 16846135515) (lf 16846135515)) (node (lf 1153054011731837136) (lf 11006197796) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 120407060603027) (lf 954846693215076376) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661785629) (lf 9150539909450900865052) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838175) (lf 1153019920428040206) (lf 8657838175) (lf 8657838175)) (node (lf 17114816731) (lf 130856782774366) (lf 17114816731) (lf 17114816731))) (node (node (lf 2617548835) (lf 864793392365174842) (lf 2617548835) (lf 2617548835)) (node (lf 125358554284164) (lf 8412580081105698816040) (lf 125358554284164) (lf 125358554284164)) (node (lf 131407143297191) (lf 103363220307976) (lf 131407143297191) (lf 131407143297191)) (lf 70926889525345))) (node (node (node (lf 1543577607) (lf 3326251) (lf 1543577607) (lf 1543577607)) (node (lf 59927477723173) (lf 6862972505321892069400) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134419) (lf 9150666020136072118318) (lf 14430134419) (lf 14430134419)) (node (lf 61030076833839) (lf 990869989521440782) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 114358739894408) (lf 3539303) (lf 114358739894408) (lf 114358739894408)) (node (lf 3825639465) (lf 6641602571436743295004) (lf 3825639465) (lf 3825639465)) (node (lf 12839366271999406669852) (lf 9372026969911710318676) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056371) (lf 13288128554) (lf 2056371) (lf 2056371))) (node (node (lf 6241624093) (lf 963856091493089308) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472861) (lf 9298185919634883772444) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564942032) (lf 16577511494) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139105067180253) (lf 9445669823322025230406) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88255274414891845003001860) (lf 123158725222496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 9371954888128416448552) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642281) (lf 8560280116893024223240) (lf 66528037642281) (lf 66528037642281)) (lf 141304224751857))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 1026930676404617240) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976631447) (lf 9150666023434607001652) (lf 122609976631447) (lf 122609976631447)) (node (lf 140203773452463) (lf 90170288537626) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981059645553180690) (lf 3424627) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 16711622809) (lf 9297942725255005323292) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232471708) (lf 9150666049822886068324) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980549861) (lf 1071971067906097194) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636696870927) (lf 1080950779504255006) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 8486313008707584557086) (lf 8523341883) (lf 8523341883)) (node (lf 64328477483045) (lf 15839158380) (lf 64328477483045) (lf 64328477483045)) (node (lf 9445872510601273245884) (lf 8560289170271767347292) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1368103) (lf 1135030260728823904) (lf 1368103) (lf 1368103)) (node (lf 1794255) (lf 9297969755648862617644) (lf 1794255) (lf 1794255)) (node (lf 132506789159081) (lf 90169349013516) (lf 132506789159081) (lf 132506789159081)) (lf 3293443)))) (node (node (node (node (lf 548899) (lf 3326223) (lf 548899) (lf 548899)) (node (lf 128104447402121) (lf 900805697581842456) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040730831) (lf 9150539918246993887276) (lf 16040730831) (lf 16040730831)) (node (lf 68727060930661) (lf 8191291194421656813580) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1269899) (lf 3178833) (lf 1269899) (lf 1269899)) (node (lf 4094074917) (lf 9298185917435860516888) (lf 4094074917) (lf 4094074917)) (node (lf 1549304248285167640) (lf 9298167925027583557696) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 132507192107241) (lf 8560181047596826542106) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893321) (lf 83572212391960) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311931) (lf 9371783744745506291740) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699579551) (lf 16577036300) (lf 140202699579551) (lf 140202699579551)) (node (lf 1121531563521933496) (lf 122059750096976) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302685) (lf 1080958477897957420) (lf 1302685) (lf 1302685)) (node (lf 17248559293) (lf 8855211866882985787432) (lf 17248559293) (lf 17248559293)) (node (lf 9003074085041039229092) (lf 8190984947447971807240) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 70927023841393))) (node (node (node (lf 2483101701) (lf 3490079) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 9150296712871999160344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174948559) (lf 8486313017503677579310) (lf 16174948559) (lf 16174948559)) (node (lf 1135039063399416036) (lf 9445777877827245113356) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 81605370723245044522893318) (lf 3293533) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1564851) (lf 9371657643955939688476) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 1080989268317175908) (lf 14967070875) (lf 14967070875)) (node (lf 1007715) (lf 108862657576996) (lf 1007715) (lf 1007715))) (node (node (lf 8043618172539944263818) (lf 1080947480969371672) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557187765) (lf 8855401011470265925660) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010313297) (lf 12013830180) (lf 70925010313297) (lf 70925010313297)) (node (lf 9372081034554964132026) (lf 140753058660456) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 11208532131) (lf 1116994971498381370) (lf 11208532131) (lf 11208532131)) (node (lf 12027664488512300269574) (lf 1080973873006903336) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 122054918258696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 70926621089857))) (node (node (node (lf 2617368583) (lf 3391797) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 8412526029114077249560) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241820755) (lf 8264979113515059462196) (lf 6241820755) (lf 6241820755)) (node (lf 110621361578709332567638062) (lf 120955809267726) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161207443) (lf 3244397) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 7822194192156302082076) (lf 4362543129) (lf 4362543129)) (node (lf 123709890978005) (lf 9372026971011221946454) (lf 123709890978005) (lf 123709890978005)) (node (lf 9224480056518695862450) (lf 15570108458) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684861595) (lf 1080949681804935196) (lf 12684861595) (lf 12684861595)) (node (lf 139100905906333) (lf 9298239962830412316700) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772459235) (lf 16577593424) (lf 15772459235) (lf 15772459235)) (node (lf 141304224653533) (lf 8781650087062056714310) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99517413499043) (lf 136352864755832) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455614601) (lf 8855473075661373751336) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835916005) (lf 78074720927756) (lf 136904835916005) (lf 136904835916005)) (lf 141303956250849))) (node (node (node (lf 9740061028098481635332) (lf 3440961) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131404458745999) (lf 7896161310237346398232) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951382) (lf 8855301948771138011194) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8855513644349823500462) (lf 891797393312661530) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 7896017197248293535772) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 9372081028500401651824) (lf 53332690001951) (lf 53332690001951)) (node (lf 16443547829) (lf 108864268189756) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551960982613777399830) (lf 109962438205480) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575611) (lf 9150422816960100646942) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132963) (lf 15972884590) (lf 130307766132963) (lf 130307766132963)) (node (lf 115457138711704186634747966) (lf 9445777921807710224476) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11745435815) (lf 1135032459752079460) (lf 11745435815) (lf 11745435815)) (node (lf 1794187) (lf 9297996777246626889772) (lf 1794187) (lf 1794187)) (node (lf 9150666052578913616040) (lf 108861046964236) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 8486204919017992585240) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040845519) (lf 8855446056262632734764) (lf 16040845519) (lf 16040845519)) (node (lf 13429788191944845590572) (lf 9445669791436188024844) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1206988890263601156) (lf 3293521) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 134702859460773) (lf 9372026936926361485336) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376104027) (lf 9372026958916594040896) (lf 6376104027) (lf 6376104027)) (node (lf 132507192074449) (lf 8707800036183045177370) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 32437673631771) (lf 105562444947520) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 9298023790048298139676) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161129118) (lf 1112511163147206668) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8389615707) (lf 140751448047696) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286297) (lf 109962840858670) (lf 1286297) (lf 1286297)) (node (lf 680003) (lf 900818892795314216) (lf 680003) (lf 680003)) (node (lf 108203214782563847118798886) (lf 9445363544462503018504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 70927023808609))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 6862945483724127797272) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670280) (lf 1035937877135769646) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1135039063399366828) (lf 8707556835206096961550) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14026924173) (lf 3277151) (lf 14026924173) (lf 14026924173)) (node (lf 1564823) (lf 6862945485923151052828) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 1117024662405972080) (lf 1810525) (lf 1810525)) (node (lf 2007267) (lf 127554355527716) (lf 2007267) (lf 2007267))) (node (node (lf 1946378253) (lf 774704907143184412) (lf 1946378253) (lf 1946378253)) (node (lf 103916399665309) (lf 8486511165991677591580) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101321437) (lf 974890) (lf 15101321437) (lf 15101321437)) (node (lf 70926889492541) (lf 8560181066288524214332) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1351717) (lf 1008911878976176192) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 8265096200508301541416) (lf 118210990497927) (lf 118210990497927)) (node (lf 66527500755045) (lf 140746616209416) (lf 66527500755045) (lf 66527500755045)) (lf 116061638501487749844697152))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 129754989961380) (lf 7896044216647034552344) (lf 129754989961380) (lf 129754989961380)) (node (lf 7852499029) (lf 8265006135112823734324) (lf 7852499029) (lf 7852499029)) (node (lf 140203907735783) (lf 130851414065166) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5704458259) (lf 3162479) (lf 5704458259) (lf 5704458259)) (node (lf 12953526453) (lf 9150359765465805717532) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766813) (lf 9150666047623862812768) (lf 139103053766813) (lf 139103053766813)) (node (lf 8121131061) (lf 990895278289027114) (lf 8121131061) (lf 8121131061))) (node (node (lf 121508719730843) (lf 783713205909569566) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401632412) (lf 9372080982320913285148) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772442787) (lf 16577691740) (lf 15772442787) (lf 15772442787)) (node (lf 139104664527037) (lf 9445723872015111913552) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125905424130181) (lf 1135023663659057236) (lf 125905424130181) (lf 125905424130181)) (node (lf 15638012041) (lf 900815594528817196) (lf 15638012041) (lf 15638012041)) (node (lf 136904835915977) (lf 84671790792716) (lf 136904835915977) (lf 136904835915977)) (lf 9482770506747171569856))) (node (node (node (lf 11342651529) (lf 3162439) (lf 11342651529) (lf 11342651529)) (node (lf 130854635823246) (lf 8265105198911463276568) (lf 130854635823246) (lf 130854635823246)) (node (lf 6510272597) (lf 8412724206189379584058) (lf 6510272597) (lf 6510272597)) (node (lf 1974385) (lf 108861986488346) (lf 1974385) (lf 1974385))) (node (node (lf 5838725143) (lf 3187075) (lf 5838725143) (lf 5838725143)) (node (lf 105016045559963) (lf 8855247889082935050268) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 1112466082901360648) (lf 69825364418591) (lf 69825364418591)) (node (lf 974951) (lf 127555966140476) (lf 974951) (lf 974951))) (node (node (lf 10671579279) (lf 1026913083346157608) (lf 10671579279) (lf 10671579279)) (node (lf 12819325087) (lf 8855446048566051340318) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 17180917879) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358887647) (lf 9445795942803289505896) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11745419399) (lf 1117024658312331376) (lf 11745419399) (lf 11745419399)) (node (lf 5436465223) (lf 9150449846254446313516) (lf 5436465223) (lf 5436465223)) (node (lf 7315742763) (lf 127552744914956) (lf 7315742763) (lf 7315742763)) (lf 3260681))))))
set_option maxRecDepth 524288 in
private def p35565 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35ec0448269015a26ec01c8917013a3f944cf4917923e25a448b49bb925225a44d7499f824e41424b3c089123225044a380ad046608bc09383ed1fca0282496c055012a39846bf8edd012e3a346bd83f707e6259c4a5816f02da05c40cf81a11e6224b44dd851f05ae0e3c43b88fd10be0aac0f78269133e0e1413c496985ae21ca4afc3f700aa0fcc28d8467012a39840498e050112102c02c83b711022404403905d0139246e02a896b20a63b7404a8e6112be09b479e891b1b0225a404a8e6107f2024c04483f3019e36fc21d83cf009a19dc78985990816415a4b4c08107be2494248848d12e22f0c4b4505380aa259a7e8c12b1f322012475c5f11fa102d608580af888e11e202ac0971d1a024c702813f02d602547308d7f1dba35ec044819b032e0664490894905ae416c480881300aa10442028f3d1e3e02bc829894111d609a44a780fd10e5015605880b500ae0154439505d812600e4702505b81263814044880700720272057c199032e05ac04a8e6107f2022401183f304ce0e0c13c8201015e36fc0668f1f080a02d4408881711fe21c444b8889085a10ac33f867311d60f34789839d00b20edc82c84871241416604b8e8d012604fc70240af812a398404b8e8d012638140448033009a02bc4098901100e04fc04e5057877202c482ac88311ea2052829cedd012638141fc8089003a0fcc33c867f08761a6c79d824b0bfe028440688c111b6186c2b183aca0a308cc1f6487b90f621f4484485991fa2162433c90b10cd413e1c18278a09b025c1a08ff283f307e42da504586f24112825c5770dad405e38182ed202d412638185e90e25281e4ff8a070f4627b27eac28706da047c37d82dd01f63f52823c6ef0c5e1d92822c1f704f1410e38182ed0dce17b43895041862608bc76650118d9a1da24e1c3850ced26fe4df89e913fe1ee44e149bfa02241043da89bea0831edc3dc89e8a04f1bbc8135029812640a2818c2e71f4f0dec1cd4a03a0621ed43cf8a02841f083c1558fa710853f560bb82ab1faa20d281fc14f1bcd40f64a887ab12b540de1c09036a0771c14392878892af25243db895692c303844b05039851a0d2416f86f30549280650087ad0f52270a500ca010f6e272281bc097051e1cc418650358126098c049802b003a18c40f4825c91f723f447d49f1a06a27c43ca89eea06b1eac3cf8a08a05f025481750338dde1da2818c9e90f3a27c2154c28d0551178e2f1843b0d6540be332827ca01f025c147900ea05b1c943b3502b851a0b7c15250298c66098a813c62f0ecd409642b88f8a047408c4f787ad137d408e3d587b913914086365876491d70e1c475501f8de61da23fac7f510f5403e1bb830491d7025c04a810b201d233647588cca03b1c0c37682e50e25406e3b3816509d140662aa85b490af241c42b485b8e621e323fbc7f710b60aaa422c87711fa211280bc6e70e25405639286d6a0271bdc1535011938e1eec4f6500f8a2e064a7c4c28f1f11071614787050e621b5a0e1d00f038a070c4d5500f9322071c4c242a3851a0a8a153c28d054d4036049802b003a07a40f3835304c5400e04990032017402c76c82511be1402e12182451c0140265028a070f36271a803c2531d99401639082fb850e0bea7c4c7311f11400e04990019d8237bc1258eae9fff1ecc5024ffd849617fc30e427f8e4a1e2a13ec27d057a09fa7fdc2eb1fed3fe6526848b148d3fde081811a840706dc101481f91c6207a7fac4b102691dbe0c0817d02720a3c18386c505910a8614682a08ed71dbc35e876a9fe70a3c395830a9fe31c24081844708ed3fbe38186e914f53fb6377876d0d96165a7f5c28f06093f863818fe092fb1bc43b6497b92fa2604245897a90e70d9c1c782ab1f4e21ca5dfc703177d3fa638381fd0aba16ca7f3c6bd0d9a11927f2cfa311153f8e3ab87e509ce3f8617686eb0e2d3f7e64c8ce30f6e339a468cc9b19e61e6c67a47f18fe223427eec2e704523f6e15e839a9fb30ba438c4fd7808e0eb27eac8fd10bd3f4e3818fd185da1c62540ca81057e1e3a7e7c7090cba0fec22685110e5e11dc15f878c9f9b1c1c00e866707f61cbc285878c90a723ac4294a818e0a11dc3668788845707e42db4225844a0ac41154a7b85da1c5a53cca7914f62a0423f8a8c97871bac3884bc185de1c625dfc2ef0e2d2ef65de8bc5179611fc5e04bbd977a2f0c2408bbe977b12142458bbc94f329dc53f848114f129de242848b14ed3f2e10085550b653f263748710846f024411b484791fe211a7e3c80b116b238c45a4fc588921b5a7e1c6ef0dad3f0601b820b00e93efe3f8884c9f7b00ac20b8fbb8c0a0fea41fc8c1107d3ee625986d69f6f1a6c3028638909324044244fb59f5a3e567ca88489f6712dc1fd4f9180763e4404fc08b013d3ec602980749f5f1b9c38a4fad811a02ca7d5c90711d921fe47f887e9f5320ec48087fa9f4f242c42d4fa5908e3e8e47f88049f4301640594f9f900a3e7647f88109f37045c1644f9991fe20927cbc8271f2b24044094f9391b623044064f91839a3e3e404883d91ea20f27c6c56d0c353e2e38381f905913e261c0830c83bf108c05d41d583aa077c0174cf19f1233c42e58bd89f1316f42e08bda9f0f07e42d94f85820611da1c5c2cd06220e2a7c1c5510b3d076e0e981db005d) (ReplayFast.packedGroup 6 0x16d433e50b3851e0c22838d07320e1232e47e88caa163052c0a78e14a15f111c36b48d991b21872476c8ed0d7120de4618836a15b158c30d50ab88ba133a854c4cf214f22c444c48d591aa240444c50a581da428e3fd881b9202206a850c3db2129427684e84e6a13f118c2309090a13b118c84dc461212502d638480b4a1331a7c21f44798a321c240858478903b23d440e41f783ee09ea84bc11500f300d403c4307851e0c1a84ac6a9087d267e255899ea12742441fd40af8e1202ba848c60d211f182c36b508d8312416a7a6d08b1e9a10347a4508b880610047ab502d895641cc816851ea0b7151482d50898f0e147a843c77f0cf142163958306a1070b9c1cd508188ba134a83fc871101d41f634e877b0cf122c648088b0a0f712cc83cc70908f1236646c88b509a141de2928432a0eb12ac28f507389561dfc29e851ea0e314fc0b184ab0a3e13a4275878520df1bc43b3506d808e16341d6506b80664192834c5390865419e019809ea0cb0f9481150638e121c1429150618e121c1428c505f85721b4c2d9505d806601d2415c8e3105538f60c481831c79416e3bf851ea0af010c043505380c20f4c1e4505184f219f281ec1bf04c1408e7d1809ea0131d0c12981510c3a3e4c0504fff91b622da7f2c39307320b227d7c293052200ba7d1cf930c393dce2d383d107913d963f286650fbd3d6e0c4851a9aff228445c842b07c6133a6bdcd7b1afe14b42998f729aff35ec7af85271ec935ee29785390a6a3d6a5e1c1f31f05282601c80a314033e4c30d48db9182236a290c049075d147629083ef0a3927c61f883f50a35272e331865d07f52726083847690b71c141c0885a8f1b1c143c649c7868a1cac3b349bb851a0b8c15249ad812e0c16147830492e740244b989c90f2a272a4b9c7a10f5a28224b2ca01138e28143d889fe902301cc38ac81111fe1fe2044c08920463ffc4f641b5836a04f411c83f7012602544d68d171bae050c6fd84eb09da14fc2a58dfd00aa05c438a896492e30acc15781928e2b025c04a86eb0e2a0acc15782e503260bbc4924965833a25944b987ad12e126b609f81b5827a0fdc04b80931bbe06d4742814d1d06267e29f84ea92d701344b3c09f12c7201c48087fb00e506d609e80970126377c04a8e39081e06d44b04895912a0fb20dac093012e377c1fb84eb0a4a1524740803912ba024c04b8ddf1ce60fe411f824b048606d4744495d813e25262158919901e21c4450430586fe0c1211cc3f7012606a40d084eb129208e448c895d0292051c6fa495d9bf6051477d4919812e024c48c42399292403c0cd81a5034206a44a88921128e08e402a895d0f9612444ac495d927a25441fb809707e6147c4ae84f91dfa3a1417a8ed48473256c3c9891d04720ba47d34949835206840d28397072a01544a4903d124225644af86eb0dda2534073894292bf1c0c38a494992be0e5c02a81a907ee0684275819b12c614d44a44963812e024c4b589b1023e377c4b0c14d1d05257e1cb805507220e540d483f7034213ac0cd81a5012e0fcc1479037061a0cdc28f89f10d8a1af44af896112b624ec07089ac92c3015411c84c90e2a27b24afc0970126025472b8dfb1d063c840b8813f1279252604b80931bf604fc741492d85ea05144a3492592c22492475c70311d51ff647a87fc923b40f44ac47198e060ba42f5871892371c0c38c49199cfa377c0a88e82922f240446a484d8e063eba412c2ef1f5d0bf6492849112e108e64a8879912b906d673785930c7902b6143811f05f9026e14382fc8113408c4e34057894e05c4095405587ee025c049808907e602547028e8d1dba398402b8055036a05c4798851f206e246482e80ad027a067c0d08165122e3c1412382f501a6026c4068805118223fc426882504720fac09640ad80ae246482e805507e60fdc04b8e8d012a39840da81711e62147c81b8edd0126381404484eb1236047c0a28121123a3c143b18f3b049617fc04f880d101e2304438884d112a08e405683ec9237360402b83f700aa0fcc04b8e8d012a39840da81711e62146c48c84e9088e35f428f84eb0e4a1bc436b873920ba40dc76e80931c0a0fe4044802b128e027417a880d1e0a23043b188db1e76092c2ff861f12ce158c13e866f0ac1246602b80971d1a024c7028f29028e24b44a48f13123624644a8491b833e025c74680951cc206d40b88f3100ae0fdc02a83f30a363ca44a48f1308e612940498e05028e022401c809d101e21c445c845d099e3ca404b8e8d012a39840da81711e62015c1fb805507e6146c22e80931c0a051c496891b0a663c7c49780cd022a36fa4a4c0570126381404b8e8d028e025473081b502e23cc41ce895e92373ca46c0844708f2246629983cf1e3d06d604b8e8d01263814044905d036a3ca40a384a5013a201447f882501a604aa0dac1b500aa41640b2893c836b015c48d80551dba025c7468d7d1e0a0bd44b1837d0609015e04b8e8d0126381409f80971d1a025473080571e5206d40ce81a3127906d60b8853f1e61015e04a8e611afe3b7404b8e8d012638146bd8089028e06740d381a9034624844a4893d123203ec16b8369071e21dc47e885f0556015c0da80d30072006404e8fa30fcd25a643f88d2923f021c0674917812a398404b8e8d02da35fc76e80931c0a)) (q (ReplayFast.packedGroup 6 0x45fe1dc90551f4145f62bd9170a2f7419c861905ca2f3003c7c85177a292419a8bac17f017545ce25c86d6a2e318dc8b7c75d1ec60fea8b6c37d11c544ae09f912aa2d7014c4b1c033029a04544b1809ca2d3430c04e516782e202c28b2c6370e9e15ec36b5163917a140a8b0c7550dad457e3ab8636978720344028fbf1f3a2f0a8aec3d30b2641228adc2e10df20a928acc7390c6d455e40280a2a2ab01242c983b0a2a7065c05d479187021cc43c8504b8b06412a8a8c5550b65453e05480cea29b1f043b4514b882209b484248cd919a217a8a4c8090ffa425a8a3c44708ed451630286970c71450e210851ea2831be44dd4f9b82323e6a892c49f224944fe83f809ca27b140c45f8884a277163c31e86f1076144e63788768a26f21fc3fc51138d3a23fc3bf9112a26b3efc11b5133800e08da898c77f0a3144be0698143025504260828109005d44b67ce80b0a257034c0955129836208da893c5a70789449629384cea247107c7d951218756447e37a8596a23b0184017511b90263eb23f9c5ff03621fcc44a5071883e41c288cc8a71165445e45784cea22b213c44a511387ea19ca888c147014115ee0dc857aa21f172c03a510d84da08da1ddc4670775442e0db802ea21316042ca86d6a20f12dc47f5105833e415a2ebc6e90bae15542cb51038efe1f82880c8e50ca943e67cc84a521f204aa87fc14d014143f642e890ea1f73e64252812d21f3005443050f788ba135287ac4a521e7034c09650f18b360ee2877c3b90caa43b64728886a1d7013403950e980660272866c46b1e9942de2d38676a16b129c489508d809a02c2845c41b078d15ee2bd90898b461582842c04d1f5941f620e8067017541ce403905f8072027a82dc51f205b1cc47e8c381060d3f3e0b88057001a02c27e6c53f0956107c28f4f838b4e0f227b9c06711213d3602c83b697873eb4540c00f046d083e019820e8edf025c3b74a77883e40b2504c6631f9d1b1636290b4922b022c504466d8cda3f32489c0391fa1242e1ff90cc920f0ffc2164905884642da480c60d20f923fe20f905a91fb108c84648f5883e422202bc08f00ad23ce37f8bc291e31c1454048ef892229da11ac091046908ee048823a91db1bfc7c145a18dfe16822cfc6ff0b3d08f6048823c8e1b1bec38647798dfa1de23bbc6fd0eed0eee1ce83ba825b023c09643b5873a0ed21dcc39d077104ae047812a85330a1414c40b7811a02da058c08d01610ede1ce83b687170d941c5409d81160272050c08b0141028e04580a291c70a3c84248c39e9a0ffc845489188363dca43ec41f20e521be43e886e90e323f4448485d91fa21723f9c8710fe5213e438884e908321c4420482390e2208a40bc871102d222e480888a8fd324043f4483b920220ea254c8c3095120be461882e91bf241c476488f920e223a462c9071209230648388c490d3241c4344831921620c245dc8c1122922b647189129153238c45447eb91ea1faa453c8f5114d220e47a8882888b23fc222486191fe21823f3c8ff0fcd22ae47f88de914723fc45d46b991e61ae2449c8f10d71224647786b8895322b4254488f915612a2222c8a308890fb644883ec911b223c1f6488b911a0fb2431c89307d9218644583ec8557218c155485f90c20aaa42ec85f05551fb642e82aa80331fb400c47e98fd200623f9c7f300311fbe3f780188fd71fac00c47e78fce00627d0c40b011a3e82824c0430759209638188248e331f6438c41f98e0e07e24e4c44f139109fe382827ea0870bb482450198e0e4062818c7cd20613fd604b8ff497831c0c5e04fc98e063f227ecc7031fb129ee3818a7a9f971c1c7e5422b8e0e08aa09bc097026d04ce04b81328273025c09c413b812e04ea0efc09503bd02ee04a80ba8f131c143c4430d851e0c32185c28f06151e4638287908f171c143c54135812e04d2053c093014d1c5e38187168e271c0c38947118e061c423c7c7050f1d036e14980da854b0a3415245b58e0e16d22dcc7070b7116c638385b09f0f1c1c7c345b38e0e16ca2dbc7070b6d06f614881bc9f0b1c247c244758e1211d223ec70908f911de384847688f71c2423d46c98d92417a7f7c7cf208517a62f48fee917f238c45f4fd1811604fc0698fd10145439e024846321cb16541d850e388360fea7b1c4af1ec543861f784e891cb230447250df8af2162436b50dd87c20eb286dc08b0bfe092c50446578ee6195a7adc421095614fc7ad40b380b202341ce87fb102622040398075016202cc1db80fd06e207c4107405f80ba017a866c08b2199017e02f82c8a1b317ec32b420fa0ba01cc16d820ea1af1ce486ac5630c41434e20f84ab0a7e146a865c0352195433601990cca1a304544508073100721c440150cf8e1632c2866c09d101f203c43888a10859432e08a80729d6309441258eb0a1931d0c26850c780a641727d5c2ab0d723eac42e41ed84360b220f2c1ed00420792862c44909793d8e25686d69e9b3d3420384091ec53ffe7ff861e843f087c1644865855621f443248279202209a861c7fb100f240440350c183ba089285fc04907593a8e25584e89c4312342694de99d4638840a48de89d4705140a88ea2a17b1cbc3c650bb8e86187285cc2af023542de3c082770cf10c26147837f061123661f283e30e86236285ac6cb0c1a) (q (ReplayFast.packedGroup 6 0x4b6e02f8086a5b308740674cb9a5b232e465b85cd197d32e62e585cf19714b665db8bb90b922eca96bc46b1bf94b5620b86a1087d4b4e22e92cca5a317ec20188608a0f05ac2338506a4a7494c21752cf82d6146a966c14d25763f1c26752cb91320baa964c49f0802222a904c09124114b1e02c83b885d714cc215422785d6089a7d1cfa301454b160ac8ff4a58712dc0c1851aa25f1294897512588ba4492960c919085d083e019804d210a02c482e807306e203ec0f8820ea57f17fc11d52bd900e4aee01c814d01394ae602983b6908b0b5442252b78c22098295ac5f114f54ace10085b2a56312dc09b4845842221141c752af8e4e1ca41fd437386e61dda7c1c3d900c23e0a956c16309d14aae2f48fe1075d4aa63f187e10dce29ea7c9c03b0ada3e4a953c72301354a9632f878ea5470da41c652a193961e2a94fc6f313754a7694e8bb9176a16fc5d9529da53a17342e38cb4a53b32f42e08cb8a537101421692551f594a66302863aa52f1c943c6529588260f541d483ab0baa006c1e452938d4a10fa90bc08d02e2129c90b80b0a52312ac947c41f07f5437602490dca51b00ec128809ea517100c344842ca513014c943d0f10d124a122e8c5d10fe2221a942d241120d4a0e29b868b08514a0639c84e6a4ff13a4277849d0e722184469861ca4fb0fc44f88519070e1e2a93dc6050c6d46fe8df8134a47f12ac91f527987ea18e293bc15924eb12c4274527387ea13a2938c53d226149be83f8d7ea4b700cc92d508fa49210aa6f9cdaf1dee37cc77c922707c2014c771908ea4db1ff4865526b80a6432a898c41f2261423e483867f08561494299852d0a72423c2c28efb1e0a058c92e508fa11e1a14780508fa11e3bea896d12d0ff1423e023809302c6029c6a28d471dfa3c0c782825f0956267c20f90e709d21d341fd8461211d048e4248807011617fc125888b0142027c0918007047549a61f688b50999499e38185f2a4cb18fc31c8727233d37ce6f98daea4c700e409f80d3013a2014404887f103a497a930c5852289497e1db91ed090e03b26f9cef707c2014c01a8ef9244e37cc6fa811512c63b7c0398efb013a027c3fe813d0496226c78089070856161433f85391e0a49763ab854b09d60fd431b525b813e3b7e4038edf113210aa92cc4e724af1824303846321a3118436b4edf80a62014404887f0ffa3b7a7e8c1b10fd13b8e01a90d09dc304540764edf80e6121c1db4df380a637cc019811512c601cc76f87fb0ff21ff4403887f113602741db842b027a04fc233846b0a4a14e473a8ee11dc612c40c1899f0e9a04dc7e8851ca4ab205c450525390c2225a928c0d3094a1fca927c2450d1e17fc2b6861b2476210642088dca4971a3c925524d912e10a2925c0372376241c924c8031141488e2ff9222a48f1dfc28e52238d1e014c1ff89071132225c44d891710fe1ff430d9223077148f61ff923d121549163ab84e6a1bb164c86e41cd8ff61fe441d887f039a16f41dc5243901a201441f887f077217142de81cca47706c40e651a387fe00cc91791a324754906441889aa477014c3fd8881247548fe210851aa47b014c04e8805101221fc3fe923b8772171486352398c3648de46a8906a46b17fc919c9170c3548c60198f938c363e4c04f522f806648b6483922b9232027a914c4a51115489e1ff8ef6a28706248a15225885a41ce8398898a44717047d845598ab2155401783cb079210644e452218a7a13aa90fc419079148767ce920aa437009404352198c0a19e290bc817112944068808862a42b0f847eb52139f5207328c7c409231d48462aa86d6a41f12d425991ee83f707ec0de520d8bfe2182905c059081602c2446c883111948262ff888aa3530f7c8d452078efe19ca902c41b212508de2ff8236a37b04e48de8134a4070b4c386520184da3e828ffc2c304f547ee8fd80eca3fb13ac27486f10e4e1b5a8fdc00d00e547e639883810f153ed67da910ca3ef23143a251f5915222128f9c44708c947c625d84b923df15f42c786d6a2c7209c8b151ed88fe0eda8f5c58d03d147a64418828a3cf158c7c8421f842e087a88bcf99222d47963778596a3c7103443051e1904622e28efc27504ee0b228eec44f20f1476e40391d9807202728ebc42107f5475625584e690df215414c46b9813621bc35c51d3836e0b228e8c601046d019603180650591473e02484bb097244241d850f1881243c28e6d1a107f5472e816813aa393009c0f451c7a122448a8e2c06b0591470e0e380f49f3f02c47cf809ca3831814891c097224546fe2768139237b0dfc47151bb84163ec27c1c41b1f0546e629584cca36f3efc3f751b585ee0be47d551b384b2011405351b18c0a438a8d7c0ed013a46b640f880aa30f1bb48c351ab82e2244a8d4c5852091469623591a4a32f11ac89291972349469e2a584eaa34b10242cd83b4a347201c04f51a18c12467e30386d6a33b1bdc154429581a604fc02b40f1852a03c28cdc3b904ce166433b5199848644328cbc8831165465623583b6a21b18040d8910ca3273d8c36b860907f5464615f827ea2fb025421186970c0a161c8be518f8c02222a8c6c6390c7a1d5c358518b8e161ef28c4c40f210942de302841b0d2e42da8b3c40f22cd461e172895ea30b00b40f351838b2642fa8c0c2e50549) (ReplayFast.packedGroup 6 0xc3c3ac939513ee270436d82d906ce0e3443a88c50e8a1c8438e89b3206e27e2042c0950d3209f44d180930d4e033c35186110f260fe43ec87d70f921f3c4e089f913ee18f41b386fd0e3a0214187890914f626cc1a1c34327d5242636c86ed0e8a26ac48482cd0fea0e3253dc28705e6270438b93dd14f62efc165835d12fe24cc0cb92fb01f625b2042c0930056007412e808527ba29ec0f4408593ca00ac00e86ed010a07a2a04c0971fd60c2c15786bd0e2d3f4e2f68fd2a80f1b7c14c540585be1bcc15154038fa60ba44265401865226cc9f389f6810b27440428933092212344fa8fe113b538fe04b8095027e38fa9ffc165140d192e373871086e7192c3d2872306e54ff6390809aa7f70e143c753f98e3a1de29fbc35d27eb0df418653f39ff627d43768a7a9ff7121424889e1126602147fd53f18126400c1308990a7df0df433c53ed81260984131802b003a07a4806835127d706d44a953e9805600748c38fd303d14f9e04b83451fe5494601e9250a7cb231447c4f8f9f1e07429f1c53f0355281e3ad84ea9407280c50353e1868e098a4cec1a3087d25064ce81a112814f7e37693dd85ca1c5a9edc2e50dda0a8a9ecc40b10c540ae0d881ca92af255c4ac49ef90ba214413944cb8df240aa262c4c513de132c4ec53d791aa18729eac3f70a9213a28d6d1ad01454f4e3b1863aa7a300447d649df8496028a262c4c5098e13244ef44c5929a13144ad4fa78f8221323e5c2e90f963e9a9e7c6eb177d4f3610082808f071e0c0c5851ea7970afc23b53c99e9a225a9e3c899120d4f160b393b6a78714cc21747618ec21b5a9dec4ab082a4ef29e0c5370cb14efe033802ea77b14ec28f53bb8296028a9dcd26d10294cde2079336a76f011412a80a6a76b49242194fb180a63ec448342a185c60a829d9c1bd005d1416033889f0a0a23941f58652a763016487850fb811e0bd430090faa75f429c268512da25a01ca9d6c37b08421e3a9d5c115148132c629a8cb0a753009c7f483c8a37700dc8dd53a788124dd2473c655109e239a9d2c41307ae4e8e03083c8a26f15542d850a3a14603aa863c405009a10b47d8d24900e920b64839249218d0fa60298fb1226e43c21f3c3e7002a0fa49cf82f5105a4e867df823aa73f0bd40a4812c82fb03540be8134a73b3f1c050539b8b2215fc36b4659a5824aea282c41d113e225c47288a30a0a14040b5846701760f3413385990cb14e660ce80baa5eb14a497a539784da4c429cac3970d614e4e02183aea7231d0c9c7c5fb1f454e36143836d10c94e2e171811aa7130d343b5538788061a142175385834646ca7a6c40b1e994e0e201842ca703181494890bd07f5466e2c382592289218e02c8f9d10fe466c7d6482b83ce07940dc829f0dad0fb604785ff04920bd41f6886310563efc0968013257d4dfe46a861aa6fb14e4215537b87be41229bcc3cf07513d3643f8f9d00b23d340588467259d4dde1fa862509d94dd602983b8a6e715f42c793719ec6139a9b7c3e504a2186a9b6c10b08ed4dae2c3863ea6d30f3c1d5513f89a244fc45c536781b2114a9b2c5410d4e10fa9b1c6f108c94916255853d24894d860199346a38b01a48e2535f8072027448c8906a4eb057493a535d831e04ea9adc693086510c629c8430a6b3107c2dc5357828a3f3a9aac04707613056610848f18294d4e33f842ea6a322742154949929202729a7d0cb249210c29a6c04d21954d2e033841d078d449e20d9126a693040c83c5347809a1014847d08f00e54d1600d91c8a68701344b3c03312cd4d061dc924108594cfe01681e8a67b010c1d8533b88163d3299cc40508554cde0b8908ca66b052c999c24d01454cc627086f10ec94cbe0b380a6a43f41e490f8476a65b1bec16e80fb10b94cae884932980920ec2195c32b065e0c7c6284be397c62f94567831115a52f965f1831506362f9265eccbd1772170c5da5325809a44b403a5321880214b421552ff81a600e497f812c97df0a34990932517de0c8c56753278b4e19dc13c806708ee0f325f1cad117c60c9c5f85325a6420c7418d8ae0a6470a5c69b5321851e0a345fb8be306662b4298fc247200e3b62985c28f051a4c2a98dd31b200e37d498ec2491be14c6e5368e00a5af4b5c6fb531982ca0d7a98bd31718022fbc1888bf6a62f4c5c5f8831d17c94c5e18b832917c5401e1259006a62b399c0b88e96a62710147d65311880a204602688111f594c3e02680531a514c360b2875b09dd4c2e0b283970eb60d72984c89708593f3e7cc8f9d081e3f3a983c699253115de2bb8f62a60b016494d530387ea0fbc34e85a30ced4c062d683cca5ff20ac40580a2a5fb1c1c382867c9d631be41534cad84a63ac2536cf01049a3b02422c36703e22112535ca6b195a29b42428a72995b12242438cb094d732a4535849119594bee0f88872a5f30ab438b4b0f80b2102c05b4afb969e2bec18e8b0ea5ef14b497ac40108614bce202842ca5e30fd4977c6990c6d480e36f9202997b173c2e28cbca5db101472952eb87ea0fbc974c7070e0a19ca973c059009a36c2972c04d00e94b8e0a280a0a5c301a41e452df809a4a6a96ec5df0e2d332e55a8aa7063a2aa2664cf9700ad29e653c88ef198f331c24384831995331e664848d19a523be24788ef0912331a2ecc5d92031)))) (q (q (ReplayFast.packedGroup 6 0x23ca94fc42103220e1405d529386925012937c04707553ac61718eb0a4db040c057457b8c1615ea4e4c7091391410e3749042a4b7180411d429f8dae0a7c0f5524f854a07928cac4b121c53e1e258815909d5140e24f85029387270c33945db8aaa176c7c3516d895614fc274510b8b1a148284cc68f0859424e02380a6a09b0f447eb504187a6412281ec3dd2091409625791ee9ff70ffc9ba4d7f82ae0bfc0c0813294f7060c25b8157026927e624f92cc917322e483f92ba93ef206c07649f588ce146a4f9c2ef12bd279644c89e1880a0baa4edc59b04da30fa4e8c41907f5270626c83fa93671004294842a9357105c84c49a384b218f2411cd7f1006208c8fd490d806e24324cec6eb0e21264623084d7212525fe2018685085925b61ed893292a70ffc92d49338b1a42fa48fc39d093e101c43049118ac60ea2486c20b249d2426255853f083e3d32475c05305b121ee1ed929290ef49b4404487587b616141d64859899e100445a9350908b492484b47f58a664aec0a6845d24dd1f5e40392ca8ef3100429693528e8f010c1e983aa8e3b082c01b90c68cf73ea40e5467581c201e2338c44708e919ae24f91e2871f17ec340861a871b1a3c483438b868a45b21b9c67b07e219d21a1d407204a480a19fc06b22150b662039194859b19ac33883fa845f1c843a34085859a02141fc8093003a008c04a822f0c7218f416c89f51fa61b9c41287110bd61a9448f42d985b226ac0428a7b13820cfc4f287b900a90cfe0d381a3071d0b6616683f9045e18f431c8085230e27d438e89c105b2279421e81a71266122424789e113b613842a7850d00aa1e844fc42d9810a461c4fa8485092227444f08933020602049c5422f845e27041c5822f1382500c11c422f859a0214015801d045e27d48c38372845f0b344c8809705b21edc3dc87a113e627944fc819d206e40bc0d1896d1366268c4a9822f023e39ca16cc08500a90b36042877913821f5c4fa833f0ef227043eb89f5010a024c16c82cd04c10b66042877913821f5c4fa82d9059b18cc16642d98fae27d43bc89c1010a0b64166c2cd13e50b66042877913821f5c4fa87f503b20d0c16c81bf1356501c42b887527ce26cc1b28093012a0e343dc89e5087a4b6435947f581260b344f98633201a09823ebc085230e26ac3eb87f5104a0d5c1c747f58ef2270404291871356024c015801d13ee1fd47e981e904c221143888bc10dd624cc07389da908b25fc049801d004602542dd85eb0d2e1a9413e80cf134601bc0438845034e1ecc4f247f5810a461c1fc8093005600741f980950c6e09840f493e927d623ac10e899d019d1f5e8c383f9012600ac00e826304ba07a49f482ed0bda213431b4779810a0fe4049802b003a1c7453d89f528060ba47ec895f0dd61de4131825d0c6e17b40f4477993b626ac1a580e912a51c760429187071729ec4fa4343810a0c3c1a189c10342403c0d481a512a626cc4f28933063626ac8c3838a8687021438e89ab230e0d0c4fa471d862250021a1c093061e098c16689f30c660cfe4fb87ad00a90b363db8054810b021416689b3067e4f9c049834304c50cfe16689b3010a025c0498991067e403c7f989c113ee0cb46fa8367a00e3c0219fc2cd13660214015801d06e6413419f93ea859b0b344e0871d06ce0d2411c4367810a0b344e0871d0ef22644049802b003a0d9c98d477981264f8238ec2cd13820214049871d072e098a38ec085005600741b9c1eb27e10b3604282cd13220dcc015801d03d6400a2f8c6eb25690e3e49980e112a50dce1668991010a0dcc801438b892227d21b9c2cd003a00ac1b3c1e707160dcc1b3438b810627421b9c093012a1534067436793ca27447fd93f30be227d2166c365010a1e4c049836713e6098c130830f06e621dc1c682cd05aa1c721b9c093010a09840df8263061e21641b989f505b2501c4d581d927d90dce049808504c206fc131830f0f9e27dc1c5897f03b20dca1c5c085040a4fb21b3c0850126098c04283670ef20e2c43b8859071d1f5641f87ee871f024c1c782608f9340f414c4779861e0c5c18889f713561f143e0929f13ca1f5c4fa438b86ca1e4c04982630ef24fac1a8838b13551de6049879304c60d4c4d582cd07190e3e0df838f06a61f044d589f5059a501a1c7c1bf13ee4fac1a8837393560b34371829886cf1e4c4fc837312221fd448688690cfe0e241b38953034627943f08357071d0d9e1b283150ef102163c983f9012e02144f986370eb23fcc4d9836713ea500c3e087d1138227e44f28365071e254c18a8373121a244443487f50ef34a9c1c6811f05ae25b40cc893286e71c8c1b2809506e61ddc4d1864104f90e3e04b8ff313661c8c1b2819f032e24cc4b682d709f21de448887f5071d1c764bf81d913550d9e04b83f9010a18dc3ac8ff313661d5c1b389c10e3a254c0d1819f10f51c7604b8093062a1c74748814d1bc11c7608f896d033a066443d436787f2021431b87d5121102163c980950d3209f44d1808513ea0d9c38e89b30f92270453dc1a91213069443dc9e50faf124449947c986d6184436d89f70c6641044c846db85b21b6c18b8721071a21ec3a2471d93ea025c81b900f1fd60c2c7f987df057e1b340d38545126611dc24489e086cf025434c827d13461a8c35386110f26) (ReplayFast.packedGroup 6 0x54a601d84090d0a094491555278b0a0ea2a92c2f324b5548e120952287d300dc1f4552385ea496a1f4c20b07d14e9e1ce849f111b223447545d18b361a04105856d0ba24e9a4b4d0f112d2186a928c09124a1458e8d094e8a257129c8b1912aaa43053487f950baa16202aa8fc0431f5d547687d8896aa370514999c03b2665190e1da864325ed54662ab860f0d7a165aa8bc70b19bd545648c928a99bb14e466e54598d12469644191a491cf180447391d09107220ca2c5513807648aaa88c6cd0ecd54062b6950097d32fa45c881c71835040e081847aa4b706c492d550f852e07427c7c14b052e3e3c051550d91aa528aa85c8b52249542609f8e90a99b1a4ca6650118d824042329c8e50ca5541e344935e994f329c538848f197d541609d813502ae0c1aa81c76329292c865908b29090a2c8aa80c2510bf61a0448a54ff8eb652523b0c7530ec14386960809e995b0fbc870906f09d529b66568a6ca9fb18a427354fb997a32fc65d85c7176d53e61f5823a914314e445054f78a6a22821a0c1e5230a0d02a7ac18105fe523aa06d40d1df12f9e0e38be6a9e71d5c2a593ea961f05ac587412d85ea04b2a5ac4150a7652d23b7c76f026904b61f183e5025a004c11d4edf87fe3b7aa78c3f509d953be2478adea9db1d0426a4ea38a763a8aa75c3d9078d53a63b1863ca6ef11bc28d44a98ec64dda234c469095151362cc944ca9cf0dec33c54e5851a0a440f154e382d6482aa70cfa10c924b1aa6fc13929bb036436b54db841648eaa6cd3b92109535e0a881451d35535625e83faa9a70594a5e54d1a8de2394a67c89f12fd53362988428a997103c430543d8e7a50f2a64c16b2561531e45a84d2879701841e554c58d9a1d92a61c6ef0ec92c3e1338b0ea983471423983cca97f2c6c3d68b54a97b1524275512d809a44b2a5dc70506e552e624f84cc86830d0409c54b7851a0a3c1ac54b589563d32a59c6830bf652baa58c69110e5392e12582531c9552be39f9022a95b14e43488428a87b1a0ca1e54aba18643aaa54c13d1229529e38187050fc521ce202922a85ab09bc439411382260b52a52c5fb0d0a1872a51c5fb0d0a186a5e1cbc3013d52868b9813a902b205444190cca93f238c81687e0a93b05ac58746c782a21b1aa4dc2b1023552662a392d4a92f019c1e354958962057c27550958a8e42528eac53b23a9524e09f809ca8f31a4483453518d0a4d428abc13f28f2455aa48c53f20e9523e0ac9416a91b0e5c0ab81aa86770ddc19d88e2a917056425893f2a913053439e8fa2a90f0d340d554859ec242d474e53dd880e4f72a41c1b9005d2d2e2e68b4aa8df100ca375481849636aaa3fc5990ca951f60b284ee9ef710047bd547b84963b3a975d2eb20c551e620693dca8ef04540a180ec981b098c60654758a7e12ac47a54738842062405d54718cca19bc2f9546f8bf61952a36c89725e950de2999437249b1a14201924ca8d74bdca34d24105b1519e46a8428a8cb1c24382851ca2031804880520d81224832a31c18910f951869048df0a8bf1d0c0a484d0a8bb1f1c13f545b82fe4b12a2cc89b25ed515e1308362a8ab0de41cd54538bfe3b424fac9f5257151462fd84091115513e1bd878e9127119c95c44a98952224aa26c26706e5512e399830aa89316bc1e654478362511614b81caa887002c3355441837215828f1c09123c550de0479436a87f14cc219522189564882a1ec5fb0c394f8604793e0a877237c46488f2a8731dc433e5437894a4b42a1ac47b14f147fe15f91fea8670a3414881e8a8630ffc2008f0aa85f17fc2fd8edaa85b207c07650fd852e2f9a3bbd0fd0eed50ae10c8213059150a62ff8df0a84f166c89b8cba87db12940a483eca84b1a3c3428f34a8471a3c3488f3686fb0df413d5421805a078aa0fc27720f9500620e9400a83b17fc91d88419082187a2d4c01301e5064613b819103bd085e10b85a90be907b610a81eca837035409d42038b52080aa0cc8690fd9505e2588136a7bb023c9ee5415a3fa0feaa09c04104c1485e90b8654a823025402d80411f5d461600f9184a81f0a3414881eaa81b091c1268eb2a81712940a384d0a80f1c1438481890a4550161fa863aa8031c1c384806707994fce0bf8136a6ef18fc9bb863ca7e3100c3458430a45748ac21653ed8e0e0f328e8c1b123a14fae31b83f509cd4fa6201868908514f9e20492b8a7c310049eec4a710c1478e24f860123c54e7e02990f0a7230a4c1478138a35b46b40795173897645ca9c5c3f50c794d9644c92f491431c2c24d42a58de60a92427c84f11414d4e960809ca6a3027c201880ea63f0a6c0f242a38dee0a8a11ec5f904794c6e384810b0591499e3839266a5f71d8c0b2899ea42f22ac44b4657881a195a48fc91f112d43ee0a490fa8d8f094c9c842d585aa4bea2acc6c70ab143e6207921697cb023c87c46db8f5a1b6a195c32b17c946ae25391aaa5ff04fc97f523d806648f27c9c2511f25463e048918ea507100c9415113883e444a804c08b20110d0e1698342a61b12949cf44c5827a1312980cfc927d11e0e2a2878287cf005c1f350cd88164332971c25325c54b76187931e91df04444774445873e1112963c40b258d4b6620a9364a597106c98052b58dd64b72953c54b2619441e0c19106a1eb050c87a48f38b82)) (q (ReplayFast.packedGroup 6 0x9e2b04c673138642f2b03c265180d58162a692d4aadf412402185630756187c22a956eac070fc431b4fa980ee3ea4a6d56018da21afc23255ff84a21a0c2fd9488a95752ac95d55fd80b2258aafdc3db135557e6aec939ea4ff115493f55f78066092c4b5462f8c5e47927fac4131fea009406c8477078d3fd603480d5078e042c7fa55f5878a57ce9709146abe30abc13c55ef84a63ceaaf6c24b2a4157ae3858cbeabd31c2c3468cbea667054499955e7a0aa4cea876c7710a0119569d890ed0d02166c2fd84090ca9579633283850f154c5698a8f54abc733dc4688cf999ee33e23cbc79711a233dcaf147978f3a1e943cb8ca099f31ec467c4cf78f6e1e8467b55e38f3a1e5464e4cf78f5a33daaf0c7950f3e325aaefc2bb0daa11daaeec2e728a944be0b8912f1f2e482aa85d2bb029a542aaedc05311d6576644488032195575e33482012a9d575624f852d25a556c682083d300c21564ad855d3827e2522a34d4690855574644d87fd2699573e296842b2b9b490486651a78eae469aa4bd497115d572e2b19354ab934d54849863509d9571e20f867d0cee1dfc35955c58c120fc403087472b4a111c1e3505ba0b6522aae1c4b7012e2742ae0c25b265d208e22e8822ab7f495c1fd55bb9026220444c95baab7b006c0359151075956eea7092f2ab73060c9625307831e147a881c5452205484625984b507ea107c3bf8699260e18e43398755242156de049926f213f427c94855b584b61d6498355b38a824b52ad8d041223e1d1aad7c14721d1157601980a282b7056c9db41fd83fa15742da513d881e11ac89e933aab5b1bac8f955ab8fb21784389543b8dfe1544a1d4be38b2640f2583cb5916aa1e7c5a0432b97c60cac5838af106262bca583c32506322c1aad4d5a915f1381e70395ab192a1e946734ecd849a090c76655ab8f461eec6514e078f6e1ed43ce8c989bc3381c0a18de0ab530c641978b0cab4f181c2b0549b8586526aad2d1ef208102d62559131016a21f28e4c0412392021a287c50f0a160feaad1c5930092079aad0c757260d567e0a3809cab3b113c08380daa50b1bac4af5115a50a3fea090c4050246204c2ff824b011622b4050800700020024058811f0242445495f4123900e22b40048122ab371a3c01d82511f260f94915559980ce10741e4412b904e04aaacbc161236542162029084aafb12dc14782932af9565611f9144ab270e5c1ad559184163412ac5c0bd1a4955fe15c82b704f14efe04a829105264efaabbc15927214c46302929090c7218c6b7530d806a04549885243827e55fa6a1d2432459218eac5957710c602a421380cf1a7a0ae415d80a92ad601b4ac08d431a0a00dc0268d691f82082c3fd882710765644849816302aa05846ad8d311a8a034c9865591836206fc11f825b0396563e9918d449a87109c6a18d36ab1b0ae415682292b095626ab580ce9a8702a4ab880ce90c755dc431958d1a6d218e8d48d692b161014abb8d4307a6563cac4803b2456027c33f8689100a352c6ba887f0c0a218c866841f1ac5350eac595771a86563e0638d129a870ae415691a9037e088c20295890076027c40288071f3a21fc44c887326724a2c33f8d750c0a563c6a5805924164cec9ec924309ee107c0d88d42ab1f1b0c88e806112ee415c2e78bbf13ad562eac58d24ab1b460c0419584ab1755dc1488293012a016c01780671ade560c682958912a6352aac4c23f2aca55e2ac3d26312915616148828d0b2607a2ac1c0bd1a2556062c283d1075955fe43b90e8aafb060c09d5577aaee010c023957b884e033aabbd57700863412abbcd6f008e344c02495772af334dc1218d3caaef00c404f95771dbe352aabbc031013e20243fe80492aee0f446b495611a6d55de20e80490062007400d86c30daa0aec9a583c908ee51ccabb86c90c0a4a4423283a90ac635a469b809f101a20fca6d8d3caaef006c15c82b7112209ea4fcc52913f1016e04a805a9a53241c69448718b0a18da22bc45710e155d62c9825caae70ca418b8c58aae3011c12c9564aadf0fac269556d863a4afa8dbd1b7257d00fe049803eaad7024c0238faeaad300cc347922aaacf06c4a87c03d2a1d00fe01f911ca43b4874402556585220a342c981eaaac7121c21551eb85220a348f555618416425aaafc3d12a4d252601c8948a23b0a44149911caabb05749c8405b80b6547a58fcb1f063a2c1aaadc26d1a79057e0af9390aab3092c69e555784b6029a9c8c4b12721525e7cc930ca767019c20e8095292e0f244e485ab2765555610580788017002c00892d0875f158c22a83aeaaa71604307412d9f32092409690faaaa30f44499554f8ab616caaa6c6cd0c1d552e37b86d6aa931cb43c5554791324262aa2c8db113e4f0a7e3cfc709a948de91b94a4aa8700cc9a845778b0615da115c22b226e3fa40f3553f8bf654faaa0c25126a154fe3429238910f1dcc329c653110d54f61f784ec915b092c04f47bf8f7e22b444e5365a5924d92a9dc89912fd54e618e80eaaa6f0f8485f553580a604544b35281a1ce01241d885630b0218647b192809ba71a143448dd2a87b0ecc86e528384964d4246ad28311aa50f2812c4ad204954ce02995309107220c4755531a19649244bf552f9dbe027aa96c7570c7d54ae7b1853d09ce1f84230877d0dad) (q (ReplayFast.packedGroup 6 0x3c7c1e98f1307be3cdc34480c11cc24ec46bed24125e51bbe11e8edd1d8a3cc411e84010dde3c4c06095cf1cc11bbe7628dbf1e5208f402183ab08c6118482486ef1c0a00e46be80551b0203040308e610ab23d8c36b92051e7a406c74683cb0bb64b740cf81a709d61ce43a9874f1e0a3cec0a595ef0d0a4e3a746cf311b7e3ca429684010dde381423389c9258a3a34821c1712255406e030819d03324b7482185db14d6042c90f4ec59b7e3ca411e80430756118c230845520921bbc70280391afa01546c080c1019a59647308f1f1e7a1014762901b02d6060c74680d3027e465440288091f3a207490580b101da3c4c025811108320f242ed9056a0371bbc702823d018239840668f1f1b7e3ca4255853f0a3e147420c81071e264b14add8e8d100e4652762c23d019a3c7c6c080551afa36fc79480430756118c230965920923b14358942700c24414a494ec59b0201546be8dbf1e5208f402183ab08c61184b2c8f3d019a3c7c82485630dde38148d4893321be3cec76287250d0a17ec12894a9133d36fe11e8dbf1dbb033478f4dbfacba1bbe063823d9dba592ca558f290dde118476e823d0a9203147308dbf1afa01546c0901b1e62576c7cb8f131d1a104c258815902fa0fec8fe84770ab60f1280dcdbf1dba08f4a558f29018a3984377811508c6118422a804d006a35f402a8d81082a12acb2a965907f619fc2fc92571e761aac4b68ec504a2417c811880d10121ce446d87fd103a52f430d8071027a470a377cedd047a52ac7948549018a39846df805524de0ea493b8e051d1a3e5c7988415095647541fd86290dde4abc80d4f97852a3e5c99b4edd9e3e36fc76e8e0529563ca46be80551b0204548478f132a92398402693610a5a3cc42559643083259041fd8f371e76495caaf55499b7e3b74702908f1e2652ac794823d00aa56649a5841d00ce56dc29f84ab0312147c94f83fb0cce5522adbcf3113921004296945b129204fc7464edda9563ca411e8dbf006a35f46c08fd7017a058c73081151dba43ac79b87fd0b0a226c79d897f1e7a4d1cadb852d1e6152ae6df94ab1e3e58c473087f5017a3812a55d4ab2c97032c70254ab9b7e045401a80c529563982b1bc2971e0940ae06984a5006a58da11ecdbf047a3814b268dbf022a08f4702803520563b7405e8f371cc20f44b1892e7080a43ac8968f131e521fe40b595db10fe3cc41db853f0956267c2338f4d0a3a107c13f82bf055e0dec08d81aaa05704f40b188231e513b7608a8047006a424c05e823f1cc258c420290eb1e521fec3fe883b1136426479d95c123663c147628edd052e082c815423daca23c7c02a81150fea3ca48478f1307a23cdcb218f31080214b4990894926c2226444d813f1cc221243fe8e8d083a05fc83e90cb0962522c1fd8267001e0bcc11e8edcac87423c78987f51e5200d46be80551b0214fc255841907f6590c79d931124ae3cf427484030d120594b25922aac8701543fa8f290956423c789841907f614fc6be8d812b363b148739641009601347308f5b031211b428f96590e5a4a7c3c55641822a59044b3508f8fea3ca408a803500a63b7c847896721d24654292814b2c863a32b28c03500aa0f3c1ed8f131e6e014caed90cb1e621fec3fc880710fe4aec9cf8f291e7a4c44b288f3aa84f3cdc79e8689284e3c4ab2fd50d270d59763fa8e04acb7014c8475659a1224a42b2bcf4d07ea4f62b2ac53b2ca7105421f5651915a3b72b27c0c11cc1590eb2195031e0959360658f1eac973c141238edca4a3016492841df84ee077ab24c4bb0972437a09cc44b089204e2b23c8092c8b1ff440e91faac873cecb20c24b1db958fe1de85b7058602ba170c28d05c20b2262ec36d20090cc662e831906620cbc58a4c5dac7e2bc419a8c5cac7f0c8418f8b0298a30cc41908c50ac7b033c805c549087d40061f783f10e6d27364eb848913990c96805900086270c4c196832518b933de70388d18f2e234467b8c9eac371a1478155e18afa464aad8c0432b6156360339472a9270f4c02187472082569423185592212165a96ec04307a601840434367a5ba0d9a3cbc7710f2d4f763d095e0a5bf0124ac651958072524a10ac39d27b9080e10a8202998f025c8ca46db8d1e4b7a1b2c3650db523be4778cc6a31f0e748c752ad8a7e4ab2ad5c57f2c35561617495aaa3d701248f5556580925612a3ac0492ac9501e0c59474a5d7107c97551dd8842501a083c10723b9361e4318d868167102c059532788364c9a8dac28723691fce04887f29fc7529c7f14505881a14128fdc03523f520aea19882aa3fb0fd48fe563b8e5a0fea400c7f1100158e643f94b5219a3bf2b1bc45d21564784a3b50ab8a6642aab1ac13d104558ce37a8464ac6300d42998115268d441620c83d3079241043c287250bb644144cf562f8ff2432a89ec171094e14b489e562d806658ae76f90e8ac5340b428e52ad89564ab2b13c0590efe107c8bfc6790ce6099c2cc917eac4b1014ae75623880e014ca34c52d28d151be342946e93cb201c4f256218b1a4102b0fc0472b0158760198edeac3706e42d695a6ac3320d40bb5617885a49248755615806648aa909c03724264b92b09c89100365602b08c4552abd423e1ff908e904700d429981151045583e3688596ac1b096431c560b9386) (ReplayFast.packedGroup 6 0x33aa913c8cb0b3d46363d58f04a22f25344ac8481129d37866f58e090292388a0dbc1b703cd2f5e5eb8de1029a54226f0cbd71bc144160a281511d4930b61258bc2866b30b419a832317e930b6616831f191d40fe1e583c708363fa2678c7030e0a1f6a675cb5b0f6a2d1265ac33f0b652f5e0a58141207d2ed65a885c115952c5e5868b130f3e2c5a5d9cbd719e233bc6758cec956f2adc5d985c519692ece5d98ab78b7a172c5da44f986ee0c1a27ac4f509f22cc427f8b4689f313e427b8b3a89eb2ab455584f5156d416e019895c9e0700d422e94769dff1c2c5dc4efb829a48f277bc90724824cea75ac4a500ae14a488b47d583621f5491d4e518d0e1c2c67a4e218c5a1daa6fac66504f5199e30683fa87e300ec4ae400b87e2002c77d86671132201c06392bb1be9199e3338e5107e2033477c800b13c23bea333c0c107e30fc43338ef91bea002c9134daf8a8242826a3c4a51c42502a656c5350e7a502a333cdaf018a394402683f11bea002c4b18efa89f7014c771449baa1a25fa1f8c3f101963be21f8cdaf017a394400596311df5002e8828daf00163bdc1f895db1df9002e82d8f0307e23bf43338df5195a3be429691051b5e351c780961b0016158cb2f823f02c6424a005c0470a5a4e1c44d88a70ffa225c7eb83b107a2115477f8035022a432c84b849b092a43ac00585c71ca213ec2824d47808e3be47818d471a8a587c77f86890866226c3fe8eb50762495c84b918d04164e3a75ad61f1dfe164cab08eb4a0b7199c6fa80931a8e35149218ef70836416c9378fd708c6118490295e1095e1374884825f2125416e3338df520b6490c77b83d11dfe0f4c6d786671bea32b477c83f11dfa1004049804d02c6424c9678f01236209642588eb51cfa00dc1058edca59f3b8c84c524387e23bf43338df52bb6031c6d751058cce031c6fa43f18cce37d46568ef907e23bdc88280931a8e35140638163255a36bc849899f08c6118402986352cb23c04a988f02a20b0fc43338df5195a3f5c0638df287e312ac3338df5195a3be40498d471a8a10641fd853f1fea3c04956846308c2481478183f1208236bca98804d20b702f472843f18cce37d495684610956351c0498d4508c610641f883fa9feb495ca7e935499a71ce4a524cad8cce032c6fa4667813232b40668666995b36bc6568cd31ca201347fa8ef72c7258ba7faccad19a639446d783cf20b63bf47cb8e7d09620564a5e8ff52379416e6568cd301320f3c209963d1b5e39440268d471a8a416c9218e7c847308e4044505b895615240ac92770306570ca5e846324ae4ef439387c30ecd334e0628cad8132199e6fa8ef91a8e35143338043018232b47288efd080a58942968ef719a641043a3806108c611844a4813d027e39f404b84b102fa156490284770dae0f2c2ed92dd034e0664275872b291d32b60608e51080a32b477b83d3083201840218d471a8a41241d5846308c20fc41e485550dae570c8828e7d027e14fc25583fb0a3e065c4a543f18a7e12ac1f8855723fa1b5c0cb872d0a3d199e6fa80391df236bc0678095259e12ac210853f1eb606241fd851f0e5a416c73e813f232a4f249d38f031dbe199cacc8ef6a79336bc77c8809103a1ff46a38d45022a3b7c03c91fb1dee11541e8846d26563bfc1058eb4a0b714fc25584210312416a9d3c039027e465440488070ffa207444c8edf022a3bdc4bf928b23f63c04b088efea59f3bf42968df519a63bf42008949027e39f4a2d8cad13924d2c77b4cd39dfa10044a4813f259e39f2656c3b3084e026401c8cad1b5e033cb118edf21d23bf48ca813d09563d6c0c48e7d020e04d2656c03907660304728962500b23bf4255853f19a63c049318e7d02b2060cadc899f2562041c395851b0a3a32b43e393a701024f8a9d3c0431a8e351482483ab08c611848e38f032a82442475a5263a4c6574a967cefd274e3bdcb119625259e36ba9d3c42701324e9c1e980cea74f12c404b841d00ce516c8ba89c9079a08041e883fb0cd2553a669ccd3244f1fd477d4cd3a3523bfc1d9922719a625249af852d0a721a2477e8f051e0602d49224cd39dfe109c1d9813d027e39f493b84b108c205f48d390791e0a267429c86930e16334c66f846b0d62470477e52cf81823942878c08d1f3a2184058849d259d35f602c90f10d1235f29c7c2591d694d86205933b2c4e119c1fa9130a51f270c94b517f80b2102c8bf524d8e223f243738636a3ef482c99d84f7085547363968788a38711ac2978492a2571a6c21f508f893e22649048e489f7702542118fba91f31b7c90191f711f1406e75d8f23041636d279ec26d0ca93cee1ed8fd69e6f31ac1888c969e631b4436584bc9e5300dca6d4f1f880e4e9a789c1bd0da21b2c2af94d499d717145ea4bd79e2633ac5e985bf17ad33ae2e685c719d53c4e2e785c30b922f421e1c41307f504364e4802f0786043423d4ef59e0a3aac17a8ef49dbb05c49924ec5a41e4732746c14905ea2afa730d20f0c560fea312c62507f536fe0c3818b28553606302928e8ddf19e433982010b690f7609e9092847b4b449264055847a1bbc1ee83d31e3e3c4c02a8f312c4a593a02acd811e7a08f437783d31e260f7c79b83dd1e3e36fc7948055018214fc2559311083e398479d93c90719360611e86ef07ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2a46bcd5307a20f7c6a5952f1a09057e5f48d6f018a0f6c6928d3d0362091446b856302be356c36182ad0daa0aec232845d0756010c682811b022a291a0afc03b018659546b191ab1f1e34c40af800a91af0f6c0df80c30d860ae415686d5207a0ea46828221025a17dc2328d752932257a061cbef1ade2fb46b480c3047e276c69b8d3d04960924689800b008a235c2f294e493b7276c5f7cbed1ad21844352925097db2fbc5f680c3047e51d4abc4bef97da030caac8d6e97db16ec5f680c3047e0ae41568d131a6e0a0c063822897db276c30888631aa62fa60658d1293b735bc0618945848a34f2141c291051a01240f141c1884214fc0c49074825b46647ca914a81f3218c15c8283057601b4ab58cfd1a1e33ec68c953f006e4c3c4839115011a0e747d885710ad222640f9820903824a6cae7891728a21fa413880f9294a1c7c2218faa818704b406280c28bbb158c15c82ad1ad215b469b903d045242b2061c12d018617746ba8d25128a276c6828bed17d2344c83388051f3a452c69e4be98ac634a479d8be897db34944ed8d05009a030c6ba89451ade17ec208867f0fb23eb4919881297d31b4c36182b9057655ac03685972c9d276e06187d9018635d44a28d25025a19fc4ed8d6917d2352c9d285d520792fa602c8d6f082240f42b1911b0bf648ca4edcd751ade16ec36493a50caa352a4a2c0c305720adc140812d0d860ab435286a70d9235a438987d90876276a48acd750b36352a3eccd752ab634922eec12d0186177415682b90fb208a49d28915128a35a24edcc3f17be310c31885bf1879251615c82b7050235d46928d4b13b634f248ac43b0259235e0228255281d1f6609685e512da0ae4156903d044117762ee86c8825b354c15c812d055a030c43186110d5a17942f7904912660882261c041286504b633f80c31aa6218c30886af0d5a130c1878d750d9e1b0c146812d0fb2356c3b68743029e2c0c8f593228fb3218c2fd8403051a4e442a58d31011e034c0a087d9018e341401a8915294a235c40e91eb2646251493f80f2922b031c6828035272234c40a080d310c617ec146873909de13ac22a849d122a234c40c861b01e6158c6949322922b05040478f9925a243cc18e89448fb34e446988141061e218c3088d1300723e8c39c826317dd04b633f80c31aa6218c30886af09860c3c6ba85fb0d860ab4147828d027a04b46ad854b2aee058caa38d311a26034c48a80390ac63e8c051924f0e72202469b9323262e20745f480f30fb2122c5f6412d827a218c3a194a511a62374423907f21fe344c0aa8d31025a34f2261cd5300164c2c1cb8d5b098604f40b081571a2634c425290ff101622d485544c39aea354c431828f051a0d741ac8739294a234c46e88db108e41fc44f958b1a26022c04f80a1270e002426192d0ab1735d412a8d3d1a6e4434ac555479aa6218c308816304c5342e130835a8187030c308869b24a1030e6b78d0b1ad25944aa38d0b018619fc91ac2ad057208a46828d53017a349438e84051a6e10b469488991a7a158c91a56518196030ab27c3cf1fad551e06380c2a45f048caa34d879f2a4c4a061d22f018619fc6c38d531a4a59446894d87a45e59746c380c30cfe04866a98d251a260484b278d4a8243010c1e9911d2092025c2b18d3d1a6217fc5008120a45f19fc34d922f1a2635bc01c809f101a236cb26861b0ac640f2917c2ad0572342c114869b0cfe35bc6b48d131a0a419c40688db2c9a3e4c30d8d370ac642b602494328187342c33f82b9055a0a44146922f0d3635bc6b48d131a7a17fc7c98d37018634141148033013e203402488db215a07a2917c05b2cba361c685867f1aa634146b48d131a7a48bc48693bf009234dab30c40124555976308925190c6354a836c39d08164942694c0452865342e33f869f1a52342cb2e80bd05720aec6928d052ad601b41e8906d1a6e00dc08a95ceacbb1a7c6a94d0b9a16033ab28cd05080a5852685cf732ca234746c195351a1559469178d12ac9f00e4916522f9a9648bc6824d29818e34a2b26c5ff1a7934a67c1869f0cfe354c68980c120be201c44c92f31a51145e29c805488fb145c1c3810b0f1a1b3423e460d9122006c1e891270c1a0eac1d6844721bd592e1b880fb0fed04a642481b124121fa409492beaac7013420287fb110222648759563076d3b162c78ec4ac87144485e4c85990a047c5c056419b6a05346c84ac196522b042e78b26a47704fc7424ceba4762d0c6758b40a47748ec5ad87af16a948ee3da923aac7353c49e9561b9bf6585e75d82431da558466ef8e73048639baaf7c37b0f1957863978fb89c0b381439e8e00836f01040db55d38286377aae7c4052c2d56de1258ed2aa930fe4017550d87ee00baa84c4b1095a036a0dbc213036d53f66c88dff041637ba752cea5029a37b43858deaa9b7050c09f8e28a9ab14d42938e30815b0db4056422f864608ba5dad4d5176a2d32a6ad4d5158a16fc56354d58b8e17345a4432196262d6c1908adea9571eac3cc8b5ca953097c05354938b7616d494e5477829e3be2a24c14b0015509e00581510292377a9e4c32323193a96752870b1d4d37a66f48efca74f3c1477e85311df14e3e1368ae496bf1e7c5af4b4596862d143ca8b46a48701ac20d9448a4771eac5ab4ceb8f52) (ReplayFast.packedGroup 6 0x2074090c0d31e0503e60268962819304fc8b490ea817f11ac66a405b811a09140d887f302521fac409884b0162049c95f403f82423494ac180c91a6e02fc6a98049007e341402d8d4b00a60ae415680f91ad208a48d1823f0505048602d82b9057600fc054806d017e562207cc291051a47ac2c6820503d608fc8bd405b80b635a406495511a6d016e01f80bf1aa6218c0648d3705720ab42dd868f04520a0c11f9235017e354c43185bb019234dc15682b9007e08a4141823f0d1e3414689803310e6349402493be807f03e401f9053019234dc02d951f0242158c03d90ac8243352c1eb80c91a6e0104148828d0786048411f81e287af02fc6a9964d10c5048605f8d5307ae35a4431868f2471016e05f8d5310c60f5c6b4868f007e016c07c80c305720adc1fc89fb04f204821e1c0c91a6e02fc6a9886307ae35a4347803f00b6010407c80c305720adc148829304f201eca8f954913f6048633b8914807f032469b86d3057200fc1e185b4807f165c05f8d5310c6016c01f85a71a2634f46b4824b0d1e04822cbc0bf1aa6218c02d80c91a6e010406186d305720adc6ba82810b721a1488e87d9134903e60648d370da60ae41f985dd008244742cb935901f1177668280bf1aa6218c2fa8d4b083a106c6928d75009a17722facd05017e354c43180530bea358c33684231aea1a14441466d87660fcc0648d3705720aec03680491f5d17d605f8d5310c6108420f8d251aea177634287d9253503e61f980bf1aa6218c0648d370186010402d911d01f2165c20f87d91aea1a146258915078635a22cbc3f3019234dc020911d1a963ebc025839d017e354c431805b1a4a02346b18d3d0bfe0f5c6b4838d21f2226469892c92aee356a1ebc0c91a6e0f0e10e91ea81f3016cabf40bf819234dc06186d30d9e0ae415682bb12da01246b480cd1a0a4b7c1148d6f0506177411f83d70d92183c07c8d13012655ac05f806d08260f3c9b483c5078610fc284914687af031420b80c91a6e25b406682b900920adc13c85970196032469b896d019a4b7c6b78d3d0bfe0ab415c8229050608fc2ee8d051ad2030c68983d724621a3402a459781861b4c15c829105760a4c2da806d2a9219da1ebc3cf02bf153421f40f99aea17ec3409230819303e4336815f019206fc95b886282bf031c07cc1bf05720ab4110815f1ad203e41eb8d1301861b0c15c82b7055a0aecab580bd04f201b41e885a7224e49bc2fa8373228e1dfc4af43d787ae354c4318611019206fc04c826081f30f5c0af8d691a0a00dc064823f0b2e235c0af8d69019208fc1eb8d5310c635d42cb83d10d0a03e22cbc0c9047e34141eb80370b2e354c4318d750d2a528c2b18fd72a86344a34acd5310c635d446988dd115641fc34a859928de1b5404f8d128dab011c9df87d88d2b234c7ce8d7508065664692804d0fb23eb22cbc3d71aa6218c6ba86851a0a032411f954301f3344c05e80f8886b1e5caf18ca487af0f5c0af8d691a0a032411f80c3086a352c20985972bbe449c1e38d75003610fc43a83ad1ade158c4ed85fb1a0a344c918854d0d0601522cbc4351a96104c1eb80c30b2d10d61eb80c3086a358c2dec4150b2f150c21f4435abb634121ebc15f07b635a20afc2b9037e0ab411080c901861b4c36186d5057616ecac8815f0b2e18d4308862b10c6354c1eb83cf0bb20e8c38b90791a962ef421a854d00aa1c2c4c08bd9178a245423586730a1e358a1ebc5bb0d861b4c2cb861110c60ae4156822101860a3c14683d729f61b243208b9f17522edc5dd8bb90dc61c8418e87a90d2a1d1446288e887af1b0c97c415f8b760ae40df82ad0442030c361815f0ada218c6a983d70e2e32e21ebc5bb01861b4c36182b9055a0f3c38b85b51765057e69e815f1ade564406182b9037e0ab41108bd30b763414064823f1e5220e442383d704ba16f431b85f90c0a553c8948d750c922f422dec0c317a61b0c1568759069a1c4c02a8baf0f6e2f521ebc28d174603240df825b2b1d057eac880c3057206fc156822117a60324308868f1aa6032c13040c9837e1b4c36182b9055a057c6b482230b7a35bc2cb856d019256444a28b928193057c6b485bd1ade15b40df86c30da6165c15c8b9501922e3468985b504a20f5c6044b9582be35a42de8d6f0ada06fc36186d30b2e030c6a9868f128a309a5c6c6c3055a057c0df82b904461b4c2de85971ad2030c38b8bb28b7b16f430888630cdb03346a945bd837e19b468995791a7a06c415682b902be088c6b4959123ce030c5cb82b90c722e4c302954f0b7a2e52336c61110c6032c6a9415f837e057c30888631aa619b4abc8be88cdb057c8d4866d1a26057c30888631aa634f468292611aea04b40628d248cdb057c30888631aa6030c15c82b70576024c0648d05171a02fc4ed8279082e18148a290b70cee19e403685d913561f143368fae971b057c30888631aa6032468280c32532276e6ba8d3d017e34943ec804d08223ed20afc6cf0d860a3c1468d6f02be344c8498163034205846a2876d049e4c5a0afcd6f02be354c14682510076235c04f880d11b620fc7df89db17ce35bc0af8d5304a200ec04f880d11b620fc7df89db0ac6235c0df82b9055a4dec1108b8c93b734f40d885ff03a24afc30f861b13b61a4402a49db851e0a3439c831d2b26)) (q (ReplayFast.packedGroup 6 0x3845594a3394662ab40708a30946728cc5579027156a332c8c64a3386363c143d584911466409c51c4a9396e22dac5b68aa7204e4f245b9485791e6232442b8a9314562dc42488b6a95271b940e3829906362ab455984911415290e3c5865f0f1a4ac427895e514ca290c5c18a3509222df2521ca93178e2f642488a429527296461b8ced152631246408b48986f30dc54ccb5101c22a6261bc5cd186e2a2450f831b023e3c1474985390d3e3be261bcc3709222cfa61bcfd503e212446234a59986e31b457e8a59190307c47ea4a6594ca322c2488c80868f0b7c1a3839aa2c719cc1008678a237164c31c50e180764cd285dc1fd005d42e630286970ce542b6351952ca13709b476c4a018bf628049464c03863a2b3a5ffcbff1805421e302842325d23d8c7dd507f8aee3eea837c2570c7d40f612b9162a04b06240d54f95880a4382755ccdf19c21eb46494497892e04fc4548da4940f152c5034e75a34e1a8c73a4e8f83561c5c0608970915329bc454813f1d0139f60d484ea8ab31d1c2308463208201841e9804307de0fdc2578d75223a156436b4c358cbe1f7a499cfc9133a0ec2454cc35027e00e474480c11c7224cc743868f115221ca499c13f12c230d401f80c11c7210140a5800b1d1204f469983df1cee24cc292854b1cde01549468691258139ee1cb91029cef010c1ef937b075615e42c484611ec61d842754e758aee49726b4c68b00a930d609f814b186a39f26a5c80719cf22649904c35827e258497d8763027a18444318039013234cc74284010a5a257411f8d6f09da495c61a4a6f827e125c0668da492d70fbca5e46538b36194c9cf48a9849639ca24bc961027e052c09e8ce71a9639d4005811500de00e404c90eb0ff61ffc40388a912d6125c1929066892f0f3c2a48413087e030c6ba876325f621ec35394bd28fa089425684af08aa47bc1d6801b078e119c7c28497092a29045378a750f561734755496b822a00e42a4806f1ad21d8c97d896b297a51f41f784ad095e118c43d843f08ea1a9c3888a6b034a3ac41ae830d057e42e24b5c5490ec652f4a3e83f5074653a411f896a9ceb045401c8e750b26460c1e790eb0ff239dc3b18257271652f273bce8f2bb652d477e4e75822a39dc78095f71ce939de054806f013239ec73b8e889cf7104c1e7963d018635d47ca4e77822a00e487595f70ff239dca5a95db1cf53e56024854908260f3c9b490bf1f2a11842c083f70ec252f2800c4611e753e568738049217e10fc1d585810186118479d8709058e0ad4381811b14d53cee7b194149aeb1c2438383c49adf40949c54d698072045487587fb100e39bc46b8e889a9702a40378099019d339e673813f1a963a0224cc70b0a5e12626a5c13f018a38e2674c6a508260f5421f488780a60b64203859b110d339e0788961827e258264cc4ad095e437c1d4846307de0fd47b185a50ac2009c1e44c3199ce33a43d68c9881e304fc6188e8b1a9608fc0a5813f022a00e404c84031cfa35a474492fb247614b421588991136206c3fe90cb00f2003410280f12c2135a601c92831ce5352e09f8c311d1600e404f88071132052c09f813d08064d449c1928b27e210ac33f852d1d0e352c74492fb1d09352e7808f050b0a4972078d1550b26115407881e49863045409f8039186225ac04f8967100e012c44c8d4a9ac716b4a204d5b8762354e7b1909a9a9738e404a93211d0a12aca398d45859a0702618c13f0296026411f8c310c0a39f461ad6110b2653a2618ce7304963a22600c7590d4618fa314c62907f52ffe6188c010f2a2ffa618c7a10f3630c2601cc3518061eb46194d3d8ec658e269bc53327d134c69078d809a5312ac29e80b509cd349616f82e703d134662ff82450c35344e00092869a1f127c39e91b89a0b4abc8374cfd857a0abc1144cfb8a264db204dc36d013605dc41b886c994b181434d924c989712ac9ff4c43896e04d261fc05300ea17147fd4c3d807a034c02d48598a52127c42c42378bf61014125826d1786001c0008d87046d244622a8910915717ec4554c098a5219625f7c7710cf12fb603083d9010d2fa6226851109792f9e0219049258a0eac22590de97ab482c92a838c97a71c840564bd1882a0fea5e2ccc9266d2ede7f39354853f0124884829e975f12d43be90010a3d04ae99b8171094e034c095881297531b5c06c94a0974711b41e64b9f882a12cc1fd4b95879e460a2d7c06b0b5e0f225c9c69b0cf12e36854842893f7108c26e49f38de2276e2248464934b14cc4ae499187be24ca4c0c14b129125a6771842c928b17fc12490ba922b0134a9844dd89c61374272909c91d34a3410748dd8bf61a044b448d784a2419a462c463132122ae3408f92913b4da400d83c6912b14dc9ad488387b60eb2423c67f086520e6a4186d68fe7107c34c90868fb30234a6546ed8f824a5a36ac2e90e251b3e1bd90bc8d931bac4f94695896a14621aac355203d19b63769180854f1bb417282a68c9b111c90f4645a39a40ec31d46438e8652922fad1b30b26455492b84e51345177622a95ca8b2f11ac1f583e50a5a165c45f85010c8a193497b92410769165e23583e5110a227432143d78bf6104444a43c384da00ec1218bc2852312949694283851e0a4c25b935c83c7127c294913e825300cc093d59f1012) (q (ReplayFast.packedGroup 6 0xd1c140830f06960d34142819b072a06941c485150dca1af43c688c70e8a24844e5474581861c14332866300ca1b64479865d0cbe0a1c16888310e8a033c34d8bd1128224f43e489548e8b1974332865f050e0334ae386111396256c4a0893d12aa1c8415589030e9214d43a2483185a2199432f86410b7620c42488b5115da2acc37f81f51466233c24688ed165e1bd45a6406580ca02ea418c6eb1061231e4a189ca90cf0b7416d8b011fa62af2372c37b0f9a0d1c140830f06960d3428a88f30cca197c0d488672bde1c6c46386e5139521be37f8287144a28445058a2318ba0dac0fa82d328311b960cd8285050e0dec3e681a505020d341a5830f068e0e244908943128224f44aa826105a21b940df82ab10dd231e32f87cd0c2218c434b89cb0daa250c4ad895512b2247404285bf11f1219e0cd851511e6198c32e865f03521c1406187850a36219c22386d7118e18c4ad3802b1395231e463826091e7024c4e548c781864424a2048678a2a15d4140834b034a20c641889ca90af15ec1304831924212344a6451586f61f34140834b034a513c3c5872d0a2a24845e886af0d62096c1fd84210f9746a406746e58dca1b8c36f8b4f2b0a2d6a28ac37b0f9a1e2c39686bd289e15d4140834b069a0e540d48515091a162c4a6451587f614542dcc491090e257c59c426981f60dac143886710620aac17d817b166a09a4380964a8aeb0dec3e6834705020d2c1a681a9034a15d450d8af901ce16e459647c985561c6642a87c88b732544950858b89d63f9a2bac58b050a15d408f8281061e0d340d481a5151e1c8449887cd06f6272c950944f0e5a13c41fd809b0a2a03fc53f458b8f9a0dec1a38281061e0d3414281a90aea03ec08f80e118d626a4390809b09e2272ca27457586f61f341a3819b0352069451880e116d515ce3e695e50e5a162a2a8c1f1158d0a16140834b06720dec3e68347050a15cc2ba855118b5162e3e68665289e475c13e42ab8dfe0aaa2bac57306f61f341408339068e06a42ba86eb0b16315c2468c548b170a041a5833901ce038458545758f9a0ba44af457385020ce40d2828514ce1c6452e4285834a0a12155c1f52c950a160d48281069a0d2c19c837b0f9a0d1c2dc849114d21eac02a428186f61f341a3839b0f9640c40d081a9034a066c15882cb205a0aac3928575050215cc2c582850b73315c58680e114c10a1637f85b915e22c5450a8abf050a1b7c3d581f30b8e1c3447b964b1bea2b922dcc49111e6294a2b9cc5b14ce15460708b12850315d4155872d0e5e0dec3e683472062068481a81a5033640b41cd82cb03521f2c14085510b72513a2a8c72f0e4a1cb438d84f10f0a2f4437f81370d5e1ac430886310b7613ac42b8acb15662d345808a2303e6071c2a886e51466231c2b9485793a2215c5c08c85151a03ec04d49d186460c6c63948579486047c5b880e1146d0a062ba837b0f9a40c41a3903507360ac4155872f0e5a1c940d081a5033606a442b944f09e20fec28a842105022744516800b06460c6c52d4a439e0a3be429b8e90945b28642428a1a93a327442488a2c947f07cc0fa8aba946703ec9c64a2d89122cc24e8c9d11faa12442448b7a93a307cc0fa84911739215e396872f0b7115d61bd87cd20620d1c81a82ab0e5e1cb42ba85b98cc60fea2bac37b0f9a0d1c3e59031034206a40d2819b073640d481682b105561b2c397872d0aea2994392944f09e22f441fd84210502274442b85b91e0a337477c49d196de29645d245b990ae3c142dc8a890f562a6a2dcc49116fa2f1c6238c81167d15d632f92a513a216e2155c37b0f9a0d1c81881a1034a066c81681a90f961e34af2878b09e24ac432f82ab14ca290c2b18631204e267c2ba8a2d153231b2516ca2d14660c8c18e8afc94673c14780873d0f563a445be811f167d28b65a98b85189a320454d485786360c745a9457594662e92155c37b0f9a0d1c81881a1206a06940cd902d2bca1e2c3c6839b059606a43e582ab0aea18c481385e318fa314c42b8a61142a23ce5498a6890af124463d458b96ee2dd42488a2c8aeb15d42c58b6715520384516458b83e61bfc320858b1912316c5338c3b11e60a1407d88568b17162c62b849114a5162e0f986ff0c820a142c580fb092231fc61c88f310af0dc4466458b83e61bfc3208a63149e23cc1b889cb119e144443280ff14bd15d651f8bab09222eb2155c37b0f9a0d1c81881a1206a06940cd902d2bca1e2c320878d09e20e6c16581a90f96215c522858b0c6618c44e5851103e615d41b682870dfe295c54380fb055620dc0bb811f1666121c59e458b8f9a0dec1a387cb206206840d481a507360b2caf2878b0f1a13c481a819b205a190442b8a450186098c12f80cb20e21acc9c4857b139606fc0f9836d050e1bfc27887050a2257842ba86d90b16295c54380fb0fee215414c80e115f52a1e54b8a1d150e2a54549c7ab06663c1252bca5711930db414386ff01f60aac41b8177023e230657b848715f115d60f986ff11e6233c9c680fb01fe295447988c9118215442e081c70dca15d2522ca93148a2abc506849115852abe18d800a95272af451e8ba715262e6a519ca330015291656580e114892a4e0fa8fd494670c6c18e8acd204e2b1242bc85716c62d842488a2690af215c5498a33146e) (ReplayFast.packedGroup 6 0x16d23a2c3ad003a4a74a4987070b6e1b4e36996588df70eb400e801f1fae41246908d231b32386470896590df6014c71a95311c651bee70c8115006a376c20290eb225a1fec0b5881b258a37ac069817101da38ac0a092fb1c111b9604b84b123611b7e36095108d2b1a5435bc187015d1ad62528143215517b60ab85e383064ac22dcc605082e2e4a2bac53729d915ce0d28a788aa31004a6644c98d260152263c4a5227d10de09e8bd7097246f21b6d163203219ca0f1c14d03c50dae45c84d286971f4c36a4347a57a22021a1c4b327350bf601f8f6285f70bec17e8c250f3a308217ec7a30f6a30ca17dcc2b185e1e7c60f42f9857a16d44e142f79a620eb2169cfe922a207a2167c35704210aae04289d30b92275a14cc3df17cd0a161e891268503102487742698e4a1b9c3e08766845f2584ae98dfa8423139489c42039ff212342488c1683df1bf437d8bdc83931f0c13f417b896e10849834153849644cc456412587be0f4c2da40f7889611248de40e58b9207241a140ad895613aa055c80f014100661bd8281072a02b43e686cf0a22066c278834b069a267c25b81a9050a06941878347040603940638019015603dc0928a31147213240a994db0f5628dc0749285145d049608f8153024a29fc2648a82824b047c0a980ff0e321c8454784970a6a37b207bca55145603fc3a240ab81c202ac24b80f7023e054c6f685371bc903de2438b6881572dac635811f01f61f2200cc7cd015a1cbcaf286cf0a2206a40d2828106960bec1bd87cd015a1cbc3c5865f0d9e14440d481a505020d2c00c8b3f143e121c59a4019850a0dac140834b0f9a02b4367851106f61cbc3c5865f0aea13c41ca81a903360a1c0d2834d061e0d1c0fa80f703de286c5128a131246286437180ff04221fdc3f6885d10aa21a441a829918ba05ec23f81b1007a02ac9fe808f024a50b400c421186f61f340d2828106960d1c50982d304220bf20f7c8c101ce07bc5988b2d09124a145a141ef890e12442dc8b2b0dd62ce2072c20301861c141bd8281072a02b41f787cd0d9e1444397878b0cbe1454320819b2bca08bc278834b069a267c25b849d07ea06a414281a5061e0d1c11f867f019e096c12a95c7098e10dc0f780f705f20bdc2ba808f024a0bec0728afd16a62cfc50f82d10dc609a4248885516a20a642f085ed1692071c56340e58b760a1c0fa80e51426286407f821110ca233c4768a1d0bc6285a108c2d3059e288c2f68a0c81cb07d42dd80e510ce2322072c0fb03ea0a1c16882ab146621744218855119e20d42d0859f11da05ec1ce86b500b20a6407287d5022a084217dcae91422121c57341ef8aea0a1c2b9836d05f62b8c5088aef15d60b4407d8c5d10d621740f78221147d0bee2b985750b760bec5128a13143e286462e81f501fe21ac43788cb0bc223b450e42fb8b76154457e886705f515d637f87011669154616880fb06da16ec14382fb16a62cfc2488c5d16a221ac2f6855110b90bee07d836d050e07d451987ed119e21a42cf86b705f515ce1438aab14162ac45538aa5156a1c0407e82d103ea0daca0c9004886f10dc0a18f14886f047c295839d07fe15cc0a184371e4915ce48388971f3a482c0a18e4e8a57050c7844515a38a0f32263ce811cfe39cc04883ff073a01547418e890a6e17fc9294437a4124f1a101c37b0f9a02b4397878b0d9e14440d481a508761a7c10142fd9fb2288a101cfd914d503de5568aab090e282a056c0ad205e15ca056c7cd05020dec1a3834b069a066c1018515072a069407b822f019e10dc17e94bd015a249217ed63b254108be3e6837b0e0a030c03286632759080e12d80cb11e61aba056c515050a047c07b857506f61f34140830f06720d2c1a6819b026e0e540d481a502a6131c2648203015a08bc38d871901f64a1453e422f8e0a030c3c6878b0cba198c032851b019e56b42628bd0815b1f340cd828106960ce409b85750a2a0a1408f815309920dec0d2834d068e02b455080e118e502b62ba851503360a041a58339026e0a1408f8153099203dc1ca81a906f61f340d2834d061e0d1c38280c30922296c11780ad0d7a1e2c331869f00ca033a117c11f1d49080e295822f14de37b207bc5150aea1f34140833906960d34142819b026e06a40d280cd018e03dc9ca865f09d6272c7ec82fd023e054c264822f13fa269c0fa8202845f14ac2948ea08407047c0a984c9140a3f5449d4153892e379a07bc0c70502033428a8575050a066c0d481a501ed02b62dd82d30dbe12440568a3909921eac11793e50e1902b62dd84910e0a030c08f80e902a62f4c0568a7d0e361e343c586630d2e215c857851a82a721ac43688fb105e480c24b853502a503de1bd87cd068e0c3c1a6839501ee0d2c1ca834d06f61f348d487050186017c357866310ae1b94164820304c11b9637287851af6162ca3e46e58e0a1e349bb86d681ef16ec38286c10db21af43c6878b09e2190432f86630d2e3e0c28d941320f203dc3728749106212443a2ca2b0e8a296a418cc730e8a2dc23a4c0c31fa617ac96d46e581c21d24418836b0dca07d416982cf118e047c38c81770d6e489c41a48c7946e3f4c513483194521d1452847c98e42026a3a4ca9b146a1d163908719823e026a372c36b050e1bfc0fa87f70e3114562ba837b0f9a)))) (q (q (ReplayFast.packedGroup 6 0x4d4a550c0b507552a6e48c959e9533095c9b5428184da18041404a978482443254ac25d0c7128e634b8fbb0aee28e2549c68f1f1921062ff824110812a360fe867c951333248b34a8782ba03648df4a8388c616249aa41d1852e00f40d88249073a226444b883b2412074443f81cb094612842b88a7fa8764b1a53ec0b509d129be900925512fd08ee15490fc813717fc04683ff073a10ac44c8897109248249648f9d10fe08ec251920b267603fc04d4a698ac64dfa533d6010761299644c88b10d69298e44b89e094c33f3c44b4a5d8c0a297252fc7410a6e4ebc99c4a5d8d3221ba52dcfbb088612b425791ef24292966aa289448bbb17743104a578e6a0c2a52ac3e707d927ee41d944493df3efca6748cfa4ae2196351915e90bb439c2118095075a0eac2c089fb118a4002420c8412acd110e3028fbb0d2e108c0499311088615dc2d1863722be4a3c85c4835a1be422236dc6910e7e4f5c483464f80a612ac43e853d0c9e44c2335c89703ea21fc37f8ffa8c9f05ac23380b120aa4ae22cfc7072975154e0a0812a84e3090451a4209811a00dc1ff839d1132225c7ce887f0f863e849058ffb25723ec4137864f04e203fc104888b0cd61b6a0fac08d006e014c1ff839d1132225c44d8f9d10fe1ff47d0920b1ff64ae403a81f506e203fc104885d10ca20d4467859f0aa6222c96484a502ed1fc612095668db7217425296188b3b225c44d887f0ffa30fa106c6db17aa0dc488a859d00a64a1c483889b0ffa227c3f886ff13de09cc106885100f24cb42e94a5386f61f1c94b4a5184da4c32527c0531f3a21fc989944d1ff529161ff82ea948712b42309366947f12ac9384a3984ba49e251bc03511bf14cc08a965a8fdb014c77189068e4349244d946e182a24322221c6050846025483f9170873f1d0c30e88d928cd07462ff81b1122e20ec424861f2ada0742103c04d080a023401b90c72b9e10b494d82070412226444b891710923e7405880fb06e21fb442e885104e606c412285ff257e187430d87210dc215a446f839f0fd2110c9044a3584da361c8864a338d8212f2518c1b903d528be0f381e503721be436b428babb6385a144c28905161f9a2d4c81d0b5128b68909048889f113422791b1196928ae37a90ae80b7016c0658f1680b7102c029839d006a034c02d8ebd0b1a09549aa800b08aa05044fbd563022a27da271c3d12b3216949d940f58cb20f8c96640ef89c613841b1400581ea00140774a29a3f24c4442d427f8f8209fa513d0bd2c761e3250fc3ff2681287601c8497014528663bf92d6942f30d43f249ef8d1e2f5477b930501fe27ba509ca130d0217ec7c98eb91a264d42509cec11e3600ec344922c9423104c1e783c72b7a0f124f7c37113dd283688f83ac94173cac1058ebc940f307460d85c11721281609a849693fb0e5c3f249d1849e002a4d4c3ff1e9a4c224d3c171225925860d1835c92bf3c9479186811e4d256e041822892ab0ad4160839a929b087c2fb4943856a0a924a0c7250dce453236ece8105ea3b422dfc6dd0b7e1c3249ec24700151306260888a924b3c64783859b1e39248e3428e02923b1c0c38287dc920739541368ed091f30acc161822891ef41e4085851e90d700f443548f387ea49f2434c25310d1215e15d885691db059450348cb8a7a312a2fad5710be92156030903e865b0cb462847a58f4a21520a1c143205520c601c8830919310546d748c785de3fda460c41722550d2e373834a9173113467d45af883616ba454c37b28b902ce01980b290df102cb13486d8072455a435c24d1f1d21a601c94ae90cf00e4a4448578566530242ac67f19f102d629e80b4908700ecaa0483184a652ca19bc37705be0cdc1cd482f85660e6a408c5eb1339203e1bc94e68fef069404347d586f209e23e9c38704fd1f361588fda8f930ab436187128f873e7443f94e08e9300cc40847458df20aa2398c70705820b1438290508df71d3c31d4295852a47a48664667884202542dbc4b50ccd1256122941c83c3092476841d783ae0784017438180c253aa163d1f509290a6602184b3209258cc1d54227ab9a4bda0e4cde502863852080c6910d163ce2078cb1f06220ca458a40c9834e0a4c08b81190086033403781010832107c82483ab01e2041c231844b018e036c0ac8183291e267ca32851d0e6207147d38381053215540e4807f29f637fc78c80c91e1904061498029022e010c82483ab01e2118c22584ab07f6036c830855702b23cea078c04320920eac37a844b08c90326064846108c64f3c936853f095603c4080841f0a364b0c0ca88a91641040623093cf020222a49e7853f033e2c82080c0990a7e55dc0ac8183291e267ca32851d0e620e0413f875b221247bc1328a6d180e30142428c0e81e30ffc7ad853f0da634346d1805924c6369c0ac8183291e471c4cf851d0e620e046ea827f0eb64424add8dc11d7e201c87040c988c2118c9e7926d1eb6044422a90bf075a412400f801d0062526cadc82270e8a3afc37d86d30202046c15a9659019237246d38dc51b46125c1ff80592b0d03260788e970192399a078c0f11ed239b40968eec81e303c4b154101a0921b4c2318461075a0074a4d85b724da008429f84ab058e040428e89f10ac21b5c392819f0b151b4e15d82ad023516de38385b70da6) (ReplayFast.packedGroup 6 0x356475d82070d22074602a910715f903de02c8ee28137037c02d81550152031c8498da91b6a08fc07b8d0300b6047432081f51b5606c40e8809a83eb14dc29481cd80aa441c6db40df81be07d40e692891e72011c7618b531db507d606f805b02aa07d40e642099d822ba479c41f5a12608fc054866b041258c475d41cd81be016c0aa80a9018e424c11f80f7962636f206fc05b02aa03dc0fa8047212608fc06f8f251d8200d438e86930b3a01544d991071e59037e02d91c11692002c02c808d07fe0e740e68ebb1d7a3abc0a780350a5226cc24f8859268e22642ce888b01be4c1411887e8839b01641ff80371f82082c38e93250ff216740e6887f085606c499d84f71da907d60638dbb00b60554849823f018e011c320808d07fe0e748e08b491a0636a46da8dab001636dc01e81b1052e053c4d9849f10b2226444b888b08be116441d887f0c0629fcab340f781ee07d4b188f2483eb011c320805b02aa47045a48a891e4635ac6b38ebf1e5607d44d940f780b6055402380c71b7636e43028b4901ed2a2630280f78d2e011c2c2887107621bc407b846494ff29fc0e54271a1ce15ec2c68d5a80b709c402d8b4e84e309c402d8b3f0126031c6d295db1d0a4ab45448e8b14de39ca544cd33146b00fc84f427180b62d3c02d8e89146a014c59f809302c646cc7378a891d0a4bec988800b1d1609c47394a89abb628d602d8b608c9f36ac6d485ff048a2a4a106c1b1236d016e59f80c7007e28d4049805b017a368469380532bb654c472c8a831cbd016e59f8163146a0ffc1ce8059212608fc544913d041a016c00593c50c9e267c465873900aa2cac34889f79ae635dc1038ec280b700d4069814100b64ab422a89f696571a1491b405b9e5e016c9448f2a841b28d489e8059007e2cfc04983ff073a08349e2864f0a7e4ab4584c4ab083e418484f464f9d7a30f476a420d946a0ecc544913d006a2cfc0b19093047e031c30883ff084e193c6b0805b1e56485434792230ac6083202dc1632126016c76a4a89967e058c849823f00b2031c01f8a35073a2c246de85fb12fe43e444c8db7122e2a22584c0c71a120164049839d1b5617fc87c8a831b6d193e0b180930c9d2a26669899e9507427c956464fa55a107c3278d05133d28d659f84270766031c0b180bd150616ec51a93c52366002c72e8ed90282034c17a8a8907c23cb45848ff3133d28d621383b3018e16ec90a856302c6424c11f80bd008e2db451a800b2b823b646dd8b2b1d812db621383b30b7648542b18da11c822cac7244a358282034c21383b3018e16ec90a886301262a2451a8dbb1d8235c479683e916da4ab251ac0d302822a240b19093018e024c51a8635133e3b52541cb3f017a011c0b180c710c6024c54191b31b7635c47998e5d1db200d42c681152bb60ec49cb8f2d16db427c79c4a83967e011c063808f073a2a0c00595c11db236ec76081b100a600d406987e72c5d2a0e05e80c7061e2dc459f80c710c601640698141150636ec760803516d92a0e069814115120c3c0b180c7012628d47578d411dae3b5414b8a831cea14fc15480550a722be25b8cda11c922dac7204a3585ea05040698a8900b202a41878a3516d63af44cf93111fe609f49c78ec2946b36a46db8241146a4c446de4b6f8b360a0259fc0c7167d2db614b90cb022a428a59fcb3f1d062db40238b3f01a62dcc5b78db500a600d475d8b630016050412492231e4616345b883b096df0ffc1ce8db500a630f45b74b73967e3b4a3f7c7ef07d64e825b6cb3f1d062cfc7698b6d1e492dc6865811508aa42925b6cb3f16da2dbe05e8e5696d700d40298b6a96db011c5a48427076636d45b68ebb23060f848cd8a511e4d2db601a805916d7034c047839d03621fbc0058fbf05ea1fac12094f896d348246d54b67829e208a5b1c161276d2d860638da496a706c401e83ff00a6082c8dd8fb1039a09045a4800a96a31a3c3448f38967f031c59f8da52c622d3e05e8e3896930584aab46f78dee4d5259fc3ff14cb29941754b35807a3f42530ca65085920a653089b28fd70504069808f03620bd43f5882921e52a2602c8a88965f0ffca344b2b80a63f043fd883b1e512ad634c80548b47107c2db8ab50ed2168c9034b21ac4a36da48fc91f136516de20f85b6963f12d41fd4b139b5236846d58059146908260298a351da634fc69d820913c119ae6b98ec31e4e397c33589e09617056c00543559fce0d5257ed5db1e4128e621186050d2e3eec9748a3895f7366c6c68aaf812a4c4251cca390aee2aba57bd1a91b212bbe1ef83aa95db18148af44438c0a1a5c221842325d12bae11f932f13a12ba651a8ed895cf18ac90a93550c87161431386428d7302949104643a4ae15a615a82c50442499a135c9170c862124122918f24b64744b2f84a3094209ac2b485710d712b96083813a95c7226444b88491f3a4afc90582f329912b3613c8372958f004ca8741d187fe074499c4643849e190a380c6ff0e020ed255ec01f24352ad620f92af15692aee2d195a693f706c44fd87fa956b107c9748ab39f720fea558c08f245119662028658955f1d8c31b428180b20a02260c4c10c312ab644c89171ff92a9e33f8aa6955700ec1ff81b10486350c04f4aa98a5a2572553c41f07fe027c4ae88050a4a595a552c6910a6e)) (q (ReplayFast.packedGroup 6 0x3af46d4805300663b7c04e853f2a62125c0a58ec12a06002a549ca7d108608341ff89f115263cac6dc92fb1d9a254a549c03b0b0a190c915823f049a090c00581650951190e2c2803f0cfe1a2c02a90ad29e6190c432420d94fa0834b118da8841b29f401d8901047e094412682430016059454984a92c460832254c03f29d212a4550cd4124ad2a4eb118dba94fb29f45498ebf23523b0401c92831d5d2a4e01d8a9304a209340058aa11e564bec7994aa182ca00fc8d48f2d1ae214fc73b4a93813e203440388db15260304add8e5a952746a49bd856329460304add8e5c94fb29f4b128a898182390253ec03b120209441218ed723525894419c0c11cb9114e2cb83ff0a6610ac44b839d28862cba0bbc6f908c9026e0bb809b1066114c0608095007e016c53e89f114724c446dc96231e5527c602d89f11b7529f601d825112a648b448086911b6e29d6a31805488a720cc0608453123f1fd4791445380760ffc2298db50a66257411f825124c236ea229c953047e09442294833807e016c75f8d390fea3aec4198a4f1b52010c1ef891e949f016c4f8c32512a5026e0bb809b07fe0ecc7208e5b007627c44a9890112ba368472c85390a66010c1ef80551542395a4f8c23f04a2498472e491f884602541d583ad08c615e46a9490187fe2aa20bbc09b0766016c01f8dd71bde345c04a80c11b22014c01b88df1bf62cbc6fe84ab0a7e427c0e684e902ee377a419c61110c628e235bc46721d905de0b28b6b1be1026e04d817700b20ffc35b8f332c4a1814795912324c63a1a35bcebf00760944b12922d154e3caa0bbc09b00b637fa058cf971d0d026e058809b10660ecc8d4804307be4dec1d5817710c65894796841f0956118435b417787be010c1d5937b2c4a00fc23083b302ee12ac20f86b78a7e418486f87851f9a1adc28c4177807e15e42c4805907fe3af46b2803b04a2437c7b1895d24c652c42928e8500aa05640bb4833813620cc058488f82b2469a419c3df00860eac230937b0b1246a402d9625007e345c6fe9659200609844c546db8956107c29f89a888a7090c9308ed887770b6471640b18db63c8c36d8453013601641ff91a9007e357c7928ebb04a200ec94688051f3a21fc7d6920b04ce05acb1294b11e42015420f869d0efe24041b980b10b320eec29147f38c0a1fca36dc7f508a7026c02c805b07fe00fc6ff8dfb1a2e46a470096251bfa107c29989e11132227c44b891711763e7443f8fad24164b1c133816b0b32444c70280550d221b6c33e84530f0a02c40d38f4c8db717e4192861c88a721fc96385992676119c20f83df23524f6433e87710f0a1ef405884891e9a114c9988a7489fb087c55e445387be4e4c86f85e5157a114a058c4b321be4dea04dc427229e016e06380bd0136016c36d80b1084e0ecc6d08e5f09fa014ca988e5c8db7031c04d805b01621b6a335c4230cd6217236dc093076602f46d081cd2bb63962335c27107c102c6335809b00b602c405484270766031c27e466b818e026c02d815d016246cc25884270766011c84995c92b82118c00591a70552015433585bb0d26089490a899d07c218c431a8ac118c60ccc660466b813602c4308805b2382057425886db008e570430291b300b202341ce866b0cfe20cc79580df1b6e21c486591bd0ff6034459a48338136016c0ae80b10962469c02a80472b8246ccae48463055205f41d980af001614c4419829708d6576c6328db909c221c242cc02d157520ceaed8da88db73b54aed8daa8cd7026c0ae84b1234e015402395c12366572423182a900164704302861128d63cac06f869710e20a5c29c84e118d1180ea358ed489fb12c40ae80472b82424c8d9955d01262b9c1fd82090849074629e8a7c8163031c04d805b02ba0ecc05893c5041203fc1d9809b00b605749e28209212608fc0e8800b285e2c8404d815d09621b6c02a854b09d61ce45958441abb63cba104d5b90a7e060c95881072c51074604d805b01260ecc0e68b210136016c0ae93c500b212c41ff8035219604543fc912d2b9e05ac33f8137205a293a0bbc74d09d502c604d805b02ba424c11f805901620824058809b00b6024c1d981cd01ff36ecaed8f2c8163026c02d815d0962424c11f8059011a047425f83ff073a074412f88ed285e0154348929b085a226444b891711163e7443f861d01624cec38f837109fa03fc220888f106605da0e8c09b00b60574258909300b2024c1ff83b304be23b40e680550d2210b444d87fd2c4a432c6db41cdab724a4429f8183020e27c204dc1d1167e073404d815523663c920e8c0bd039a395c0638b3f02aa073404d8b63212608fc30185ff14de36d4793800b0db60742301c1cd1da51676883805489ef036409d41cd818e073222fc49f0a524ebc97a420d9b7616146dc41cd813602f45b181cd00162d9c6d041cd80b6055404d91b3039a58c46dd41cd811a016c04d8b6307fe002cb188dab14de29642ff8dbd0d22247c0e6409b813602f472b809b017a031c1068da1008e39745a4845996ce002a106c0c7017a368402d80bd02aa424c11f8e41073a014c01b84591cb2060c9588c431c920bcc06880910419116605e83ff073a423c4d941f5a3823c8206fcec123823af204dc09b01be07d4b188231922a3c9a0fac05b0136037c32096311aba) (q (ReplayFast.packedGroup 6 0xecc4fa86111bfe0e345ea868f1dee4c1450f8533113e05ac23392d704ce166445d85230ee21dfc02a8e05231527d602d83ff14823802467c3e12306366a36dc05b1bae03046c8456b8a5252e22b2c4a528bd0eee02d8e030776159402d86ff1bae29bc6f845658182016c37f95331b2113ee0ab8301026d114e2309154877715ac1dd84530aca016c57b44538776016c6eb8d7d1bfd0eee02d83ff0776014c22984fb2c4638bc7ad84672bb24ae227dc4530db60eec04d96230b0e1844431805b21ce455427d89f508661a2c68b88cf00a927d623080950c22218c292853913ea10840c484ab14260feca32919e93eb347c4678e3091bf007c99f44538776014c02d83ff08a6237c71344538776114c02d83ff0fda1a2c6fd8dfd00aa10840c482eb0a8a37c444c8897231e21fc24e89f49427182458f46078c0e5102229c05b08a637ea36dc3bb00de188e1d9809b084e43722b5c05b1c050eee060805b1b21037e22684748137026c06f805b1bdd026e2b5806f084e016c8a7809b0ad646ec3fe889b143201bc1d984270b760ffc17587f910fe23ac31192b908ce4dd42cc924b0416014c06f805b044a033c36d83bb1eb6389236dc4270b760f844bb8a130db5286634990689427181421380cf08461a6450c86728db738c49888e288c47026c2b591bb07fe1fe443f92b908ce1ff444d83e901be016c6ee88eb05d638bc7ad8e268ad715ac509862307fe037c02d86db148358946fe91c114ca377a509c09b0c460ffc299842b112e21fc06f805b15121b6e06f805b1bae030402d80df1b21188e2b580df013616ec02d842707661b6c6ca83e10c46284c6ce8a411b2e4c4452e801d1b3e24cc38589d6948358943114a1381be026c02d859b0d120a046c746238db60ecc213809b0b760f8406f805b0ad6365467f861110c636343118fbb15f612bc2568d9708ea14b42358ca909ae47bc1d44623812a1b6c1d98427013616ec1f080df00b615ac6ca8cff0c22218c6ce859b0d1246946cb842109560fec30392570b620ea43118cba8db715ac50986db01be016c6fd488f8eae2bb42a58a408db7184443180df0136016c36d867f0d121a4c68b8e0300aa29745768dfd0b1e15f489e8f63111e377a36dca4f00b251ac06f805b0db637f2527c043149d2a269d88e02949f0164a3580df013616ec02d8427149e1ac449980550a721c2c66f853f1bf9293e02c946b01be026c02d8e030a961d5c9d888811bfa206c97d9245015a002c22a813d02b200f414b80f301a6377a520c58f0afa0e8c9b84a1381be016c445490185ea261a445c0c11bad1c7e3448e028a47107c29183f50cf91bfe02d8e008dd321f451f816b08ce579c905456b81be026c02d8e010d1e0e342b683b99132245c68c8df081bf0ee405480df0acb109c037805b019d11a69ec962e8773026c06f8efb01be026c94486e91d860ee42348e41155e3aea234ca4f01bd0ee606f86e92c463af2104d2fb02b208221dbc3ff1026220444c91f6800f022c1ff839d0d1e0e3412585ff1132225c915888b122e2124091887f000e00047fe861b257e0ee41db871f0ad6159414386ff08d1037e374809b07fe284c02c8d7d2c4a24043088ec301be498c737490194265894374809b00b60ffc48083251d823af4347838d245602ac44c8007027a048c5718e6e94271ba45448da892033abc374c3b31202026c1ff820b23761fe441687fd113610ac213806f0b760f8443f92b926ea16642dd8225197a2adc3748bbf090e2902480c7f51202026c6da80c11cae01645558ed293a31d5c2a5940519e2496431d49019202026c509959b10c616ec4e8867f0d2601543ab8aed0a96163c2be8cf11ec6139c553c46123de1dec3ed87e115430e6438b49d1ab36218c1ff803b120e48ac44d823f049a090c453800b25f6274402c860293a3059497d87632b4201543858ed523862a8422a8d0913a12a8638591c30182115469389d09427240404d8a130d1236f40608e5f00b22aac76d4a138136566c43183ff007616ec21389072456226411f824d0486201c005809d027a2a8450986b095434f4c5508d3c94272a5424b49018136566c7928aa70d2601544808e5d00b22aac76c49018136566c5098f390076016ca31832512023cb2553c3ff0076016c192922a9427026c02d8427064a284a54ac54b2a052a4e0608e5e93a335bc27648df9dc60baa3f4c41f2cad190e25888ec88ff0a5c0a5800484d71fa406e80728477125c9a9420d8c0a2a5204dc05b013608346ff8def047637ec1358d91006e237a135c05b047637ec68a8d111bde380c1ce91a91c0214cca1b897f113209ac6f8423b80b6345c6f78e03007e08ec6c880532a663804321946b022a432c6fe87fb0ff21ff497d881b10fe226c00593e708660a5c23f8539000a015409e8e748477016c68b8e03007e46a49bd8e010ac6248c4bf80c11132375c48b8227294637f44e8853f02ca39da106c09b041a08ec4f8c7f51e4d08ee04d820d1d863cd411d8dbd12a6588c128824d1e5e27c453ed2fb001508ee761803b00b60ffc8d483df26f63ce42c4825112ba240429c8f2f00aa232c00582650475083653e820d0fea016c6da961b12a529f61068a7d0fea3aea53ec20d2a5200ec53e891fa352247a53ec05b07fe3c94299832512b9083653e820d1526) (ReplayFast.packedGroup 6 0x218c04d859322aa446c302805b24ba495c02a93f11af1016e04d915503e203dc0fa80b320ce08fc2c983ff01ba10b433f863f0de2446c304860508561494874805b084e0e342328447089610dc60088f31af507d604d83710b1a17bc0f880f7035a15d40fa8001020203fc02a895311960d9a2f7c9f10aeb0dc404d858d035a19fc8c180f703e200cc000842707663b7c08a895321d2596c11f814b0a724dac6f9875900a90dc60fa80f7071a0dc42ba80070296125c78084b111da17147be868b1efd17160f892890d263e022bdcb511e6515d61db895e871b0004311426b88a640f20fac863076e07c400080f70136109c1d9838d03ea0b6c2bd90e8835b03dc0f8803300a6026c024808b07fe0e74416890b085a48ac1028899113608fc0f387fd035a09aa1c6c863076e07c400080f70136109c1d9838d0aea15ee71f80491e4a39746b8866a8aeb48f4799438d884e50f21b8c7ed03e10b6e07b961d03e10a263028257223508b62a781aa83eb07c407b9261047e254a003c00703e3000416d81f105120dc40f8c2db045a07c400080f7013636ec1c689070cfe083c0fa905f100a1f0c6de438d81ee00e421383b30136000486e85932306226444b88071f3a417c04e920b047e07d424b816b258a083c2f7918485b708b40f8800105b60e34483869100aa1ba4590438d85b60dc600080f71132201c01c88ad1b550b6e116809b21ce000421383b310c60b6c483867f1a1236ec2c990dd08a618148b242db9132201c00080f70136109c1d98dbb0b264374aca905e851325fc6de422d845a00045228db4845b2264403800101ee016c01c9641013907c604d804900020ffc0f88807113210ac116838d12fe36e46de8d091b4200fc2c6857b084602542998db521ce356a116c0011b7608b404d800110c607c44038899120e19fc1ff859322aa342492b937d123d08b60008db507fe1f5c0f8420f8b2627d20f8c1f101ee417c000948101ed07c607b800103e2417c0fac93d1b5507c60008dbb0aea218c00080f70136016c1d982570b26460c21384972c82439c86e845313ea40f42f7918528b63402059c0f70066014c045809b037e0ffc1ce88051012201c43f82890ffa2264380937520ba10b42e280b281bb03dc83390e90066014c045809b037e0ffc1ce889711363e7443f82890ffa3e84905870120ba01cc0f880fb06e2083c16d885f2512214c139822d01ba1f9a0e6c8072a75001eb1680f68003026c4c8883303ea03dc01c814d092e052c0058001000e12c44769423140a092c02c809707663b5c3018d7d039a3b6a502d22d01ed001e07b83ff1e461a3cadb922a800303dc419814d03ea030472d8e49071a226440380f7000e22b40008b2e9067026c4c881f501ee0ffc4198059140a0e3401c809d1f3e201c0b587f52c4a52b4add8f231e56015443e8f34940b03dc8ed8898906707d42ba880711320e3450f4575a3b203da0fac09b132215d40fa8f331afa20ca4f8c0f70fea3c923f4c151001515d63f481f50c82218c07b809b084e164c8d485750296125c0058a950d6227d22bac09b22aa164c07b857526be35b433f868b13cb495c48fd15f00a91fa63f481f501ee46a40a68f231afa030472b47e983ea15d448f80f68aeb541c07b43b78fea03da0fac1f51e7215d40fa809b008203dc21383b7029a3c944c88f332c4a3cb437489330d66015438586930a7214fc66f43b78aea07d404d804101ee109c4f28f2513223cccb1283b71e5a1ba449986b300aa0d9c385869302ca2d521dbc0f707fe02840558805100e19fc44c83b726723cb429287e893cb03dc1ff894926be4aec29285290cfe20143f48f2c8aeb20cc0fac0f707fe0ecc532805903ea15d4b1292631e5e0824745457594ca07d44f880f683eb026c2c980f7140a07d41dd800b00aa052c07b83ff0a7225220faca0501ee002c2ba8151028a3a0cb1281f48aeb281400591a901ee0ffc2ba8f232c4a3b4c790824714ba132405545758c0a026c07b85750cfe446c11f89e5014115d6302809b22aa115407b83ff120e02ac44c823f1162446c2ba8ab4940b181404d85930082095c36d911b227619fc48388971f3a482c0b5809b22aa03dc2328449089629bc09e8a0494df4d7c07b4a65813629942c98a9301ee026c1ff860507761b6c02a800b0a722602532c0f701821fd472b4a4f8c6e18f433f823f0155290624b8948946f11942248fba943f030472d49f58ec641ba467c095009219aa36dc25729d1148e30286990ce50eee34c8aec81ef148c1dd805b07fe1b6c46789f52c4a03dca568dfd0dd201524fac42700b6233c03785230136439c1dd83b310c6345c700860508a627d486e49a9806a4c92467c6db0a460eec04d805b119e58946c88dfd1322107c255853f0dd2508c4d44909a1ce01241d8944121a1233e29183bb0766026c02d842710c6233c4c88e010db6016429183bb0136016c8c18d171bfe223c02a8a190d26225ca3589091bf9223e34c888e919f439c67f8d9b119e181422989f58af61a5c36b874f10e11b6e02d8dd70db60ecc2138523013601bc02483bb00b6025401f8d170cd51bfe3858cd48a47148c02d8a371bf5148e04d85230b1a016c9bd8d908a47148c04d83b3084e01bc1f0918300a6016c37f8dff1dc60e32291c05b0db637ec02c805b0776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ae295809b1e1114ae47a88a5111e24044fa8423012a1844431809b0a5614dc21180950c0a353c785805507f6214c12e92108a5700ec3088863013618146a78f0b07f634c48e0849d1cfe14acad7913f100e1ce444c88470c6d23d6452809b0a52100447a49f5813636c24f9c04d1f811c863908fc093e3100491249e1a3523c32447c0c1111d23d647a83f0934b23d46fb4985852e002a447c0c7111d114622884bd089a490a4afce6d1ec23a740b8948492a73b3475b490b84ba18fa447d1a91216223c1e9806108361d1c8298559211616bc6ba86e508c246c44a992fb12be00fcad2495f8e9e181412e92990cbe1cdc4d68feb1f9a4f2a447c90b01363c1c6a78df70c22218c02191a9111e261497d8eb70ad60154786803b11ea257a4c2c04323521844431888f1bee217c75b8ecd134a4c4429f825d131e261429c9636934b00ec766856b00aa257c78649778a5a3e524afc6932455223e1dd8699111e152c3ab858f154e0eaa485c90b07a601843a390412116163c8f949539fe24b7411182b308ed24f6294849f21524bd248fcdd71bfa377c0698eb49217026c783890181363c2404d89011d6e37dc8e0803b1ca639fc54d89e092032404452490793f23c2a480c09b1d6e026c2b5803b134a026c47ac2431d9d229604d8df6886f181497483fb1a6210da414c149105121ae069886a8ad710042028e6488b72264458856a886f12cc21b83b088af116c22b486ba92e1ad242fc2a90df2163c99e45a9852e438443585a9101121663388475095a13b2429c6990eb239ea419c267293a1472267d25f099d015e0a480568fdf095c98f47e78d2e18140ac84b10fce21648de403d812200f23f5c2f529f24bfa3f3c15909621f9c31b403d807a06c417a82410fd6034c3f741f18292379204dc09b03e120b62db904b228920563da8b1c8137026c00086051bf2024c9488f17018e576c6d947ed84b64f4a3f3c75d0e9e53748de46db80724eea234c05908d112662b183ba88f745f451c409b813607c4000860508f63ae406085931caa3b4436d8ef90072052c12380a3100a3e7443f87ed24164334233816b21a63c5a23dc001013646a478c81f100860ecc0df87e71e2e11ac3f68805114a2054258815902fa469c23d805512661c2c29784990926038c59c48158076000424b870101451fb643f933b0dd11f9e04c86052522501c97d91231fd63be47408ed104ba5034480466b848e3b42119d30113ad026e335809b000236cc1d9860521ba3ae411281ad04661fe443f83e111d625dc9488f168faf051c6a3466b800236cc0f880530002181434b88710ec63be4930823f029619ac86544fd831623d20f8c0011e2a07c404d800109fa46a4afe8db289fb07c404d86970c0a00040a692bb101622d472a8095084621c41fd8739093a4202145d41b09fa04ea0f8c0011e2a1f9c04d86970c0a00040f8828b012636cc3eb8d812bb63c5a145c6970c0a00046c9828b1bca034c8978e17083e3c0c9ec8818851700046c991c1051507c606381f08fcf07c400080bd1ca91f5e2c2935508921614438936326a91f161fd887113e64552234c81522cd026e04d80011e2908ce0008f19237636ca04dc09b08d2102c0468001073a4aec4028f9d1f4208cc3e28e8084673e6425290f510c208cc76847c5a3821f0ea858f1688d3000478c803f01360164000839d1aae11a4049804716923be40638db3006a1f0c0aa8e81094a44bc78b8ed1083e34c43f581df04b23ae23e1c0011b6600d48d990931d7206b411f8ed113f646ea380c2431da1077e302913b0c7218f434c81de8137000404d92bb10121ff4380926b1b651c0600086e98182395216dc60505b63eea335d0c30ab9180e56a81a117f107ee0fd950c88a312f47898451005d11a6302809b00b207c420b869b0c0611a46c84623851244e48aa460986ae521a301c0cd03e1143e2878a268bdf1f1494b45c58ee245fa2ced60b0ced15d625c837126aa10de9b18636876f4abc5198768871b413c13c851d057e02ba1b8c09723e20fea1a1c1e903fa2eca0fac1f526a90d065648ac50b922b2a0efd2af0ed106b60d68db2831b114406d4025a3821e340c681df004a04ca16dc59322aa07d64f9863683e300046fc41ad9e32082c75c40ff855a0ae411494e481ef3eec333834281bb58049aa409b8002026c72a80cb1bad026e062809a81670af480c89c28137000405e8df880b701248aa8605227628da000c0b300b6026c000858d035a1a1407b81f100663b7c4568eda8167016c04d80010b1a06b4348804901660ec407b81f100660ecc02a80b51dbe588c003c8ad1da9000605980f703e2016c30880330136012400083ff084e0ecc003814b092e002c25888ed07c2508c49986b3105a44549158cbf0496171c76b40b381ee07c402d83b705b656dc833405b87fe07c407b81f5016643a406e842b0a4a419c11f813d10c6026c02d837101fe16340a584971e0253d4258949502fa0d046b881ec81ff0dc402d83b307fe07c407b81f5016643a406e842b0a4a10b4431809b0092000421380ff0296125c78084b1292a49dc47683e10ea611842e283ad1b12442207fc05b07fe07c407b81f5016643a406e842d00023ccc34984970b3a03fa1b8c9f100b70ffc0f880f703ea02cc87480dd20ce10b433f823f027a) (ReplayFast.packedGroup 6 0x13c0f7c0471691072e02a870b1e45042620d86050d2e169cb04404f809e042404d888f1b610426027809b1e12027c308886303de1814049841f07f612cc24e85b723820834027809b03961a5c974904b0c6e168c3aa800b1ca6042473f41cb813e07bc3028093083e0fec25985b72382013c447809b0016011c30888630126353c8f781df047e0c2c0e541ef841a013c04d81ef1e121a5c04f809b0c0a161443893550e72115478581fb88b626ca0f7cf091e16394c02687211e19072e7848ecf1cfe0bd40a482251e1a082c55f80a51715042602a814914bd013e44781092382013c0058db51b4a21ac6d54109911e0834084804f001636d46d28da1105236da0dec0932362106c30290b70d2e07fa084c20d009e027c04991b10c22218c44784b900a2158447a8699044a229405cc5751b69014604991b1097212ec20d86050d2e169c97496092096014431b4075a05a4fbc18340518eaa06ec8b94025812646c425c84bb2802106c30290b70d2e169c825827724f218dc85c8307014a009404991b1014a1a6430286350eaa02e2027c09f012646c433a820d009e127420d861110c6223c3028731008e587c69882f726aa077c21b96010d3207bc92181bd00ea406c105800b10a6014402a4075a4861a6411f8093236212cc01b841b0c0a072c035827900ea147433e8109078207d606d950c80eb19fc20d865f079a012c03a87fd1136145c21941ef88360efc1de85112b3a07ec33e41cb8cfe00dc29284331132226c41d87fd00ea003c0c5c985039501ae0c587870a39014652f8e5a809f223c04f961f00d619fc34c81ef0cea024c8d88225009e01a42a7805083df214c3a04051ac3e07bc25e84770d7a3f9c02841ef8d82113422480518e222ef2027c88f013e19d4106804700d61a6433f961f044a024c8d884510d7a2edc3189093034635ec388841b076e1904228871b0e5e1cd4219889711363e743fe81f504163f04aaa8bab179e2f345e581ef009e014416e828706de1e543bb41f583ea15dc50541f597562f3c5e68bcb0f2a3bd2035c09f0cea08340238605012646c420d81f50b1e587c1bc806b0b3a0f044ed926e86f3106c228872f255e458c33c8279055e0de438b87dd0a9e33dc02a41ff8b4e211c0ff859c88a3106c2284741a036282c005874100a9211e20d85a721720f343978be88ceb223c4238697044a1a6433f809f012646c425c84b711ea18c4452935510a635ec2a7846508661be444d8ba10ffa19d247ac1552125229631893551af6153c23286f9014a2b0c59e81c715f1214e1058676908f027c30888630ac119de7918575829e002a2b0c41b0c0a4ba40498575236106ee20d85ad0ac206ec2ce420d817a027a05cc41b25d212ec3b49173120a16b42b088e30cee00b405c8132813f083475c820d01363c1cb09809e8fe71e4c2a74701847e55e46b744998dca3a0204fc20d1bf2223c10687011b66223c10681ad0076452404f423580ce45d2106c09b09323adc24c8def0932223c6d48499046a223c10680ce8d6f39bc99b8e40841b00cc37280952622083433f86990d6d08367dd84ad095e5004308886323de181410646b780aa3af4200853104751266447809b093236c444786b70932364235bc88f019e08d43728499111e0254a008fbb262212bc2568db70802184443191ef077601542988a4089331adc04d84991bed1ade11a861110c6223c35b8a39019d1ade44780cf111e08d424c86b7280218444318fbb095e12b4a7e8dff23de0eec02a88450aa11ade4298499046a02549888dfc8a57425c9248a18893308d424c861110c628e44294523822a4d0a24cc52b046a026c35b84010a463eec7868499047e394cad084c90e39148e30888631e1a126411f89531a9e148a35bc52b046a223c067809b012a4c44785452b911e14ac06745779d0e4cdc72d456f9dae090c55445678c0a1a5c97483fb270215dc1dd452b846a14ac20085668a471d8c6b74499841600dc9158523093213222b3cfbb095a12bc3088863280218142b38fbb095a12bca0080370c0a48ac33f856f041b18dc3b1820c8adf184443191ee8a5708d47dd84ad095e184443194010c0a14ac2b3c23f1d9a47bca74452b846a18444318a39012a4c4450591768a4745e48bd4235846a3aec11a87f51bdd08d644788f51b6a1adc11a840111ea00ec296961b12b908d647a852b046a0134291871d1f821fe47ce908504ce3c843f984c88a47584c791423591ea223c2918f21019e082c35b88f5007614ac20d8605012a5634133961b1aba3b4c833917b0362229440688051012003402780511f2220fc7df87fd0ade159c1fd81cb046a5554891849d05a23a0c2468487088a46d2291c52b0d6e23d44238f2111ea14ac28b841b0efe148c2d38f22908f240472b958d04ce211c76949019ede42dc13388471de123d63fa86b6914b090c01d809f101a3efc89483e512b9211e01d81b10486419c4ae88f510191ade6fd8847093e14a420088a50a56214c033841b111e26cc44b88a31202169c35b90b8920326cc44d87fd29fa425a423c52b10a62294423809508361814b0983fb1c5612dc0a18dea908f2294480884713651ade35b83cc93eb119c2804901914a37f48e081431bbd23d61f29134914b223c6c84853911e033a423c89b0ffa55823a0c74108bd)) (q (ReplayFast.packedGroup 6 0x181409880e50c66004c1bb810d0082086415281eb0056438c03080832116106c34c8025076e144c28481aa804b039434c81310836004c1bb810d04320184041837b0426030c8e080250459043634c841b019e3f7404a84511f7606ac0c4817f076d03961bb81310836004c072818d0432020c086832d073504360098219054a043400590b1052619da086c0130082106c9d180610c0a18e4009908b202e04347f9959d03b6255c1558ef5128d043600981d32116025c8e0810c831b04c41bb80e50026181406788f900ce063467e88e31fba4fcc0bf84b704590a4e2648c63064e3242072c3770262004cad5841b0c0a1d543a582930082018410c808304260a949d1908b08b22f5cace849901ca25041a587d10cf2413c0d540e58c0a106c3a58013008201d4030908b04261d543c992e92b56252c88e81db0dae11c47f2832b01c9126610c841b25d2504418286d708e23e2a22cc41b012e447422c42938262106c3028377002656ac0678cfd11f2019c4718293031b063488d40e595ea2c9c56a8b2501ca2ca20c6c095031a076a149c45902fe0a4c09943778262106c00983770d3218cc0f2901f255e116e00e802b03cd0dde009915d06ed116630292e90eaa1d2c8b9807529bd0dde0678131012a106c957860521c6004cad592e90c461d5496f8fc522a90cfe8c18012863b56740174131862e04c2012c18100490c5e8ae801286270c7400543038f6a1eec650413b88360cfc09d902d00ea19e41818278860b106c189941e8263004cad5841b0c0a033c04a8067280249ec061869908a245541fd899d1fce112436b86f9060a05a40d09153238204c43328376860b004c8aa927b0186033ca00841b0c0a02541fd84492b563f9c36b86f90d32267402481df08a20c140cd8fdd003213e483e88df0cc204cc5eb8bb5072638dc7bb87f51ed506360c68fba860b06ac0bf8bd7060a0c5a228c69900ce025420d8605273219841e6854f0a120fea21bceab086e33943db8c96886f1ec43d787a919290c5e00580f181e22bc4581831715e510d60678199283d10ce6118c210f5a2fea1e0c9d913da123c49843bf941e53bc56b4393968a52ac5af8b5a870f3be4782853907050dde1bb8d7b1e0a0e0e61893dd19ca1e6c64a437b8e124fb21bcc41b28021cc21bbcd7b04220c72194c9b50b9226da18ec31d1e6e321a18ec37706520c7463a437798ae0c5c62f4341a2c609e433c4311aae631c41888c8e86671f943bd9160866337848828e93028e3d0a0f8c1f11df10cb61c9945506f64862189c387070619e20a4cf0506260524714431382a2051475342df8de240520f8d4d703e23852106c33115c2300c56841ff8efe15143f141ef9c0e3f7c66f87a1192505260a48dec821304241a041cf9dfa3c1429881bd9682059e5a1879d168d042608485cf169504265aa85cb1699027e4ac894f0912248202bc14b029e38a2027c04f262e0cb4630831918f101463cb843511a21e943d48ca2809f0e241899316804b4c6c8e2908a8027013c04d8f07013e024c302841b2362004c98884ad004a1a5c2d390b9138601442b34025813e004c04991b1095e1814663802504b6059c3b194e900ae0c3402b82af06ee404c1b1405786c20d7c16f9012804b013c4478db300261814663804f1df2015c0098605013e083404991b1198e295c0278ef9009e027c009888f035a0894049931102c62afc012849880af0504740402585ea39340958eea8027027c04991b10836223c30280130d2e169c85c89c3004a096cada91450212590c287858303fe12cc89384650da6179c53c4025813e004c04991b1004a211c03381bc804b1a5c20d86050b4e270c04991b1096e12e4012805185760ae49934013911e013c6d9809f03de013c75c809f041a0ccc027888f035a089404991b10836295c00985b709661814398809f006e013c77c803f00a208fc02b92e50ff620ec7688037288d004e04f809323620ccc447820d009e06b41bc8563006e3be472a92e50ff6209c41d8013052e073a1bccbb7218a4d5202bc0a506f1004e00981b11dd239e402b8eea86f339ac71d8e8d1c990cce027888f035a0894106803f0c0a106c04f88f50e62024c8d884b9097612dc0278ef923de15849aa86990c6622946bd854f08ca2f3437c833317410576026840f25ca1c547d6404f81360de475b8379111e026c6d8804f013e05741bc809b077e18444318443006e024c988856b1e1639fc7298171022a44b21dfc605009e027c0ae86970fda1844431888f0b0a21c42b487e682bb0de404d8eb706f2223c04d8db10136027c027837901264c4401b83bf02ba3c34105856b1e1639fc76e8e5282bb026c1bc809f0126013c98883bf006e12c40ae8f0d04163c2c72992e50ffa469c44d855100a90efe04f804f111e0de430888630136353c52d4379813e013c1bc825b008e4cba1bcc20d013e024c8d88605009e1844431841b0e6212b42579311008e47bc1d883bb08c6137446284db1ec618dc2d695a7004e4b2c7c288b908ee28240d582b328aa19f21b7d3b9266d013e04f81ef009d0bde22e893c850f1d7c31e42778e6a0c1a028c093008e47bc0ef404f84ee013c4478da8804b009402881bc804b024c8d88067004a211a13bc04f08b23aea0ffc6050126107c1fd84b30d2e4ba4416404f813e) (q (ReplayFast.packedGroup 6 0x2d92035c2110c22026c01280270032004c302828900aa58348aa899d0de2012403584e509c208b403e82a5055e4a5c0f793a702960cb203ec3431e1901ae3b4854f1af61c940f7405d9ea23d2c0fd8f54804f218c6c14019804a18140da841f0112006434c877f101e0db497888fd0681006604481b5004a004c30283370082084431b863d04ae1f3401391550182107c0cd81a9003201f41c6851f0a3a19f41fb81072175009e01280130c0a084419b81b5011218f412b80c1083e1f3431b91c10082009c0e99083208a40c415f867d0b6a1b440d484fd00f607d2013c605004a004c1088337036a022431e82570182107c39887cd00821fdc011802700ba0fec69282c9096606a483c806a811306d420f80250c0a022434c877f06da18da044c33701820cdc0448083067d017e02f86d68113004c10886050c7a095c8aa899d066e06d4020809b004a268c087802b03d2450404f853f133e022409e8f4f1cd205dc709409f8026181431e82572382026c01289a3013e3d3c7348e13029205de2028a4e813f25cc044850d03462f5c04f410f8c0a18f412b91c122aa01044d1841f26220fec2598a5701ae043c0bb9344821f075c85d8bd702d203c45da8f3e81af05dc46f405f8432084ca158dbf00be3e6c23780d7021d06d60da86990c0a084431b41b5866e031c1898013077e095c0da84590c0a009404d845088b315fc2c88631210d0ff678385311e1506d600983bf04ae0c4c19b80250c0a01540da91550b26460c26583fc88a33c1ca18845887fb010417e807d01060fbc1fb84af11be1cc485d8908836b181404d8013004a0efc2c98257036a4e9c196814b07fa14bc7a443fd8ad6293a0dac3130c0a004c01283bf0b2618dc12b8337008245548c1846312661184040847507fa1c14331865f288211446a981a3036a027a1fec013004a4554302809b12e60e0c26b83fb07fa11667838df70016052c527445181120e0c3828f6313950c4e19b80c700260efc12b8211066e18148aa91830c6e020c408854f1af6015418981a1033600641c9845109960cce46f833288a33f9c27c444f9bee1fa4784431380260efc12b80550422181431b838301121c1442d865f1396510439784490dae1be41894435993a2c6c1918c76877f0844302863c877711541dbcf071bee241c78443878c0a07ac8228a8c86f3002c6fb82471d9d0dce3ea837286ef058c8d94337804a0f8419f433382662f5a196ce0f0a62382a193c0b3144e0db2182d01d0daa013a012c013004a0c1401f841b0b4e42e439286970c0a270c97485872b560c9c42b877f03da17cc8c386e7268a2e8c36b43278d2e106c30285a7138642e49748587216e56ac94b85ef0dda1f1ca388333043607b42388514860b009434b86050026161c31b42fd834239f2012c01322ba0092155c52f0a723c5a084c80f0681009600982fd0556096401283bb0c0a1b943088327055a0ae406188631a3a1f2411486371b0a125c18284df02110c16009825906090c9e00982fd0556009419390e70026096401295ab06590aae00980250c0a0c9cad5841b0c7218f4061916f012a0aaa193c2c1064d0cb67b183059f76033a17ec0130b220094ad582fd05820adc7b1830485fb004c2c880252b560c9c17e8304864f106c30282c5280209e497e43179caa3c5c6fc8e81081e410a143cc1514950096009915d0049021e20d806106f616bc7cd8086826326fc02a40f799be04c467040258026009412b95ab0c0a0a1c07b86390c7a030c3af8751062e0c9c23684b32486438c114845a862f181400982570c7a1d443af8639018656ac15a86d709660c1207bc2870026009418b92df01ed0c9e1bc86d681ef03dc0674317ab2e004a07bd40101ed0c0e17387ee85271ebc1814287850e004c01282570c0a084431e875105260c1630290e31f760aae04980ce850f004c01282572b56181404b91b106f212e425d92df22e64e6c1434293897a11248aa422d845a0a4c5aa87b916350a4e3dd8814845b2d0c5a087b71631077ea6d84971bd901166718ce10f36324a012c0130b2600940498013008a096420d81de8423164c009418d86563be209dc01f284100960098593004904c63ca8ce2821b42c477c405780ae3c12072c7f51bfd01d609a8137066e237a012c02500ea039418b819f0836004c30280cf086a06940d3819900ce41f43308665079a231c7fb915505c63fc47f3912322720c1c5eb80f1070d0396009915d24f6106c03a8013019e02540724075804a004cad5841b0c0a1a6497481a500ea1d543a589bb021a0104030807f010250cc0f493a321161b5c015844e821b01d43a587550836181434c92e9002656ac06792df034e066404a806720fa1b5c5df87e321c619bc22683cc80eb181497740258836004c098802502d2025c03a92af04224552072d2af0c4501d60128169012e068c0cb81a10262004cad586050d32529c3aa874b220e03940208061018201d4041911d211645cc4e4813a80eb56ac20d8605098645cc36b807509ed03960d181a10d32529c0cb8169002656ac30280cf060a527c96f8ba8804b04c420d801306ee039434c86331fde0434020821901060a949d181eb0cbe00b401592af2272009419d81a9033604cc5eb83bf00aa2c5c0c683192b522c043cf8b04831b3be429c8b22804b) (ReplayFast.packedGroup 6 0x44fa0e7c41d00ce1a2c298840d0ee6227c44b850511ca228c2cc8657079a0fac4fa41bd800236c207ed073085d01fe6fd822f123d01ee009805112ca033c3c791cd0f120af415786370d9a1cbc8a8822307f610941e992dd1f0a0f2a00cc01900a90096101828680330094acb80192366004c0b19011034209649c2903b02ce1c0c373807b24c90096012805480f7161c7e4405b80b62b745f5831b17e9016e02d832f063e316202dcb1106322bfa012c019004a1d743b180cf002640ec02d81bd043a020c03f807b0112073c19d81a90342066c4aa9083282e280c15f81d301fa076ca8480db089613a207ec63905f64994939844701f9074e009903b1406505c31a81d505f6567407e41cf802602240f841bd819e46a4012805b00321d743b1874f019e0104009903b037a0cec0d481a1033606943e689552072505c16981d31ec61b5c2748447011203f417d86351766002c0e7853912be38620e7cb4119060c6c63440fd855633445bf8ce315162d0464184ff01fa1c8c18f8718837b0064012805b002640ec0b384e122a9059e70381ef02ce1ee43d38cf482cf07bc7038c9f0f3e326a044c2c1058a3c6202dc0190ec6033c336805b043a405a02dc703019e010400c80130112161c02d81e90c5a00ac0dc827722e102263ae8710804b00940cd81a10352006419d80cf03ca022481c9403002640ec6bd8167066606f20b3d039002640ec31a903305f604ec394813302ce2f5cad481ce83cb033c0448019004a095c81c859303c9009600980192076009406780410032004c37382b50b0e087402d82571c4219b43b481e90e5200ac1fd827784ee109215ac64b003109de4128bec826f055c09b41f1992232fc3d08cc282cf06a40cd81a1026e07c4583806b82ce1ed43d18b5c804b35ec2a781ee803300649b582590f95006603580250026164c8aa802708c2439c31b91a1239a255400c4075862210d2035c2b500d60ad40128013289e06a4067819b03423f642c991830c6e020c1fa805500ea09da16dccbf19861e5466042c58d0e3c72160c4c90d163cd215ac2b500260b043c791cd0f120abc35e872f0e26004c212805512ca0fea160c02700310ad60128013056a46cc12c86450c7606840aa863f2896164400c830500150ad68ae80ce85135434017900f0e6d09de1c981f11bd20cc4298869301ed026e13b8feb012e0fea02fc78f0f120abc35e8712804f26748aa402584ae164c31f401980a20152009c05f084600640098605004a184404d8027012a1a5c97482890f890a961f79608853350942bd4289888611ea13cc4ad150d08a62048652843712ac14c42198e0a0b7a109c70914550846652801883fb106442b41f5a06e28a20e9c57f0c0d06de48e952a836b1844192417787ea3fd20a9c0192b8d04962ff8152821f0f4464c409f811a0f5a03ec3d32b890176162805c80bf0064009919b0f95017616082790b3d016e8c3884d0436079200cc6110136009401380130032016c34c875705b6004c302805b0d32164c8aa84550c22026c012802700321d5c024805f0f8e1ce4084841f00fa027c02e407d8026022403e409f869640e41a1405f8026027c02f40898106460a02fc09b004a1844013801900b6004c34c805f0eae0b6a02fc05f0026016c34c82110c22026c012802700321d643ab873900fa02248aa918308aa01740208bb30686580415282b10249022602d869900be07fa03ec6050026016c34c82112c1a033a02fc2110c22026c01280270032016c3ac8699002618143e0805f008201f4211867303fa19b40f4407d8026084402f80410c22026c01280270032016c3e086990eaa4f7c38b81e905620abc0fe8acc80bf184404d8025004e006402d87c10c0a004c34c82112c1a1d6406784230ce607f4336804903d1016e009805b00be01ae0d091b280bf016c308809b004a009c00c801322aa017c04a84231f764abc26d86230c660304087405f8026460c2c9804900b6184404d8025004e006403e805f0ec64c4481c81f500d5017e3028013083e1cc42c9804900b6184404d8025004e00640e9863302ee043c0db805f036901f600991830b260124308809b004a009c00c805b069602243b1903903ea0794319807c83eb1f34173895a8113026c01280132306164c8aa805b0c22009c00c81d30c66043c0db854f1af607d489c83790d961ca42da80830342066c03a808883eb18cc8c1859306060d244ad81e4821f164c024903903ca07ac173810f11f233f48e941d38c460a2436587250f9a16d41b941b58c66577481886c5203e0e1a02fc0410ebe1d441a483911462017a035c02b03d1016e0358611013600940138019002606d404a86672622188c319805a836b004c03591c122aa460c4ce80490422184404d8025004e00640da90dd0ec64c442708ff3010a074c319808302ed074e4df8f591d323b9c78282f5065106d6009806b083e026c0129183009208443088027003206d4319817701060cda0dac6050c461b2c39282f9068105de20f860503ca079c3798731005606e45098ab282931afc3658768821f0ad4162822880d7004c035809f804a460c04190dc80d70844308809b004a009c00c80130c0a01ac31981e522aa568c0fe810f013e0d548d9410f8e9e1d8c4a18908813f026c012801307764552044ca07262a)))) (q (q (ReplayFast.packedGroup 6 0x3e0c19fcdef04ca248c701824f067d0e361f18409200e002c1c6833b1b6910261f883e3200e16ec0058001071a3c241dd962101821a1475d8e57007625da1f8c3e300160fc46fd8dff0e861a3c0a7845e87e310040059007071a3c8c34796151b6a002c1c68f230d1e0004784900707a630321f1cdf9200e002c78a849f0a4e0c121ebc6810d8d0efe7c18dfe871b401c1c643bb9e463e0c793438d893e14a418243879bfe3e0c49142e58002002c784844f0e86117a0c9d2a70dd623b425783970eb6152c9e281630f020c341ae8eb105ca06ac38b819326060b0c827437393d608f21acd42b010d0d569ab880525c50d3e1928f94869705047e7434384c23e241af43419d62515a15cc407111901b615d82b900da3eba19fc999132a08f219dcd4b20cd09e6663860b083612c404993c521ce48146a982788007000c0049364866f4d5486b84ee86671d34884433195421f6a197c48919550cb61318c1e86530184225844710aa00ba18fca8121950c6e98583970a96529c07d4319872e0bfc3ad816527be515a189c4f310c244243098b32860b054418243118ce211d40c0933c860b4e7437042ff8a961d6c4fe41818d82583a09bc18105fe04da181c261132d06361ac818c85f7127c293874309990b160a585a8844717a49bd40079e2e3cb41118f2b0d1e01541628db7000e02f472c82f9880a01344b442e7928a3b52003cf2b1b6e1a3c6b2803f00aa37f4019959b1d7a001c79080fb0a963bf480390672456052c08a880d10120f9446d87fd103a4a0422a91fa800f36dc6fe8033287e22644038006858b3cb40638f2b0d1e359401f8dfd0182396420282c51d7a1fd479080fb05bf401c91242c5ab363caa160cd53057b42446b142239e2e3cb411180bd1cb2000478583d1008e031c6db83ab055e245479742239e2e3cb46fe82231bfa033c0008f0b07a23e0cb108f2f1d7a17ec3428251251a203446d861b0ac64122111cf2d00023c2c1e8934b00ce2244797841d1aca088c4218ebc856b4c2c4768397294e043a157c3d10b4e106caf982848547011c1e893bf1fae49bc9a5857904ef3f9c1094223abbe16342908447041f11dc15982bf030a01968ff80648407000478541f38aca47b426941e581e6478426941e38b4e18341e885af0b3903ee3ad90e700920e5c47692a70a9612bc2568f630fca44240dc93df1fc207a2035c76d12fa4392022d37327d500663c9804500d6004c81d81e300321dcc0d181a716b22a7c3f984e101c6333a00cc001008a01ac00c801301f61384aaf8f1081f71e4c2a7806b83c6004c3c98045207601ac00c4075821e557c20e95be80d7004c2988ce30ee601aa02fd3632abd006602287930032017c03a86350346424a03ac047076213842a7405f8032004c3c980452076078c02f8773034e2a7c160854e80bf00640008013008a017c03a84e10e8e3c4203ac7930a9e006202fc019033a00040098793008a033c04a854f0eba138426c871122aa0894788907d083a27043148f352bae2eca00cc0130a62078c02f87730eea1bf40008793008a40ec308886303ca07cc3ae80fb01820064388807481f71e4c32580fb19be059c2be81a51fba33645458bc90b9a04546ea41f3802614c40f180450f2640ec000805f0ee607943ba86fd0c22218c0a480fb01820064325807582ce06840d2929300e903ee3c9864b19be059c0cd81a50f9a3f745bf8a8b0b662f2407d82dd19b6171c0f985a11b1623320f2c7930ebe1c440b3834f0692069403acb4118d20384545404580ea21c40098793040616140f1861110c60114143854f0e06495c8aa935529e205944854045800221c42fc85310f26004c4f389eb008a03dc67193650ee60ba443883f505fa3d4c942955e80eb004c29881e303ca1dcc02f8001041e088c3c9801300ea0ad42a740758f260a1c3c78791239a513c32282af0c6e029415180750015088e3c980130fe60ad4143878f0f224734a278789057a0abc31b89650e5e45441518593034607c4276807b044601d420e83a329f63cfa12dc0011bee544c75b41e5802614c40f1820f03ca1e4c12d8093008e4e143f98163018e24cc0d48225050e1e3c3c891cd0f1207c415e86370d7a54f41549151074601d4a7d8f4484b7004c29881e3041e07940008793058a0a1c3c78791239a513c157863712ca0a8c2c981f1034601d403d841d1e81083e12d820f03c614c43c9801303ca059416282870f1e1e448e6944f055e18dc809835c84b7078c29887930026153c0f2c79319c2017c13b87951fb2337a0f1c79300260224345820300d714c420081e504b6002c39c91a91b7a00040f18f111e4e587caaf8e0308aa13842728115029601aa12dc7390ec63c9c0f1c0011e22587cac08e030062078a0f2c5850c7e096c0f2961f2aa2097212dc23f04b62a6470183f11d850b4e2c786368547164c15142c58f26004c4ce8fc9249a246c3888933267a580c1d482b305621b0400d83e108ee553c1e6405f8f26338ca27903b00bd0b063ae84e10e22333c2478cf4856b267492681a329e10a1e0d4805084ef1e4c022805f80be10da101d1cd207621c2035c793168201ac59686c9143507c68e687890e5e0fea0f7c23f0c7507960008f10839f10740338773080214c444b81cf0a0a228c133859920fa141c1e641d387c6) (ReplayFast.packedGroup 6 0x3c5c78a8f19037a053422e91971e0d06f602191a907a61d1c82080610b1e1194223832907e60f1a0ddd13714ce16c20b9c46b0b2e05ca0c9c46b0ce232aa0b9c39d093e4d949648881117a0ed4323850082bb17e40f7412b9caa05c47404113a43a0282003c00700aa005c07d8f1b007e044c0638dbb017a3974026812b06de3a22095c0c71b7602f40008f0f1cba152c0498d71096249d42308463006a04549028f39272e3b62089cf1b1e4a031c6dd80bd2c62397207dc01700aa001c08980fd1e3600fc2968e01080203ec4c0800a8227005c78d80071e4a14a424f92d31c0103f678d80b980023c3a00bc0fd007e01540038017017202f40ae811302e6152c200852d0856226444d89170ffa064c0958b4f1cbe023c253833282571004095419382c6424c11f8f870e7252949a68e5e82e708c472b411382260574049841b02e6152c02e81bb072e1d6c95382ff1f0e1f8423181931aa506ee0b19093047e017420d84010126097caa890e704f214b42158899112e245c7ce85770d1e0c6419b83a308c2354c84881ba82e7100472b812b8a5a04aa0aec113018e36d4296854b02c602f48498da1047e02340ae8dbd270e0ccc44c849d122e334c275415d8a96031c29684010856226444b891702ba2d8c15a864f1b71057606380bd1b42058c8498d090016097c13c834b1b49044e06380bd037a10040008e530a5a10ac9738ee28173001c07e8055002e057405e80b90a52127c200817307a255447eb926f0ac6115415781fb0e86002c0b08397212609f4a17823f2cbe397c6b98d771db63b0c175808d036200dc44b886124264d1c4d08113137906ce4d98899122e22c4294849f09a207ec09e845521264d5411f90d482e7005c4d98899116202f4294849f02e61a3c127800b0e8606cc268823f07b9093e5b1963103c739244868e408367245c45887430bba0bea0b9d6311cb502e60638d031a0e14a424f84011b42023405c8dbd0d0a0ccc11e93870022225c0d4819d034e3e744e2896f126e3eb40b982d705a902e606389b3113202e41e882af24dd02e648b88b11b7202e40d7cb630c9d02e6294849f097e002c3a180b909a1057600b815d017a05d600096311ca5057600b8001018e36c2095d5d10855027e0008eb6802f031c6d980bd0256005c72a823f04aa103c0268eb91da2027c78e815d2bb63c1a0aeceb91da206c472a8d57007e106c0f18eb91b663c640d6856d2425027e4818fb4802f031c6d98d57007e02f472a808d081e013400b812b047e027caed8f07006a432c08a87f9225a3e740b88fad1d02240c13c8f1c825702f472a8db3212623d409e812b1d01027e78a809f1e0e554478c8ed10a4e002c3a1849f0bfe117417d83ed24d222dc459800911b61ff48878944813f514c78f4017818e02f472a800b008e005c78a81632951005e6d98eb9006e093c3a195db1e0e027c78c81ad002e15b424a409f87a23f5c937856308aa0abc1f685fb1e39005e24f8db31d7200dc127804d081e35446aa8f19035a15b47e0815d264a484c3fd87f9100605d400b81af036622c404f87d904e60bec2fe845710a10fb63a18fff05f50eee1f68ed086e736f47b98db886671a141b943198d1e32ba07ec333000e100407e803f00aa0eec22183190a5a033c07d83131bf610a424f889908b23644189934e88b3100400894608633110c07e803f00aa116407dc75b072e152c48e82b501f60c6222cc3bb0666001c20095d51b6a00cc29695b712b9000e9908899100e36ac2ff800311591146adb956888870ccc21a83bb000e0ccc20080011b6214b4019947b12b90eee0038333080203f401f80550776110c2128dfb093e14a40608dd7011a0f4c1c389d52852494a1c3c68f070d110e003805501fa0ccc1dd8435800237da1ddc03f0776109695382ff0dd60e5c3ad891d02ca152c73b8f87279e3a3a204c2512a41101e0a690aa87e3566c75b43bb81820f8ca858e57007214b41f885bb2c420eec75d868504a23e521f8cf230d1e56dc7ca43e380023c2422e83b68677542c78a433381fa0154003833b1bf236cc01983331e2a1d6c2a592a708aa52547408497022a0cfe06991ae867703f402a8007072e355c01f83331e2a1d6c2a58165254e0bfc73b84631f0e2efc7474333893e37e429392d2865b0fbc47640fd80aa03f400343138d1e248c7b98dfe81fb0ccc19f8313001603f498e80011bee152c296832d1bfe55441e89606865b152c347832c81fb152c803833b01fa55441e882650a5a301a07ed007080214b407e868f20b636e207ed00701f90cee8038001067636c2199c313067e002c01f8001066637dc29685590e8e410423084630ac64c740008df71a2e152cb2f8e03240a098c4c7438da0820f4c02195b1145a0fcc2aa905286671004005852d13010c4e19f8df90626152c803800b1b66419c404881d0ffa20347df814b022a432c8fd800f08aa49dc74087eb1da10c4e6fc900700160c4c2a58d57007e03043a390411caa11542308563007246ac1628e811d720ccc7c343138dd23c1c2358407073a152c6fc90070116355c005803f06aa0164740815924ee3e1c23086710e9a00e40a5905f16622cdc56c8f9f100a0c4c132433f87c60fc41c68dfb081214a424f800b000237dc0678f732aa20cfa204c529093e002c0008df72c42)) (q (ReplayFast.packedGroup 6 0x326c3678cf4832701143c9825b0a2e1a4404f8193000208dc39e81cb1e120f4c1118cae846f096c02287930a2e1a4404f819304de0f4c11b864b04e657ac6ff42738d2257ac07a8f22846f0f4c0308ce1034e08da137c0010d2237dc7868a19155a3b3a11bd2dd040608da12dc0450f26027c0c98df91e2a3c6439e85350d1a1c2c0a6825581e6192c66f81a316a908765e0821c846f1e4c2a78287083214341e34223997e069c10ec20325b9064e1ef821d0b1a442c2fb91870d92472204fc0c7013d03be1cf88d907d64ebc214409f808a03bc3488223013e064c0608dd7080a41042b185391bde1a441dc842e832714e402187931bee095429f8dfd25ae064c1ef82371bfd09560218793195e0f7c6ff89332a2d027e02280ef013e030412a8e41007206d4a584255a082158c348928d101a201c46d889926de10c2111c04501de1e4c111851704aa37ec0608dd7080a37bc348842f1132245c0da873d0d2223543108e030ada0efa12ac0ef008a1e4c28b80c10d22095475d86591c810956060869104a200ec7ca8e570e7a00ec128928d20ca4b02111c0ef086a027e077809f01de011410bc7930a2e1a44128803b1f2a00040608e5281df011475c8df904a203bc1e9815d06064124ad885631f06280478e415d8d061a340ae8f1c81df37e475c803b1aae00fc02180450f263c1c12a82230d061a3478e8f1907be03049bd85790756158c37a8f6308aa118436b82c51df205943b08e77133e03bc2928f17042e11ac18b94f506023e6c0ce828a844709547838df91d72094402180450f26096c1ef8f1912661c2c1118c2b074609940b2916d1e2e0c4405f425b9bf23ae494682551d7237e401d90490ac6010c1d58455058a3be40b28f0704a201143c9880d100a236c451936f0c42186c39c83eb133e03bc42c8f17055611ac280879519a909566fc8eb91e2a011429a873d251a202c45a814d21ed08de49983110dfd064e0c983aa84471c2c2b68cee81df059402187031266461c94282ad072a39dc13080ee8407010c101421f8a721c2c3df8a1882e7053439e90ff10ce202c1f594c682bb3e0c78c40f396ae068c6704045818e0112064c3970015011602a80f3019205cc21a80f3008a0324009861110c605cc0008f1113c24a2c44c88070fea3c2497d89d1001608fc36d40c981e601140608055007e032472e8d7100023c3c030841907a6414c111821b078e3ce43c18473279a087c14c909b18810326079804500aa00fc000815d1a2e37dc1c380610832010c1e990530446086c1e3878308e6087c9d489d3005e032455e85db2091057601f8055018208c4030841906f60f4c829822304360f1c3c18473043e50940ae8e5f1cb600e407a84031156395c9158e410636401a0aec231083200fc030837b04460f4c1e3847320a6086c3c1821f284a010c01c89d310e605741279006846300040608e5304623c4411b8ece8463010c00080c11ca6101401c9107092e39fc04e880b100e22d444c86b521323c2478680b515dd03d622e853301e9087e2d5821f1f364b720dbc183291905be1368df082db0e541c882c882bb0f1c9d4831c81e7031c02280f300aa00fc6ab854502ba49143ab91a908c6118492b915f0afa47bc0db877d066105760098f1d018239542088df91e2a46a478c81131df21d641278e81037a3c1c1ce93b11102201c558815d21fd044e8d48f191e2a004c78e80c11caa06f478393b11102201c33590fe81e7011402a8df901e6053478a814b11963be2079c04500aa37e478d811301e6232c0608e551e3a10442fd900700723b444818bc281e7030472a8f1d1e3635446aa8f150462018420c825508ba0f4c12783c71d02119c06984a5007210442fd808b25762014404880b1f3a2f944308445103a22d40b7816d0742004407980ed09a63eb416886e30e7609bc7d5425588323c6c78e85fb1aae00fc77c90070e8600e422e86db07ae20344058f1911b622d41ec83810c3e134c9d184730ac612742d5878305921c3c4a642319e2a030472a8f1d082217ec0458f07073a0164118803908ba093c74084a51562034c4308881103222bc267424f8a8a29ec0c1948d01020322118cf151e3a3be4803874300721b6c1eb880d10163c6446d88b507be55ba0f9c743073a12945588861110222bc0f941139aae00fc11182311e2a21f40b58df91e36030472a8f07016a4a9c80381128463355c01f8231044715141e982230b5e3e6c10d84fc8463441c74084a51bf208c41cb91030e7211741b5423181823954783840b073a441c7408f1b07763be2111cf830efe01842a283d325ba422c2d792a908e63f92101c223255507ee1de8672808b031c0038045037a08c402a404583f6011400391a9002637fc7018dfd28b237da0fdc0451bf105ce11881bc808b001c308804510c605cc02a854b0eae10944e88cf103f505ce02280072352004c0de88c30406022c0b9824f1e123c4424f8d37214e101a127d4591e4e14b4235845d093e101c0a688af11662e3443f88a7076a170c24941ef934a096a0b9cf351e463c342968172808b001c0f78055007e355c01c854b0eae10944e880451f0e3be411f845524ae3a0424b915f01a6164c75c8297235908c62ac91a90a961d5c8d382fd033e3f8c96e41fb808a495caba915e83df001c8d480131e3a) (q (ReplayFast.packedGroup 6 0x422c4e480430326021a04fc013071a020c0008f0d07e23c3a045c3970115020e0638df90106006401380291e0e02e404f80290032009c0418f0701723c5406180ab00821f0a05cc55911d902ae0418f0700260e32043cd7f010d022e0b2875b0a963e1c0554083818e37e4060808b073a0ecc0148019004e19fc04180b91caa3c5c740840b11963c5425280e11e3a249448191011da1038601488cb1e2a004c78d840b073a051c25280391da2483440289de8173020c00c80270052093c78b408381063a042348e5480f7442485f890900f6285c4b892b481570d0c13087df054e0d8a041c0290032009c321833a805303040144081829e0bda014c00b010202840148082814346a47c181168107020400c8083013f06f435640838032009c04080c70016030c33f80130106059c02080a1013e377c6fd886b1be102861e980612116272420d837b0b5e064c96e81191fe2067c8e7876e813f002c04f8e571e4a3a0c1aa8f20813f0d9c00594270142203440388db11324bd41738f2c8107004c04083d3018e002c02180190cfe3c5478d8df90e86401c0a880390db63e8c406880b07d6236c45a8621075e134a040c00b0086031c04083df13224dec1d5856308aa03ac0008df701c23ada040c081018e027c00c867f004e1ab42a587571f0e020c0558e531bee047c73f40ab813e0004041c0190cfe39544928f0701063c72040c0c70016027c0558081003246a433f80fd00023c24299815281033c5478e808123523c6c2fd80190cfe4022055c0c70016027c05c80bf003219fc0008df7089e0de405540b980321ab40898080813f002c0218013018e027c1ef899126f60eac2b1845501d602e400c869d00aa03be0008df7042e3ada075cdf901c23ae204fc0eb018e004c00c809f0172027c05f867f00020b7c6fb409f804e004c0058e551e0e3c6c6fc8059200e1b6c07b809f100903ae009801901d61a7402a80ef0a2e031c00c867f01fa00047848153801600040a98df681df3c5406385351e36002c00c867f02a637e2075c0c70032009c009800b0cfe03f40ae910701d602fc0778dfb1bbe4f0c3a194270a6612949d740efa00e00040058f09089e03ba075c019004e004c0ae877f220e151407e800b0cfe395478a8f07021a37e4740808d00b21d0c2059007094a07cc2fc80eb11a622bc31084d30ac6115499e415d81fa006433f8195003219fc000815c832b002c78a8f1b1e2e37e42938153a00e054a0aec2e51e15045e00c86ad02ba4b7408b81950baa41020cac3d300c20f2c326874683270f4c030908b1392025c0ea904082cf3e0c1c6402987a6018400c855920921d1c23184610052059c01386ad0a9645743ab91a70c6215f442f82fd033e013c82b81c504061f7a0b3c74708c20f4c824806102ba175496e83cb022e487a014c74708c2118c2ac8061008600640618f830836009c829837b0a96196c2d6865f240a1b5c014802b0e9a1cdc14494090fbd05762f2904080830f4c030908b083611cc10d87830081054e80483eb0609047e8ca891925e503be3a1853301dd03de2a584ab10fa34a405a84e9032a1f3c079c263004903ae7ce887f258e4cec2cc84671066054a071c81729c5038601c82c4817f0ffc976409f90fe0b6478b4081818e37e203ec4031cbd01ee04081aa8083018420d837b00820d6202dc44709cd011614b814b01d5009e35980130d610066022879300b6009c030803f008646a406380c122ba1d1c1e990410b1e15f404f85591266118403d801908324bec1bd825d00fa1bec36b401980261e4c04480192bd63caa03dc57d0b1e004c3c98089007e355c78c86d70e161d3c4ff807b08323b1204fc027037a016a03dc79305fa01ea013c05b002601143c991a90112030404f8027017e394c78889e10e1609f4767826d189d027e063809f00b6004c02287932352022405f8e531d6e10140f740bf8002027e0608e5500b646a400989251e3a3c1c02287930112020e1408ed080b7011402d8f1b013e031c0608e011cba020c29c95511f0600e4080834e81070f4c3c98f3301061324af5409f80b603f2041c3d30439016e063809f008601143c981931322439c499803f01060f4c2ac90410e8e160423080bf0d22016c0b2822309d60bf40d3828725ba07140ee931880b700fc005873f0e8e1184820858100861e4c4c8893321ce03843b384e109ca08643958167034a40e496e81dd00b503863a38461208216042ac80430f26264449990e719e60bf40288c9d04c607143dc833501e502fe060803f008a37e46ab8f1902ba3954385803913fe481478e84110bf63b444818c2c8107011404186910326010c3c9809f132224cc87380bf02ca038439c899f039603dc3c9819d00020a1c786885b0e163234a478b55170e047c73f40e1808a1a440218793132224cc3c980011e1a14e4af5870b19be09540408cf309c22a740718ccc817f002c39f86910f2600046fb8f0d0a72087c803870b04aa0c546158cf3138e3232041c193008601143c9809f132224cc78c868d1e0e1c2c65f808101062a7411b816516aa03844cf8f1710b202fa070cd57007e1d4c07080e318de33341a98461074628ba11bc68d0e1637e480382631855088e3a9876104261c1c1e540f78f2613ac21b86cf01ed072e39c87930a4a1eac3d9879909d6) (ReplayFast.packedGroup 6 0x54c0014081802e020405e8dbd1b42023406e8da5094a03946dd8533270e08f444b80111f3a4c4c1368daa81cb36946d0804708062d240058dab21f6298a06ec0011b6236f40728db71b4212fc47a80dd000236c4ae185f9047e011c6de958104b236e46d58da90d1209b4894884f270503960758dbb0a52368420180e5270d03ae0238da1080600046d895811b721a2497a80e5912e03ac6d54081802e12fc2998d911b7a100cb208948802f005c04080bd00021fd46fb408182ea005e0408016817f44244154081817a02047b980f701ca02fc02a9107031502fe44a889b114e02fa07bc081084e004c08b8899112e226c40387fd257638046fe8df12196100424f80f6822f50fc4d981171e5903f670181cf1bf9028625f822e810302041e8934b08ce56642cc8067097e0a8c07e815d0286100c050947304ce059c17540a1897e0284133813502cf08bc0b340a1a0fa05ac09a88971146208c050923b1bf9059e44c889f100e23948748e0328de38020aec0fd097e0a8c1e895990b564d2c20e8067280200fcaaf8fe7088e11949b186f902ba083ca39847302da58d49fb415da84e208a07ec3d12b3216ac9a5841d00ce05fc8ba8b670016055c07e837d0bd904d6080943e80bf0f440bf841d00ce45d4151934b2b02557c2c29183003e3f9c22395ad00be04d40ab8a7b01fb47fc07e4135883a019c8ba817f084e242c35180550a2e579409a8c43034605ea09ac4770a9e0acca2a8382810302f425f8167084e020430886ad083a019c25f817f22ea04d425b80e516ce002c2f684fb01560df4158949b0402057402a91f9123605ec5d994c3050d04d60bf841d00ce45d421386110d5a509425f80fb0f2614dc39e81930ed6055c8ff813525661afc81041938f26153c67040818102062e25f8167845e208a0a1c1431d1502ae67e81f6810302047008f3901563cca09bc1cf01f5020620e806722ea500425f8427007e020425b95c32bae0f3423680b901ca2d9c00585ed14f604dc1be801f03ee526c1d895ad17661ac40aec545036d020625f815b010205743fa871e82bb37fcaea8f2a82b71074033917502fe055c8ff813525663f2c100837d0266007c5334135883a019c1e680fd939211dc25c81348103002c04087f51bf9005e00b963101fa05746938093007e056c1e8860d1fae5924871415b82aa109c0098e5d097e396c347815b0016059c3a18e59220e009c3b5814f16ad056e0ad81e2810735ac6b3808282cf002c3a181b282a7109c33f8691000d005e03e80fd2c62397c0a9801702bb050c71c40179cba397c25f842711ea08fc06e8e590a522354b2f80170ac64134356415381fa011cb0f8b491cb6002c34481531c723924a8e93c282a7011c5a488f5047e09647248e41036200dc105928b113220ec0c5413b8966146a06ec1552b86178c399860f0aae037208fc12d1da9046602a869d01f5045e213867f0d2203ea089cf9d11463eb4280826728710406213867f020203ea07ec7f52c62375a03ec40500f903de008920c81eb502c8888615156103be30083c281d73e7413693d123c502e62c780b881c30f44aaf85852b5a17da04dc3070e66026a05fc45d022a228205cd1a106e102aea8a92ba814310042948502813f3fb49aa408b8d1e03d2043c5370e7a074c5524083840e3afa03fc3d11fae15e49378093050a0abc2db821280f74a2c92495548087013413693128083310c95880d902764614180954a8053092452a40198032030c01480c7008246a41ef80a100f6264482485890af2178403f8055008600040778f0e808700640148041014201ec8d480c307be41242c485790bc201fc357805500860eac2308087018205940638f171aae3c1c235852f1ec639dc36b8083062d021e0b284ab133e14fc20f90610ec1020e0ce84fa80ff0e5c3ad88ed0a961f7c3828f6280f7010405080c700f610d46fc407b81820104050808300f6015403f8041014202fc00c867f278101ee041804100f602848d480ea81070104014807b018202848d480190cfe3c1c78d8f151caa0534768839d081617fc12580390146219c4028055241a093c2528e8080ff0004784407b80fe01ec02083df2216115405080c7015501fe0638df9008246a478a8f1b1e2e57b4768407b8082028406383e3018e37e402091a91e363ae478a84091e2d010601480c7003219fc013809f008202e403d8013018237fc7018df71bae2dbc6f8407b808200640138029018e1ab403d808a8083027c0418019004e00a4063867f00fe03041278087037a006433f8029018e020c04f807f0182009c127808701861ab4020838c810f00047068dd91bc61014530407f813e020c01480c70032030c07080c1037a0e3435680871bf6117403f40e1813e020c06380190cfe37dc6fe82271115027e04180290032009c33f809f0d5a038497d8a95017200e424b88c300023c2c296935281c3006404f86ad010619fc0de800101ea3c22055c001076d027e0418019004e00a4061867f0026027c03d80ab0182010404380f71cba101407040f781ea395c7418f231da6101491740ab8032009c0098083015603ae11880fc81c33c946048f2c815700640148027013e01ec04180c707c501ee1cb80c302ca1d6c19692a711da232c1fa84af018211842a58f870e6201ea043c3d300c2))))) (q (q (q (ReplayFast.packedGroup 6 0x702010c043001a00c401080011bee3c447878eb70066100c03d8f0d0d122694915407b880600cc0008eb70b0a01ec785852d12ba252411f8953048604f4254407ba5f6002c7678209026a39fa010c07b004200c40418ec31e6a045c79740838116500420e8095007e100c041803301ba1a24b0a842d1132201c874813d01ca1d8ca2440e58e0256fc27640dd9d7e15bc795408b884e3b043568f3301ba03ea041cdef1bfe022c6fe407b804200c4213803f00fa3b04799811500f63ce203ec067083a563404a84ab07f6575c1e6846d2802495c76291a1248a1d7497d86b112150086a008031012a00fc1e8810f00be01d4acc810109c603ac79c85990042025420e83fb0bf23cb4072932104ce485a018c001006206f46fb403180fa00c430884270d5a03ec0a9808302b64e0c0e781410ada3af20adce032b363b0a0a0c61102a64e0c24d81cf01fa094475e4031807e01f4271802100620f44acc85992802043c07282670c22054ca688e031d863cbc128966081cb107411a907d030a06740cb80e509d101f620e8095095656341fd805f2bae01f2041cf351bfe210c75f407d844a184421386ad053206d41309519172e30a461394fd0b8200cc9a88f3480bf56341e895990b5609ec1c281c08087003400184271bf60004784804300263dcc7928f2300be3c84200845080bf000c6fd800d00023c24021842700263c94019958d04ce3b4cadb85ff115a20344048fbf0ffa0c7a021c00d000637ec0008f091e4e100c021804900be3c94ac08f230d124a2cb0a8899113608fc40387fd21d201f40a5822f02b6002a03ecdfb21d204f48aa8d5f015200fcb009195212e052c1178e3d040a0104005405f80063c9c2018dfb0366000c02180012aa23c22021c0031e4e100c6fd800d1d76010c792805f1e461a24b0b961480bf37ec0008f092abe1154019811500be3a0c117833e8087000c4218dfa801b109c01f957b0126072c000800d0026010c6938e5300fa4f1413c800b1c9238e40ba811502820bd40b18a15034e066458690710a5a396203ec4270026397401f80011ca607140f18e5a8087109c0068013000200fc20280431e1e35c40e28f3300fa3b049e2827900163a2401a811501a605048968bc502d641c4796407d809a10142138013006e082c7e093250ffa05ac44d8a1900aa21f47968779000d010e202800d0002109c02193c5001601f476785ff0492020c78692150d1e06ba041cd4f084e004c0238093007e09c420f815305f101f6213804d080a0034009807d02a625a203ec03f038a013420292cf012600fc6b68a828087109c00680130c820004049803f008635346a78d491d6e081c5418152808701342028427001a004c01f81c500860fd40b1909304be23b4a1189688087109c01f81c5080a004c3208093198e4a440a98083085a1c7444b8ebd1f3a1ada006c001008e010c6938e5302ee396c0068e5d169217d40058e411c920a5c01b820b048206c433d9096801b010c0008e5302ee396c72f807d2132226448b881b109200d408a953100f6003c0068e41278a002c7248249257e5294191953882ef011caa883d12b02074c7208fd71cba39640a9856325ee226448b8d191c91010e00080431e222944767404380fa010c0f981ef278a002c0ee837702ed0776213861102a650bc356842d000e226439f89170c3a09240ee41ef808e010c0f9822503de07dc5a4800b02ce08047618f351e5e082c08a82970a5a2e840d38a3c8403294476a8ed71d5e022e2968115011507de21382990d5a3ccc76080070e16082c3c9893317b507be30881ee83e7011cac08177008e5604aa881ef82a627dc52881dc808712ac20c81ef03a6010c0bb85f5270a41820bbcf3914a23b62021c09309560fec01f804303e629446bc8ec31e6a05dc105852b0a7a01520f9c03f1db635047578ed702ee0454292808a8087013479c8f331d823f043fc8f9d00863b620e9c0472b02074a0f7c04d00fa18440e9829912d1077648a8eda83ab3cd41368ed683a7024c20c84ab07f60f447eb926f0af2183c0b1853f0e4e162a0e5d57b0006395c0e5842700263c940008f09009a101401f807f259e3c8a0e5c0031cae3c9c5288ed2838b224414283d10036008c38483ab213e0aba0decf1110863ada0dbc16522d906ce2288f22826b04d4a8d41af94d210b20cac0d92409064e12986da8317439c2c9826a82eb295ca2590e282cf0aa423186f682bb32fc1978a70828700cc12588ad20d6201c39c889920ee427209acfa52a45045e10588452641022e344808a81ef23ac07ac46b058d03ae2018f7a81cb019c04a846101b611dc01783a526950376105852a81174ed4aaa4087ab02557c00e95be8103060ca47400990ee002200bcef304da3dd2004c49721d1000e00b8081000602f46d08405084e004c6dd803f000236c403f85331b72426444c88b1122e00246d28565035e002a004c427002636ec3478dab0c9e29645854003802e02040458d91000636940a38427002636ec684803f1b4200046d8841b01ba021c2028da50a6608ec21780091132201c45880f481bb36ec6db81531f9e51b2045cd91084e004c6dd8641000236c40458372810f19fc348868f00aa36e43bf85a70c1a19ca001c427002636440018dbb097e441cb2080550072021a001cdbb1b6e) (ReplayFast.packedGroup 6 0x5c40728912849f36c46db84691b49090600590e1101a3efc8cc8daa847b104411e81150e9209b475788ab1db108f66d4823b915636ea104c411016e04541048748808b00ec02242379d6e39bc14a8ebc846336c46dd8f3d1b5508be0248a11079e4da42369633217d089e20983c92bea006c9b4422388260f3c85f804914224da42c0844708ee0b0c2d992e083fb07f4164421f8a8e53fa10ec3db2a4d086e8fc8ae480ef00dc03b40ad8a7602b210cd3b120aa480203dc07b0a35085e0cb93bc825701346fb94b52c5d0006000812a831b00040c6420f80021b72086c001021906b600081ac8413000448141e1800207820e4c0010391081e00094768407000469a420180023db20fbc0011df107ce0008e1c83df000470d41e5800237920f1c0011c3d07760008f6683a700046e541cf80023c6a0e6c0011e39072e0008f14837b00046aa41b5800235420d9c0011aad06be0008e14835700047ae419d80023d7a0cac0011b8d063e0008dcc830b000478b417780023a720bac0011cf105be0008e9e82cf0004738415b80023a6a0a9c0011d41050e0008e9482830004740413780023c62092c0011da104660008eee822f0004763410580023d1a080c0011e0d03f60008f4e81f7000475c40eb80023aca06ec0011ca9034e06680188193031c6da40bf817e032c0648dd70822364402690cb0ff23e740b78fac8193033405f40c780a657e205fc0b50002240c72a8411017e0134a6c40bf8002031c6d940b7800236ca05ac0011bf102aeb0082768117025c25886251f0d020e8fc8309292101f6208881311c202dc86c816b0ee2524203dc7d30a3101de385820b0ada01dc40085d280eb14ec20a84ab277a14640c380af20f206dc36f91d480cb0a5c25280d303c9000600084270031017e01a90a500f1010e14295df0389008634e8006802322e40d5400f9a4e359499b8d32801b0324881400382c6267c956853f0956024c20f90611a0a003c05a4001802202f400680110126000c6da8d09084e00fc6d08405000236c401090e7278a0ddcaa8800b1b5636ec6dc82490bfe1a3c84c8899122e187430d87390e7e158c9aa84610086106c160404380aa36ac6d08dbd04fa1ab413680070d722f82010c00d000636d40008db11b421014213803f0042004c0e28dbb1b72426444c89170c9d00860068da90022011c0008db11b4210140018db51b7a00846dd961f169236e41128dab04fa002c0b3868904da090454b829711ce2e6c42585c1107a1fc2010c00d1b7a36a40018db50022011c6d08aeb13de44346d54011aaf600346c880031b6a109c01f80011b620044320801306e636ec3478dab049617fc7c98da921ce00844f88db6802300340008db12af6000c6da8427007e36f4201804300ca55446dd8dd31b721ab484c8899100e212402f80111b6d017e6c8958d04ce04946d54043801a36f4201957b000236c420e80951b2234240018db5084e00fc6d480431b7601d403e8db91b6e1a2401d852d24564d4c766813d0ec60392021c00d1b7a00046d8957b1b22000c6da868511564a346dc880700be226497b8db6806303bc6d5400f81264a44305841b02c64ab429f899f23fa34142368a3e801b003c05e800c8023073c003400f801a010c007803121ce01240088423084e004c04a803f000237dc6a78f0f04e23c34a9b868f0b023d8c767824b028655a2018c00d0086003c0088427002600c40008eb71e1e01ecacd8f0c80f7109c0078013001a010c008803100023c3c75b928d100e226403d943102a610bc1fe811880f7109c0078013001a010c008803100023c3c75b928d100e2264a3c8a74806310d4008c4272802004c04a803f0022380401890e700423cb49908899100e022c8744031884e004c0088e01064a419c018880719ce3cb2008d4010846025401f801100f6439c010808304963b54200852d1292022e24b945b09620652041c4270026054c8738033007e419c915880d07ca100446d861b1daa158c0a183f5095e3d8c2d6890880f700442138f73002606d4833880d100e236c44c803102a610b41f284010c363af42b68f2a806302542558d452b1900467b99401012a00fc6ff83131be224342ff8def21ce00846fe840125ee225c44d87fd2196004490693e1093a377c90280d928b50086a00806708460254948958d2cb219a45d1400f8086008400790e7084e00fc0008df71a9e3c44019840300623c3c86e859322aa114c81e925706f221946b4922a806300cc00092831d9d003e01f800d008600840329551001e00c403d4065a802107403390e7009202548aa845324ae464c1fd94832a120acc15f810500c901ee2138f3905321ab47968137270500c6aa880492802107403390e7012a00fc255958d07f6575c1e6846d015646847008f39053200cc201922b047e0d9c05f8165255e267a007c04300425544873800d084e1844a1286ad001e03ec3c98711006201ec79a85390e16045466f81a7153901ee019897f2506073c76a40319c0603f44bf400f80860084aa8800d083a019c04a84ab2b1a0fec13385f92bae0f3423680ab006200cc03d8edb022a092c4568967101a003c89a407ba802012401f9543039a08fc80390e9017e04f424b86cb031e0102018c00d00860084aa8958d04ce5094701840312fe227c47290d90ee2)) (q (ReplayFast.packedGroup 6 0x74643e819703a10b1e2fc8bee858b14bc86742c1910a17e445f85c50a010ae64d38de2801b1ce43a1800c856b10ec66f42b18d42038e20b80e2855b012475f42ab809a0022088c11108aa12341e042a9812e12c41fd41fb8a2207ea153c09b0c0a033c1ab8636854b0ac42ec859c8547112414042998a16144453c40f181e23c1214ad19d06550a3e1b680b3252d0a36146828f03520d72145c00f1b79094e1298eca8513003c0e64287801e380a140d36305a6119213ec4ab0a76105403d8279232202ba132c265004909ee19c84f883a312ac0e842798a7612ac23c93bc84ef15b41228f2880ef1a3403b406ba55e01aa071c77f0a82038a139ccdf0c963382071c86f26c20fd444480e30a3d09c634681368233003cafb811884db235c86189f284ab0954508426b9b22542c6db4259882a3eca12ac3cf08da0932129c1c71df902ae1e7936901560eb2126d109217d047e4b6811f044509060668db68463006405b400f815202fc04c800e8457117409091e109a9089e0a781ba843315b401b820b0929044e207811283d7557413c406b809201aa0eac39d057106ee01a8ee083730f3c11340ff87ea0a9206bc5b90025033e7db80128193230400940c79f7a004a04dc69b002502462318d5280fb02448db40758092217200bc44b01ad003e00780bf019e25b40248641002e088c04d859317c6455496f827d0ce2190403a80c71b5636c46db807d04da166c23581bb1889031e2088241018e09b4767407d80fa342433f868713c9026e320896d0446033404d8075018e045478795f71d9d01d66dc8f0d2bb63caa00bc96d0c82033400b84bf023e03e46d58db9043236c200bc0cd12da005c03a9183079e0324066896d25be45548c18593082a150c32090e70956114c83091a1087618dc3a7807b2c7e242203ecdab1b722dbc6d8407592da08843208543082a1aac21f83cf01da033413e809b019201d43b884ab009a1904355841100aa03fc7438f331dae0754091868300f903fe343870b13fe313c1fd826d0bf208a4767409b846236e200bc0cd082a150c4b680170b26460c8aa92df0d4e0f3c06484ab22be418492b4017819a10542a1896d0092026c15686c3018603fc38b843f04c60f3c17f80168137033420a854312da0124320809b217e0eac2c082530c8244dc13e80c90956232c230906106ce098c8848c0b17be1df43288c10813707ac320827d019a10542a1896d00920f3c06484ab11961e0c1b38263013608ac0dc932923aa45b42b185810e721d3409e860f0aba0fec40688051306264c46d94b50c92188478741b98956418446590e700920e8c0dc41eb819a150c4b680490c8207ac85f83ab0ac6160412682539422047c10984ab0e9a1df410b858a83d7033420a854312da01241e781eb049a439c25588cb0ac641843c182632652026c0dcc46103ce00ac0dc83fb0dae1d343968695175d032679180c91e1109369738db91b7636d46d888cb200e2372117d2af0ec908864ce8fc92651086e29a838283d7370c6e88dcf1e7a36b20f3c1e722b607aa00bc641043609b400b8dad018e3b9210dc411048209346e740cf8032033a104c2532685047e4b6822e8063117408a803081db060c25b821a802b449445788b3002a478a018c743029e134c45788b310c2005640e801501d9003e104800f006202fc066812d023e542c12a411f823e36da096cebb2a163af2070c5ab228e0384159822081df153485040318412003c2088543082a00c4464887b025a0964135803b01de0154aff8ed884d703342a1841510f636a401983db087e19fc4648ec100aa17ec39e8325204509662a18415119221ec1ed812d00aa381429a823b887e273c65992af208e1d9437883a8825b02fc75d80cd04a900c610480cd044a0964135823b04e600c4096854304ee3b5c10582711d9d00c60668030847709cc07c823a84ef04b41f48ed68477033411d8db884e7033407c8da884d70334112826b0a8637bc12d94fd1bfe0fa46fb8271879e4b64137cbb10a6a0152135c0cd1bde096c02682250a86104404694fd1bfe38042e885fb0ada1a046fb83cf176225e47e087fb122e130212dc0cd1b21096600780bf1d7609566da812d1da505ce128868302e509366e186551ba1090608a874881eb36647158e1111d6117408a852701e9086e961821b0a3d08f63eb80728413003c00c80b5039603e405b40e59e563c342348e86801f003c10480bf0482093402681c7022a002c09683db0a920594072823d1db103962a4804d007210442fd825111ae2034402880911b63e743fe881d211a01c40b580e52462187c33f873912d610fa126c241017e08240078549049a0f6c76086a510f659542098ebd2bb63ada126c611064a419c4028f9d22963aba120c0bf01a600c46d4423d8d4a161443d87632c0500c620880308413034c05f80b701f604b40924045849a43844068809107e207423f89110089071e43b90e0808b2b1c02240e58ac6071c1d483ad08aa007c00292c5092d003e05f80d3001e3afc6dc812d1dad003e06980bf0822082411e8241009a045486587490ff61fe413688071f3a3abc870800b0ec600fc2a4816525f6540ca5e800f092e0fbc1fb80e50ab9090605f80d3041208f46d48549048205943b192fb2a0652f41f783f7093a00fc6848db71b4a) (q (ReplayFast.packedGroup 6 0x53c023830b041e01965fb80a51629011e5b181f7029e024c2db8155096e441c2f188f502fa289402a902d04f6069c08d82ef0435010e9e28002804311740324001830a0004118804b009a00fc07d8035022a038c03f8137048a0492000c185081e012c1188b6303ee000404681cb024a127c01a809c800306140258231014e048c0fb8b63008e01bc04980a90002010c010806d0161000603781ad081e02a400089a8824706142a98140814f0614025804702c6029c091825f025608c2010c793004104ae0d981eb01c5048eabb804b16c6190c0c280b1809608c4058807f01c7576c08040b1809a009c0038077826e01dc07d409d8bfe00c202ec15b02ee05d43a182188097027402e8171032a012a04ec1710096150cafd809d1c01017602581710a8657ec02e809d809605c407a809d025605bc0da803301c6048c05880548247012c0b880f5013a04ac0b781b501c6150c20f80550e161a34091873d0a6a08ec21d82728247107c7418f0908160e7402695b71da6419c2ff8123100a43c4440889281c7013435080e3006639fc784800d2b3e202440581b98ffa22d411e41b582e2012c04e80cd0256150c07a816f036a107c04680551b7236946d88db50d1a1c2c65684a5073a102c39e8535116e22bc43088bb1f3a21fc2fc87bd26764b1c3b884670b321474587867c836b03341588db082df04ac04e804b02e203d40b781b5037a06e203bc11500ed06f60468dff1bee37ec6ef868d0816381429a84a51be237dc1ce8dff0bfe483410c926911a637bc22a86190ac64ca20dcc055036b012c0b8812b056237da095c04b02e203d409582ab036902c674380b11e4506d6095804b02e20f3cad9809d01ea033402a8da51b6a14d4148412b809605c420f83cf2b660274066822f1bf50276025817101ea027409582ab03a212ac07a80cd00aa36e46d5868d0bfe092c01c849710d23e8c005873929a504ae0b7804b02e20274095416f84b605c204ec171009605bc04e8195809a03d4004409d879e56cc17384ab079e5954061867f2b66107c2a1906101ea033401c8497013a203446d80551b563ff439c8239213905be025817104b60f3cad982e7022a01546ff96550186107c2a184ab20c21c2c53989d7033e427c75140f58a86107c04b81832afa12dc96185b720c613f4a8280f5003e02ac0834147824e05ba096c1290281044e39e853501df053422e8fc721fd039636094c48163051c39e8535098d01660f281af039208aa025c04b1e5a02c420b8059009603940dc869f07b626ac8058525081e0234787846b11d6221444488bf102e46241338f25093e14041638f1e81cb016402580e52bb63c3a072c0b100b2012c70080e501f23c92072c3cf2c0a0b9c20b8d750a92402c17580e5058a3e5c75440e59f2e3ab2058c04b039d0166025805900bb03346dd4059809600640e9404b81de012c02c805d0162061434f841707b6402c78595fd1e4102c612080b080bb016402580ef00ba16ec07284170d3e0f6c4b6900b025a235c402887f11d6542c78440e5881e04040da81bd05a9017602c8231082e1a7c1ed900b019a09ac6da4059809603bc02e8058816300640ca4059816236dc785805901ca258c79040e59e1601640c28d65007e03d400440b1819a061202ec04b01de02c4089950b007e01746b68f2301ea039202ec417007e09b4104854900ba0154119870304420b4411b42338e161a3429782b505bd0826aed8f0880bb1a842a6804d082e00fc054805d05a20022089c0b1007e103c066824f1b62342407a839d08d636d499d849f16d2220207ac4170a920b42058c0190202576c05b404b81de02c40dc8185055e0a14aef841b07a235d4306910b1122012c23385a7008606e406980b7039603ec24f852711ae044c40240b181de02c4069841b007e35946db8f2b030a09b41e78ebd2c0a012411090bf0b0201549b495e90e1608cc048843d19623c82058c0b12a1603ba058c17101ea03bc17383cf0836015410482b9058a106c1e78d751e46152417580b08573402caf48f22841314bc01f841b079e35d40698db51b72152438582eb05b236941698da882e3034c8a740f581ea0f3cb0240f581de542c06981cb041202da077cdfd016a03d406681b9082e1a7c0b880ef29aa127c16041b98b4e06e207acdfd02e20ae417282f701ea364217bc2b905ca05c4293849f016a105c35082c1881e02346c88df725ae075416090cc85cb033405a42b982e202d420b83cf2c0a0334117c4bf1bfe0154702870b045e0894a7e8bbb0c962ee2117c221217e08cc6628595045d05c605a841702e21a7c1ed900b1bf505c66fe80b5019a36440b88dfb016a105c2a4840f05ca0bac01a81152bb60ae2175d57705a10b96aed8d1a82e303346c883cf02e2581417282e7933a3f249bc42e59c52388c16fd5e9058b10f416241718a92105c1e78d752016030c168949905be089401a94fd081e4c945d881710a5e37b216fc0c3079e526420b8d75009242fc2c093690122273c297805485b30f3ca4c8417009242fc110858126d227b404842d78bfe092c81140f5a9aa117408a80f505ae03dc70942d79a1e4464a7b42458ada082c1228fa885ab23ac4408889100e200c40b88e88413013408a80090c8608240fb42d384a246aa168c09724ee0b26154860b0121) (ReplayFast.packedGroup 6 0xc0028001001e0084026802b0d4a0f6c01780290b7a0042014c96d07b61a942c2900b2caa580c3b180288057003c0008021001201344b18f27001e0004010802b009a001486587f90062576ca5a8f2e806300040078f1080570024010804d000a000c000800f079e104c8c1802b05ce00c4037822512c63dd480d8eff1ef100c60028413000615241e7900b011600841558008805300a4aed8252805300a4764402f90ea006c4b683db0d4a08748d4841319d20f241e3900b0a860382015c6a702bd00260028001001e032c701400580020a22001c00f0002000c06581cc8007000c00780011e71000e0108003001225b400283250a4500a60e38f408023000400780112bfa542c7ab4009800a000c069802b082a150c0108029009a000400780f90a46002479390070c8603b2014c0210006034c002802b0a8600041e796530d5600ac000800f1e6a0004014811f0a46232c803402181a60082015c0210056003c00084411e2100ae0108001001e088c79a80298002003c1368ec28043000414540119ee2576c7a9400580020a1a001c00f000207cc069818f0402045408c80018002004c0658001000a004c20b80a9002221ec00186050026105c43d80c9079e026c31b858f054a1c5a008c013013618142a6924d10ea21c400e8036800b000400984170136181405480290096032443d83cf000a010c0108011003a00bc06783b1059e007404d8013082e032443d802f0762033c8e08605079e010c0159139069a26fc14081df088e015a017c3a300ca0694098402b87ee13f400980c9079e105c04d92fb22da118413c802b24da11f483c882f27c500ae1fb80310a3500468e08605002603240669291005600bc00986052522105c1fd809b0546032400980cd0056033c3029291173e105c1fd91c1079e21ec04d9155044a00440a486ef0a220a645de81a50079004600980cd044a470404d834d00224d245de803d807a406a015c013079e026c302841725d20e9c0368d3080430004302809b0026105c014804b10f603241e78043000a0a3c010802b019e067c167806480871b2c39286ee805700040258021033e004c06483cf082e026c30283fb005601aa010c001000a004c20b809b009600a430280a9004201740984021800200a40028013082e026c02580c9079e21ec302828f019e011c06683fb01fe037c01582a3076229e4010801f033216d40998f30805700040098417009621ec06483cf000a026c30283fb00520a3c067876309b6455412e40058002004c20b809b0c0a02a4021802900021d5c3ac8013009603241e7841701361814015819f00d6031c1fd8023003a0012035c0df054629e2015c02900021d5c3ac8013009603241e784170c0a01ac04b802b0ce22f5c02bc05712a100ae0328103005501ae01480010eae004c20b809b0c0a0fec1518001015200a40258013082e033403580cf047e03241e7860507f6037c3ab887b22aa23bc1128bbd203653f49a1826a80d7004c06483cf0c0a105c1fd87550e961d6443d809b25d2164c2be8635074e0db4059806d14a645cc00590b30529012e01480010026105c04d86050a92150c2a680370046007443a8071075a0a3c1e3803f015500de009854d0a86152420b809b0c0a0fec957806b0352068c01b804b05460ea2025c013082e026c3028585064d00de04d80ff0c0a004c20b92e90b5a00dc1519378806f163c31a9033296e45cc8f790c5089a2272014c00101361814009841725d202a494c863710e2164c01480c9019a0f3c1d383a321820db4059804b07ee01944bd84e7033e069480d87e5006d012e1fd806d0e5e39843c680df0ae61f92014c0010136004c30286370b2621c494c84170c2215242a1854d0052007412e8071075606a40d181a7051a01dc025836c80ef0074011841701560f1a038c00100d710e4009402b812e00ac00e8023000a2f5c88b402980021814009809b082e4ba42a485430a9a0fec31b8871064e06a40d183cf0c6e164c151936900360f1caef844d08ee47bc159872f0e6a404c1ae80288007000c1084065878201944ee8491125d0196088848b12710176529810880af2564242894e8097216c33889cd127224ac49483651275011e1c5885b01ad00460088a78806f131401b40438efe04240ff403d814200de11680548063066c098402f854e05a2014c05100ae03c2010c2c3293650d2002c169012e0fec097802e80071d540098417013618143e0871701ae458caf840018096032c0e7804b0196012c0008037007e000c0e5803703ee1d0c021823100960194103800501d605d401a8020800b00dc0258231008601941038001000607dc04985b7009a0924023807f000a00a41f3840b007a045a002c2490bfe1d0c007808d0406059c0a18035022a0a5c22e88410362102c00285710062208440c84a1094620fc43f8a7e808f07dc124830b00ba011c4be809e80bb01740b3406584be23d201bc0430096000411880fb006e049403281cb007e0134037811500d6050483681210202207c03f87ff035a01c2035c0fb024a06c401b803f02c2424c11f91070bc629ec02a82f301a201dc03e807f073a0402032c41f012612ac29f92ad20c228d2023c74305ea0192021c04b16c600040498231083e00fc021806b03962d8c0fb874303c2024c2db806f022a)))) (q (q (ReplayFast.packedGroup 6 0x1c0c07f8013004e05a40d0910301861a7499593df1a15009e2a29025072e07dc131866d041900860628013230e0104025826104c600840d48960804303140098027230e03fc026835d033e072c08a8535151e1cf401081ee809b03140d281a105d23f649428f73221617ac026819d03c645ac07e404d822a286c51287af1441012e02581a105d20d841cd404b809e0d6c0fb40418dce1d9200bc0c5017a004c0018017008203949b1804b035206949c480248097108405e80c5005a03fc02080170cce004c3b286f30d861aec07293630e7202ec06080b70006012c29281a70346016408a80f901de288c448819d0e1606aa025c0c50006012c99582608097012c0c64041802e031405e802d01fe199c0c480130006030447f8545096651949b1804103fe030c34e932b044a06b41308ab90097067c012404180060e5c0d280f2802f031405e802d01fe0624009800328e609d40c880c1002e15143bf8f6528ca1f6c1c48399072e030c330869d03fa098c1f08602802f00b406280c1016e02f400b8027833a078c0948152802f031405e802d01fe51cc00b81a9034233ac3328392802f031405e802d0cce108405d8013000651cc04a8041004e19945ff826104c6163400b835d0346086c0e54017809207640eb80170761010606280bd005a03fc33384210176004c001804103ee098c0b4832115ba1edc56940418cce108401680bb017a0314009800300820d7c0d1843305262ff43dc8c2a808351cc028866f03124bac06280bd005a03fc33384210176004c13a8191012a09840248faf008216342f981d906ba068c21b85350395010606280c10312108404a80e70096068c0cf8351009a0bc40fe83e1008101360ed88f92b3a04ec06d402d8cce0314009947304ea06240c880bd012a0a0c25b91072a0a03548ee801f005a03648ef8103016204f408685e3009a098419e838b221207a417681ed004e04141668050820b06740a681e2809b02f40628191031251cc13a8667050612dca8280d523ba040c058810d027a477c06c802d220e03040098003020a0d8c3b293630d7e1b9c14f804d044a06b45c480e9171d013606280bd0312064433384b72a0a004c00184211ee6041c28d81a7009904160098003230e0b8c14e829b05c21b5c8488465106a06b451d8b99091e2e3a081c1a102da0c1c2f140b1896e4774141947303120644333950501aa477c88380c5017a004c04a80b103460b348a140b1859612dca8280d9005a007c06a811d000613c42f183070162098419e838b221207a417681ed00aa039e013804b297e2d5a058c30f15a62a8c1b480b1106e21e495181030eca1bcc9b186e7159e2b5c56f80e70f72283c0d38ada82072b4c1b18ae1230e1eb456f40ff892e072207cc0ef01e354d40824003800602d2076c5d51105029606280a68073023401c823f0a9202ac0058261014217fc0b280cd014e419c40280a512da0154019809f0d1a0b5c39c8049126602b4119807c814b0594052875b11da488425784ad00fa085403b83cf049900e62a480c51f0e023439c80ed0156002c10f80550d0600e416b40ed81da031404540ed8a923e1c93b86f102b2031420b82a9001602948488345027103ae20e94012b7d038605e80de81774fd4186837f0175024e04980950119037e065804281bb105c80540d7933a192c8ea40d1812e0b22067c24b00fd01d603a842321ce0254230809107460af446740c784c6079a014c029016900060008e4a8167000469640b1800205e2055c0011cb902a60008e56814f00046d040a58002349a050c0011c71027e0008e5a813b0004720408d8002375a045c0011cbd02260008e6280ff0004724407d8002396203bc0011ca501c60008e6680df0004723406b8002390a032c0011c89017e0008d2a80bb000469740098002002202bc1cf11560732026c04d149230642478c12809b01345238489182d013624184811499012e0448013026e011e34681ce8087000406e4041994e057433884f1015e042c65f8a7116f20b742488caf0a1a330c1ba80410db21afc37a86f1196e0b6c66093f9121e23ec2df870d197616ec0fc8cb8808319c429f91f2807700ec1fd403d8bf61a04114403b91e600c428c40378d9a12d401888f70a3100c625a963a805f1b443078b9e80571a941ed85bc802317ec0084029848e0492001c003039d0056356800680231a0c32b400f8bf61a04443400981ba072c00780110012006405b8033039a073c08a845d029a04b4092801513be06144048a7b103a03440dd40218066051a008c00f003200440c7811508ba0534b2392ba802300240088257007e08c40d98033022a11740a691552c02049400a8185031200840a08157008229ec10280d100bd008608e812c8023002407d82310076045422e814d002205040928243002a43fc0c2880d0bda3efca9240118242207c40590ff04860492004c0090396003c0fb81510462073c22e8193200e1d0c404880b2a4203bc40e88b5030a1494090822709a606240a080d1093a472c0bd4009801202f405a81cb03ee006405b915508aa00cc0a88125022a091cb2380a280130734004800f817a02d2004c12501f600240e5823122d60402004c1f70396107403382470c024ccc40681351f7e44a40a0826722e9001613880068007092c09240018012) (ReplayFast.packedGroup 6 0x4a541564027817e00b40218549037e01dc0698413079e002c21f802707520eac94a801b079204542aa80450c5e51f40444027805a01dc00080430a920f3c209843f01a6002c03e809f0056009c0178031822a14bc3b988f11fe22a42017c3cf08260f1c1e2801b01d900b6000807d005a576c005402d819a010a015c055004f1aa404f402580020192010c02501be0082012c00100f90086a85808c802f0aa4521925701720ec2006d2af1f85002e05280b68003010400b80250082033400580a5002e00ac2a18001013e003403b8b95079e027411292d9041609ba006c0170082002c015809f001a022c06680a500020d1c9cf400d8082033400580a50066005c01585430002026c06491c10c0a0f3c04f80770142014cacf880910161ff445a91bb00e602743eb859322b1002e020800b01ea125c020800b01ea013c2a180cd0002005c05380a10066008435092d5001a0f3cacf80771012202c02981b88043009c02a400b802e02ac00b808b00160104000801708ba0084464896d00aa05cc04e40218002008400b814d0082150c25b84150306147c3b8809704b21cb4830957d013e540401e809d04aa01da010c0330002005c09380a0801701040668017014d000600b80210002010401688cb001600bc8038039002e0334053814b0326203440288db10fe00dc0459501071e4e7c04e8563006201da01bc02d0002151401b402f8132005c01780aa8073000400b80411192027a01bc1d1079e4b52018c3cf217d00be01680010956469c3ab92fb248a151420a92d90d4e41840d087e50be20e8c8af890b2aca495a016c0170151000600b800101510096065808c8003005c0008021811a005c06f40018002010420a853f095600840128199033e146c9ea83cf24d90096020843b002e014406780010096105404c853f0956009428d8519032e066ca5e93d50e4a1bc43b3830f005a27a449a848713c500b6016803f007201fa016c98f127e26243dd9058804b010421d801700a2033c000804b0132009405691d502ca0e8c1318085132e185c4cd40258082005c02880cf019a000402580990a7e00940b2819709ca098c9de898d124e09a40884025802e014406780010096010420a853f27aa1bc422383a307b60f3c13e907904f21e140c388f90ece4f8c304900d12ea0d240e1809c8043010402584ab0a7e10548308099087e030c012826304c205940db94bd0ea600b40178447004100be20a84ab00f626ac06b8a6a805b14fc20a843f018612ac83081990a36111c1264025802e0144067898b000100863a98099049a0982000c041082a14fc25583fb005a182c000843f018619749de8519032e0132000c02d008214fc00b80cd079e000486981971d462c241d2806c800314fc01680412bf6035c1e7841509560fec30580510096418404c8017005e0004131802120f24d2401282bb213900966828024805f14fc0b281b7009a0aec057402d8096010429f802f00620f3c0164031882a1aac21f402f808214fc20a84ab07f6012c017843f018600dc018860f0ab6155c1e4801b075900c629f8415095600ec01883fa806f14fc020804b005900c63658031042e0132016c415095600b401d402f882a12ac01d83d5005b00dc017802c80a3012c027c01701550136255841520c20132025c017009601fa026cea3088e47f2025c017009a013c0258040809f4c44045404da5f6010420a86410096284c53e804d03ea020c0c193bc809b0154123808100821054255864100960fec02682f5028a013c0d094bd0c5a2b42027c4ab0a7e010420a804f17e62fc43dd87b317ea18945fb404f80821054509853f09560fec83086270c5618b49f580ad032e4ef43c582b724ad013600b80a080974bec29f8017012e0154005804b0142091c17a892d130e26c402681a1135d01363dd87b3136a40a44dc404b935a40dc9de4041802e010a016d07904f20afc3c540218dbe016a00bc0c5005a008400b80c10842025402084ab0a7e3d6c1fd872d0f160afc94f801b00ce41e405783ab0762139c0db83e10b0a1b7a016c01703820022010c0c50842005c0048545031241d401081a11152267a010c421002e031400484ab0f06062405e802d03ee00a42a29075205a008412e804b0e8a00b401093db018a02f40fb802904ba1514150802480970634027819f04fe1394012402d8312005c0628009017a00840b2875b072e4a9c97d834127c500860628021005a111c0c4854528ca108404a8049008212ac05e88cb20ea439c1fd877d00964efc36b80eb2212157c063404b888e025408380af0576018c41c4041802e0022016c1890a8a005c02491550842025400484ab20ea0ec41fd877d2aa500862a28189247e005c0628008802f02f401680c50182008405b801700ce004c0018041039e02d40898054808303c40d7402d802e018c033818911fe41ec01640278e7a009a016c545248d009e29a822a80433d6c29f8095262212ac00b806300ce062483c80af0d8206dc53b84e6802f062404a9473002e12ac1668fcc802f03140c480c1016e199c0098191017a108401680bb002e008447f85450efe0fd428e95ad004e1f3c339804107520eac02485d680830fd42ef81fb07c1009e00b8189084202f40c88667018a030405b802d017600842a2877f0a3a56b446388ff0966)) (q (ReplayFast.packedGroup 5 0x272406a8003005e1e440028611039a061401f864300aa1abc01086830ee6335c2358100800b0074003814101c202d43088003039a00040c28231026e1ab400280150f26003c3b98831020207dc011803302ae4fec02b8b5901f6053400581ca800f0074003800980060022003c01d000e073c008800d01c202d409f82310032045401a801d014620243fe964500f2115401b4011803a00040c28231036600fc0718023021e021a006c01d000e073c070801d016a06cc01f81250052090c0fb818b01f5001e00e80e1016a00040c284a7011e000c0e682310c2217ec003900704a203ec00581d50201002e024801d0006073400081850046554409b86ad002a0c6c3b9893300363942003c01d000607342fd8611023a00040c2840d10da42d450e839d02d6203408088e50056099c0088015000e0f4433f947f0061000e00e81b3007e00e40e5800b0282000c092400b804e00b40ac84b101a20aa400f80d9076213b4305800c8007007400981cf0bfe00e40e580e1016a000c0008185046200640d9803f023a04fc50e880d100a20fc10a8101038a04dc002827721b603ec2b1800b265100e600e80e1016a0004a858184806f45540d640058cfe00140ee867f008e001a001c0130005002e03a800a8037006c0f84033846a002a018d599001500bea45800a805b516c005402ba0fa002a013c423001500960bf800a8047107400540218016006ca00841d07a2043c9a5959907f611dc2d2954c801b006c006401d818a002a00dc0950017002c01080a88017010c012800b0a9257ea005c01b01a6002a00dc01b000201f4aed80768037010c1e780250036026c06e401b80360074049401b8036010c1e790bf0b0201249b48001004a526417384171aea00ac048806101860174059805f0da6577c346815c803b010c00d804926d20f3c85f85810002009420b8d7500460f1c1e495df228e084c15f8549012e11840128043082e10fc32f801d09ca1d848148367092e24fa00ec3f907ee025c275873702ca3faa00dc043079e00040128417003649bc013401b80360f2401585ad003a283200dc01b00d20eb48a3911f0b5a0f12015cd75078e0f24aef85ad0121009e021802500020f3ca4c82e7082e0ea41d5818100360f1c1e48f850b5a479404680430a9251f45368264804b022c0168077004e00942dd80430002088c04e4027804a16ec0218549000206fc01380d3079e2844005822504164eac0cf8f851fe212b42744027805a01da012c027005a010c012806b12da01c2012c0430a9200040698413079e002c21f802b006625b484a802f004a00c4037403384463afa015c3cf0756) (q (ReplayFast.packedGroup 2 0x61400181cd000e050400281cf0072072c017802d02b212c43c8801f01aa27248d38017022a015401187730a5e040423580f716762a14074811b05c6319a002c01d00120074003814101c202d40128003039a00040c2802f005a05643c889c9000a07dc418814b00aa152c27a4005803a001c0a08001005a) (ReplayFast.packedGroup 0 0x3f003a06cc00c80010462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35565 : (runProg 6 (evenMask 217) (s35565,get4 s35565 0) p35565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h72 h74 h80 h85 h88 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35565 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z980 91),Z4714,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),Z5462,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 Z2716 37),(R (R Z6979 u24 24) u88 88),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u72 Z185 72),Z3644,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1199 u88 88),Z5033,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2226 44),Z5688,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2860,(R (R Z7335 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u91 Z544 91),Z3868,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1483,Z5124,Z1483,Z1483⟩,⟨Z2403,Z5960,Z2403,Z2403⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7640 u24 24) u88 88),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4302,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1592 91),Z5295,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2577 98),(R (R Z6492 u24 24) u88 88),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3246,Z7852,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3418,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1036 u88 88),Z4917,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1999 101),Z5491,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2779 u38 38),Z7022,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3696,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1354 u74 74),Z5054,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2281 37),Z5750,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2893,Z7376,Z2893,Z2893⟩⟩,⟨⟨Z622,Z4050,Z622,Z622⟩,⟨Z1509,(R Z5149 u36 36),Z1509,Z1509⟩,⟨Z2433,Z6086,Z2433,Z2433⟩,⟨(R u57 Z3112 57),(R (R Z7673 u24 24) u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4383 u36 36),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5345,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2619,(R (R Z6736 u24 24) u88 88),Z2619,Z2619⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1100,(R Z4942 u36 36),Z1100,Z1100⟩,⟨(R u57 Z2076 57),(R Z5547 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2806,(R (R Z7083 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3756,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1389 91),(R Z5078 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2332,(R Z5784 u36 36),Z2332,Z2332⟩,⟨(R u121 Z2933 121),(R (R Z7509 u24 24) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4134,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1533,Z5174,Z1533,Z1533⟩,⟨Z2469,(R (R (R Z6404 u24 24) u85 85) u88 88),Z2469,Z2469⟩,⟨Z3174,Z7703,Z3174,Z3174⟩⟩,⟨⟨Z887,Z4530,Z887,Z887⟩,⟨Z1801,Z5387,Z1801,Z1801⟩,⟨Z2651,Z6835,Z2651,Z2651⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4995,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u98 Z2148 98),Z5606,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2839,(R (R Z7117 u24 24) u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u10 Z471 10),Z3820,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1422 91),Z5100,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2367,Z5848,Z2367,Z2367⟩,⟨(R u57 Z2951 57),(R Z7583 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z711 80),Z4202,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1551,Z5201,Z1551,Z1551⟩,⟨(R Z2537 u97 97),(R (R Z6473 u24 24) u88 88),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3203,Z7808,Z3203,Z3203⟩⟩,⟨⟨Z926,Z4626,Z926,Z926⟩,⟨(R Z1869 u108 108),Z5427,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2684,Z6921,Z2684,Z2684⟩,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3375,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1003,Z4730,Z1003,Z1003⟩,⟨(R u37 Z1970 37),(R Z5467 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2734 101),Z6988,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z194,Z3651,Z194,Z194⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5037,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2233 44),Z5695,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2865,(R (R Z7340 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u91 Z555 91),Z3879,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1496,(R Z5128 u36 36),Z1496,Z1496⟩,⟨Z2409,(R (R Z5984 u24 24) u88 88),Z2409,Z2409⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7654 u24 24) u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4326,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1606,Z5314,Z1606,Z1606⟩,⟨(R u98 Z2581 98),Z6692,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3445,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1040 u88 88),Z4923,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2032 u36 36) u38 38),Z5499,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2784,Z7026,Z2784,Z2784⟩⟩,⟨⟨Z300,Z3729,Z300,Z300⟩,⟨(R Z1358 u74 74),Z5061,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2299,(R Z5761 u36 36),Z2299,Z2299⟩,⟨Z2902,Z7392,Z2902,Z2902⟩⟩,⟨⟨Z637,Z4074,Z637,Z637⟩,⟨Z1513,(R Z5154 u36 36),Z1513,Z1513⟩,⟨Z2437,Z6134,Z2437,Z2437⟩,⟨(R u121 Z3137 121),(R (R Z7677 u24 24) u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4442,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z5353 u36 36),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2627,(R (R Z6794 u24 24) u88 88),Z2627,Z2627⟩,Z3275⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3519,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1104,Z4958,Z1104,Z1104⟩,⟨(R u121 Z2096 121),Z5572,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2813,(R (R (R Z7095 u24 24) u85 85) u88 88),Z2813,Z2813⟩⟩,⟨⟨(R u72 Z392 72),Z3786,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1393 91),Z5084,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,Z5793,Z2345,Z2345⟩,⟨(R u121 Z2938 121),Z7537,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z681,Z4146,Z681,Z681⟩,⟨Z1539,Z5178,Z1539,Z1539⟩,⟨(R u80 Z2476 80),(R (R Z6457 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3183,Z7771,Z3183,Z3183⟩⟩,⟨⟨Z901,Z4546,Z901,Z901⟩,⟨(R Z1814 u97 97),Z5399,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2658,Z6859,Z2658,Z2658⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,Z5000,Z1160,Z1160⟩,⟨(R u44 Z2172 44),Z5634,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2845,Z7144,Z2845,Z2845⟩⟩,⟨⟨(R u10 Z478 10),Z3827,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1427 91),Z5108,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2377 u102 102),Z5852,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2974 121),(R Z7606 u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4218,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1559 27),Z5239,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2548,(R (R Z6478 u24 24) u88 88),Z2548,Z2548⟩,⟨Z3207,Z7813,Z3207,Z3207⟩⟩,⟨⟨Z933,Z4658,Z933,Z933⟩,⟨(R u37 Z1883 37),Z5436,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2688,Z6927,Z2688,Z2688⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3382,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1014 u24 24),Z4907,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u37 Z1974 37),(R Z5472 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2753,Z7005,Z2753,Z2753⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3666,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5041,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2242 44),(R Z5713 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2873,Z7347,Z2873,Z2873⟩⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨Z1501,Z5134,Z1501,Z1501⟩,⟨Z2420,(R (R Z6053 u24 24) u88 88),Z2420,Z2420⟩,⟨(R Z3099 u108 108),(R (R Z7658 u24 24) u88 88),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z770,Z4346,Z770,Z770⟩,⟨(R u80 Z1635 80),Z5320,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2585,(R (R Z6719 u24 24) u88 88),Z2585,Z2585⟩,Z3263⟩⟩,⟨⟨⟨Z35,Z3460,Z35,Z35⟩,⟨Z1055,Z4930,Z1055,Z1055⟩,⟨(R (R Z2036 u8 8) u36 36),Z5506,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2792,Z7030,Z2792,Z2792⟩⟩,⟨⟨(R Z322 u8 8),Z3743,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1380 91),Z5068,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),(R Z5771 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z2910 u88 88),(R Z7490 u85 85),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z654,Z4094,Z654,Z654⟩,⟨Z1518,Z5165,Z1518,Z1518⟩,⟨Z2443,(R (R Z6246 u24 24) u88 88),Z2443,Z2443⟩,⟨(R u121 Z3144 121),(R (R Z7681 u24 24) u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4486,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5375 u36 36),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2641,(R (R Z6820 u24 24) u88 88),Z2641,Z2641⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3539,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z4977,Z1114,Z1114⟩,⟨(R u121 Z2109 121),Z5587,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2824,(R (R Z7107 u24 24) u88 88),Z2824,Z2824⟩⟩,⟨⟨Z406,Z3799,Z406,Z406⟩,⟨(R u27 Z1397 27),Z5090,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2353 u38 38),Z5819,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2942 121),(R (R (R Z7570 u24 24) u85 85) u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z691,Z4162,Z691,Z691⟩,⟨Z1543,Z5184,Z1543,Z1543⟩,⟨(R u57 Z2490 57),(R (R Z6461 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3193,Z7783,Z3193,Z3193⟩⟩,⟨⟨Z908,(R Z4566 u36 36),Z908,Z908⟩,⟨(R u98 Z1847 98),Z5403,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2670 u36 36),Z6871,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3302⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3613,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1168,(R Z5017 u36 36),Z1168,Z1168⟩,⟨Z2211,Z5648,Z2211,Z2211⟩,⟨Z2852,Z7312,Z2852,Z2852⟩⟩,⟨⟨(R u10 Z483 10),Z3840,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1446,Z5115,Z1446,Z1446⟩,⟨Z2382,Z5863,Z2382,Z2382⟩,⟨(R u121 Z2978 121),(R Z7618 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z739,Z4242,Z739,Z739⟩,⟨(R u27 Z1570 27),Z5244,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2559,(R (R Z6484 u24 24) u88 88),Z2559,Z2559⟩,⟨Z3211,Z7835,Z3211,Z3211⟩⟩,⟨⟨(R u27 Z941 27),Z4670,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1896 101),Z5443,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2693,(R (R (R Z6959 u24 24) u85 85) u88 88),Z2693,Z2693⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1029,Z4913,Z1029,Z1029⟩,⟨(R u101 Z1995 101),Z5485,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2774 u38 38),Z7012,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z247,Z3690,Z247,Z247⟩,⟨Z1329,Z5048,Z1329,Z1329⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5737,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z2887,Z7369,Z2887,Z2887⟩⟩,⟨⟨(R u80 Z608 80),Z3903,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1505,Z5141,Z1505,Z1505⟩,⟨Z2429,Z6066,Z2429,Z2429⟩,⟨(R Z3103 u108 108),(R (R Z7663 u24 24) u88 88),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4355,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u80 Z1651 80),Z5324,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2594,Z6727,Z2594,Z2594⟩,Z3267⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3488,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1066,Z4935,Z1066,Z1066⟩,⟨(R u72 Z2055 72),Z5525,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R Z2802 u102 102),(R (R Z7056 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u72 Z334 72),Z3749,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1384 91),Z5073,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),(R Z5776 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2929 57),(R (R Z7504 u24 24) u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z669,Z4110,Z669,Z669⟩,⟨Z1528,Z5169,Z1528,Z1528⟩,⟨(R u44 Z2452 44),(R (R Z6356 u24 24) u88 88),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3158,(R (R Z7685 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z866 65),Z4506,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1788 u36 36),(R Z5379 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2646,(R (R Z6825 u24 24) u88 88),Z2646,Z2646⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z4986,Z1140,Z1140⟩,⟨(R u10 Z2124 10),Z5594,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨Z2831,(R (R Z7113 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z450 65),Z3814,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),Z5094,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,Z5839,Z2358,Z2358⟩,⟨Z2946,(R (R (R Z7575 u24 24) u85 85) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z701 80),Z4178,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1547,Z5189,Z1547,Z1547⟩,⟨(R u121 Z2523 121),(R (R Z6469 u24 24) u88 88),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3199,Z7793,Z3199,Z3199⟩⟩,⟨⟨Z920,Z4594,Z920,Z920⟩,⟨Z1854,Z5409,Z1854,Z1854⟩,⟨Z2676,Z6892,Z2676,Z2676⟩,Z3308⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3618,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5022,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),Z5661,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2856,(R Z7324 u85 85),Z2856,Z2856⟩⟩,⟨⟨(R u27 Z515 27),Z3859,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1467,Z5120,Z1467,Z1467⟩,⟨Z2392,Z5872,Z2392,Z2392⟩,⟨(R u121 Z2982 121),(R (R Z7635 u24 24) u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4275 u36 36),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 Z1584 91),(R Z5273 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u98 Z2570 98),(R (R Z6488 u24 24) u88 88),(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3234,Z7842,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z971 91),Z4690,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1903 101),(R Z5454 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2700,(R (R Z6974 u24 24) u88 88),Z2700,Z2700⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z985,Z4718,Z985,Z985⟩,⟨(R u37 Z1961 37),Z5463,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2720 37),(R (R Z6980 u24 24) u88 88),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u72 Z186 72),Z3645,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1254,Z5034,Z1254,Z1254⟩,⟨(R u44 Z2227 44),Z5689,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2861,(R (R Z7337 u24 24) u88 88),Z2861,Z2861⟩⟩,⟨⟨(R u91 Z548 91),Z3873,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1489,Z5125,Z1489,Z1489⟩,⟨Z2404,(R (R Z5981 u24 24) u88 88),Z2404,Z2404⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7641 u24 24) u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4314,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1596 91),Z5304,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2578,Z6570,Z2578,Z2578⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3420,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1037 u88 88),Z4918,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z2000 101),Z5492,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2780,Z7023,Z2780,Z2780⟩⟩,⟨⟨(R Z272 u38 38),Z3697,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1355,Z5058,Z1355,Z1355⟩,⟨(R u37 Z2284 37),Z5751,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2896,Z7383,Z2896,Z2896⟩⟩,⟨⟨Z628,Z4051,Z628,Z628⟩,⟨Z1510,(R Z5150 u36 36),Z1510,Z1510⟩,⟨Z2434,Z6088,Z2434,Z2434⟩,⟨(R u57 Z3118 57),(R (R Z7674 u24 24) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4398,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u98 Z1752 98),Z5346,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2621,Z6744,Z2621,Z2621⟩,Z3272⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3508,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1101,Z4947,Z1101,Z1101⟩,⟨(R u57 Z2083 57),(R Z5548 u36 36),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2807,Z7086,Z2807,Z2807⟩⟩,⟨⟨(R u72 Z386 72),Z3763,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1390 91),Z5081,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2333,(R Z5785 u36 36),Z2333,Z2333⟩,⟨(R u121 Z2934 121),(R (R Z7510 u24 24) u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4138,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1534,Z5175,Z1534,Z1534⟩,⟨(R u80 Z2470 80),(R Z6430 u85 85),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3178,Z7719,Z3178,Z3178⟩⟩,⟨⟨Z894,Z4538,Z894,Z894⟩,⟨Z1811,Z5390,Z1811,Z1811⟩,⟨Z2652,Z6850,Z2652,Z2652⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4996,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u98 Z2160 98),(R Z5613 u36 36),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2840,Z7124,Z2840,Z2840⟩⟩,⟨⟨(R u10 Z472 10),Z3823,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1423 91),Z5102,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2368,Z5849,Z2368,Z2368⟩,⟨(R u57 Z2953 57),(R Z7587 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z712 80),Z4206,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1552,Z5205,Z1552,Z1552⟩,⟨Z2541,(R (R Z6474 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3204,Z7810,Z3204,Z3204⟩⟩,⟨⟨Z930,Z4634,Z930,Z930⟩,⟨(R u37 Z1879 37),Z5431,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2685,Z6923,Z2685,Z2685⟩,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3376,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1005,Z4904,Z1005,Z1005⟩,⟨(R u37 Z1971 37),(R Z5468 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2738 101),Z7001,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3661,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5038,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2235 44),Z5699,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2867,(R (R Z7341 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z557 91),Z3881,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1498 u85 85),Z5129,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2411,Z5998,Z2411,Z2411⟩,⟨(R u44 Z3069 44),(R (R Z7655 u24 24) u88 88),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4330 u36 36),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1628 u24 24),Z5315,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2582,Z6693,Z2582,Z2582⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3446,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1041 u88 88),Z4924,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5503,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2786,Z7027,Z2786,Z2786⟩⟩,⟨⟨Z317,Z3735,Z317,Z317⟩,⟨(R u27 Z1377 27),Z5065,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),(R Z5764 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2907 u88 88),Z7394,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z640,Z4078,Z640,Z640⟩,⟨Z1514,Z5157,Z1514,Z1514⟩,⟨Z2438,Z6154,Z2438,Z2438⟩,⟨(R u121 Z3138 121),(R (R Z7678 u24 24) u88 88),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z826 80),Z4446,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5356,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2630,(R (R (R Z6806 u24 24) u85 85) u88 88),Z2630,Z2630⟩,Z3276⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨Z1105,Z4959,Z1105,Z1105⟩,⟨(R u121 Z2100 121),Z5577,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2815,(R Z7096 u85 85),Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3787,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1394,Z5085,Z1394,Z1394⟩,⟨Z2348,Z5799,Z2348,Z2348⟩,⟨(R u121 Z2939 121),Z7559,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4150 u36 36),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1540,Z5179,Z1540,Z1540⟩,⟨(R u80 Z2477 80),(R (R Z6458 u24 24) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3186,Z7772,Z3186,Z3186⟩⟩,⟨⟨Z904,Z4550,Z904,Z904⟩,⟨(R Z1815 u97 97),Z5400,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2660,Z6860,Z2660,Z2660⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1163,(R Z5013 u36 36),Z1163,Z1163⟩,⟨(R u44 Z2175 44),Z5636,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2847,Z7146,Z2847,Z2847⟩⟩,⟨⟨(R u10 Z480 10),Z3830,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1428 91),Z5110,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2379 u102 102),Z5853,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2975 121),(R Z7607 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z724,Z4226,Z724,Z724⟩,⟨(R u27 Z1564 27),Z5240,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2552,(R (R Z6479 u24 24) u88 88),Z2552,Z2552⟩,⟨Z3208,Z7814,Z3208,Z3208⟩⟩,⟨⟨Z934,Z4659,Z934,Z934⟩,⟨(R u37 Z1885 37),Z5439,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2690,Z6928,Z2690,Z2690⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1018,Z4908,Z1018,Z1018⟩,⟨(R u101 Z1985 101),Z5473,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2754,Z7008,Z2754,Z2754⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3668,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5042,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5734,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z2876,Z7349,Z2876,Z2876⟩⟩,⟨⟨(R u10 Z567 10),Z3890,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1502,Z5135,Z1502,Z1502⟩,⟨Z2421,(R (R Z6054 u24 24) u88 88),Z2421,Z2421⟩,⟨Z3100,(R (R Z7659 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨Z776,Z4350,Z776,Z776⟩,⟨(R u80 Z1642 80),Z5321,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u98 Z2586 98),Z6723,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1057,Z4931,Z1057,Z1057⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5507,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2794,Z7031,Z2794,Z2794⟩⟩,⟨⟨(R Z323 u8 8),Z3745,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1381 91),Z5070,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),(R Z5772 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z2911 u88 88),(R Z7493 u85 85),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z665,Z4098,Z665,Z665⟩,⟨Z1519,Z5166,Z1519,Z1519⟩,⟨(R u44 Z2446 44),(R (R Z6248 u24 24) u88 88),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u121 Z3149 121),(R (R Z7682 u24 24) u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4490,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1765,(R Z5376 u36 36),Z1765,Z1765⟩,⟨Z2642,(R (R Z6821 u24 24) u88 88),Z2642,Z2642⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1115,Z4979,Z1115,Z1115⟩,⟨(R Z2112 u97 97),(R Z5588 u36 36),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2827,(R (R Z7109 u24 24) u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3810,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1398 27),Z5091,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2354 u38 38),Z5820,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2943 121),(R (R (R Z7572 u24 24) u85 85) u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z695 u16 16),Z4166,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1544,Z5185,Z1544,Z1544⟩,⟨(R u57 Z2499 57),(R (R Z6462 u24 24) u88 88),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3194,Z7785,Z3194,Z3194⟩⟩,⟨⟨Z910,(R Z4574 u36 36),Z910,Z910⟩,⟨(R u98 Z1848 98),Z5404,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2673 u36 36),Z6878,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3303⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3614,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1170 u24 24),(R Z5018 u36 36),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2214,Z5650,Z2214,Z2214⟩,⟨Z2853,(R (R (R Z7320 u24 24) u85 85) u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u10 Z484 10),Z3841,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1447,Z5116,Z1447,Z1447⟩,⟨Z2386,Z5869,Z2386,Z2386⟩,⟨(R u121 Z2979 121),(R Z7619 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z742,Z4246,Z742,Z742⟩,⟨(R u27 Z1571 27),Z5245,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2563,(R (R Z6485 u24 24) u88 88),Z2563,Z2563⟩,⟨Z3219,Z7836,Z3219,Z3219⟩⟩,⟨⟨(R u27 Z945 27),Z4678,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1897 101),Z5447,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2695,(R Z6960 u85 85),Z2695,Z2695⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,Z4914,Z1030,Z1030⟩,⟨(R u101 Z1996 101),Z5488,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2776 u38 38),Z7013,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z268 u8 8),Z3691,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1344,Z5049,Z1344,Z1344⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5747,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z2888,Z7371,Z2888,Z2888⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3907,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1506,Z5144,Z1506,Z1506⟩,⟨Z2430,Z6068,Z2430,Z2430⟩,⟨Z3105,(R (R Z7664 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4362,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1654 u88 88),Z5327,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2600,Z6728,Z2600,Z2600⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,Z4937,Z1067,Z1067⟩,⟨(R u72 Z2056 72),Z5529,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R Z2803 u102 102),Z7060,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z352,Z3750,Z352,Z352⟩,⟨(R u91 Z1385 91),Z5074,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),(R Z5779 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2930 121),(R (R Z7506 u24 24) u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z670,Z4114,Z670,Z670⟩,⟨Z1530,Z5171,Z1530,Z1530⟩,⟨Z2463,(R (R (R Z6401 u24 24) u85 85) u88 88),Z2463,Z2463⟩,⟨Z3166,(R (R Z7686 u24 24) u88 88),Z3166,Z3166⟩⟩,⟨⟨(R u65 Z872 65),(R Z4514 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1791,(R Z5380 u36 36),Z1791,Z1791⟩,⟨Z2647,(R (R Z6826 u24 24) u88 88),Z2647,Z2647⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,Z4989,Z1141,Z1141⟩,⟨(R u44 Z2129 44),Z5595,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2833,(R (R Z7114 u24 24) u88 88),Z2833,Z2833⟩⟩,⟨⟨(R Z455 u74 74),Z3816,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1402 27),Z5095,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2361,Z5843,Z2361,Z2361⟩,⟨(R u57 Z2947 57),(R (R (R Z7576 u24 24) u85 85) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z705,Z4182,Z705,Z705⟩,⟨Z1548,Z5190,Z1548,Z1548⟩,⟨(R u121 Z2525 121),(R (R Z6470 u24 24) u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3200,Z7803,Z3200,Z3200⟩⟩,⟨⟨Z921,Z4598,Z921,Z921⟩,⟨(R u98 Z1856 98),Z5412,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2677,Z6897,Z2677,Z2677⟩,Z3311⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3619,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5026,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2221 u108 108),(R Z5665 u36 36),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2857,(R Z7327 u85 85),Z2857,Z2857⟩⟩,⟨⟨(R u27 Z518 27),Z3860,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1469,Z5121,Z1469,Z1469⟩,⟨Z2394,Z5879,Z2394,Z2394⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7637 u24 24) u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4278,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1586 91),Z5285,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2571,(R (R Z6489 u24 24) u88 88),Z2571,Z2571⟩,⟨Z3239,Z7846,Z3239,Z3239⟩⟩,⟨⟨(R u91 Z973 91),Z4694,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5457,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u37 Z2703 37),(R (R Z6976 u24 24) u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z4722,Z989,Z989⟩,⟨(R u37 Z1962 37),(R Z5465 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2729 101),(R (R Z6981 u24 24) u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z187,Z3647,Z187,Z187⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5035,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2229 44),Z5690,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2862,(R (R Z7338 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u91 Z550 91),Z3874,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1494 u85 85),Z5126,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2406,(R (R Z5982 u24 24) u88 88),Z2406,Z2406⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7642 u24 24) u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4318,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1597 91),Z5305,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2579 98),Z6614,(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3251⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3441,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),Z4919,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2009,Z5493,Z2009,Z2009⟩,⟨Z2781,Z7024,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z287 72),Z3725,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1356 u74 74),Z5059,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2285 37),Z5752,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2897,Z7384,Z2897,Z2897⟩⟩,⟨⟨Z630,Z4054,Z630,Z630⟩,⟨Z1511,(R Z5151 u36 36),Z1511,Z1511⟩,⟨Z2435,(R (R Z6122 u24 24) u88 88),Z2435,Z2435⟩,⟨(R u121 Z3132 121),(R (R Z7675 u24 24) u88 88),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4406,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u98 Z1753 98),Z5347,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2623,(R (R Z6767 u24 24) u88 88),Z2623,Z2623⟩,Z3273⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3510,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,Z4949,Z1102,Z1102⟩,⟨Z2086,Z5561,Z2086,Z2086⟩,⟨Z2808,Z7090,Z2808,Z2808⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3776,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1391 91),Z5082,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2341,(R Z5786 u36 36),Z2341,Z2341⟩,⟨(R u121 Z2935 121),(R (R Z7511 u24 24) u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z679,Z4139,Z679,Z679⟩,⟨Z1535,Z5176,Z1535,Z1535⟩,⟨(R u80 Z2471 80),(R (R Z6450 u24 24) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3180,Z7728,Z3180,Z3180⟩⟩,⟨⟨Z896,Z4539,Z896,Z896⟩,⟨(R Z1812 u97 97),Z5394,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2654,Z6852,Z2654,Z2654⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),Z4997,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5625,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2841,Z7140,Z2841,Z2841⟩⟩,⟨⟨(R u10 Z473 10),Z3824,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨(R u91 Z1424 91),Z5103,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2374,Z5850,Z2374,Z2374⟩,⟨(R u57 Z2955 57),(R Z7599 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z713 80),Z4210,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1554 27),Z5215,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2542,(R (R Z6476 u24 24) u88 88),Z2542,Z2542⟩,⟨Z3205,Z7811,Z3205,Z3205⟩⟩,⟨⟨Z931,Z4650,Z931,Z931⟩,⟨(R u37 Z1880 37),Z5432,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2686,Z6924,Z2686,Z2686⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1009,Z4905,Z1009,Z1009⟩,⟨(R u37 Z1972 37),(R Z5469 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2740 101),Z7003,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3663,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5039,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2236 44),Z5702,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2870,(R (R Z7342 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u91 Z558 91),Z3882,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1499 u85 85),Z5131,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2414,Z6016,Z2414,Z2414⟩,⟨Z3074,(R (R Z7656 u24 24) u88 88),Z3074,Z3074⟩⟩,⟨⟨Z764,Z4334,Z764,Z764⟩,⟨(R Z1629 u16 16),(R Z5317 u36 36),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u98 Z2583 98),Z6713,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3447,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1043,Z4925,Z1043,Z1043⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5504,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2788,Z7028,Z2788,Z2788⟩⟩,⟨⟨Z320,Z3739,Z320,Z320⟩,⟨(R u91 Z1378 91),Z5066,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),(R Z5765 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z2908 u88 88),Z7396,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z643,(R Z4082 u36 36),Z643,Z643⟩,⟨Z1515,Z5158,Z1515,Z1515⟩,⟨(R u44 Z2440 44),Z6158,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u121 Z3142 121),(R (R Z7679 u24 24) u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z830,Z4462,Z830,Z830⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5360,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2632,(R Z6812 u85 85),Z2632,Z2632⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3524,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,Z4963,Z1112,Z1112⟩,⟨(R u121 Z2102 121),Z5579,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2817,(R Z7099 u85 85),Z2817,Z2817⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3789,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u27 Z1395 27),Z5086,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),Z5811,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2940 121),(R (R (R Z7567 u24 24) u85 85) u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4154,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1541,Z5180,Z1541,Z1541⟩,⟨(R u80 Z2481 80),(R (R Z6459 u24 24) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3187,Z7774,Z3187,Z3187⟩⟩,⟨⟨Z906,(R Z4558 u36 36),Z906,Z906⟩,⟨(R Z1817 u97 97),Z5401,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2662,Z6861,Z2662,Z2662⟩,Z3299⟩⟩,⟨⟨⟨Z139,Z3595,Z139,Z139⟩,⟨Z1164,(R Z5014 u36 36),Z1164,Z1164⟩,⟨Z2207,Z5644,Z2207,Z2207⟩,⟨Z2849,Z7148,Z2849,Z2849⟩⟩,⟨⟨(R u10 Z481 10),Z3835,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1429 91),Z5112,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2380 u102 102),Z5854,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2976 121),(R Z7608 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z735,Z4230,Z735,Z735⟩,⟨(R u27 Z1565 27),Z5241,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2554,(R (R Z6480 u24 24) u88 88),Z2554,Z2554⟩,⟨Z3209,Z7815,Z3209,Z3209⟩⟩,⟨⟨Z935,Z4662,Z935,Z935⟩,⟨(R (R u37 Z1888 37) u38 38),Z5440,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2691,Z6931,Z2691,Z2691⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1019,Z4909,Z1019,Z1019⟩,⟨(R u101 Z1986 101),Z5474,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2762,Z7010,Z2762,Z2762⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3670,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1307,Z5044,Z1307,Z1307⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5735,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R Z2883 u24 24),Z7362,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3891,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1503,Z5136,Z1503,Z1503⟩,⟨Z2425,(R (R Z6055 u24 24) u88 88),Z2425,Z2425⟩,⟨(R Z3101 u108 108),(R (R Z7661 u24 24) u88 88),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z804 80),Z4353,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u80 Z1644 80),Z5322,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u98 Z2587 98),Z6725,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3265⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3463,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1063,Z4932,Z1063,Z1063⟩,⟨Z2042,Z5508,Z2042,Z2042⟩,⟨Z2797,Z7032,Z2797,Z2797⟩⟩,⟨⟨(R Z324 u8 8),Z3746,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1382 91),Z5071,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),(R Z5774 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2916 57),(R (R Z7501 u24 24) u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z666,Z4106,Z666,Z666⟩,⟨Z1520,Z5167,Z1520,Z1520⟩,⟨(R u44 Z2447 44),Z6261,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R u121 Z3150 121),(R (R Z7683 u24 24) u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u1 Z842 1),Z4498,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R Z1786 u36 36),(R Z5377 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2644,(R (R Z6823 u24 24) u88 88),Z2644,Z2644⟩,Z3281⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1138,Z4983,Z1138,Z1138⟩,⟨Z2117,Z5589,Z2117,Z2117⟩,⟨Z2829,(R (R Z7110 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z443 65),Z3811,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1399 27),(R Z5092 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2355 u38 38),Z5832,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2944 121),(R (R (R Z7573 u24 24) u85 85) u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4170,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1545,Z5187,Z1545,Z1545⟩,⟨(R u121 Z2516 121),(R (R Z6463 u24 24) u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3195,Z7787,Z3195,Z3195⟩⟩,⟨⟨Z913,(R Z4575 u36 36),Z913,Z913⟩,⟨Z1850,Z5405,Z1850,Z1850⟩,⟨Z2674,Z6879,Z2674,Z2674⟩,Z3306⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3615,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1193,(R Z5019 u36 36),Z1193,Z1193⟩,⟨(R Z2217 u108 108),Z5656,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2854,(R Z7321 u85 85),Z2854,Z2854⟩⟩,⟨⟨(R u10 Z485 10),Z3854,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1455,(R Z5117 u36 36),Z1455,Z1455⟩,⟨Z2388,Z5870,Z2388,Z2388⟩,⟨(R u121 Z2980 121),(R Z7629 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z744,Z4254,Z744,Z744⟩,⟨(R u27 Z1572 27),Z5251,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2565 u34 34),(R (R Z6486 u24 24) u88 88),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3221,Z7838,Z3221,Z3221⟩⟩,⟨⟨(R u27 Z954 27),Z4682,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1901 101),Z5450,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2698,(R (R Z6971 u24 24) u88 88),Z2698,Z2698⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1031,Z4915,Z1031,Z1031⟩,⟨(R u101 Z1997 101),Z5489,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2777 u38 38),Z7014,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3692,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1346,Z5051,Z1346,Z1346⟩,⟨Z2276,Z5748,Z2276,Z2276⟩,⟨Z2890,Z7373,Z2890,Z2890⟩⟩,⟨⟨Z618,Z3927,Z618,Z618⟩,⟨Z1507,Z5145,Z1507,Z1507⟩,⟨Z2431,Z6070,Z2431,Z2431⟩,⟨(R u57 Z3106 57),(R (R Z7665 u24 24) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4378,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5333,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2604,Z6729,Z2604,Z2604⟩,Z3269⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3491,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1068,Z4939,Z1068,Z1068⟩,⟨(R u72 Z2057 72),(R Z5545 u36 36),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R Z2804 u102 102),Z7062,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3752,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1387 91),Z5075,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,(R Z5780 u36 36),Z2325,Z2325⟩,⟨(R u121 Z2931 121),(R (R Z7507 u24 24) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,⟨Z1531,Z5172,Z1531,Z1531⟩,⟨Z2464,(R (R (R Z6402 u24 24) u85 85) u88 88),Z2464,Z2464⟩,⟨Z3172,(R (R Z7687 u24 24) u88 88),Z3172,Z3172⟩⟩,⟨⟨(R Z878 u85 85),(R Z4515 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1799,Z5382,Z1799,Z1799⟩,⟨Z2648,(R (R Z6827 u24 24) u88 88),Z2648,Z2648⟩,Z3285⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z4992 u36 36),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z5596,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2834,(R (R Z7115 u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u10 Z460 10),Z3817,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u27 Z1404 27),Z5098,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2362,Z5844,Z2362,Z2362⟩,⟨(R u57 Z2948 57),(R (R (R Z7577 u24 24) u85 85) u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z706,Z4186,Z706,Z706⟩,⟨Z1549,Z5191,Z1549,Z1549⟩,⟨(R u121 Z2529 121),(R (R Z6471 u24 24) u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3201,Z7804,Z3201,Z3201⟩⟩,⟨⟨Z922,Z4610,Z922,Z922⟩,⟨(R u98 Z1857 98),Z5416,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2680,Z6899,Z2680,Z2680⟩,Z3312⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3620,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5027,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2222,(R Z5669 u36 36),Z2222,Z2222⟩,⟨Z2858,(R (R Z7332 u24 24) u88 88),Z2858,Z2858⟩⟩,⟨⟨(R u27 Z522 27),Z3861,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1470,Z5122,Z1470,Z1470⟩,⟨Z2395,Z5954,Z2395,Z2395⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7638 u24 24) u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4286,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1590 91),Z5293,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2573 98),(R (R Z6490 u24 24) u88 88),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3240,Z7849,Z3240,Z3240⟩⟩,⟨⟨(R u91 Z977 91),Z4702,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1958,Z5460,Z1958,Z1958⟩,⟨(R u37 Z2708 37),(R (R Z6977 u24 24) u88 88),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z992,Z4726,Z992,Z992⟩,⟨(R u37 Z1969 37),(R Z5466 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2732 101),Z6986,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z191,Z3649,Z191,Z191⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5036,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2230 44),Z5691,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2864,(R (R Z7339 u24 24) u88 88),Z2864,Z2864⟩⟩,⟨⟨(R u91 Z554 91),Z3875,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1495 u85 85),Z5127,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2407,(R (R Z5983 u24 24) u88 88),Z2407,Z2407⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7652 u24 24) u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4322,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1598 91),Z5307,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2580,Z6618,Z2580,Z2580⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,Z4921,Z1039,Z1039⟩,⟨Z2011,Z5495,Z2011,Z2011⟩,⟨Z2783,Z7025,Z2783,Z2783⟩⟩,⟨⟨(R Z298 u102 102),Z3727,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1357 u74 74),Z5060,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2291 37),(R Z5757 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2899,Z7387,Z2899,Z2899⟩⟩,⟨⟨Z634,Z4062,Z634,Z634⟩,⟨Z1512,(R Z5153 u36 36),Z1512,Z1512⟩,⟨(R u44 Z2436 44),(R (R Z6124 u24 24) u88 88),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3136 121),(R (R Z7676 u24 24) u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4414,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u98 Z1754 98),Z5349,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2626,Z6775,Z2626,Z2626⟩,Z3274⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3517,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1103,Z4957,Z1103,Z1103⟩,⟨(R u121 Z2093 121),Z5567,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2811,Z7094,Z2811,Z2811⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3783,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1392 91),Z5083,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2342,Z5789,Z2342,Z2342⟩,⟨(R u121 Z2936 121),Z7531,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z680,Z4142,Z680,Z680⟩,⟨Z1537,Z5177,Z1537,Z1537⟩,⟨Z2475,(R (R Z6452 u24 24) u88 88),Z2475,Z2475⟩,⟨Z3181,Z7770,Z3181,Z3181⟩⟩,⟨⟨Z898,Z4542,Z898,Z898⟩,⟨(R Z1813 u97 97),Z5398,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2656,Z6858,Z2656,Z2656⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z4999,Z1148,Z1148⟩,⟨Z2170,Z5631,Z2170,Z2170⟩,⟨Z2843,Z7141,Z2843,Z2843⟩⟩,⟨⟨(R u10 Z475 10),Z3825,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1425 91),Z5107,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2376 u102 102),Z5851,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2973 121),(R Z7604 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z717,(R Z4214 u36 36),Z717,Z717⟩,⟨(R u27 Z1558 27),Z5235,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2545,(R (R Z6477 u24 24) u88 88),Z2545,Z2545⟩,⟨Z3206,Z7812,Z3206,Z3206⟩⟩,⟨⟨Z932,Z4657,Z932,Z932⟩,⟨(R u37 Z1882 37),(R Z5433 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2687,Z6926,Z2687,Z2687⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3380,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1011 u24 24),Z4906,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u37 Z1973 37),(R Z5470 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2748 u85 85),Z7004,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3665,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5040,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2239 44),Z5703,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2871,Z7344,Z2871,Z2871⟩⟩,⟨⟨Z560,Z3883,Z560,Z560⟩,⟨Z1500,Z5132,Z1500,Z1500⟩,⟨Z2416,Z6030,Z2416,Z2416⟩,⟨Z3096,(R (R Z7657 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z765,Z4342,Z765,Z765⟩,⟨(R (R Z1631 u16 16) u24 24),Z5318,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u98 Z2584 98),(R Z6718 u85 85),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3262⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3456,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1044,Z4928,Z1044,Z1044⟩,⟨(R (R Z2035 u8 8) u38 38),Z5505,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2790,Z7029,Z2790,Z2790⟩⟩,⟨⟨(R Z321 u8 8),Z3742,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1379 91),Z5067,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),(R Z5770 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z2909 u88 88),(R (R (R Z7489 u24 24) u85 85) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z651,Z4086,Z651,Z651⟩,⟨Z1517,Z5162,Z1517,Z1517⟩,⟨(R u44 Z2441 44),Z6166,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u121 Z3143 121),(R (R Z7680 u24 24) u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4470,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5367,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2639,(R (R Z6818 u24 24) u88 88),Z2639,Z2639⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3525,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1113,Z4967,Z1113,Z1113⟩,⟨(R u121 Z2106 121),Z5581,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2819,(R Z7101 u85 85),Z2819,Z2819⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3792,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u27 Z1396 27),Z5089,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2351 u38 38),Z5813,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2941 121),(R (R (R Z7569 u24 24) u85 85) u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4158,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1542,Z5181,Z1542,Z1542⟩,⟨(R Z2482 u108 108),(R (R Z6460 u24 24) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3192,Z7775,Z3192,Z3192⟩⟩,⟨⟨Z907,(R Z4562 u36 36),Z907,Z907⟩,⟨(R u98 Z1845 98),Z5402,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2665,Z6870,Z2665,Z2665⟩,Z3301⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨Z1167,(R Z5015 u36 36),Z1167,Z1167⟩,⟨Z2209,Z5647,Z2209,Z2209⟩,⟨Z2850,(R (R Z7308 u24 24) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u10 Z482 10),Z3837,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1430 91),Z5113,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2381 u102 102),Z5857,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2977 121),(R Z7610 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z738,Z4239,Z738,Z738⟩,⟨(R u27 Z1566 27),Z5242,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2556,(R (R Z6482 u24 24) u88 88),Z2556,Z2556⟩,⟨Z3210,Z7833,Z3210,Z3210⟩⟩,⟨⟨Z936,Z4666,Z936,Z936⟩,⟨(R u101 Z1895 101),Z5441,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2692,(R (R Z6947 u24 24) u88 88),Z2692,Z2692⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1025,(R Z4911 u36 36),Z1025,Z1025⟩,⟨(R u101 Z1987 101),Z5478,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2764,Z7011,Z2764,Z2764⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3689,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u10 Z1324 10),Z5045,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z5736,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨Z2886,Z7366,Z2886,Z2886⟩⟩,⟨⟨(R u80 Z596 80),Z3899,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1504,Z5137,Z1504,Z1504⟩,⟨Z2427,(R (R Z6056 u24 24) u88 88),Z2427,Z2427⟩,⟨(R Z3102 u108 108),(R (R Z7662 u24 24) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4354,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u80 Z1648 80),Z5323,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2589,Z6726,Z2589,Z2589⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1065,Z4934,Z1065,Z1065⟩,⟨(R u72 Z2047 72),Z5516,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R Z2800 u102 102),Z7033,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z326,Z3747,Z326,Z326⟩,⟨(R u91 Z1383 91),Z5072,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),(R Z5775 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2923 57),(R (R Z7503 u24 24) u88 88),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z668,Z4107,Z668,Z668⟩,⟨Z1527,Z5168,Z1527,Z1527⟩,⟨Z2449,(R (R Z6354 u24 24) u88 88),Z2449,Z2449⟩,⟨Z3155,(R (R Z7684 u24 24) u88 88),Z3155,Z3155⟩⟩,⟨⟨(R u65 Z859 65),Z4502,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1787 u36 36),(R Z5378 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,(R (R Z6824 u24 24) u88 88),Z2645,Z2645⟩,Z3282⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,Z4985,Z1139,Z1139⟩,⟨(R u44 Z2118 44),Z5591,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2830,(R (R Z7112 u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z447 65),Z3813,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1400 27),Z5093,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2356,Z5834,Z2356,Z2356⟩,⟨(R u121 Z2945 121),(R (R (R Z7574 u24 24) u85 85) u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4174,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1546,Z5188,Z1546,Z1546⟩,⟨(R u121 Z2519 121),(R (R Z6464 u24 24) u88 88),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3198,Z7789,Z3198,Z3198⟩⟩,⟨⟨Z914,(R Z4578 u36 36),Z914,Z914⟩,⟨Z1851,Z5408,Z1851,Z1851⟩,⟨Z2675,(R (R Z6889 u24 24) u88 88),Z2675,Z2675⟩,Z3307⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3616,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1194,Z5021,Z1194,Z1194⟩,⟨(R Z2219 u108 108),Z5659,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2855,(R Z7323 u85 85),Z2855,Z2855⟩⟩,⟨⟨Z512,Z3858,Z512,Z512⟩,⟨Z1461,Z5119,Z1461,Z1461⟩,⟨Z2389,Z5871,Z2389,Z2389⟩,⟨(R u121 Z2981 121),(R (R Z7634 u24 24) u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4274 u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1580 91),Z5255,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2568,(R (R Z6487 u24 24) u88 88),Z2568,Z2568⟩,⟨Z3233,Z7839,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z967 91),Z4686,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1902 101),Z5452,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2699,(R (R Z6973 u24 24) u88 88),Z2699,Z2699⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,Z4916,Z1035,Z1035⟩,⟨(R u101 Z1998 101),Z5490,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2778 u38 38),Z7015,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3694,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1351,Z5053,Z1351,Z1351⟩,⟨(R u37 Z2278 37),Z5749,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2891,Z7374,Z2891,Z2891⟩⟩,⟨⟨Z621,Z3931,Z621,Z621⟩,⟨Z1508,Z5146,Z1508,Z1508⟩,⟨Z2432,Z6084,Z2432,Z2432⟩,⟨(R u57 Z3111 57),(R (R Z7666 u24 24) u88 88),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4382 u36 36),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5342 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2616,Z6730,Z2616,Z2616⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z4940,Z1095,Z1095⟩,⟨(R Z2058 u102 102),(R Z5546 u36 36),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R Z2805 u102 102),Z7065,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u72 Z383 72),Z3754,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1388 91),Z5076,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,(R Z5783 u36 36),Z2329,Z2329⟩,⟨(R u121 Z2932 121),(R (R Z7508 u24 24) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4130,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1532,Z5173,Z1532,Z1532⟩,⟨(R u80 Z2465 80),(R (R (R Z6403 u24 24) u85 85) u88 88),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3173,Z7701,Z3173,Z3173⟩⟩,⟨⟨Z883,Z4526,Z883,Z883⟩,⟨Z1800,Z5383,Z1800,Z1800⟩,⟨Z2649,(R (R Z6828 u24 24) u88 88),Z2649,Z2649⟩,Z3290⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4994,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u10 Z2136 10),Z5601,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨Z2837,(R (R Z7116 u24 24) u88 88),Z2837,Z2837⟩⟩,⟨⟨(R u10 Z463 10),Z3818,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u91 Z1421 91),Z5099,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2365,Z5847,Z2365,Z2365⟩,⟨(R u57 Z2950 57),(R Z7582 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z707,Z4198,Z707,Z707⟩,⟨Z1550,Z5192,Z1550,Z1550⟩,⟨(R u121 Z2532 121),(R (R Z6472 u24 24) u88 88),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3202,Z7807,Z3202,Z3202⟩⟩,⟨⟨Z925,Z4614,Z925,Z925⟩,⟨(R u98 Z1860 98),(R Z5421 u36 36),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2681,(R (R Z6920 u24 24) u88 88),Z2681,Z2681⟩,Z3313⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3642,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5029,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2224 44),Z5687,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2859,(R (R Z7334 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u27 Z531 27),Z3866,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1476,Z5123,Z1476,Z1476⟩,⟨Z2401,Z5956,Z2401,Z2401⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7639 u24 24) u88 88),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z752 80),Z4290,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1591 91),Z5294,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,(R (R Z6491 u24 24) u88 88),Z2574,Z2574⟩,⟨Z3245,Z7850,Z3245,Z3245⟩⟩,⟨⟨(R u91 Z979 91),Z4710,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1959 37),Z5461,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2710 37),(R (R Z6978 u24 24) u88 88),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3355⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35565 ok35565)
