import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s41144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171569856) (lf 8707863086577828479002) (lf 57349)) (node (lf 12148121763) (lf 963880280748900424) (lf 12148121763) (lf 12148121763)) (node (lf 35738221944865) (lf 9371909854331165917228) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789603) (lf 1062971565098647603) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828892453707914) (lf 3424565) (lf 130855037943876) (lf 918828892453707914)) (node (lf 131403519221903) (lf 105564391079976) (lf 131403519221903) (lf 131403519221903)) (node (lf 647179) (lf 806221308240166920) (lf 647179) (lf 647179)) (node (lf 139104396091621) (lf 8117414143935113560072) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101715631349897) (lf 3309933) (lf 1153043558988234832) (lf 101715631349897)) (node (lf 974887) (lf 16107880534) (lf 974887) (lf 974887)) (node (lf 1540295950055694358) (lf 1112518859862933518) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 8121131061) (lf 129751768203276) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636696870927) (lf 1035913685531148316) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221977629) (lf 8412616103305648078876) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218709) (lf 16577691740) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 8781442890692871716878) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 872488965) (lf 3178761) (lf 8191147090228696973344) (lf 872488965)) (node (lf 11342766215) (lf 1035951068926492768) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728441) (lf 1080969476167958586) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 8190984947447971807240) (lf 16443547845) (lf 16443547845))) (node (node (lf 1728659) (lf 3408193) (lf 7231970450385677025328) (lf 1728659)) (node (lf 1369121227842879528) (lf 16107536428) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1062970472097415308) (lf 990866690986631176) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 8707854069482969071624) (lf 1957999) (lf 1957999))) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023575) (lf 16913399932) (lf 2023575) (lf 2023575)) (node (lf 16711868617) (lf 135800021450778) (lf 16711868617) (lf 16711868617)) (node (lf 991351) (lf 8707745985290935238668) (lf 991351) (lf 991351))) (node (node (lf 105014032031887) (lf 774711504212951080) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187741) (lf 1080989265364287516) (lf 106115557187741) (lf 106115557187741)) (node (lf 69825364451359) (lf 990888681219186736) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634747966) (lf 8781641049076476379150) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1171591) (lf 3375385) (lf 1062937480238071840) (lf 1171591)) (node (lf 11879653513) (lf 126454038577176) (lf 11879653513) (lf 11879653513)) (node (lf 55531042054213) (lf 9150539933640156676168) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778593321) (lf 84671522357256) (lf 6778593321) (lf 6778593321))) (node (node (lf 116560313417880) (lf 3244369) (lf 8781650074967428808752) (lf 116560313417880)) (node (lf 1080969475564880040) (lf 123157382692916) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698586323) (lf 16577036300) (lf 14698586323) (lf 14698586323)) (node (lf 1144046262788374702) (lf 8117206980551277395980) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 51131384569869) (lf 11275427880) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622837) (lf 6346436651858344083484) (lf 16711622837) (lf 16711622837)) (node (lf 1117010369560772760) (lf 882793492458659872) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389615675) (lf 9445795892225754628108) (lf 8389615675) (lf 8389615675))) (node (node (lf 53328528793625) (lf 1144008872681259052) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697964) (lf 1144046257351671838) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1008928926708973726) (lf 1112510066856788028) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023841401) (lf 107762474844186) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 109962438312073) (lf 3211553) (lf 120958090969136) (lf 109962438312073)) (node (lf 130304007577741) (lf 138548935098396) (lf 130304007577741) (lf 130304007577741)) (node (lf 15436792008) (lf 1080989269927690336) (lf 15436792008) (lf 15436792008)) (node (lf 16846282987) (lf 9445453616455050592264) (lf 16846282987) (lf 16846282987))) (node (node (lf 1261025489527685128) (lf 3293533) (lf 8191345268403510935620) (lf 1261025489527685128)) (node (lf 12685090997) (lf 126456722931776) (lf 12685090997) (lf 12685090997)) (node (lf 121510330785989) (lf 1153019920293822476) (lf 121510330785989) (lf 121510330785989)) (node (lf 111830139851395718072385586) (lf 87970325725196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506840682637) (lf 1966147) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126004373065261234) (lf 9150359765465805717532) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846119067) (lf 1153009474127421472) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 8781370833098833657870) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123708011454623) (lf 1144013270727770164) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575599) (lf 1117024660258488360) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976316379168) (lf 122052099571763) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304358969537) (lf 8781496940485470027802) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 90119) (lf 3162371) (lf 96767761055776) (lf 90119)) (node (lf 15369347241) (lf 131954818244680) (lf 15369347241) (lf 15369347241)) (node (lf 70922862534705) (lf 1080969475362652206) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876069) (lf 1071978765091717214) (lf 1876069) (lf 1876069))) (node (node (lf 9961593105863866925062) (lf 3408183) (lf 15838576720) (lf 9961593105863866925062)) (node (lf 1071961176731410598) (lf 126455112319016) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1925325) (lf 806229004821676040) (lf 1925325) (lf 1925325)) (node (lf 139104396091565) (lf 882780299124572168) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269787) (lf 3309935) (lf 8707863122861712195676) (lf 1269787)) (node (lf 1564857) (lf 16107962464) (lf 1564857) (lf 1564857)) (node (lf 14967038103) (lf 1153057303823384590) (lf 14967038103) (lf 14967038103)) (node (lf 7852433461) (lf 792710505600253964) (lf 7852433461) (lf 7852433461))) (node (node (lf 86441664369572064459407374) (lf 1144000076588236828) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723839311901) (lf 9298059818845317169180) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053652125) (lf 15838576691) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304224522429) (lf 8781496933888400261134) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 8117414157129253093408) (lf 1006706695)) (node (lf 11745419399) (lf 1135030260728823904) (lf 11745419399) (lf 11745419399)) (node (lf 106115288670369) (lf 1117024661466447930) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911075) (lf 5682236760618164142088) (lf 16040911075) (lf 16040911075))) (node (node (lf 10537345171) (lf 3178821) (lf 8117450194722365145136) (lf 10537345171)) (node (lf 132503030849709) (lf 102266258800686) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449862223) (lf 1071931485487259656) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538450182222) (lf 8781650052977196253192) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 8043618171440365453450) (lf 3416479) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825639465) (lf 139654889193596) (lf 3825639465) (lf 3825639465)) (node (lf 16711950549) (lf 999897533902471194) (lf 16711950549) (lf 16711950549)) (node (lf 2040055) (lf 999876089399083020) (lf 2040055) (lf 2040055))) (node (node (lf 122608365592719) (lf 900812293779554344) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021037) (lf 9150620974244193681436) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424664186910) (lf 999895882286219312) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 141304358887647) (lf 9445732842930482954254) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 40134926082057) (lf 3522841) (lf 8707854082677108604960) (lf 40134926082057)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 11953940565910645915652) (lf 1080989268317077576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843396739112) (lf 8117261021547782684680) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 5838725143) (lf 3375445) (lf 8781532987974186729532) (lf 5838725143)) (node (lf 483379) (lf 109963645616186) (lf 483379) (lf 483379)) (node (lf 14698569875) (lf 1112492471449255948) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107185) (lf 9445372553860781031436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 103914654638235) (lf 12080144436) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416524441) (lf 7895963154052764991516) (lf 12416524441) (lf 12416524441)) (node (lf 6376104027) (lf 98417028759584) (lf 6376104027) (lf 6376104027)) (node (lf 16980599019) (lf 6936669404126758780942) (lf 16980599019) (lf 16980599019))) (node (node (lf 53330676293661) (lf 1035923581135798318) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808193998979228) (lf 1080962877890134056) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 1071960077420576828) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 130852219371546) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1155211) (lf 3375405) (lf 140749300564016) (lf 1155211)) (node (lf 130304812884109) (lf 102265185058846) (lf 130304812884109) (lf 130304812884109)) (node (lf 15436791942) (lf 9298276029010826690656) (lf 15436791942) (lf 15436791942)) (node (lf 59930565189677) (lf 9127460872) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1261038684137005064) (lf 3277151) (lf 8707863109667572662340) (lf 1261038684137005064)) (node (lf 16443187381) (lf 139650862661696) (lf 16443187381) (lf 16443187381)) (node (lf 16443482325) (lf 9529876494) (lf 16443482325) (lf 16443482325)) (node (lf 2007219) (lf 720652911562194956) (lf 2007219) (lf 2007219))) (node (node (lf 14832607389) (lf 756688309610414104) (lf 14832607389) (lf 14832607389)) (node (lf 1548349) (lf 7084360458003596869660) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 16577331248) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 107761669537806) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123708011454617) (lf 1035930178205564986) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 9297969755648862617644) (lf 12819325087) (lf 12819325087)) (node (lf 17248821471) (lf 135805524607056) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751857) (lf 8707745992987516633114) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 120957017227296) (lf 77978150488493595035746308)) (node (lf 125355869667490) (lf 131955623551060) (lf 125355869667490) (lf 125355869667490)) (node (lf 96718788228421268288241696) (lf 7084387492795500675124) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 5239505895649074839560) (lf 7315693637) (lf 7315693637))) (node (node (lf 95667109314694) (lf 3391803) (lf 129757136912476) (lf 95667109314694)) (node (lf 1071961176664227982) (lf 139649252048936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925259) (lf 12013600776) (lf 1925259) (lf 1925259)) (node (lf 130307497500845) (lf 8781532959386884407304) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 85232590957989897477251082) (lf 3506547) (lf 9445804943405474496604) (lf 85232590957989897477251082)) (node (lf 1564851) (lf 126459138850916) (lf 1564851) (lf 1564851)) (node (lf 14967038103) (lf 16577151002) (lf 14967038103) (lf 14967038103)) (node (lf 16712114357) (lf 8781442889593360089100) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326811) (lf 900806796221415454) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570745373) (lf 8412679153700431380508) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976811278492) (lf 15972810803) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513900345131228) (lf 8707745986390446866446) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617368583) (lf 3293453) (lf 882793493264105504) (lf 2617368583)) (node (lf 1384489) (lf 1135033559263707238) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 9298167925027583557696) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121016421) (lf 6936615357632695353352) (lf 8121016421) (lf 8121016421))) (node (node (lf 12147990681) (lf 3293509) (lf 990888681219424304) (lf 12147990681)) (node (lf 106114751766697) (lf 126455514972206) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513262256791076936) (lf 806222408020246540) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192090855) (lf 9445804897225986129928) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 33537319477275) (lf 3383707) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543129) (lf 1080987066072563736) (lf 4362543129) (lf 4362543129)) (node (lf 16711852185) (lf 10737836064) (lf 16711852185) (lf 16711852185)) (node (lf 2039929) (lf 8191345237617185357836) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104910) (lf 1035920282600914984) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472885) (lf 9298275991627431346204) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025195679) (lf 1071953475719815216) (lf 123710025195679) (lf 123710025195679)) (node (lf 140204578824383) (lf 87971265249306) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740205152083657170950) (lf 3293467) (lf 8781650066171335786528) (lf 9740205152083657170950)) (node (lf 59927477723149) (lf 105563585773596) (lf 59927477723149) (lf 59927477723149)) (node (lf 116561924391109) (lf 1135039060915486792) (lf 116561924391109) (lf 116561924391109)) (node (lf 7315742819) (lf 87970057289736) (lf 7315742819) (lf 7315742819))) (node (node (lf 14429659287) (lf 3359063) (lf 8781641074365243818044) (lf 14429659287)) (node (lf 1532083) (lf 136351925076026) (lf 1532083) (lf 1532083)) (node (lf 64327672045637) (lf 76973800554508) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507124990128) (lf 6936669403027247153164) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14832345243) (lf 13422362691) (lf 14832345243) (lf 14832345243)) (node (lf 1531963) (lf 1080956280014962716) (lf 1531963) (lf 1531963)) (node (lf 14967087323) (lf 1112510064977739808) (lf 14967087323) (lf 14967087323)) (node (lf 17114816731) (lf 87970459942926) (lf 17114816731) (lf 17114816731))) (node (node (lf 10625756967207516225564) (lf 900818890849321012) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592287) (lf 8265042157312772997160) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329681) (lf 1112511166905303108) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889394241) (lf 8117360110635189665818) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 24740957888517) (lf 3440943) (lf 122058407919676) (lf 24740957888517)) (node (lf 61026184060943) (lf 125354929586206) (lf 61026184060943) (lf 61026184060943)) (node (lf 4899512329) (lf 1117024664285020260) (lf 4899512329) (lf 4899512329)) (node (lf 1639370194860933164) (lf 130851011411976) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 88520954929289) (lf 3440993) (lf 9445795923012080205892) (lf 88520954929289)) (node (lf 2007221) (lf 136352864600136) (lf 2007221) (lf 2007221)) (node (lf 2007253) (lf 846775145766289422) (lf 2007253) (lf 2007253)) (node (lf 2056419) (lf 8781370831999322030092) (lf 2056419) (lf 2056419))) (node (node (lf 18144022454295) (lf 1116976279800709144) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723839311931) (lf 7379535384781250838556) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 13154803780) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 129751902421006) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1008911880453079196) (lf 963875882702389312) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325151) (lf 9150449846254446313516) (lf 17114325151) (lf 17114325151)) (node (lf 15101304993) (lf 140746078945331) (lf 15101304993) (lf 15101304993)) (node (lf 141304224686273) (lf 999883785980477466) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 140748226822176) (lf 1204363)) (node (lf 3154452519) (lf 131955757768790) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744817) (lf 9298023803242437673012) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789637) (lf 6936606350433440595976) (lf 15369789637) (lf 15369789637))) (node (node (lf 1812127763) (lf 3195197) (lf 130856782774366) (lf 1812127763)) (node (lf 35737416622121) (lf 105564659515436) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758931085) (lf 846775145363636232) (lf 13758931085) (lf 13758931085)) (node (lf 8855504637150434525356) (lf 1062924286098538504) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 102815008792731) (lf 3424633) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564823) (lf 139653278580836) (lf 1564823) (lf 1564823)) (node (lf 14430150809) (lf 846775146571595802) (lf 14430150809) (lf 14430150809)) (node (lf 16443547861) (lf 8781496932788888633356) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326799) (lf 1026907585788018718) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714816837451367415836) (lf 1080987066340999196) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332690034719) (lf 846773490995847216) (lf 53332690034719) (lf 53332690034719)) (node (lf 9335178535360133824700) (lf 1071934784022380558) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208302727) (lf 3244303) (lf 8781532972581023940640) (lf 11208302727)) (node (lf 11879653543) (lf 139654083993726) (lf 11879653543) (lf 11879653543)) (node (lf 9445602264933327044768) (lf 1135039060378615872) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121016361) (lf 8707502788712033533960) (lf 8121016361) (lf 8121016361))) (node (node (lf 98966516727954) (lf 3293515) (lf 8191345257408394657840) (lf 98966516727954)) (node (lf 864788446912544936) (lf 139649654702126) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 184724396580936) (lf 806232303625043980) (lf 184724396580936) (lf 184724396580936)) (node (lf 140203773485287) (lf 6493893502061884063756) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 51131384569883) (lf 3309953) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639513) (lf 8264852999531353325596) (lf 8120639513) (lf 8120639513)) (node (lf 16711753881) (lf 792721498770374688) (lf 16711753881) (lf 16711753881)) (node (lf 17249018041) (lf 8707863078881247084556) (lf 17249018041) (lf 17249018041))) (node (node (lf 18144022470681) (lf 1008900883859898412) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905971885) (lf 9371783745845017919518) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610245099679) (lf 882808889044140092) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099733975230) (lf 8117288053041151606810) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92369178402950) (lf 3408159) (lf 9445804910420125663264) (lf 92369178402950)) (node (lf 11879686285) (lf 125354795368476) (lf 11879686285) (lf 11879686285)) (node (lf 15503909065) (lf 1080987070099095636) (lf 15503909065) (lf 15503909065)) (node (lf 16040960235) (lf 8117288043145546956808) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429708439) (lf 3178845) (lf 999906875724660804) (lf 14429708439)) (node (lf 1387141674337476658) (lf 116561118134336) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 1531287651155091524) (lf 999897532962947084) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1007733) (lf 8191048000041778364428) (lf 1007733) (lf 1007733))) (node (node (lf 10805813389) (lf 15301959780) (lf 10805813389) (lf 10805813389)) (node (lf 138001528627387) (lf 6862963500321660567580) (lf 138001528627387) (lf 138001528627387)) (node (lf 14967070931) (lf 1062937480976498720) (lf 14967070931) (lf 14967070931)) (node (lf 9372081034554964132026) (lf 720654011073822734) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677910173) (lf 1035926879670681652) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228243487) (lf 1080987067146305576) (lf 4228243487) (lf 4228243487)) (node (lf 53332555735073) (lf 1153057307447263300) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304359002361) (lf 7231970438291049119770) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9887652997285959254020) (lf 3309873) (lf 13153992772) (lf 9887652997285959254020)) (node (lf 97318524477583) (lf 139648580960286) (lf 97318524477583) (lf 97318524477583)) (node (lf 1646729) (lf 1144052859924365436) (lf 1646729) (lf 1646729)) (node (lf 132507057873125) (lf 8117360100739585015816) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1319065) (lf 3309929) (lf 1071977664975962192) (lf 1319065)) (node (lf 417831) (lf 16107864148) (lf 417831) (lf 417831)) (node (lf 16443416773) (lf 1112496869630050318) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 107761535320076) (lf 2007157) (lf 2007157))) (node (node (lf 18144022421519) (lf 837755301926486044) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064438813) (lf 9298023790048298139676) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441861148) (lf 974928) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768189) (lf 7231916388498450808846) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1859747) (lf 131954281373760) (lf 1859747) (lf 1859747)) (node (lf 35738356162593) (lf 1080973873275011116) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 999920075568562268) (lf 1859683) (lf 1859683)) (node (lf 141303956119745) (lf 8191345245313766752282) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 90117) (lf 9482770506746634698944) (lf 9445732849527552720922) (lf 90117)) (node (lf 15369347235) (lf 1008916277022687304) (lf 15369347235) (lf 15369347235)) (node (lf 70922862567473) (lf 1080987067414741036) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772475619) (lf 1062971565836959838) (lf 15772475619) (lf 15772475619))) (node (node (lf 1171471) (lf 3506485) (lf 140750642741316) (lf 1171471)) (node (lf 131403384938639) (lf 109962437656616) (lf 131403384938639) (lf 131403384938639)) (node (lf 876635) (lf 1112466082901360648) (lf 876635) (lf 876635)) (node (lf 132507057823949) (lf 8191201120230085984264) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10805780617) (lf 3342701) (lf 1071986461069115472) (lf 10805780617)) (node (lf 974871) (lf 136353804124246) (lf 974871) (lf 974871)) (node (lf 14967038163) (lf 1071955127135223822) (lf 14967038163) (lf 14967038163)) (node (lf 8389566549) (lf 130851279847436) (lf 8389566549) (lf 8389566549))) (node (node (lf 52228882915343) (lf 131951865454620) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311925) (lf 8486403079600620503068) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890928797) (lf 14898937907) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719037) (lf 7231970431693979353102) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 8707655924293503942688) (lf 4630585349)) (node (lf 15503532199) (lf 131956428857440) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 9298023806540972556346) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099008066820260036) (lf 8707493781512778776584) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 10403111059) (lf 3440961) (lf 8117414165925346115632) (lf 10403111059)) (node (lf 1369129474381430828) (lf 136350985551916) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6376005711) (lf 990890333439754248) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 8781641045777941495816) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6862900449933387776138) (lf 3219847) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653869361316282518) (lf 17047617662) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430052505) (lf 990876586591281178) (lf 14430052505) (lf 14430052505)) (node (lf 1040503) (lf 8781532961585907662860) (lf 1040503) (lf 1040503))) (node (node (lf 122606218076303) (lf 783718703467708456) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472891) (lf 9150611967044938924060) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825364418591) (lf 990888683031461936) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634616894) (lf 9445723835731228196878) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1237127) (lf 3408153) (lf 1071944679627030560) (lf 1237127)) (node (lf 12416524425) (lf 16107372568) (lf 12416524425) (lf 12416524425)) (node (lf 11953940565910847266882) (lf 1080987069293789256) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8120770601) (lf 6936669400828223897608) (lf 8120770601) (lf 8120770601))) (node (node (lf 1237015) (lf 3260753) (lf 8117450201319434911804) (lf 1237015)) (node (lf 1080969475564863656) (lf 16107601972) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14295916691) (lf 806241099718197260) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788341934) (lf 8190993956846249820172) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10478164998020239958042) (lf 11543863340) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12953526441) (lf 6862945485923151052828) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867253129368) (lf 882803943993278496) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8523833435) (lf 9445804899425009385484) (lf 8523833435) (lf 8523833435))) (node (node (lf 53330676293663) (lf 810743599766863918) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697948) (lf 9372080983420424912926) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1144037465621479582) (lf 999902477677985843) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023841377) (lf 10335420442) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 106507) (lf 3277089) (lf 122057602613296) (lf 106507)) (node (lf 12684992653) (lf 92369580261406) (lf 12684992653) (lf 12684992653)) (node (lf 14362935430) (lf 1117024664016584800) (lf 14362935430) (lf 14362935430)) (node (lf 1126030764565946594) (lf 96766150443016) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1261038684137005078) (lf 3342685) (lf 8707854102468317904964) (lf 1261038684137005078)) (node (lf 12685090997) (lf 16107700288) (lf 12685090997) (lf 12685090997)) (node (lf 14832804051) (lf 1153057303689166860) (lf 14832804051) (lf 14832804051)) (node (lf 2056437) (lf 6493974566855176880140) (lf 2056437) (lf 2056437))) (node (node (lf 121508719763613) (lf 16644137080) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227824150620029082) (lf 7379481341585722294300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1153057305031344160) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492541) (lf 9445453619753585475598) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 106113677893785) (lf 864793392365174842) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 1135039058768003112) (lf 12953575583) (lf 12953575583)) (node (lf 15101321437) (lf 122057803939920) (lf 15101321437) (lf 15101321437)) (node (lf 141304358904033) (lf 882790194729222170) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 155655) (lf 3227907) (lf 103364830920736) (lf 155655)) (node (lf 15369412777) (lf 131954817695811) (lf 15369412777) (lf 15369412777)) (node (lf 70922862469153) (lf 9150485876150976970798) (lf 70922862469153) (lf 70922862469153)) (node (lf 7315693667) (lf 1153043562411065438) (lf 7315693667) (lf 7315693667))) (node (node (lf 9961593105864873598986) (lf 3424567) (lf 15972810832) (lf 9961593105864873598986)) (node (lf 1071953480082833550) (lf 16107503656) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1679499) (lf 720650710592782344) (lf 1679499) (lf 1679499)) (node (lf 132507057627309) (lf 8117450172732132589576) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 32437673631771) (lf 3482023) (lf 8781650099156684619868) (lf 32437673631771)) (node (lf 1515687) (lf 136354475212896) (lf 1515687) (lf 1515687)) (node (lf 1761431) (lf 720660606197432346) (lf 1761431) (lf 1761431)) (node (lf 16980582645) (lf 8117360102938608271372) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615255) (lf 756691608145297438) (lf 88521357615255) (lf 88521357615255)) (node (lf 33538661785629) (lf 8412670146501176623132) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811344076) (lf 15839158380) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104664527069) (lf 882783597659455502) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1543577607) (lf 3195149) (lf 8191201133424225517600) (lf 1543577607)) (node (lf 15503581351) (lf 1144037459983581280) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 1080973874617188416) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007335) (lf 5903597689503081414664) (lf 15504007335) (lf 15504007335))) (node (node (lf 12147957907) (lf 3195205) (lf 8191237171017337569328) (lf 12147957907)) (node (lf 106114751783081) (lf 105564793733166) (lf 106114751783081) (lf 106114751783081)) (node (lf 6375989263) (lf 1071955126732570632) (lf 6375989263) (lf 6375989263)) (node (lf 13503516619794991923246) (lf 9445732839631948070920) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 8043618172539877081226) (lf 3441021) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825639449) (lf 7084252369413516525592) (lf 3825639449) (lf 3825639449)) (node (lf 15101239449) (lf 1071941381091909658) (lf 15101239449) (lf 15101239449)) (node (lf 2089207) (lf 1062926485121794060) (lf 2089207) (lf 2089207))) (node (node (lf 7010483411371519295630) (lf 954855489308098600) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100906021021) (lf 1117024659453181980) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664121374) (lf 1112511165563125808) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887615) (lf 8781713106670514438158) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9740061028098481635332) (lf 3162395) (lf 8781641058972081029152) (lf 9740061028098481635332)) (node (lf 33538393350157) (lf 95667980976156) (lf 33538393350157) (lf 33538393350157)) (node (lf 125907840344261) (lf 9371972920119112007752) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621361843262521384) (lf 8191047997842755108872) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 10268893331) (lf 3391829) (lf 9445615774628938547260) (lf 10268893331)) (node (lf 417827) (lf 123157785346106) (lf 417827) (lf 417827)) (node (lf 981902380739747986) (lf 882803942651101196) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 141303419363505) (lf 5903651734897633214476) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 121506840682651) (lf 12483387450) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 8264898035527627112476) (lf 16711622825) (lf 16711622825)) (node (lf 6241869851) (lf 87968916832288) (lf 6241869851) (lf 6241869851)) (node (lf 16980599003) (lf 7231817309306648477710) (lf 16980599003) (lf 16980599003))) (node (node (lf 53330676293657) (lf 1135002772938129454) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 9297996775047603634216) (lf 1564735) (lf 1564735)) (node (lf 53332690051153) (lf 107764152664132) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023611969) (lf 6936768489915630878746) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1171595) (lf 3440941) (lf 107764756545596) (lf 1171595)) (node (lf 1062952877965025420) (lf 109961766567966) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1646665) (lf 9372063005305799114848) (lf 1646665) (lf 1646665)) (node (lf 68726792478765) (lf 120955406614536) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10805780631) (lf 3318163) (lf 8781650085962545086532) (lf 10805780631)) (node (lf 1548469) (lf 123158724870216) (lf 1548469) (lf 1548469)) (node (lf 1810645) (lf 12013649934) (lf 1810645) (lf 1810645)) (node (lf 2056439) (lf 8117288045344570212364) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 810731505138958360) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026805) (lf 9150395794262824747036) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605853) (lf 12616958003) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 9530114062) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 864779649745649816) (lf 1116994971498381370) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325179) (lf 7084387488397454164012) (lf 17114325179) (lf 17114325179)) (node (lf 15101321377) (lf 130849266335795) (lf 15101321377) (lf 15101321377)) (node (lf 141304224751841) (lf 8781532969282489057306) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 122056528871456) (lf 1138823)) (node (lf 125356406538402) (lf 1008923973604081750) (lf 125356406538402) (lf 125356406538402)) (node (lf 106115691421873) (lf 1080966177230372916) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852564549) (lf 5682227753418909384712) (lf 7852564549) (lf 7852564549))) (node (node (lf 95668115988618) (lf 3440955) (lf 130856648556636) (lf 95668115988618)) (node (lf 1450033) (lf 95669054717996) (lf 1450033) (lf 1450033)) (node (lf 128657491853450) (lf 16577003528) (lf 128657491853450) (lf 128657491853450)) (node (lf 139104127393965) (lf 9445615746041636225032) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85232590957988797898440714) (lf 3252619) (lf 8781713150650979549278) (lf 85232590957988797898440714)) (node (lf 1466535) (lf 16107995236) (lf 1466535) (lf 1466535)) (node (lf 15101255893) (lf 792718200235491354) (lf 15101255893) (lf 15101255893)) (node (lf 16980549861) (lf 9445525676248111906828) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357582479) (lf 954849991749959710) (lf 88521357582479) (lf 88521357582479)) (node (lf 95507501207548606221221916) (lf 9150548916650155622428) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9298154428528259072156) (lf 15973376110) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345131196) (lf 8781532962685419290638) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9666265043505212620807) (lf 3326221) (lf 8117450185926272122912) (lf 9666265043505212620807)) (node (lf 2751782921) (lf 136355549110392) (lf 2751782921) (lf 2751782921)) (node (lf 9445602264933595545776) (lf 9371954901322555981888) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040457) (lf 639585919246123016) (lf 6913040457) (lf 6913040457))) (node (node (lf 14295474329) (lf 3342661) (lf 999895880608383024) (lf 14295474329)) (node (lf 132503030833321) (lf 16107552814) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513262256791076936) (lf 639588120886624268) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203907735783) (lf 5682236762817187397644) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 51129505521691) (lf 3408255) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120705081) (lf 1117024659184746520) (lf 8120705081) (lf 8120705081)) (node (lf 16711950537) (lf 12013797408) (lf 16711950537) (lf 16711950537)) (node (lf 13872528070710259515448) (lf 8707854071681992327180) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8191210140627843072142) (lf 131952670761000) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557073053) (lf 7895981169550786134046) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202833862871) (lf 1112519961656279088) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 6936696432321592819738) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9740205152083657170948) (lf 3326235) (lf 9445732852826087604256) (lf 9740205152083657170948)) (node (lf 1351139265865973805) (lf 109961632350236) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 125358017413317) (lf 1144046260170244168) (lf 125358017413317) (lf 125358017413317)) (node (lf 8255283307) (lf 6493974564656153624584) (lf 8255283307) (lf 8255283307))) (node (node (lf 10671546515) (lf 3408215) (lf 8707863105269526151228) (lf 10671546515)) (node (lf 1466531) (lf 138550948364346) (lf 1466531) (lf 1466531)) (node (lf 1531274456545771588) (lf 135799081926668) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1153054011731837104) (lf 7231817308207136849932) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 103914386186381) (lf 14228217940) (lf 103914386186381) (lf 103914386186381)) (node (lf 11585104751533025091634) (lf 9150341751067296202780) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853203) (lf 999887084515123232) (lf 14832853203) (lf 14832853203)) (node (lf 17114816699) (lf 6493974567954688507918) (lf 17114816699) (lf 17114816699))) (node (node (lf 10625756967207516225560) (lf 963869285632622644) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523358271) (lf 1080973873006575656) (lf 8523358271) (lf 8523358271)) (node (lf 53332689952801) (lf 1112518863486812228) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926620958785) (lf 8191147086930162090010) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1206980094170578948) (lf 3506479) (lf 129754989428796) (lf 1206980094170578948)) (node (lf 11142112670088899641358) (lf 16107421726) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436416009) (lf 1117024664419237990) (lf 5436416009) (lf 5436416009)) (node (lf 1639378441399517228) (lf 140746616209416) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10805780631) (lf 3514795) (lf 9445804930211334963268) (lf 10805780631)) (node (lf 466995) (lf 138551887888456) (lf 466995) (lf 466995)) (node (lf 134705007206597) (lf 882783596854009870) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056371) (lf 9445453618654073847820) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454287) (lf 1134990678310223896) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504365) (lf 9150422815860589019164) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718556701) (lf 13154312260) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792886373586534460) (lf 130851414065166) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1008911880453079192) (lf 1008911878976176192) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9371810785588751483038) (lf 9298023798844391161900) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 141302345474209) (lf 140749501890640) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224555201) (lf 1062934181703188506) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1335435) (lf 3358983) (lf 7231916398394055458848) (lf 1335435)) (node (lf 6912598055) (lf 1135024763170685014) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744801) (lf 8265042163909842763828) (lf 141300197744801) (lf 141300197744801)) (node (lf 134706081079493) (lf 7231754255613330292744) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 5570256915) (lf 3277117) (lf 140752387571806) (lf 5570256915)) (node (lf 35737416605737) (lf 109962706092076) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906611405) (lf 882803942382665736) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368015970476) (lf 1071931485487497224) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023615) (lf 16108011622) (lf 2023615) (lf 2023615)) (node (lf 15101255881) (lf 882803943590625306) (lf 15101255881) (lf 15101255881)) (node (lf 16443547829) (lf 882782498147827724) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365609119) (lf 1116979578335592478) (lf 122608365609119) (lf 122608365609119)) (node (lf 95509714830349899516968988) (lf 9150593952646429409308) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825498701911) (lf 96762392371248) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872510601273245884) (lf 1152999578523009038) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1122439) (lf 3260687) (lf 9445615759235775758368) (lf 1122439)) (node (lf 11342766217) (lf 1135043454868357240) (lf 11342766217) (lf 11342766217)) (node (lf 9445602263833815416992) (lf 1144046259633373248) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6912811049) (lf 8781289765007005958152) (lf 6912811049) (lf 6912811049))) (node (node (lf 116558702772370) (lf 3342667) (lf 8707854091473201627184) (lf 116558702772370)) (node (lf 8855301943827497320616) (lf 102266661453876) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1728595) (lf 1112477078286237708) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 6936615359831718608908) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 33537319477261) (lf 10201686040) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526453) (lf 8412426952121298173980) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227720) (lf 792721503333777440) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1153058410315284664) (lf 8781650055176219508748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 35736342749213) (lf 1035922481624170540) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971869) (lf 1080969474288910366) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202699612319) (lf 1112496872717058108) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881518900173848766) (lf 8707583863400931000346) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 109961364447366) (lf 3440927) (lf 103365904662576) (lf 109961364447366)) (node (lf 15906250925) (lf 126454307012636) (lf 15906250925) (lf 15906250925)) (node (lf 14430052487) (lf 1080987070233313366) (lf 14430052487) (lf 14430052487)) (node (lf 15906726115) (lf 8191075019440519381000) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429642887) (lf 3195229) (lf 1062957271447371844) (lf 14429642887)) (node (lf 11363716799950966136882) (lf 117660629778496) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804051) (lf 1112518859728715788) (lf 14832804051) (lf 14832804051)) (node (lf 958547) (lf 8707556834106585333772) (lf 958547) (lf 958547))) (node (node (lf 12684894365) (lf 15436177510) (lf 12684894365) (lf 12684894365)) (node (lf 138001394393243) (lf 7084324429206577840156) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846151899) (lf 1071944679626792992) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 8117288046444081840142) (lf 2072701) (lf 2072701))) (node (node (lf 123705863954589) (lf 131953476067380) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341871) (lf 1080989266169593896) (lf 8523341871) (lf 8523341871)) (node (lf 70925010313249) (lf 120952453726259) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304359002353) (lf 8117414153830718210074) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 94568470126730) (lf 3326257) (lf 120959433146436) (lf 94568470126730)) (node (lf 131403519221927) (lf 94569274638376) (lf 131403519221927) (lf 131403519221927)) (node (lf 13490495625) (lf 135800021213210) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091627) (lf 8707655911099364409352) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12416393353) (lf 3178861) (lf 1153042459476590672) (lf 12416393353)) (node (lf 417815) (lf 138552693194836) (lf 417815) (lf 417815)) (node (lf 1761367) (lf 990890333842407438) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 9395896332) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121423) (lf 864776899690758172) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 9371810766343270563868) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492372788973043740) (lf 2023504) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180253) (lf 8117360104038119899150) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11611218083) (lf 1116998270033264704) (lf 11611218083) (lf 11611218083)) (node (lf 70922862583841) (lf 9150485875051465343020) (lf 70922862583841) (lf 70922862583841)) (node (lf 6913040483) (lf 1071977664975962163) (lf 6913040483) (lf 6913040483)) (node (lf 141303419248833) (lf 8707854079378573721626) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 155653) (lf 9482770504547611443392) (lf 8781713113267584204826) (lf 155653)) (node (lf 15369412771) (lf 1008916274136809539) (lf 15369412771) (lf 15369412771)) (node (lf 70922862567457) (lf 9371954890327439704108) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504007331) (lf 1071978764487606323) (lf 15504007331) (lf 15504007331))) (node (node (lf 9961448981879698046982) (lf 3522869) (lf 14764703824) (lf 9961448981879698046982)) (node (lf 131404458745999) (lf 123156577386536) (lf 131404458745999) (lf 131404458745999)) (node (lf 12175328519692063621130) (lf 806222407751811080) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507057823917) (lf 8707709954294892953608) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12416458905) (lf 3162479) (lf 1153051255569743952) (lf 12416458905)) (node (lf 93696104730989123072213014) (lf 139652339056726) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761491) (lf 1071934784626606094) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 140746884644876) (lf 8389566517) (lf 8389566517))) (node (node (lf 86441664369572614550798358) (lf 1116978478823964700) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738221912093) (lf 1080973872201269276) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103322218653) (lf 14899634270) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653533) (lf 8117414147233648443406) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 8781442900588476366880) (lf 4630618117)) (node (lf 11745419427) (lf 131956428505155) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728433) (lf 1080987068354265146) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892455) (lf 8781280757807751200776) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3522881) (lf 8191201142220318539824) (lf 14161207443)) (node (lf 1369129474381430824) (lf 138550008840236) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7449747535) (lf 999897532694511624) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324271) (lf 9445723832432693313544) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8043492070650799079562) (lf 3375485) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (node (lf 16711868569) (lf 990890334647713818) (lf 16711868569) (lf 16711868569)) (node (lf 974951) (lf 9445615748240659480588) (lf 974951) (lf 974951))) (node (node (lf 122608365592731) (lf 837761898996252712) (lf 122608365592731) (lf 122608365592731)) (node (lf 103916399665325) (lf 9298185919634883772444) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664186958) (lf 1112510066051481648) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457101795695841518534718) (lf 8707863079980758712334) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1368199) (lf 3424537) (lf 1153009474127659040) (lf 1368199)) (node (lf 101716705222793) (lf 86871887822876) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953868501719538221060) (lf 9150593976835685220424) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1621361843396968488) (lf 7231817306008113594376) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 2080579607) (lf 3293521) (lf 8191237177614407335996) (lf 2080579607)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1112485874379390988) (lf 14698602707) (lf 14698602707)) (node (lf 1144045712696983726) (lf 8707502790911056789516) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10805813403) (lf 11678081070) (lf 10805813403) (lf 10805813403)) (node (lf 12953526425) (lf 7379454319987958022172) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867118911640) (lf 1112496870838009888) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523833403) (lf 84671925010446) (lf 8523833403) (lf 8523833403))) (node (node (lf 35736342732825) (lf 837765197531136046) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401632412) (lf 7379472340983537303592) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1144037465621446814) (lf 1062952878165819452) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023841345) (lf 122056126218266) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 122891) (lf 3293473) (lf 129754184122416) (lf 122891)) (node (lf 15906349229) (lf 95668115193886) (lf 15906349229) (lf 15906349229)) (node (lf 15436677254) (lf 1135039062526099552) (lf 15436677254) (lf 15436677254)) (node (lf 1941613) (lf 103363220307976) (lf 1941613) (lf 1941613))) (node (node (lf 1261038683667218440) (lf 3162463) (lf 8781641078763290329156) (lf 1261038683667218440)) (node (lf 1515701) (lf 136352327729216) (lf 1515701) (lf 1515701)) (node (lf 14295916741) (lf 806229005224329230) (lf 14295916741) (lf 14295916741)) (node (lf 2007267) (lf 6936696424625011425292) (lf 2007267) (lf 2007267))) (node (node (lf 12684861581) (lf 16912572540) (lf 12684861581) (lf 12684861581)) (node (lf 1126003273486450842) (lf 8412499009715336232988) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1810525) (lf 11811577904) (lf 1810525) (lf 1810525)) (node (lf 70926889361469) (lf 96766553096206) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123705863938201) (lf 963872584167505978) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114341567) (lf 6862999537914772619308) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490653) (lf 135804584968272) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358904001) (lf 8117450182627737239578) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 548871) (lf 3252619) (lf 107762877497376) (lf 548871)) (node (lf 15369412781) (lf 963886877818667092) (lf 15369412781) (lf 15369412781)) (node (lf 96716463925156082222497824) (lf 1080987067548958766) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6778806341) (lf 1153057309192093790) (lf 6778806341) (lf 6778806341))) (node (node (lf 96217938911367) (lf 3506487) (lf 17180917840) (lf 96217938911367)) (node (lf 1071961176731410574) (lf 136350717116456) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1925339) (lf 806232303356608520) (lf 1925339) (lf 1925339)) (node (lf 139104127590605) (lf 8191237149027105013768) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 85231410240267290920763402) (lf 3391859) (lf 9445732885811436437596) (lf 85231410240267290920763402)) (node (lf 1515671) (lf 138553498501216) (lf 1515671) (lf 1515671)) (node (lf 14967038163) (lf 10335182874) (lf 14967038163) (lf 14967038163)) (node (lf 16712114405) (lf 8191147079233580695564) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615247) (lf 837756401438113822) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810925) (lf 9150539909450900865052) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265136760400524181660) (lf 15838666860) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104664527037) (lf 8117450176030667472910) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 8707709967489032486944) (lf 2617319431)) (node (lf 15503515783) (lf 1135032459752079460) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695649) (lf 1080987068756918336) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040911015) (lf 78074452492296) (lf 16040911015) (lf 16040911015))) (node (node (lf 12147990675) (lf 3227973) (lf 8707746005082144538672) (lf 12147990675)) (node (lf 132503030849705) (lf 123156980039726) (lf 132503030849705) (lf 132503030849705)) (node (lf 7449731087) (lf 1112519958971924488) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538449985582) (lf 8781713103371979554824) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1286173) (lf 3539325) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 8264843990133075312664) (lf 8120639541) (lf 8120639541)) (node (lf 16711852233) (lf 1112519960179884058) (lf 16711852233) (lf 16711852233)) (node (lf 2023655) (lf 1071933684510752780) (lf 2023655) (lf 2023655))) (node (node (lf 8191075032088930599054) (lf 1008898684836642856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557138605) (lf 1135039057962696732) (lf 106115557138605) (lf 106115557138605)) (node (lf 105785658228184424395685918) (lf 1062946276330856496) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358756543) (lf 9445795893325266255886) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 9740205143286557491204) (lf 3195163) (lf 9445723845626832846880) (lf 9740205143286557491204)) (node (lf 59927477755949) (lf 98966515908636) (lf 59927477755949) (lf 59927477755949)) (node (lf 125908377215173) (lf 1080990367828721736) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925227) (lf 8707556831907562078216) (lf 1925227) (lf 1925227))) (node (node (lf 10671562903) (lf 3490133) (lf 8191345264005464424508) (lf 10671562903)) (node (lf 417811) (lf 125356808634426) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 76971183071244) (lf 1744981) (lf 1744981)) (node (lf 141303419347121) (lf 84671790792716) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10537361549) (lf 12886040640) (lf 10537361549) (lf 10537361549)) (node (lf 16711622809) (lf 8412471988117571960860) (lf 16711622809) (lf 16711622809)) (node (lf 8255168603) (lf 135800424103968) (lf 8255168603) (lf 8255168603)) (node (lf 16980598971) (lf 8707556835206096961550) (lf 16980598971) (lf 16980598971))) (node (node (lf 10625612834976808796184) (lf 837768496066019380) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592315) (lf 1080969474959999016) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329693) (lf 990899682174271556) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590881) (lf 7231916395095520575514) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1269899) (lf 3457325) (lf 12617121852) (lf 1269899)) (node (lf 1433647) (lf 117658348077086) (lf 1433647) (lf 1433647)) (node (lf 5436416069) (lf 9372081019704308629600) (lf 5436416069) (lf 5436416069)) (node (lf 68726792429613) (lf 122054918258696) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268893321) (lf 3342687) (lf 9445732872617296904260) (lf 10268893321)) (node (lf 16443220149) (lf 126457259802696) (lf 16443220149) (lf 16443220149)) (node (lf 16443416773) (lf 806241099852414990) (lf 16443416773) (lf 16443416773)) (node (lf 2023651) (lf 8191075021639542636556) (lf 2023651) (lf 2023651))) (node (node (lf 8117414157133615939724) (lf 963853892469833752) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738222026797) (lf 9297969746852769595420) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057749) (lf 12617932860) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419772) (lf 120955809267726) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1008894837821505688) (lf 1135009370007896122) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819226783) (lf 9297996777246626889772) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490593) (lf 130853897093200) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224751809) (lf 9445615755937240875034) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 129753110380576) (lf 1204359)) (node (lf 125356406571170) (lf 1026938372113596502) (lf 125356406571170) (lf 125356406571170)) (node (lf 106115691421857) (lf 9297996781644673400884) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307497681093) (lf 5903588682303826657288) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 783713206178758790) (lf 3473723) (lf 140752253354076) (lf 783713206178758790)) (node (lf 26941189365801) (lf 98967589650476) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832738501) (lf 806241099449761800) (lf 14832738501) (lf 14832738501)) (node (lf 9298240007368016167116) (lf 990866690986868744) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 85232590957989897410068490) (lf 3375481) (lf 9445804944504986124382) (lf 85232590957989897410068490)) (node (lf 1466519) (lf 136354743648356) (lf 1466519) (lf 1466519)) (node (lf 14430150857) (lf 1112485875318915098) (lf 14430150857) (lf 14430150857)) (node (lf 16980549845) (lf 7231970430594467725324) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606352326807) (lf 963857191004717086) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714830349899919687724) (lf 9371909845535072895004) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9298167940976408625308) (lf 17180917811) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513900345000124) (lf 9445615749340171108366) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9597689991) (lf 3162383) (lf 8191237162221244547104) (lf 9597689991)) (node (lf 3288670217) (lf 138554572365948) (lf 3288670217) (lf 3288670217)) (node (lf 9445602264933595545760) (lf 9150611986836148224064) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913040425) (lf 8117206978352254140424) (lf 6913040425) (lf 6913040425))) (node (node (lf 14295670937) (lf 3162443) (lf 1062946276331094064) (lf 14295670937)) (node (lf 132504104607917) (lf 136351119769646) (lf 132504104607917) (lf 132504104607917)) (node (lf 184723389923400) (lf 1112467182681440268) (lf 184723389923400) (lf 184723389923400)) (node (lf 132507192058031) (lf 5903597691702104670220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 33537051025421) (lf 3441023) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825541145) (lf 6198817663272125448220) (lf 3825541145) (lf 3825541145)) (node (lf 15101141145) (lf 10738393120) (lf 15101141145) (lf 15101141145)) (node (lf 17249018101) (lf 8781641047976964751372) (lf 17249018101) (lf 17249018101))) (node (node (lf 8191210140077751713934) (lf 1134999474403246120) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472877) (lf 8264916051025648255006) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202833862815) (lf 1153018270220443696) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106334) (lf 7231844337501482516506) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 92919001325703) (lf 3490077) (lf 8781713116566119088160) (lf 92919001325703)) (node (lf 1351139265865949196) (lf 116558702215196) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 125358554284229) (lf 9298276015816687157320) (lf 125358554284229) (lf 125358554284229)) (node (lf 7449960547) (lf 6936696422425988169736) (lf 7449960547) (lf 7449960547))) (node (node (lf 14429642899) (lf 3424599) (lf 8781713131959281877052) (lf 14429642899)) (node (lf 1466515) (lf 139650460008506) (lf 1466515) (lf 1466515)) (node (lf 1531287651155091538) (lf 990890333708189708) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 140753663541424) (lf 693631313797922828) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 121506572230797) (lf 14362435670) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 9297915703657241051164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846135515) (lf 1112511164489383968) (lf 16846135515) (lf 16846135515)) (node (lf 16846250171) (lf 6936696425724523053070) (lf 16846250171) (lf 16846250171))) (node (node (lf 10625756967207516209176) (lf 1008905281906409524) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341807) (lf 9298059825442386935848) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329633) (lf 1112519962998456388) (lf 70925010329633) (lf 70925010329633)) (node (lf 14167680482238421270592) (lf 8707655920994969059354) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1206988890263601156) (lf 3178801) (lf 130854501072956) (lf 1206988890263601156)) (node (lf 11142328850567662002214) (lf 136350046027806) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1646789) (lf 1135043461646352504) (lf 1646789) (lf 1646789)) (node (lf 13429788191944845590572) (lf 7231916385199915925512) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10805780617) (lf 3424615) (lf 999920069864292432) (lf 10805780617)) (node (lf 466967) (lf 139651399532616) (lf 466967) (lf 466967)) (node (lf 14832804037) (lf 882803942785318926) (lf 14832804037) (lf 14832804037)) (node (lf 1859763) (lf 96766418878476) (lf 1859763) (lf 1859763))) (node (node (lf 34636831121435) (lf 756690508633669660) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064504349) (lf 9297996768450533867548) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861204) (lf 655411) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224768237) (lf 140747018862606) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1008911880453062808) (lf 1026926277485690944) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 17248821409) (lf 140746079264848) (lf 17248821409) (lf 17248821409)) (node (lf 141303956250849) (lf 1071941381092147226) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 792721500716531744) (lf 1335443)) (node (lf 11342766243) (lf 1144031962425442390) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171377) (lf 8265105214304626065460) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443613413) (lf 630578719991365640) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237139) (lf 3309885) (lf 130857722298476) (lf 1237139)) (node (lf 11215908654132681343016) (lf 123156845821996) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832738445) (lf 98415418146824) (lf 14832738445) (lf 14832738445)) (node (lf 9298226494919463764140) (lf 1152996279988125704) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 120409073885339) (lf 3506553) (lf 120409073885339) (lf 120409073885339)) (node (lf 1368215) (lf 136354877866086) (lf 1368215) (lf 1368215)) (node (lf 16711950551) (lf 84667764465690) (lf 16711950551) (lf 16711950551)) (node (lf 16443416757) (lf 8117450174931155845132) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421577519247) (lf 1134993976845107230) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187765) (lf 9371954881531346681884) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690001951) (lf 98418102501424) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 8191345238716696985614) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3293455) (lf 990879885126402080) (lf 10134610055)) (node (lf 97318121824393) (lf 1144050654123114616) (lf 97318121824393) (lf 97318121824393)) (node (lf 565315) (lf 9372081002112122585152) (lf 565315) (lf 565315)) (node (lf 8121000009) (lf 9445372551661757775880) (lf 8121000009) (lf 8121000009))) (node (node (lf 116560313385106) (lf 3178833) (lf 8781641067768174051376) (lf 116560313385106)) (node (lf 1080961229026328744) (lf 105565196386356) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5839167571) (lf 12013633548) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788374758) (lf 7231763265011608305676) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 51129505521677) (lf 10470121500) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622761) (lf 9150296715071022415900) (lf 12416622761) (lf 12416622761)) (node (lf 1008923978503880856) (lf 846764694902824992) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2056315) (lf 9445732841830971326476) (lf 2056315) (lf 2056315))) (node (node (lf 53328528793629) (lf 131952939196460) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905906333) (lf 1080987066475216926) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202699579551) (lf 990895278289027123) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 96767358402586) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 109962438189190) (lf 3490079) (lf 107763951239216) (lf 109962438189190)) (node (lf 103915728511117) (lf 16107405340) (lf 103915728511117) (lf 103915728511117)) (node (lf 15503794311) (lf 9150621006130030886998) (lf 15503794311) (lf 15503794311)) (node (lf 16846266603) (lf 8707583853505326350344) (lf 16846266603) (lf 16846266603))) (node (node (lf 7895918115861830975622) (lf 3244381) (lf 1071964470836330564) (lf 7895918115861830975622)) (node (lf 11363716799950966136882) (lf 123158187999296) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295916741) (lf 1071933685114978316) (lf 14295916741) (lf 14295916741)) (node (lf 958515) (lf 8781343810401557757964) (lf 958515) (lf 958515))) (node (node (lf 14832378013) (lf 1966091) (lf 14832378013) (lf 14832378013)) (node (lf 138001528610971) (lf 7379472334386467536924) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967070875) (lf 1071944680231256096) (lf 14967070875) (lf 14967070875)) (node (lf 70926889607229) (lf 8191075022739054264334) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 106113677910169) (lf 1116991672963498036) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341855) (lf 1080990365681238056) (lf 8523341855) (lf 8523341855)) (node (lf 70925010214945) (lf 120958292295760) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304359002337) (lf 8191201130125690634266) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 112160656171146) (lf 3375413) (lf 122058944790596) (lf 112160656171146)) (node (lf 105015240155279) (lf 98967321215016) (lf 105015240155279) (lf 105015240155279)) (node (lf 745551) (lf 2023475) (lf 745551) (lf 745551)) (node (lf 139104127639781) (lf 8781442887394336833544) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1253513) (lf 3195245) (lf 1062971565098647632) (lf 1253513)) (node (lf 516119) (lf 123159664394326) (lf 516119) (lf 516119)) (node (lf 12618104422856248672278) (lf 999897533097164814) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131109) (lf 120955675049996) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165839) (lf 900805696709787676) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860061) (lf 7822320292945868685340) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441811996) (lf 14764703795) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067180221) (lf 8191147080333092323342) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12148088995) (lf 1135012668542779456) (lf 12148088995) (lf 12148088995)) (node (lf 35738222010417) (lf 9298059827641410191404) (lf 35738222010417) (lf 35738222010417)) (node (lf 15504023779) (lf 1153042462899437660) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171700960) (lf 8781641055673546145818) (lf 9482770506747171700960) (lf 9482770506747171700960)))))) (node (node (node (node (node (lf 548869) (lf 9482761497348356702400) (lf 9445795899922336022554) (lf 548869)) (node (lf 12148121769) (lf 1035937874786959432) (lf 12148121769) (lf 12148121769)) (node (lf 35737953509409) (lf 9372062976718496792620) (lf 35737953509409) (lf 35737953509409)) (node (lf 1053968771944571042) (lf 1071978769118249054) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 9961593097067773902854) (lf 3359031) (lf 14898937936) (lf 9961593097067773902854)) (node (lf 855780697969049742) (lf 125355600674856) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1794253) (lf 693629112828510216) (lf 1794253) (lf 1794253)) (node (lf 139104396091597) (lf 8781496930589865377800) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12416393353) (lf 3285391) (lf 1153052355081388112) (lf 12416393353)) (node (lf 1515699) (lf 125359358771296) (lf 1515699) (lf 1515699)) (node (lf 1827031) (lf 1153019920428040206) (lf 1827031) (lf 1827031)) (node (lf 7852564565) (lf 7231916387398939181068) (lf 7852564565) (lf 7852564565))) (node (node (lf 86441664369572614550765582) (lf 1134992877333479452) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723839311917) (lf 9150485866255372320796) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053717661) (lf 16577708126) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653501) (lf 8191201123528620867598) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1105927) (lf 3326217) (lf 7231970441589584003104) (lf 1105927)) (node (lf 15503515811) (lf 1117015862219309152) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728417) (lf 9298194943326812946490) (lf 141300197728417) (lf 141300197728417)) (node (lf 13208400242012121219110) (lf 9445363544462503018504) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14161240211) (lf 3547567) (lf 882802289357127728) (lf 14161240211)) (node (lf 1369129474381414440) (lf 98967723868206) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5436465167) (lf 1062947927477813256) (lf 5436465167) (lf 5436465167)) (node (lf 69826438291503) (lf 8707863076682223829000) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043618172539944263818) (lf 3391869) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543157) (lf 139654620758136) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 999883785980239898) (lf 15101239497) (lf 15101239497)) (node (lf 974935) (lf 990868890010124300) (lf 974935) (lf 974935))) (node (node (lf 122606218043535) (lf 864783496760524840) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021045) (lf 1080990364875931676) (lf 139100906021045) (lf 139100906021045)) (node (lf 105784551419033653416149022) (lf 999895880608145456) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985967) (lf 8781650056275731136526) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1122313) (lf 3490073) (lf 8191345248612301635616) (lf 1122313)) (node (lf 828759099802173576) (lf 92369446043676) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953940559313576148996) (lf 9298167929425630068808) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1621351947657871400) (lf 693629114774667272) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 5838675991) (lf 3342673) (lf 8707746011679214305340) (lf 5838675991)) (node (lf 434227) (lf 105565599039546) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 846775145632071692) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 8781289767206029213708) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88521223397517) (lf 12080734260) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 7822176177757792567324) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 87966299349024) (lf 1794139) (lf 1794139)) (node (lf 17114833147) (lf 6493947546356924235790) (lf 17114833147) (lf 17114833147))) (node (node (lf 53328528777241) (lf 963865987097739310) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298010295745849426076) (lf 7379481348182792060968) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1144036915530088606) (lf 1071960072789655603) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023808609) (lf 129752707727386) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 221195) (lf 3326241) (lf 130853695766576) (lf 221195)) (node (lf 15906218125) (lf 98966650126366) (lf 15906218125) (lf 15906218125)) (node (lf 126458200129670) (lf 1144046261780856928) (lf 126458200129670) (lf 126458200129670)) (node (lf 68726792478821) (lf 107761266884616) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10330428900450345598984) (lf 3211615) (lf 9445723865418042146884) (lf 10330428900450345598984)) (node (lf 16443187381) (lf 138551351017536) (lf 16443187381) (lf 16443187381)) (node (lf 14832804037) (lf 806232303759261710) (lf 14832804037) (lf 14832804037)) (node (lf 2007251) (lf 7231844329804901122060) (lf 2007251) (lf 2007251))) (node (node (lf 14832345229) (lf 17046790270) (lf 14832345229) (lf 14832345229)) (node (lf 1126004372998078618) (lf 6862999529118679597084) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718605909) (lf 12013928496) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 103363622961166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123708011454621) (lf 1008908580441292858) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325103) (lf 7084360466799689891884) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 129754385449040) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358772929) (lf 8191237158922709663770) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 10738073632) (lf 548883)) (node (lf 98967590600866) (lf 1035944471856726100) (lf 98967590600866) (lf 98967590600866)) (node (lf 96718788228421268288241712) (lf 1117024660661141550) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852630117) (lf 1153052355081461870) (lf 7852630117) (lf 7852630117))) (node (node (lf 86871016292486) (lf 3359035) (lf 122060555403356) (lf 86871016292486)) (node (lf 8781505959783715618958) (lf 138549740404776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794187) (lf 9127223304) (lf 1794187) (lf 1794187)) (node (lf 139104127590573) (lf 8707745983091911983112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 85232590831888008332066826) (lf 3424627) (lf 8781713149551467921500) (lf 85232590831888008332066826)) (node (lf 2023609) (lf 139653010145376) (lf 2023609) (lf 2023609)) (node (lf 14430134423) (lf 12013748250) (lf 14430134423) (lf 14430134423)) (node (lf 16712114389) (lf 8707655913298387664908) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282395) (lf 864777999202385950) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810909) (lf 8265105201110486532124) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344028) (lf 16577822828) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104127525053) (lf 8191237152325639897102) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1543626759) (lf 3260685) (lf 8781496943784004911136) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 1144039659006836836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197630113) (lf 9150593972437638709312) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846502) (lf 6493893499862860808200) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14295474323) (lf 3260741) (lf 8781532981377116962864) (lf 14295474323)) (node (lf 132504104607919) (lf 125356003328046) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412361) (lf 1153057303420731400) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538181550126) (lf 9445795890026731372552) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 18143888236557) (lf 3359103) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543145) (lf 8265006119719660945432) (lf 4362543145) (lf 4362543145)) (node (lf 14295834777) (lf 1153006175592538138) (lf 14295834777) (lf 14295834777)) (node (lf 2023639) (lf 1152998479011381260) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140627843104918) (lf 1026913083346157608) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557138589) (lf 1144046257217454108) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862875) (lf 1062946277069520944) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204578824415) (lf 9445804900524521013262) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9740205152082650513412) (lf 3277083) (lf 8707863089876363362336) (lf 9740205152082650513412)) (node (lf 59926672416781) (lf 102265050841116) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377247941) (lf 1117024662405972040) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449976939) (lf 8781343808202534502408) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893319) (lf 3539285) (lf 8707854098070271393852) (lf 10268893319)) (node (lf 1482931) (lf 16107651130) (lf 1482931) (lf 1482931)) (node (lf 51132995625029) (lf 98415686582284) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663541484) (lf 6493947545257412608012) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12684861595) (lf 13422911560) (lf 12684861595) (lf 12684861595)) (node (lf 9150449853405299277976) (lf 8486258964412544385052) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376087579) (lf 990879885126164512) (lf 6376087579) (lf 6376087579)) (node (lf 17114816747) (lf 8781343811501069385742) (lf 17114816747) (lf 17114816747))) (node (node (lf 10625756950164884652056) (lf 864790093830291508) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592303) (lf 7822320299542938452008) (lf 4362592303) (lf 4362592303)) (node (lf 53332690051105) (lf 999906881429028932) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889590849) (lf 792718202181648410) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1155085) (lf 3359023) (lf 120958896275516) (lf 1155085)) (node (lf 26941189316623) (lf 123155906297886) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120437257) (lf 1080990369707769956) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399517284) (lf 129751499767816) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1253527) (lf 3375457) (lf 8781713136357328388164) (lf 1253527)) (node (lf 16443220149) (lf 16107765832) (lf 16443220149) (lf 16443220149)) (node (lf 1745093) (lf 1112485874513608718) (lf 1745093) (lf 1745093)) (node (lf 2023603) (lf 8707583855704349605900) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 1035911486507892760) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 7084387479601361141788) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555767837) (lf 13153894451) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 122055320911886) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8265006124671624773784) (lf 1144016569262653498) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325167) (lf 1080969475228434476) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 135805658841168) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686305) (lf 990876586591518746) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 130852622024736) (lf 1335431)) (node (lf 125356406571176) (lf 1035945571368353878) (lf 125356406571176) (lf 125356406571176)) (node (lf 106115691323553) (lf 1080969475765305396) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676963) (lf 76974940848136) (lf 15906676963) (lf 15906676963))) (node (node (lf 1204243) (lf 3522875) (lf 129757271130206) (lf 1204243)) (node (lf 35737416622125) (lf 102266124582956) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906480325) (lf 846751500763291656) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368016167084) (lf 999873890375827464) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87421711769747) (lf 3408249) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564839) (lf 138553766936676) (lf 1564839) (lf 1564839)) (node (lf 16711868629) (lf 846761396367941658) (lf 16711868629) (lf 16711868629)) (node (lf 16980549813) (lf 8117414146134136815628) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282383) (lf 1008893187278503966) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899919622172) (lf 8412724189696705167388) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1826911) (lf 17181335680) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 990869989521752078) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10134560903) (lf 3211535) (lf 8707745996286051516448) (lf 10134560903)) (node (lf 3825541129) (lf 139654083887115) (lf 3825541129) (lf 3825541129)) (node (lf 9445602264933595480224) (lf 1117024661869101120) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121016393) (lf 8190993954647226564616) (lf 8121016393) (lf 8121016393))) (node (node (lf 14295670941) (lf 3195211) (lf 1071953475720052784) (lf 14295670941)) (node (lf 132504104607913) (lf 138550143057966) (lf 132504104607913) (lf 132504104607913)) (node (lf 184724396580942) (lf 806229005090111500) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735727) (lf 78074720927756) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 51129237069837) (lf 3539327) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639529) (lf 7895918118056491204636) (lf 8120639529) (lf 8120639529)) (node (lf 16711950489) (lf 16577200160) (lf 16711950489) (lf 16711950489)) (node (lf 16712114361) (lf 9445723834631716569100) (lf 16712114361) (lf 16712114361))) (node (node (lf 1318945) (lf 864785695783780396) (lf 1318945) (lf 1318945)) (node (lf 139101174472861) (lf 9371720695450234617886) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699612375) (lf 882808885621522483) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099734106302) (lf 720660608143589402) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110512261243017) (lf 3359007) (lf 9445795903220870905888) (lf 110512261243017)) (node (lf 12685025453) (lf 123155772080156) (lf 12685025453) (lf 12685025453)) (node (lf 125358554316997) (lf 9372062992111659581512) (lf 125358554316997) (lf 125358554316997)) (node (lf 8255299691) (lf 720650712538939400) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671546503) (lf 3490135) (lf 990899676335702084) (lf 10671546503)) (node (lf 1482805) (lf 109964048269376) (lf 1482805) (lf 1482805)) (node (lf 1531287650685304900) (lf 1112510063635562508) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140753663525040) (lf 8117261023746805940236) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 121508719730843) (lf 15033524320) (lf 121508719730843) (lf 121508719730843)) (node (lf 105016045559963) (lf 6641602571436743295004) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853147) (lf 1062937480237834272) (lf 14832853147) (lf 14832853147)) (node (lf 16846119099) (lf 7231844330904412749838) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521357631641) (lf 1026919680415924276) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341883) (lf 9371846801737359360040) (lf 8523341883) (lf 8523341883)) (node (lf 70925010313297) (lf 1153029268759904324) (lf 70925010313297) (lf 70925010313297)) (node (lf 14167680482238152835136) (lf 8781442897289941483546) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1206988891270258698) (lf 3211569) (lf 140750105870396) (lf 1206988891270258698)) (node (lf 11142328850567594819598) (lf 138549069316126) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13490495625) (lf 1144050660901109880) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441399468076) (lf 792708306576998408) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 12416458905) (lf 3211625) (lf 1062970465587003472) (lf 12416458905)) (node (lf 516147) (lf 123159530176596) (lf 516147) (lf 516147)) (node (lf 16443482325) (lf 882783600276701198) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056518695862450) (lf 103363488743436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165851) (lf 774704907143184412) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 8265006121918684200988) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839366271999406669852) (lf 1466448) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224768221) (lf 6936768483318561112078) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1368227) (lf 1035933476740448320) (lf 1368227) (lf 1368227)) (node (lf 35738356260913) (lf 8265042159511796252716) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214564941984) (lf 140754065293392) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141303956250817) (lf 1153006175592775706) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 89070240874630) (lf 3424519) (lf 8117360113933724549152) (lf 89070240874630)) (node (lf 11745435815) (lf 1026943869671735392) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171361) (lf 1080987067951611956) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906676933) (lf 8117197971152999383048) (lf 15906676933) (lf 15906676933))) (node (node (lf 1269907) (lf 3350935) (lf 140753327095916) (lf 1269907)) (node (lf 11215908654132681343016) (lf 125355869110316) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15906480269) (lf 135798813491208) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 8191345235418162102280) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 102815008776339) (lf 3539321) (lf 102815008776339) (lf 102815008776339)) (node (lf 2023591) (lf 16644964472) (lf 2023591) (lf 2023591)) (node (lf 15101255833) (lf 98416626106394) (lf 15101255833) (lf 15101255833)) (node (lf 9298276040562678857908) (lf 8191237151226128269324) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606218076311) (lf 1144001176099864606) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557187757) (lf 8486529180390187106332) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701855) (lf 135801497845808) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 8707854072781503954958) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11208351879) (lf 3326223) (lf 999887084515360800) (lf 11208351879)) (node (lf 12416589993) (lf 1144052853146370172) (lf 12416589993) (lf 12416589993)) (node (lf 1613893) (lf 1080980472223924296) (lf 1613893) (lf 1613893)) (node (lf 8120999977) (lf 5903651732698609958920) (lf 8120999977) (lf 8120999977))) (node (node (lf 116560313417874) (lf 3211601) (lf 8707863098672456384560) (lf 116560313417874)) (node (lf 1080969475564880044) (lf 109963242962996) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430150867) (lf 9396215820) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796782) (lf 639588118269378572) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 51131384602653) (lf 10604339230) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622745) (lf 9371657643955939688476) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867253227672) (lf 1112492472791433248) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8523849851) (lf 8781713105571002810380) (lf 8523849851) (lf 8523849851))) (node (node (lf 35736342749209) (lf 1116987274916986924) (lf 35736342749209) (lf 35736342749209)) (node (lf 7084401006900703232156) (lf 9371954882630858309662) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1144037465621479638) (lf 990895284127760444) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2105473) (lf 103364428267546) (lf 2105473) (lf 2105473)))) (node (node (node (lf 900812294652502150) (lf 3178785) (lf 11811815472) (lf 900812294652502150)) (node (lf 130304812916909) (lf 136349911810076) (lf 130304812916909) (lf 130304812916909)) (node (lf 15503908999) (lf 1117024663345496150) (lf 15503908999) (lf 15503908999)) (node (lf 16040943843) (lf 8781370829800298774536) (lf 16040943843) (lf 16040943843))) (node (node (lf 1253401) (lf 3277149) (lf 1153029265336959044) (lf 1253401)) (node (lf 1387172460663054386) (lf 125357211287616) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1745107) (lf 1112519959240359948) (lf 1745107) (lf 1745107)) (node (lf 1007667) (lf 9445426597056309575692) (lf 1007667) (lf 1007667))) (node (node (lf 103914654638221) (lf 1966219) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844221082) (lf 8486276978811053899804) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14698569883) (lf 1112519960582537248) (lf 14698569883) (lf 14698569883)) (node (lf 70926889558077) (lf 8707583856803861233678) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 123705863954585) (lf 1135006071473012788) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575611) (lf 9371981909726180720680) (lf 12953575611) (lf 12953575611)) (node (lf 12987084341976450695200) (lf 135804450734160) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304359002305) (lf 8707709964190497603610) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 112161729912970) (lf 3391797) (lf 129755526299716) (lf 112161729912970)) (node (lf 131404458762415) (lf 102265856147496) (lf 131404458762415) (lf 131404458762415)) (node (lf 876623) (lf 16576544819) (lf 876623) (lf 876623)) (node (lf 130307900350637) (lf 7231970428395444469768) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1515673) (lf 3244397) (lf 1071978764487606352) (lf 1515673)) (node (lf 974911) (lf 125358687682646) (lf 974911) (lf 974911)) (node (lf 1540295949585891350) (lf 1062947927880466446) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8121131093) (lf 122055186694156) (lf 8121131093) (lf 8121131093))) (node (node (lf 17044242358287) (lf 1008892087766876188) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738221977645) (lf 8265042150715703230492) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053766813) (lf 14765416540) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 8707655914397899292686) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15369314467) (lf 1144019867797536832) (lf 15369314467) (lf 15369314467)) (node (lf 35738222010401) (lf 8265105209906579554348) (lf 35738222010401) (lf 35738222010401)) (node (lf 15772459235) (lf 1153057309057876060) (lf 15772459235) (lf 15772459235)) (node (lf 9482770506747171700928) (lf 9445723842328297963546) (lf 9482770506747171700928) (lf 9482770506747171700928)))))))
set_option maxRecDepth 524288 in
private def p41144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5438b80bca38f12442458a39146a1e6c3a3869923771c4c3ca4a2d81ce123c245801909d616342c5816902ba02f438b8a2d23760cec21a83e5238b255c3e38966a377092400d89f3238a1f4c4fc89ff0e8e46ea8e2c9f30492006c5158747144646ee3c98681042128b6245848f0b161c5c8e289f3145a26e451587472376288a8e2c437067610d41f2895723871f1c51c82b5138128b600d8a2d0e2e1c4c109519ba33624728e0c63f12b127ce3e387c913e546fe35b828a938f01b416889c6a37b01a451c91bf138128b68de8a2ca37f1a2413551bd8f8e1f4c4ff89b713f21d1c8ddc6890f2546e6340879287730ec41dc89b70fa626e24efc48f091616448d089b5075e28624dac9ad0f9a26d24eac9d50f9a277a8dac87f122d46865168a290f9e27ca516c7cd0fa627f250cc6390c7e28b43e68a1f144628645104a2d946a28b450c8a30a33b03348ccc3f1035544e600c8a1d89d602fa0d8c3e3035506b60d68319036128662fe8a1894371cac8da4a19803646e250ac82b1427248c43049e18e261a0431186f10f2120561f8881493b7289c247833b086a0f941f18a3d0b86266c2cf81c12025275e38b879493a31c5c3a38794939f17f43114845923621124e3c3df06bd2056036806b01b2466217ec01b05f9039e073896285fb0ec4275879b0d021a2410840e78026039c27d82fd0a5a118a17eca0d138e039c27d87291282123c036806b05fa27544eb870d0e760c241868347139e20543e589db13c21a043a387910f261ee44e891a093af28344ea84fb0032123c26587290922006c4eb8a130e760c1c1848347139e20543e589db13c21d1c37b87b70d66181a509c7290dc61c2c40a89df0f86276c4f083e50f6e1acc31a89d885fb13ec00982fc941b1ca438883410e75271e39489c70e761c3400d82d7042528064e680e2908724a442149f18a7202f24e3c2d700320d344e3852d0179279642080e293a7462c42049d1891e122c0b1858c939b21fc42149c781ce13ec4b6c01308c52286450887f925221fa443c7530f711c3e19482c7046644e416f440d903a221c18240e78026039c192c51d05fb14cc23140e78e521c3c39d80e705fa0bec1a0834d068e0c941848941138e14b42908a0d13a627c44b68a130e1227943e887cb03960dac50d8a19143a0b743a3887f0f6e204c35b88a10819271e394870f0e760d1c1848941138e145c4f88a1314021f443e58a1b143228743a387b70d6618ec50b49c78e5246ec39d49c3803202f240ac9df0fa2273a387c7110e1e006440a8525017925ae00d80130f6e1ee435b86b30a12467240ac70d0e161b8c3948941142a286c40a8a130fa21f0c4f88a19143a0f9431a87b70d66285a40ac70f0e22006429b80bc81cf1ca44a08309064a0d1c1a6896b237614b428b8529140227c44b689e5142601241e6836b0fa21f2c0e58a19143628740738747108a1edc40a86b7114610364e38299081925ae1a0834d068e0c9418483070e5201b44b589cf13a6148428e89d113aa01243e887cb0396276c4ef89e101ce1d1c42083670f6e20744e686b70d66221c16483cd1386276410c8725060946ee00c8341069a02f28dcc6230d0a083a4f2c309060e01b44f283670ea61d3450e87c5143544de0718305226e21028dbc70b0e7546d61f2874723521ee24f7c06d1312267c4e091af13dd46ce1db816ca363006405d51af82160de47df51ad8de60c8a8d5c7470ded46a6247806d00d6006c00985c122be07740d551a780320ebc05e51a58e560fbc3dc87bb0de609ec19151a38a6e258a8d0c1ab0b81467e06e8322a33b08bc191519b902e211a8ccc5bd0369465e168872b0ea61bda8cac37f070e277a8c9c0690036084c10883b904d5464650a84411419463e07e805ea31b094482d435385920d4a51dc7d11475462e49888d0851b1d1c3db428b85160c5c14651898be203e40ae81f4a30f07dc11751858aae04923cdc79b0dc61e5a8c1c2d10e9a0d9263bc2d106bd181638a879888771cb411386050c5d10de21d8309086d31d661b8c750f8a31da8c0c7190c4545fe3f383e50f7145f61a48246a2f705648bcc06900f910ae2158419064545de2838462a2eb454c30888f99162191c407c80f11f145ce0348267093e01fa47fc8ff115b244c45651718686091c8b7c317086514063938500a2db12740b3807ca2d70c148b4c8711236222a8b3c069093201fa8b2ca3d144e1f2c4fd516386860d240f9516184b201fa8afc0cd019617048aec48f003d281e0358090937708ac2fe862e935326a431c8a06934326ec31c89a0a2b701d48acc2a122af20ac4918876a2ab01ac047809100ba016c06c83ed0692449a8a9c43d0c22008c223480d80ea20b440688ad088d45463088670a29f0cec21a514d905e452e48388dea293130437b51478cb2124a8a2c0f50171450e2ac86f6a28309c4044513f8aba124a03ac06300e902260328088a27b1b84469913b9252243289cc30510fa44de4988886a26b090402e512987e21d1c8945133905244c6490883481e303c4191512f9242212a896c90111d620c2895c4bd09f944a639585b50fba1ee2893c72d04460c8a892c3eb0ea60d8a891c1ff003d448624c8452a23f31cc31a8be0a23b088c3174c5d8e4a1c9c62e511b808611a288cc32706d6103a88bc1fb003d) (ReplayFast.packedGroup 6 0x161c3ca879b0dd61d1c226879705fa205651187c71471113622680e68f2f006c51982fd8d021a2410a40f38e2a01b48c180e701e60bf44b1872b08990bf607382fd22ca1cee394844d86961cea17ec0e706860bf41dcc7290e750bf61a1848f00da289c4f589dd130a28f41ba8a33056e10cc1f1899b0b86086e2cf810b1fb903ce38a806d2306039c247806b003203cc05c91390a3203e450d85bf086e0ee40d682b713de1f1c51140f393021d1c89c879481cf039c17e87d30f8e1e5c07988d1043611344b591c5068a0f9440a83b7086925ae4d98a3912aa148c50d4815868a123c245872b14360f943a38519102a1edc21c896b0b1a256e3648790889b261c4c042fd81e6234400d897f14460bf410783b508990bf646880e7043603cc3cb89ad12fe268c511848f0916006c17e83b1016210dc2c683b912b608424d1ca1b0a46190c501497f81ce23444d680f313021d1c511872b0c7218fc510897f143d261e4fc8747130d26064f989ca8f2f03e410d43b98492470c1dc40f391a2086c07391a1136a28d48ec83450e560f944c080f301de1e5c0ee896b13460c8c1678a18934723440738a3523b2086c8d083e50f2e0774395848f13451e5e10d80e711a2260407791a1146a47641f287970e560d14247806d00d610d421c81ab056a0f1c1678323134747543dd89958a0e1702079c3e50e560d144ca80f3134246a43dc87bb0de6475419149a1891614642918450932b0f943cb8345091610d421c82b5078e02d44c6c47508a126064c080e711a2468410d806d00d2006c0f1816d075e0ecc107496b8e56123c37186e90f7225ac2e0498181ce23448d091d907ca086c1a2848f091616442c584e709d2078c4ef8434910b0fac3cb48199032221216ec2c705b9234610d85351302039a464c72b0e8e1ed240ec0c90e421bfc25e84d51192207446884fe930326044a0498b837625324c0c643129d25be378862285b724a4465421b84360b6c4b34581a336039216dc0e705b61f044b243ad8b0a079c4c642db92de0b6c1d684cd0b02079c8d84581899a16021d6c96f05b6262c1d68581a36216144c643ad93160eb4073896f05b616044c68527130225524c6c06d00d246ca4c0c01913010eb64b782db00da01a400c89ab0b0226cc1d682fd02da02e24c5c94105b625bc073898b1422149c4aa498b83ce00644a9898185fa02e24b7c21b01ce25344b4c7c912cd205e0368069003202ec05e83bb02d90eb600c91cc8437039c16d83ad12be1d1c395821b0bd61ee43da83110d66205a4adc6810f35205e2f888170e26256c4d88631135d256e38991c0902f205c248848f003600643c886810c0e1bdc265851b129e25043208958902f149c4a789410c76256a10dc019043616142c080ba8b6718e44c0421b8436205c4b785b2902f1ecc2fb45b387de1b5436786890571086e4b789b70e8e1cac39087970f6e1ee435986b70b2e16cc4b48339132a086c40b82c7059227644f189c5131a1c5c14c81bf0f221b2469c421b934e26944d1898b13620b241e681bf043644da4b7c9b70e8e2504395917f0b6646fc1f287970b2e1edc3598969132a0ce440b82c5058e268419d89d8902f1c8431c89c913d2285c10c83d5060a223440b88d72256190c507852713510eb61d689c092d325a431c896e93ab12f427f49c3897a13524e0c0e7102725943e7894c875b0eb44a1895f102646fc4a249bd88720c2c143481385b6039c409893a92ab190c504481387ca1e5c19c8721128225944a5821905920dec3a083d506a622444098889060a190c063894f0a3625524dbc06d00d616d40d649a18e56006400987b70f7225ac8ea85b5233d1e5e03682d10ea60d9a1d6c79700320eb41d980b88f2f0f943cb833b08660ad44af4995818e03144ca479792be113603482b504d6006c342821285b70b6c4ab43b9a3b228ac4f9879714450b6e16d80e70f8e0ee422691c3147e27041da91bc8f2f0ed4344879a889b039c3e6896507720b6c516844d137a0ed48e4444d87720f9439587470f6e0b6c51680e70e621acc226853f0e2a1e541da89a0889b0ee43a382db145a11344e187150f2a0ed44a1444d87ca1cac167833b12d50ee607387d30f8e0b6c5168019234226dc4fc89ff0d121d1c3cb83bd077202e216dc0e705b627cc22689cb93fe1f4c515444d81ce0b6c8d08a2d0e62272c4d68a230c8618fc8ed8a03143e14fc22689e09147228c48cc91b1231272e07391a10e8e1f4c4fc8987934e1cac31c863f13ee27d44bfc6b30bfa18bc18b87b685b728b407391cb239e47644bf87cd05b60ebc8eb898685b728d48ec91bf13960f9439589b5066e472c1b489d523a60b1c380898705b618e41d0887d146227b440e86b307aa223c3db873d06a525fe07391cf136a28b48e5873112fe190c31f91db1406287c29f8719089a28624bfd1d9075e475c4bf51db8c8618e450184591441476651f8a2b0f8228a251fc7cd0f8e28fa8ebca35136a01b403489570f9a25cc0e391bf1396475c21190111f6204dc77051bf80d60abc8df51d780da01a414a90611f7a04dc77a51d58036004c35986b7045d28d651187cd1469474e09691d0931325fc3e38988a3a3006405c49d98c7227628e7c01901ce28b48e591cd876e0ec405c51cb92ae1f343e3896712ca472600c87470f2a)) (q (ReplayFast.packedGroup 6 0x8348e089408fd7271c4a5806d03ce078449e893f06fa042c7e547db850e08ac35e43ada01206c64ad8965075a1f6c0db83b7036210da1d6c3ad0fb606dc4b687eb0363205c3ed81b70fbe06c44f6496d92e6205e4ad8965075a1f6c0db87f30fd7276c49f43ad93d60eb449e81bd13e6178c4ab43ad93d61f6c4ad83ad036e06c44b283b70fbe10da1d6c7db12b60eb44b247db8fd606dc036806b091e06b43ed88171143141c2df481d924623f2079c7bf01e5205e03681b700d61fac0d6895b12ca17a407990688fd71f6c4ad81b70fd641a440e88a1102e27f2450d06912b6123c45089eb0b8e147c4b648a1836e205c4ce481d8fd641a43ed848f0b8627ac4cb898f0f96267a3f5c7db091e1fac2e189ec8fd725344b687bf12b606dc036806913da24fc4c589650bca0f440b683ab0fd602cc05883691296258c4a9894706661bfc88c88a105b91f6e4af895b036e01b403589f50fb61f8c4fe8a29038620748ce899c93eb41a44ad80f312c926de036806b07c603640d541b1891e01b403585c30b7e14240d8497187ca1f9421c495b936e06dc247806d00d6255c4b889ed12b624ec0e0893f07c6276c0d585090b7e1f944af495b93da25c44db89570eb6123c24589f50a32148c4d0858b12a6253c2b6895b216242a42378e7893eb123c8d483e50b7d27b60db806d00d606b44f64973891e122c49e859113e525c64db806b036e255c3ad848f00da25343e8897312e2072c8348801035a24ec29285be936f26dc4a689fb13d627dc4fa81b7091e27fc21c83e50b8e28045018437127a144c8d34a03837224ea500c9f5091e27ec4f589f7036e27fc21c83e50a3e171a4ffc9f720d20d0c07349fb93ea24fa4dec06b07c226f24fbc9b713ee25324f9c06d00d227cc76789f9827a3f424fbc7fb12bd0d56164835493eb06dc036806b035a17a40db89b713b625324f4c30d061206aa4edc06d00d6276a4dbc1b713ea41a43e289e9136e259a4f4c9e9127d27d64f481b700da01ac49f85e9035927ce09781331e1524be498892e93d327a41fa81b700da01a40b783d113e61efc4b6898b02da0da405880b3128e254c193870905ba228420749f3a0d21f3c0b791a312d927a62f189e913db24fc4f5c06d00d627ac7e981731ef927ae036806b02ee05f47a349e9836e01b403589b7035a179483487c512cd279e8d089fa93c7153c0c1810e93c30c6421c49df83ce10da4eec9b500e922ae49188aa93b70f8c21c830d0355276689788289383270403949c989d616324e0c445136b20cc44f88b29333239449088bc914b2294453892c92e706dc036801b002601ac4b881ad0b7a0fc40d5915f12ae072c49d4971927e070c4ab496d927e06fc49d495b802603f402d488192362202447c931111d207651481cb12e503ce40e894f01ce03cc4af89b5102e25b42f585f1130e123c00c851b099626644b482b300361cac3a388c90d66256c4b88713042926664da8019091e03cc28d84cb12be205c2f8801b0daa1b5c340868913321cac3a386b312e208524ccc81701e6039c4da896d130e25a24c9c3ed050d25b61d689b0902f26d4079801312da45dc2f18535102d25b607985f70b0a20744da8019129e14d405d481d936a257c07980e7091601b4035846b08a225b42f885e30b0a06b44c9898b103a270449f481d81e625b42c285f10bc6039c4da85651039262e4c5893c93270adc21b878f0dad262e4c5893e903b01b403581ad003220744c984411332272416b80be939701b403580691dda3b2c0c18eb4903b254c4c38963003202ec05f881d0a3e0b5c8c889c98416251a4e0c9cb206925b6073898712c626d4079801912da147c4e083ad01752706079896d0a3e26d440b89b5091611ac228895f138227844e449c181e626d44af87c9138217ac235801311921acc23249718922006c167871712e21e424eac3a72305272e036806b1eae060c7da49c98c7a27d24e2c1371c7d25b6235896c9383122c235845113c218f451749bf852e25124adc74712b623224dcc33d048d26d60798513002626ce293846292d325344b48962936300644d7c0f9017526b6293851308c526ae29a851f08c526a62e385f6934f03244ea49a594020b72079c0f312bd268e081805a91a31ca48db40f381e623441d883b50036268c34082149347234407382b70dad25c637b86810c0d234646889709337136c37b497192e2039a4c4c21f050d25c64c389628f2f006410dc0f9017103ce0798a0d12e2039c3cb897101e6039c19e820700da460c22682b7086e10cc07c83e3043602dc4d1421b891e170c03689ef1336086c4c487c7137246bc4cb499b93d61f1c4f3421b80da26fc513899b130a0de410d49a3856e151423c917092e3039c07987170416081c248848f09161a643cd879309d61d1c2c688150162057450689a313b625c2079c0e701e6261e394834b236d0bf61f786be81e7039c17e89a3068603cc519881507ca10cc15889869347288c51987d313f1261e3ad80e70922123c2458a2314661f1c3e98815238e27e439587470b1a0d0c1f287b7086610d415581e30d7e26062a284590a7d25fe38991b892d70c5c184824685fb0bf407387978f2e258c468c9570fa625323cbc34307ca0adc21942fd81ce006c22682b705fa1b5a226c98122c903ce00d871501e6) (q (ReplayFast.packedGroup 6 0x467e51681f2a33b0fd4151519184d62a8244dc907113520ce44f8832a2ff139c2c64871806a281a431c90710c521164228870a2cb248c46d515f846a013a8adc5e90b8544e62a887a90bca170a896c7150f253f2e0348fcaa25711cc25c5119846a0a9a852c06d2147027c8c24fdd80d63f2e01a808e9f1b1274035807d82c201f27c3c02100e93dde25c82a71d7b283c4624a3f8e5e1cac2e34a27890e285e397872b0b7d284618986f50c5d23e6121805e895f23e4223448180e620a441589211246212c411810f0016013a227c44f0902284425784a5094e17242438a171eee28fa50bc44f090228260208fa8889f120424a8a11089e282425184af094a129c7ce910b008211d451386d715dd12065088a090946129425384810bba285c83e4a2789160a040484a178b92289c50b80411ed1289e24385070b82289c0cc9033093a3b9a513cf8d093a3af250bc5c900de128451384870a0e17042df8469032a06640cd872b147e33d43d786290c5a0c8c0828d43142e1bda6a1c4e90e6e14fa513c4871eae40e46a28d430a0e17042df8469034e06a43d786290c5a0c8c51386f709d21cdc07f853e944f121c50bc4db1403028426544819422113c25184a5094e120423e85c9090e439c7ca8dd71bb243cc876849d00823c94500903b0a0e45dc2e085bf08d211e40b781a70352068c3d786290c5a3a4c1918fed004204bc039882909d603fc490853f10961cdc08786f7012e132a508c44f094612bc25284a70aca175c2ec8a27142e2842513c5c91f0e010451390531f5311d48bb4a2780821724500911508ea289a500c48714013e1e2438faf1f523dde28384750b7e11843598aee9c7f122c0474a298042013a427c907109d113e514844e94071b2c360444f889e12942e484871406125424e8f231c0f1ea44504a03889e141c22784a5094e172424385c10b7e1ea450184991d8e11d45fec04108c5280e25284a7140528a62278a09094a129c240847d0b9228a45fe47798ef21e0c37b4c3f850e1b125fec4870916141c2e085bf02de1ea451f80410332068c8bb846908f211d4748843b20723fac010812f00e620a4490884b021e025c00f4a3f9f2612547d04a2980de129425385c9090e15942ec84a10a0e11d42df846108c61cac3d487ad045a01040218f611a060c8c0828a198e72150a480c22b05111fa65108074889f282425184af094a129c240847f08fa286424c849514521fa400a8017004e11d401d80411c6e3e947ce8ec31f4e00845188f87089e240409680f9147b13bc05d490180e620c441988eb113e2404471866f0af628ee30484cd08a9113e24c8ec3004212547ce856d0ae201cc41589231046013c11882351efa1b2c12b8c3f089e0842518c769146128e607c84ef146b027c05d4a3184a20504339912d00ed1fa627787e8945b106c21683229457122c511c2d505a6007a510d12d0ce51fa623a84630e5e11942e4848b0fd23e9c510822b0121288670385c90916288c2a287391441288e703848b020a28864fd808e8fd311d4231850b0a0a1cbc2328495093218a431687e9144233f23f4c489091628ac51687390e6a288c19186f71f4a3e74761841b0fd21b04401827f0ef23df4135824f17f11fa67618fa50912121c36587e91efa1d6412783591f0e09ac3b48bfc945b151408281030646106c40286cb0d6a45f45168e371efa28be11a8a82945b27ec04a4a2b8f4e1eac37b83230e6a04142a24a29894612bc25284a7145617648288a291eb9288e244848b0e720c8c3d58285012a288c3604a2b892a442c7ce8a2988ea0104513ca2108c9288e24484870fd21ce439a83230dee0fa43ac4a21940e1ad45774a1f804208d48ad4a1b8e6a1bda50cc4a320f92826251849720fa282424d84970946129c2e484871422285c8738f8d0bba28048194a17894e172424385d70bb23e54500903a942343b42eb90e0941f23ac43c4a098a0e126c24b84a5094e172424385c10b7e1ea4501d0e51f2617640cc90389403141c4ffc1990b81270601289c093fb125427a845093f7064c0cb832293ef176425c49f591d624024f9c499010127b624685c0910f1cac1f588868f731cac3dc435f85a20e941af820113d7027c00f49e788f611524edc34b048d0eb616883ac933f1ffc2948802906b20d44908820933b03e40fa499793ce468451d8a26931f3b8c09b901e931701b40358973861a0c240da496d9026258a4b3c5e70b2122ee45d848492b722ac45f491d804a01d425988859066227c46347eb8be216421d6c3e906bd06c61d681b120d225944ad81e703d207843f5893f0be224f4036891d0ae6254c442894b02163ef2442c88512ce1f042948962923b24f403680191fa2042c48e495b92ca06c483483ad091e122c4ab88170f860d1c4b383e50866256c2c8893d0ae241824adc16320be175c830491d92960e7405c48259226209240bc9630f9a255a0d8c3ad084e271c248848b00d225944a587eb123a076449f895b06ee0dec4a3894304d6083434a87f712c606c440b495b927e109c3f5848f00da01ac7e58f770362060c4b190a50fc2170a48ec95712ca123c2458591127a15c41be90a283631bec3908427138e252c3df81b1021624f40f1893b018a0ce4399891d108f23cc42380e2902f25940368fcb06ee0dec4a38943040e) (ReplayFast.packedGroup 6 0x4844161827b01e24552945c5490aed03c608080f0a513144406e528791664a164198072a50720a403952818a16037293fc47900b949f60fb8290a4f7125c30d869d0e2a115a93cc4ef242d49de38a8794a4eb096403d527388ee00ec02d52718f5216fa1b1c75706c549be06980d7003d49b68988086a4d7213c41d8086a4d300ec00f52678ec219ca932c51908c5498e2838460a4c348ac223525f8206018292ec8d90aed00de01b8058a4b712648bc41f1885e07c292cc0292281495e09b8076a4ab10bc0f55253828a4852928c27d06c1493e020826d012949360fb801e926f152c0884897912e24da925c673090615e2924c1451469491e30c86210ded49163d48802a48748b41915241807611dc02e523ba25e152c91d810ea47f207c49a523d88ba007a91dc00f111148e6312879d0d5148de1208058a42b027c09251fd882e48528d4c02100e5139e24a84e6a2eb0a0450351618052021a8aad21500b1428e1278f869f7303ac07b832293c70a0404949c1805202224d3c0750002022249cc75307d60d82498c183120a24a60058086924f007405c46ad8c9e09c4356423d847a091419149238082023a490c029105244c4044491b85a23ee2257c43d095d244e01a91549223018c4e0490f849a47f2406c43d10192436238917492171c9c4d3490580ce278a479c06922c1189e3928626888b10f42224449887a1122221c43d0885111e21e844689fb1c9c27e47338e421cca27fc72709fd1e8e39187a28f4b1c8c3d247a18e461e8208ac06702290436033810c8227019c089411180ce0442087c067021d022e032808a85b30b1c16c42df858e0b7a042c0650109021e032808680e7018c039407780c601da03cc06300f1229e0a290a2913f0b448d44897914e225a424c8a71091223648d888c903f246c40f481192362042008c89f0021214e44f8852907f227c41f44859246121246bc8f311ad233647988cc90ab23cc42a486d921621b2475c929121923964948926912324a44484033926200ca437c93110dd215e4988856917323ac49c489d91d62272405c9131015222649088889013248440448b79242241245ac92111c91b8648886e0911b243c3704485916e1212445c8b90909222645a8484860b2234182481f91160c1240dc889060900ce40d80329023207c019401190220042405c80b002120264048010a46b01b403581aca41b10f42388611004648328c2c14722f2121c09249f380d227ca146c72b0519454e036918493771cb44dd412780da049a091c06d024504a60368128825701b4095511d88e2454a04ac06b01291ed639587b486cf0b441b3436585a20d923dec72b0f791ede39587b6824b01b4092408180d2020203dc06900f51eee39587ba94231cb488e462f8e5a18ba047c06b011d01fe034807e8ddf1bbc50840e78f7e039a8b6c06922d931763908c5c920f13342c648e9920e23a2117c62d045d48ce01d80f5246311e402d522f864603dc916c2e5017148ae4558822a453125427992278c42115a900c5552401489623a89fca2ff12548bf52238bce2652851c06b2145488613c9186a43f09e4191490991d62422273c4e708ad48763cf86ac93ff15442f389fea4370a0435f5219892a139c90bc47b08a1483e07a920ea42b10a401b521380ca208c41b804d010e037c01cc16f03d900de01b8038a423105c13f82c0807300e4191520f8176005402c520d888e482e47f867080fb01a424e807c904f227c413520988fa481e3b48578a40b17a4402513b860a1b8489d8888812301ac01f82830121480e0ce8322a403154c37b4d439a861bda8b4c16d14913ede7db813b22d13ede77481351f6d2136491884ca3ff47fc09c813f1f6d47fe81e81311fdd284e00e80bc91b7284c46d51f580d615740d191f49da33f6c7728ed102663c5a7edd1ff025e04f47ed51ffa05204dc7d951fd849e3bda8fdc23500a147e6411882b924620aa8fbc24f20e5432e861876121954496168912491bf237c48388aea3eb049400a808e9ff33fe479881391db13fe609a81411ff1428e0c690a2a3e71d443dc51f18ed219ca8abc021046a01d48ab82a68903008424051ef806a01628f3c7ab050a1b027dcd1a90b213b5e1f191e703650d8e16883e906c53b2e765813b026204fc76b4ecb9f72050409c8eca9f733bac09a8fb8a3db05540d551eb95d22b743e38ae4a3d3176c2bc51e7861a10c27d1c7630ed23e8a8f2c30b0511478e20082a291eb246c47a487b913e21ea8f0c4bf0ded27262f189c8a3bf090c07d8058a3bb1ce4400490d921a1b828edc14d013e02fa8ecc0170421475e00b820e90bb23cc42e516982623b5213bc30522d209da406c0250c2220328eac57723a7459445f48fd91fa248c45f4053899a164a028c053000201428e7c31908614736417886303a9212e42589211151235648d88d4a397087c144436185a20d828e4c34d064521e647588792231456e3d4915a92cf15444b34867913e219a8e3d1c30925471637b8c770eb1470e330865f0ded457e239915e812701ac04951c1880207428dfc01704d608428dec47b08a5232e17283229087210c46551b982ba16328dbc0df017546ce3d985c2a3631b943788798a35f1ea4360457f8afe124a8d4c74d06c122664918898a34f0d1421851a38b9a15e28d0c2e50179)))) (q (q (ReplayFast.packedGroup 6 0x128c24254558a2e118aa29c82d105622b445f844509661334a28c5c90b1d165625391608b1f163c2438594a89f08aca26c3ed0511512e097824f00ed206e4159131103601caa24c02527a1017602d805d043e4d12a23c79f0b5551160b5825d010128865108078a887108c15f54418296454aa1fc47726dd50f646f857aa87717d421381f4a87306749a45437831a023aa1ac885096d23ae17180b89037000404341818cce15e20bfc023087a152c03388bf117a230445584852262209422286510ca6021c026804f09a2133c475817f03020cd410c881aa867256c2225431826e50be0128072875300542ab81550252454c040859107d20ea444f5353893e4d4aa16c47900be50ae2928462a8530b7c4e680e48d3f283410746978d2e122434f5427845618baa12c55d024d089600f8a23044a0c8a3a4c7490e96124aa11c47525495086341844b0c45507e1ed87a0a83b005c10a541b850a50660cb8092a82f12740b0858ca82b06d4a09c041140d504639f87a0a81f00ec231851f00b5503637f919b81c6466c399540b8f8a0f4c208440f8dfe1f242078732a813128c25889990b49501e88e920d115a11fc46084b4a80b129c25a93c10111500e32c869aa8031d1c3dc51a38a92468a9ffc55109254ff60008072a7f71b2435f53f988fe19c29fbc4a509694fd62e584b0a7e7096404053f1827a4eac9dd53af8bde4eba9f7c15501014fb644488fb0ce54fae4f685bf07e21eda9bfc82526fd4d569aa9214a7d306640f953e7891a1a629f2c14b27c7155c2c653e1891a1632451c03d0855103e451840ea7bf179493853dd82ce02029edc4db09d24b6a9ecc55d27af053490a53d5a7a622149dd53d380424f4609e8072a79f4ee425953cd82c24bb2410d26d10414f2e0a2819124294b6634f86990e924b629e4c80b105913ce0cc808e89c3197432d84f309c21bda9e3c42f05854f1693688bca78717640b984a7277e12ca9e0c83f118d4efe45e913122c14ef60b98086a777176425953b9904e231a9dbc7a9276b15442df53b38f5217129d8c42f03e94ebe3c2858aa75b227c09553ab910a01ca9d4c88500e94e9e2a58484a74b278c14089fb085208fc15c53a38542022c9d0d13110e923e607d88f8a73f15740d9539d915611129cdc6590d814d5e8989356a7330274191539784da4cc29cac75b0d394e4e06f80bca72313bc05e538f81fa47ba9c6c01f015a08529c5c23105794e26413804ea70f487c9c2c1a7011d18562ad85590c294e0e41b9381915644729bfc023088a013426691b6a6fb17242a249c98aa2059c4e4498d89de26329bdcfcb07da21c29bcc1a91f954dde2d384fb08c54dd6138808aa6e704a497d8124a6e34da4222536f807611944898462a6db00ec23c9176a28312b48a0536b893a05548bc536991be4a2a9b3c7610bb615f29b2c31d05114d8e2a8850726be124c9b0c60308d14d7e283862f08d14d7645a88d8a6b716442c687150e921bda9acc5510a0e178c23486b90b7d0fae3a983eb0f6d4d5e0b79160a6ab0fa4094535384c201fa30dc62f08c1185630a861b0ded4d469459309107e238a9a7c90910794d360b99160a69300d490f823d26914d2e2f1858aa69303ec8f753478c9e19c29a2c107261949762a593250b9e44bc92e53438952222290fc08f243e281a9a0c283050a0c8a99fc4e325b54cf60d381a90645487e1f6921ea517173c945533b84da281a99cc151266f027c0945335892604a43aa8360a667208c41591a8a66305bc04a532f905a4cb6456911ca657081400f532981fe07dc191532781fe0c8a992c1770a9e043a8d0c0ff23414c8e2858322a64310ec234531f850a024a98ec03d007e0c8a97cc49725f14c6e24385610abe480e9238456919b068490146e1919a1b8227ec4bd09fa135416d88d2a633152c0b9926b021d4c5e00b8212a62b470c89f5313899a2442988c0ff01de0c8a987c16f010d28d60a88a34a61b03b4191530b808a0c8a984c4ab02fa021a983c09f260b13ac07e80baa607140c2655301810e44cc03944f789361e2c27b8592a5ff196489fc06d227d4bf62c9812925f70fa444f52f98c3e4a4a97bc02900994bd6012861125e74b7403952f18b9a15d2977c49f04ce0202976c49f04c20202975c4ab0306022a974c06d013e02e4973c1fd003d4b960cc8fdca5c702444fd8fdca5c317cc2c852df820648da96ec9b5088d4b6e32e92d98cb61bda96bc63d16a54b563048446a5a7121447352d1892e124a967c4cd0be21632966c50509954b2e118804ea54b125c95252c98a6207d2957c4ab255d4b1e2828a00a58b007410852c39f0e47e451452c18082248c503827913f610a408281f4a56b126c30e861725694afe3bd86f6a57b157c37b52bb8f16480424952b9831a494a95bc211003a02ea95ad2010b2216343bd899aa5670f9c44f52b1a56201ca949c65904b64a4a958c82d104a0132957c183010d4ab622984510926185430d84c10ab61bda3bfc77f0ded4aae24d92a98f0a1a52953c49708ee4a9630f8452a547040c939515584b64552950c61f08ad4a7e40388050e8e1ef294ec3eb0ea61ef294dc5fd0c5d4a663ec8794a52f023c01e8322a52b1964949c6c90d3149662569258a523040c02c528f8cba196c946c4dd09da1bda908c54b022545563648241057a) (q (ReplayFast.packedGroup 6 0x4f8e2559376a543125c95053bf894e4efc9dd4363893a4f8a090c12106c556a62e984b2907f05f425585cf0a9220faad3c09f02555696283853cab47129c9dd55a18956021a9c4d38911654d0e2a49342ab3f00d48ba41dd83ba533a44bc3d70e8a0d4c44b87a0ab3b027c091524d808a4932a05c7bb110e0f941e248a58e7e2294a05559980d656627d9cfb3030640aaacdc7410edd3b4603680691d973b2c768559987da0a423edc49100d61f6c145559781b206d2a3fc0c701c5223e38287410eda51fc1a9487d911e21f2acac3e7050d104619986fb06e21d0420888a5914a1db2ac9c70105b956460358f50ab1f03340d5557d82c655f2a72c70129c956363a08354ab170fbc3dd558987ce0d9aac3c3e70d81561623892f2ab07129c936d26d2351549e2a5952713b201da4dbc06d00d606b424789b70fe61f7c2df55818b2655fe30484cd089155f63c4859094671d143d14815902a28ca999c02100524ccc0274beb8d922faa40fc60925e500be0178031103d55ee1f18434aaf301e41cc889b913620baabbc4910916096c34d55758f1e1a6a8c2c957003d051e0c68147230a45e400a8e3eaae71c3439d483f907e169aab8c3b3086d55be09e8076865f0a8419782a2a18f431c1258f20aadb05acaaa556b8496050403b553d894e00a411a953caad30264062810eaacf142c3168322aacb05348bc5563a4b209c49d054c1895653029d0d3a1054155868e193feaabf11cc25a555d8bb212daaadc26300fd556625c887990f22312aabc1a1013e4cd2aaac2630101554e020892308c605bc27d85a6aa3f0104462951f1212120c35455518a0e4ed2aa7c4fb08d1474e8e98578a9b7270410c8029010e008402680c507b2536aaa6c0f500b2009c044808704da05bc8fe82b903d609240968076aa970a04a094179805e05e4043482190420132aa4c029004212d445f88bd118220ac89888252352021c026812d02de037c0f75547869a2342aa2c01708761192aa1c03b08c920fe476883f010d5506239953f894e00a425a93b9009d54f6239953b896a4ee451455398a4e0182a9bc15f04ba01eaa9ac0a303160492a99c15f00f554c609f91c0aa5f0bac107552d829e47d2a95c15b084e0f22a94c09d01da02f2a93c137021d54968a68076aa47090416155218c3a185c37b551f918a22f448488b50b5616940b784fb012a11a413686250d5d54760ed8922aa370664283809508d2171413686252a331e7435755178b96545625184b6889f12d422784b8aa27109c21186d4a7cf121c9f355118ed2193c510550f83ee48ba0bdc17b22c1543625284b6aa1724d43d1550988da51b4a4c55078422085c0fc82ed0ded541624f82690101540e20082a6aa03152c099810ea9ff04fc2e78549240d53f6011846f08890176438937b00b953ee0128444a6ef152445a91310b9e4c240be802726ed53e64fd81f2a9ef126c246867b0b2553d63ad866ea9e7093c03a4907825a241aa78d11d0c2253c246fc44511be15d2a78c8b113ea19baa77c13d250b15e494288e2a9db157428680a7099553ae0cc89229373084410a82231371513e4918a070a0e513c23454e993b201caa73c04122ed51763c38696a75f107411f82c28db7517403b44d98aa2134e24d93ae85eb136436d84d281d30cac07140e181d20bd407054e5865a1ccaa71c021279d4c2e021930aa9c3126422853e382aa4f8aa6fc31d048d53764988828a95311bc01484a7105220b489888250112021c02794a9018a0f6410c94db866a44daa6cc13512614f3e01484a7279e0132a6bca130429535646184b2a9a70f8c0d7830d086909de0168276a9a300a42539161106a52a227ec12f285d032606484fca99f0d1421a54cd94be296431f8a46a99711bc25951b5a36a0b7aa64c0bd298f007410954c586da2af2a61c4a7096553060c19160a97f12740b08080a97b05a406054bb8b6a52e61f887baa96f12740b5808096b72b0c571836b159d2d661c2838b06f230425abcb59296a2d5c1b58b5aa96b2d641b7837517cd2fae12d940297cb00a4410804e943b0b3c16a8a1c96b32d645f2838117d552ce125918d20c952c68c68ef4a95f3a1409a8e4c97db52bc5f98be906d62fb2a57d4af17d60ddc5f354af86e20e0c5f254ad819a06d2a55c02324c252a623780230099529e0128074a94b129c04454a388da11cc64d54a1859e0b5405f549f82c652763c4858e926344bc89884ab1261213e42788c2a93720ac45f84b4a9331844a4bc46d088d525636394029097212c087549388da4bce01292f281ab035400f54918c5211a2a47c72d0e561b12a46c0d3003d02160148084a8231cfca08876f2917239449948ef925e23baa44c4a70115446e314911aa90f129c25a546d92b612d2a35d46d28d5521624684870d8e1a52a41c8191259520631c8ba6a8ff223c492547d804a2774222547b891a51e6396872b0d7951de014804ea8eb04d403b547388e651c60149404a8df22ac43b540788de501a9ccc0c101760b3c9cc546da8da2f843208c70a8db190c31e8bdaa8d72f4c624863f189d51a622c8544a8cf193c2528888a4db00a49368828a8cb12e4338846b0c121152501c7a9140516b60b784fb0b59518e0b785c0a8c324a4087545f826e152c087545da29a15daa2dc48728b317a470354578a92) (ReplayFast.packedGroup 6 0x202e6c882cd0596009421e80631bd6023c00a8027101537ae63e82c502de4a5c6868deb033a38fc1915297859a0b24012812f29d2043271fc2e31c09323e17082169017202c9e488c1025a04bc09e960f22a635f2029c053057a0afc1a182c50126281c1f180d7007e31f4191405380a6323c162827904fa34c494b82c30852544444f8e3eaa230b245675297aa224a5a71fce3f06c15446163820b15854a5e029962d0d2d38fe375875513f60c8c34d803d1c7d322e4fd929680a7504c16293fb191e50e4a8882c32a4e108c6ad80531915544616293fb2a22248c13e8279011a589aa88cc8f28721a5ca93878f2a220afc13c827d047e248c64582c5011a58140c9912708d1322e6458d4708da5782647c2c527f658ac34b9617058a4fec0db9439191e1e14b1682bd057e024c11f957aac5b0b2413e889f159d4fee140865927f645d436082bd057e024c06b83f10686449a99dc0272675585e16296172c5658b2b13c23f2c4d544616482c72a2158b634b82c51bd6585e140865927f645d415e82bf0126035c1a18413224d57861b48d4f2bb6342c04f814f2bc247d4a7e96171aa558ae304960d804a5832b14c4db0b25589e162929b2c4311a4b02c72f01b20c8a6f5cd91004a1e3cb138dea9c0b0f0408c83c89bf71e1ca004debac0a01ca647cd75191e3642654c16f059a0b240128d752c4201cc414882b225e22fc0868ca9191f1294647846f27aa35f2654cca91bd637ec695846f03464fd47025627827a35f2b10c13b027a36f2a46c13d025e348a90ec49b0f1e058c4b3484f8952487208ac2cd059236546c18d0d08da17442a78115109e12c211ec03500d6523411e561b81da47baa1cd6132c3650e401296211aea57c445f882b00e635ac09a813b1a1a229c6985625959a2aec53f8a0d2c4718fc5685621ab3e3642b0ec79f1645014e24d80530d35586eb0d86c928721e3cb0e961f89360094b0f96150d39587e24d8053891a014ab0ed61b0d923642b0dd439004a1e3c34b86090936500cb065439ac2650e46be5619888e585e4ad93f4ac2b1824b06561393b233a2b08c2eb042d50e6aed9438ac1f57c468e5439806a023c50383ed058a343463e9438ab8b2214aae552785920b1c161951187460ec455d48a58f8a2292a14c2512a21103e195942886670ccc207531982664c6291dc0672475502e464940a934f129c4d354b5826e549a208c7cf08210ea624e83a896b32d64a5a54ab88de52aaa16c03b2859503619c940ca81f11e4a07525d82664972518c063146151d61289474a9670da4a59518d849e46329fdc28127f54a260219288ab27127cae241dd87c60772519c32d2b250f5e1eb8a32a93f17cca4f5445893a5112981c5592605272624e89c8a417482c22343ef83520fbc04a53dd893a4f72ab6c49d2ad9582e24c8456abfb126c6ed49d993b20994afe8609004a582c6ba55fd93b257f43c7849b0d3a19646c8848d13b257f43c7849b00a735d423695f1117e20ac455942f29f604b4029560d9b2257d46ba560b894e55d263dc2c518f65482b04c6092be9581e5938ae90f9e2ca2abac46d252b580c25a4ca1893655d24ecd2951ad6009412580751942126c4ec8d0d00da155c8a38d912c0b20ac45f9604a52b4a546b255df88060e52650d2951ad6577c012843d00ca0b341658da1049601d44188829113a2024ae680291a9e48cc6505295a52a57f424d89d9004a10f403282cd0596323c686802908e201b42ab8809228e22f46c893f71ae94a5612d9294aa9b155c24951fda3fa07d294ad5fd093635ac4ec82c5048255346c886590d922fac94a94790f16185c900914700da3432aa6c4ad2a9a5816af88d74aa9b31f416288bf117a20ac898942f02765534698560392b6111ab00c151260d488e06681b293b3276409a8d6a93b3276416682c9285e20a48978931021a044c0b785471b06577c9118d7c93b30b3416495ff1a6205cca1789d9021957fe09781351a7957f6aef8d7ca59f155c96755fb88160a8aafcc3e1051d57de3c795caabeb11b422395f392b64fdaaf8c46d27ed57be2a485a6abdb1d5433155eb916a16aa4ccc9990b55577eaef923181fa00ec91855df991e577c6ba55e98b9a511a908c137242123ae07f88eaab9b092cae655e7828a063cace83df03dd579620f81f4abc73ee405c55e1899a02ec05f82eb01f234f2aefc4a7004a10f403282cd059600a440493c9115222f4a7e856f29955776118918eabb704dca1889d924230b341649210a7930b341658025279250ba17ec2fd0d79576604f9545003d575e2fe8a10abab179c2c655d38bae12da483d4fb120e50baae8c43d12210046253843d00ca0b34165802908de008c25a8011118d573e24c88f2a14b054485255cd85920b1c09d840107254d2e2a8934aab97155c0ab8592ab93256c25855c782920d5c0c78122ab8b09a403f55c3aaba2214ab755c1806a268aadfc0f523de090c97155bd912e16aaaddd1332981484e0149212ab7302ac00f53f589464fd24ffc50713fd56a625195a89197493446555b780524c22adac5490af156ce127880ca71311c411a938922394bf624e8167013e155c97e93d6a72b15e43269394ab6305348fa55af88e62bbaad6c50724c648e42e2538b84da4e2aad5c51308c14f2e2ae93caa9ab15dc251914b29a9))) (q (ReplayFast.packedGroup 6 0x1d4418889d125604346b587850eb60b2416395cd05f20e5420188a71ac1061e23684b4821b00cc124802500ea0b34414912f10622274495849b0aca276417d86df05ee1b7416482c70cca0bcc0db89a31ad60e641c984030ed6249442b891b1a1a044c086854f030d246e0a5891a93470bcc012843d00c60b2c1668033049201d44148809004e24ac24d812d12ce35ac09a891b1a4e128ca29846b134611bc6434d0b8ba212ca674c0331aca009421e806305960b3412480751052202401391751aea00cc124802500ea20ac45f95f11b2132a60b78922925724ac6548c7f05e734c41798d6a925700cc124892b004a10f403182cb059a01d44148809004e50da654cd6504b600ca64bc1a3011d31fe13280329237155c3f542f3804a0bca019c9d9006633a244dc07911360e4a408c55719510b1613682a480a7027c0a780528313027c029c2eb017d00ce02982c5004a00cc30481891022246c6cd8c7f20da092c03a861d0c2e20c44168c97113a22b4afe8ddb0892229c90084cd05f2164ca8e858a9237204448d8032902320446ba4c9798fe0b14aed8d1d257231ee2b092bc902306240198609004a204424d878f02c6259caba84a31b05204623680330c1206240128447115a2304408892b9a1a576c6be4811a79635f49fa8d82831300cc02980250312204448dc60900a611b40128447116620cc6894189831200cc6ba8609004a24ac48d846d004a01cc09686090f1e126c22388ad118212e42e485910aa615442aa8c7b025e12d42518d52925718243c7849b004a055c2ab95cb0b2213342e48449115a230423684b8831300cc6ba8609004a062448dc82d115a525a0c4cd7d289234c2019c053291a00cc6b2849b059200940c48d6b049601d4418889d05f21a7432e8365152d0be612582c9058e1d6c3c28399072a04d42018d2e831300cc2ab82f90296126c0c4806b0be2164433d849285f300cca468053004a0be4408cd9b20da0bcc6a342f98aca014c4ec82fb059a1b7c17c86dd05920b2c1638665004a10f40318c971236345c1258075106220a4415889d225e202445f95cd1a1657fc0898393073211f4201876b096a24ac23788109a2f0b341648025087a018c69e8d172bfe4a5c03993c902ee20a441580271b8644bc45f8d229237155c0298c970936009404f8151214a04a48fa81a11a56092c03a88311056227445f95cd1aa6128c25b85c9123534ae02980251a7a370c42c88bf1056344e6f08074992f0b341648025087a018c6cc8d39027601cc9e488291056009c89788bf10b2369c64b8d131a47044c23e95270969325e69c802500e620ac45f88591b4e216e0d190a490b3174ca8a4033a91a014c01988591b3641b46ed8e3f2bb61d6c68e951125712166019948d0312014c012885b10b2576c64b8d17049638fc03a8765105634bc45f86c72c1e34aa64bc18d004a4ae40a293cb013e121c2468fdd0d3a1d6c71f8dc3192e172c23795e111cb13344d74859836e276417d82cd0dbe0bdc36e82c9058e19940128dbd049601d44188829113a44bc6ca8d23026a043408983990726153c20181870ed6239442c4d95831a009421e806305960b346de824b00ea20a4404802725720514243848d2b3a0254959869c90b700946cc8da12aae05049e58d9500e500cea46805310b600cc6cd906d1a8e512444d95cc8067014ca46885b2bb606244ec80331b6236d4418889d2872345cae68d0aa87352346da8831141e014c0c48db11bc250e40d1809304da0a8c6b584011a6136d6012807500e651241c88d3c9b63366469c8765289236d441586c7117e36c4252955cabc31114aefc95b09715236a46815b05d60854abcc01d0435555e68995db1b4152360c4948d09361e3c34e816909d653daa46d48d1ae95446243848d0d39523621e80631afa576ca888d0b291a51249e4882b004e22fca8b89f71a4e549e2359176aa23053c8fa94399a62512441588bf2a2e360a6cac82b1b4e353e45f95168313014c4ec93e70d2e1d6c0c48d951a9e216c0198d9b1c7e41b26a7cd4f2bb650e471f92b91a2d38fe16482c7004a38faa1cd2b91a2500ce16482c7004a216c0198d391a7a38fe12581412af1365634b875b00a60b2416380250f0a378403a8831113a35946b595df1b2937866b2824b1ad5353e16482c7004a36f46d0824b00ea20c444e8399026a4ae46914ca980d642940a8955690b700946de8da11a9e0bce12595cd113601d20c4c69703124f9c17995db25723432179cca90d2d06263c3878f0eb606246f88ddb1a8e576ca24813d1a3a20bc0a7914b23ea468c6f041898eb627646548d310067512409e85d9006620bc23793d5229611f42bc4033abb60bec17982f905ee10f40319449027a176441793c910c6452c2bc8549102200cc42d8841031203940e74ca98f1e35f263ec18f249a48ba029c9d919d2014ca09480ba86a01ca08ac5050ded014e40580530d9a1b24a1c8025055a09f46c88d752c12364425291d918fa13cc047816f031a045263ec217141a4764b068c7d195234c263ec2c9113e31f2654cd912c3e32a40474deb8332024a405d41300a61b3436482ad04f209f415780252c2a202a63ed62314fd202e4058d3105920b1c63e8e3f1bd6589271fc2c5029206347dc81ea9bd70d9c68687550e9a576c34e849b1af9) (q (ReplayFast.packedGroup 6 0x44eab68e64819701ac06595a913ee39b47358041271d032e73788bf22ca213445580cb08fa128c736924b1cd61764a4c80050226399409f9208822705948fa8e410266044cb1a8578a4970104035938e819722fc40e91652a12000c002946f1cd617640658e65050b09343b48283827e492a065c5d91922213421e816505d6599c33384cd018202fc99880cb050a0a0c9934667890622ac8b284430cce15d2998c2eb00a602fc720801526625402b33c48528ae152cb32ce6d23ea3902a37d509000a2314507843d2ada4f7473282490802478ca81826d046213ac9ee82492ada399445f884d103a51bc97e86771c821d6c09895dd264a1544736562d8f5e1d62207c7692a6204fc0ea839b018a103aa37c60926f2399445f889925fa059c7208067026251bc333839b05ae54a4109546f918e219c45f881d0ce612143ad854728dd577624e81670b254de61319378aa53007405f546f893a162c2e481d102de024a9c9c60908854e3e24e9359a6b24ffa9bcc16505d64cde05f92e7803a0852905c1a327ad47960a69336a3bf477c78091e500463c0c2529508a3cb017470b49d980ce27628efcee100ba1a8478089131c2e0a7cad484b913ee17242ee8eff0a0e482a14fd381117d0a2645594fc834f025c9c9405d9c96017482f805d12265994b338289034e504c9b2937b23ca58b2144c87126f2069c144821f271d069e80781a710e209b46bb937b01223f2c01a806b23be5774069823125ce54a417b84cd02ca41b412684010c22110ca37829e834f4dec0488fcb1aee069ab34c0672cd103ee07d922cacd3153c969960caccf017477d566580ba4222b28c54b28cd58b601a937b2ca20a240a683132c5a45e29b2c31926c9598e4fa8676acc3184458951df9f9602448ef9650acbf268c7de565d859e0b4c109565b84c65932b2cc64f20cd595e2ec90b8acab0014a8056538bde2c22b28d37b035e3f2a8efc03523be05345159178a40b1ea4902564f896a3af675e82a0ac9b059403d564b8c7e2c7ab24cb1f2c8f18e458d5645859e0b4c37486f50c46084ab21c0ed013a02eab20c24304760c8ab0dc14f025157760d391df2bb9583e0668322a3c709348f155cd81a657329dbc1772bb5482e77e8f051dfe4edc78146478c9e482a02ed3a90c8e11e402e55ddac3606ba0d3c035034e57728efc03523be2332323c6471e01041e01a847908ca18b4231850b2752041c02f82432c1e449a927c16f249d58fe00e820ea97b0baca5e55dda3be0c8aaedc131238123e60d4931e919701ac0a890a5013e02fc0ce81a11195191e9d48035122611e49b6846308ca142c28286471162231425c93f7096a17242518eed1e7627dc2ee86291e623cf43088443099a463c07e88f9224e151414287ab0e6a024c37b91c324020fa4aed46479226203c23c803508ca189430895dd0c8d47c612691f0ac7b15242e78574ac7711c4734562f8a9658bab1cc26d2825244e03589132c6f010451153ed8c9e4fb2b1ac75b06a258ce13182eb02ca0f1ab18c14d04c601ea97ed56d25f958be0998576ac5b027c0358487003e4f5c0fb88ccac5703340519152a7df12749f75627881617540e8562580ce152caae9623a8ce22f2b0fc2632a5d585eaae923b11795856051812aac27155c2c94107820e4d14b07c8cd263d58360bb854f0b4d582604f814d0175580e04f814f017157fe0aa8557024d52362f7948c9347019c4d155fd8aba569aa26c923289a504aaedc7770eb157361f4811f035d017601a805c922711ac020846308ca244ca1c559f829a5672abac40b054d555e09f85cf29fe236c8e0551588e23872a1cc4712871525ea468781240152362c8858f09d24802a1cc46d1cd150de09d81d0a673155c99c53fb8bb64f2620281d0a75301ac01a8a22a70b09f404983e3057d4d2616782d304294b2e11f82e5042d4af601392cb23b116e62dc8468a56704ec0a0903ca52f569c0b6521f8a9604dc2bc51ef85d6056c866c4230791414e243848d0d353ff67fe8217283a085411c823f1b6a0b4c6454ffd859e0b947304fdd807e487a7edc27d0125398602089230326487a725c72d0e5e01042344e3f9c7e04d40a08ffc9c7f3f8409b90d09bc3126c34b94f70d39376e096813b1fb647d48664dc3a05e05048254dbd80f226d4222423d820608f26dac27d032e025211ec23d00c136c62a585491c95366e25284a3221536662e585d71d55365684a85d1211d360e07a91ee9afb0a046f5941b0cb21b2436093fb057e1bcc21787b89aeb097c3c786969ac300946a9d3a9096934f673085d71cb134be2da85bd0a7d34ae01e93849a4f41642e890509a47172c2eb90529a3b08f4a09827d04f2248c01a806b2c3647bc51180fb26925814122c72d08d108f6122941304fa09e4491959f006a01ac511960508d21cb421d823c9a2f097c6504d13827a4a2a674c49b0d2a12342c54c87894a12c263fd6032b51276625189a38a9e2222495c2eb29ae085c492c0df0462014248dc46b29cd1dae10b941d055a281a36fc4711d2d1b7611f8c8e8733152c2a48ff0872b153c0bb8110872717642e9908e85f70b3c16883c685f30b54168812885ef034c06680b885e711bc10b82150462007405c80bf01be1334028922b29f904362e985dd221900ceb098c7f19d235d40198249004a) (ReplayFast.packedGroup 6 0x11a47dc86b51612290c0f08533018e2b8c58f87c928194b960ac8d809b1f3e3484840cb80ba032c0884d11a7ea597c45e40cb9a22363c065843d028e3e34a7592e4a70312947544d8f819639ba6c3c2632a6534467c68d8f1a220244a0d94eb1b0e39b26c7cd8f1cdd4b967368e6b27ea22f47388e831c81476e397872b0b89361e73593f5117e22ac6498c9119163ee43088159088613346c0c2e5018119de12687690ced344601a810300b2051c03e8d8723b636049fa88bf1a22172c21e806728ae199c0ac84cd00f6081c06051db806a4b8c8ed4d87a5ca36146c391daa65b22fc9fa4d8f806a4b8c6c791daa5c728ac8bd51db806a040c02c95c125c6466e19e834302b2476a088c46d022127fe020932c8223044477a48f782ba02ea088c05d022227fc78095b108fe06dc9c08823117e23dc25c8efd0c97175c011911d0c2208d4458864b009e01444fa8339005619bc3b3919aac6703e4b18c15b2b9b0bac06055b18222482c78054518ed204e42bc532d8a0e06642f585c508d21aec04a49ff82220174780920b094627fc77f532788d21aec2e2525d8a0e1712088c1111c2d48ae38b858ea3b707d488cc5270181244e47e8676921b0f842194111a4660172065c4792b810176489805d0196044448648dda65a2372088d05f0222403a428c403208907360b790a4822339a4844922b1cd20444844911920da10041268023039a421c428908529fe04fc3b4937111c2133444e839b05ae476c7e14851a0da05dcaab9084839b41b4126802309d6059c9b590871f8610040bb854f0262073406f80c101760b5c04b810f10a244bc44e885f073647043ad9450a233008cab69327223222bc45980270016452c4139561099a421c92e96312ac213340b295551456098c175956d1a423fbcb1e875b0ec258cc1e48ff707be10848fd80df0172587c04e95cd0646087c04a525da4ba4212915d381104507360bb804d039a002c430884d26490446088900ea233008c993922b009e013411880df2c3d044608895b11f85044673490892c6a04cc88e88b1115222bc4598a0f225e452c413811120da15de1268401223104462a5810904c6059417595612aaa133424385770af617243ad963307920d441ef811106ce05bc3a985c2ac6b2724842561f82ca0bac493961eaac30bac0b280c1017e037c00e80510462587aa5ec7fb086d4de61f287baa3bf137c8db509f89d652f2486cefb0197017448991df019624349bc909f094a398c81296352ac242f2b1ac4a50946272486055dda416398aab0d38128df22fc4fb537981964de484f84a320c5427e84f920b12194e3e3c09560a6f3427c48680cb20120104035938f270222fc4fb9060a5fb22a488e520b8046542284fc0cb1cc51d563aa8364937305dc2a785aa921b032c83242a58c5a11a214fc4a32a11032e84f82a501960a7c25a84a3008208d448689b920250a7e065829f213d482604f81aea36f0284981509fa02a0a9672582a494370924a0349b98c4a103a152c0cb054a286c4dc829f27ee27dc8494c37849a540a4dcca1b054a032c61b93f72ada26e483a4dc583f2181a61bc2a5053e032a50dc2a50196286c011829f09720e4c28380410c2208d45e6c4690c4a12ba50dd56d093a01ac14f95a900824d6483889b9849a501a152c0cb054a286c4dc93f713ee443a4dcd2fd117e22aca7e84cd118e219c4dc90730802425c1c99091276e04fc61b8fc693734bf445f88c710ce231450780231156111c3049073080242442ec953102de010404992090a0e11a421d89b8943755b424e80cb14364fdcad490d522261004035804126c6141c368830b062e11a411a843104462f3250dc0cb117e22aca7e84cd118220944628a0f046a1b4402880df046a4f740b380c10492081c88c81c516a10a96065920b0549140e2819270854b0a944fb9090854b286c97e82a4986f053404f91b703a90a9601188c710ce230441288c5141e08d4027802720e610041529091072609b46e24a1b917e22aca7e8023088e13344608825118a283c50d87bf0816177484f84370f361efc11a86d700a2013c1528c2d185630e406f802704da14cc04a8d2f186e1f0461d509f8c124de250dd2fd117e22aca7e84cd118e219c4608825118a283c011823500a2013c06f8027213e286c20082a5212209b42ec8dc5812a05bca984a1b8bd2371450d52fd917e22aca7e8023088e182497e4a1b8a0e49c4a48853f0ab2156c50d520b8196482cad4806b00824e3c84b520b918a283cab6907308024f741249118a41309b412482a28197324c0658e509d07019cb2849c38b96396a44cc8bf11565262370c041081f141c2344113897a1b844e140cb9cde032c08995a927ee27dc75489c91d45044e08984a51ce1044e08988bf081e000c44c9209103a10f424285471cd6515c2a5946f049a3a0c9058e42a8df19cc3b48e64a663193c3394899917e044c9048165087a599c735440f917e044c46388671156226422284470e0e4c9c73585d91cca0934200840ea64f111c304844525fb13349bc4113917e2074ab6811308fe1294743824d22a1044e45f881d087a4bf40018113049a482433984850eb6151c27595dca5fb127445f88ab103a22f421e8445099a044c12692091ce219cc0b392fd0eb6164c720854700ce519a904c64f1ce1))))) (q (q (q (ReplayFast.packedGroup 6 0x42629f4c4a525c937aeaa590cc8dbb095c36e44f39bd609f42f5819923b613cc01f93e8935f051404f89aea7d33ee4645842927d15ad648496b3918a4fdab3ec4711d394336919967d2c764332b3ec46d2199598eb31883088cf00ec23350cda19a203296fc24123b24b7a866c02504a24334b3e8611088e22b4460948720d95ac607a8241006d59f68668249004a108c0ad82eb0c22111c45488b3115a44c441388c1290e59f4734923781ea09048eb9236a19b09447b380250c22111c45889f50492056c17590cd0eb619bc23f92e51ed55abe327866eacfb00a497b8a2901be08c40f5967d057120860148820ad5b1cac3615623ac464fdab55c2eb124d5aa62e494c2ad4f057495b56a5894e521c9e0808aad47027c9174927924e54bab50c09f0f455a7e172930aa3f33e1c8fc92f6ad3b09b415c4c7d8aae54d463e569b84ae584263ec15d00da155c929809f18f95a662669248ad2f056c0fa5135807644d292fc24124bd5a56394872b10095a4e2538d52ad23201c40187390f564c2cab3c4632ace1192b47d30b22ed5a36327920ca3df095c8f7568b804a5a262539508ad0f0e0c54a56858c1219d2b41cc7b02555a06266967fa86612d2a14c14128514e76266939cacfb05bc1368084acf705bc0f74907905622ac483499b89d2266ab3cc13d23d1589e09781772c4d47a63b091e89b7b00942c58591099a04b46de56778e461c9435456758aae055c2c8560385d6580ab09c1512c2559ce44291a8ace312946a955b58b9e56d2b37c1510b1d59b609a812f205952760b4949c8397193c8a8405d8396017482f560d8bea200a083d08713463f0a02ec05d004a072c083908929e620b4456911d1cd153a604e9208a6fb09b450f48f78be213ac2c743a387be0e8c44f48ef82ba163a3d1c0f909d623da083d2330396403c02e81cb020e422401294f3106227d41278611268e422a398c12f29d223ba083c0fd00ba1e8c0e5802529e620b44568829116a20c440789f5049e11e401a84650c4a118c27d936d1c96041c02f8231210e18448a884490c8a11fc7e184cd0e624df4b06566b88160752b33c1f9003d597e16780bca76717a49d956518cae153444456358c7e2e82ad8c557025523be09793248f4742240e5c46d0395177e3d188ef0bbd4c9e170834ea2b34564a794111894a0442887c0fd213d41969b69096839701740e5932720ca58d488795b1094a419a887c025223a542445684a3118212e42e4910f20c558d69b781cb1cc5573607c95cca64f01740e59326ab6301740e592e520c94c9e012892320ca402430892f518fe04bc83181a31f79072e02e95b30395443e020910ea227058c2c74e038a0e11a4700c6bb0b7d072e0e5936f00ba380473791130496092484e90731c064fda889c041004a58d46b0826d094a128cad891129c0339bc7008249049641cc7018041096a12e425185c9221e425a701c025117e2304455882529f6111c26686091255380601280751ac220b42518825008206dc11a9157143e28a402883cf066209b4015802d2b62380c7009136a21f066428393272b61435619d832283970174012936f0396504c1369635049609243688e6f221e20b44158825115a22fca7d844727ee1334304892b21a9443e0128073221e4fdc45f88ab088e182409682351516087c123833d05e5443e012807320aa4354a24812f221e4014b1ec4eb00a558d603a882b117e4fdc50f8eac83974dbc02e80910082504c0e5917d1cde08d45458a830d6a290629184688397248c0b780630396092c8398e6f202a08d4520847d0946425c0d18fc7025e1202520d01527aa427c84841cba82609b40128075106220b44158a0f115a22fc15182a1088e12e411a86351cba072c52186b514814dbe23c936ea7db128c889536fa7524dba972c0252a1148b62ee84b8a33722140c342e380821194065d41304565132046c2e301810176065808d00ba11acae0963a934712a44d148718bce15448d9408d92460174065808d031a3f0a046c05d2c6a4b940658f8d011a42142a58d8720da1da40ac807b0492019c21e887108fe48cc9068e6890e34fb4845408d80ba4b94065884b1af60232425c2d52335023604680232c7a152c048819702de27ec7dc81592cb60b9443880c120da025c2668139109611128cdc2cf01f2056405c487182b248b2046c09110e2023473481032b8201646bb8d7b233627ea438c0910326065c4388a07193a327c00a8159245d58f67c69084ac6b032c84455b183320252972c0cb1df5192e27882f10179032e23680ca8223193c35540cb80ba044432580ca9b1f1334a7e466782b201ea325c66725c6199c325843d028e3e346c794eb21324fdc45e8e831f89363ea75908e9ad30314a064d1189f605bcaf746678c963e34688866693a7274c27f4d11894612d445e88b52122172c0208923282651340b7822b2a9e57ba333d4eb212d192e6c7864b0082051c048941b09e6418cad885cb094610f468884b1117e35a46b386671f72322c26692e4ab633e34830464b9b1e56c40db911d116222cc456880f104e230425a84b908fe192aad8cf8d29d6008c14f908ea5c7008c14f519f8bea467a6c7c0231b1e53ac84b84a30b9615249fa95e1117a22d4020808f02de4b8caf784fb011e05bc2d58a070122506c0db8e4b2aa6) (q (ReplayFast.packedGroup 6 0x48da8dcc13d1cd527164e2813d025e3922626cc4f189a18e45e950cf893646e27efc43b04213eee0ad878f11ed00e693f80389b1b363409a81411ff536367ef8137219d3626b368fdf02763eea01cd6df0072203473790891b123634b7951fd880a0e5a869c2f3258931f60ae8c7ca0cb4e7c0944be589b6132a410c55113290bce11f8239064500e601c880d004a0bcc4108073105622fc5f29088a05b291c31a8a5a97cb203480a95a920c920868fe843f049204b4b8c8e852cda4c1c7ef42f3adbe208498982f2925305cc494950090430924b6f803921a620345f288211d0b3a1409d814120913a16816813d219d2f9672e813b1d09208640680392cda04b4b6f824910422f928fec13b20292f96836813b208120860148025094e5aec7dd90a502de2f9441080870462037cb758836a1a72034012843d21a647f497980731222182441684cd104a599472e8ea12d923a628fec2eb101a009409691fd28e2208c4559237888e111430484cd266d47f672e813d1d41434e4068025087e05a4b6296c1116608c4419882728ee01cc72e812f2c7a393201cc249087e00e412092df246e5b3430482f125e6188c09686ed23f900e6b6f803905e72034844403984920bcc4068025262604b401c94af026e05047ef80f9013e4f2c05d90d3099a50cc9fa54af901a4242989c4a725ab0094a4d807280730924179880d004a03e42758a35295e13ac0ae80f9018223dc38b85f1094e10fc01c96a72d96188cb7186f1085e1e4a01cc23100722f92179c80d087e056cb8c96c104620bcc96a8e9921ee4ccc09b80f92c063fca96ac15b101a0094b6288b3104e51c474c42f3887e056cb8c82eb08462034012843d2e3a0bcc75080f92c0603049898e4c85e75b8c96a82f2ae3b03e484f571b89d65272b5dc0252d755c6612096c0ae2f0e840955715888e11146f0c609099a3782b89c22504520c8ab88c2bb2e130c2cb84481f89361a5c829881f0b215b8e01488a9116622b4898882711825b8ab87c13712615c3601d847900be1cec2a2570b84be584ab84c30905215c1e19a80291382021c10c96f0ae0b027c0a281289b33366474f85d11d495c0e83b85dd0ba240aaaeac55102ba5752b80c13d02823d52b7fc765234556962f595a4adf7126c99c90a507d25beab7ec19f06455bee6ba8361113e197434a56f984be5172b7bc48d0b255bd62528fa6ade73e1c01291f929515bc606283d9226d207e096881eaddf04bc7fd56ed813e051405c56eb91565b2ab74d049026e3eeaa9cc1732a01483e44f8696a3fb03d402c91fd01ea54e490756e781fa02e2aefd5df088d5a6e30482312d355b962ee8ea4838f06f40e38820a62704dc9895471804a51c41189476adc74bdc25394c3010e037c2e4967aadc31e3c24d869c938b271472c56df901a3dc2b6ed13113815b6e09b8f4ca88f12b42a78183288d584e3c78de0a4ff090444cc03b24fd203640696130f9609448368d1d2c26009444c8251290e3d9ab6cd6cd057a0b0c1f0842b299d5b5e191827b05825b561f286c0ada70fa40d956cb888e111430484cd256d09ee13d96caacbf0b54b2f56d182de048ab67c14f2429584eb09880cad9b0b3c169820eac271f2c1209612ad9709fc19156c9ab462214a2456c784a23992b62c447088a182426696c384ae0bac0b49336ad7f04ec09e8e80ac27092497a812d0cca10fcb6052fba14a4ce497d9612a1ab0b3c86a5471804a5a6c175952f0c12007422380b91166037c41392f68f9751c4734911d1166209ca388665087e4bd4406812d0492094483687cb025e5b04118805101be580c7e1566584ae24aaa38d471020e00943089499115a2304a438e5118fe4bd4096812f2cca38b2a38d4711019488602082390c5a4882b5ec5e924e147e603a882b117e20a489884a723f245840e094c2a8e31994012843f04920944a3896bd2d165afc308911d25ea31fc45988ad025a04bc41388c10972071c02882312d8241c48fa8fbead830bacb4d952f003a07e48c080bead7b041c3328025087e402c308911d2a124bd4afa88b1115a11fc25384a3025a405c4fa88c11ea2404c04988f90cde12e40d1875b0ae21724808858f05d60bcc1e391810de20d9aa38c107004a09b4a3896bd2d7e0a04012861125ea57d463f812d025e42648fa8fc8ad7f00947b38611223a542497a88b1115a11fc09689f5118219bc91682eb0eb63dd421283c8ad7b3d4430882812bea405ab5dd0cd290d5ae650a8072ad6f027c8d052c1884a0aea866c4a7117e22f4460882b226220948d4916103724bda3e5c107201d191e2ae85e9132908f63ce91eb0f921f2c5854107a19a504c083846b219a08f4866827d050209e4083864708d61994236891b1c96248c0208bfd08ca064c377862f06463ee437286f1085208fc3de967d0bea1ce4960946910020d3c1dd85870f315a8e0a481ea820f4334aa58106a74b050409a8fee820f041cb5b908a820f43343278025087a53ac491818d0c22111c45495f5020d37ae0a296a28c8f191c23587bf219a1994a09804108ca0a044dd86cf2cc1191e6f596b921164e9401286110c8d4e96b5c90cd04925aec0488d7b1aee4e92b5dd6b904a241b421182490f7e433433286cf057e0b0c13c827d1aee35ec11f8c8aad734fa4b5bd0cd004a53aca098281053e) (ReplayFast.packedGroup 6 0x33d423696a72e6a326c6658dcd1fc604f4ac156a788da5cd49588d1a99eb5cd467a846f2d85340e68196a719d65c8cba48ca3254e3732ba4c4a72b4604f445f88bd105644c40398077000209240438fe32e670b4c167861f04295c8e25382d1196e335403695a3144622f401391312612021c66c816f2bf95b0e6428ce5256301b48dc4d03ad4e340c01496c319aa4ac46e656c3894e0b449df93d52d85340e67a8ce519f632c424b93d5094a128c68192ff19f95b0e65b816f02fa57f466c56a786260c441838315198233acb648d7eace74d4c6b3566da61205bc6fc4d8f8bb2008c67295a3279e22fc06f88ab1b1e597a7f1c2d105aa05bc0b9817d1a363f8c6e74df985a20b546928fe31bf159a624f898c943b059c50e563d84825b32958c2cf05aa008427780bd017e037c09692b0ac6f1e3c17d4dd78dea0c4c2e485dd1bae141c938935eac37126c8a3561786260c44acdc307062a3302aa2c12f2e0646a2992c06b2c6d49a62398c80a49f055472251b985a60b549344fe582ce52827f1c55d02552de65bc837716dd3c760ab8e449da71c14acd4e458aae0be270dc16b0f1e09a417d4c8781760cfc05f4a4189de014a0c4c189008229047228ed31f52347433286a11c3610f423691b90942387c7f185d91c265cec6434ed39c8a290402081891f52199435091b909423f8c02084a522ee11ac25a88bf11563b4c928911d1e393b4e88e8ed29c8b290402081891f5219943508fe5237212847f180411a3a45dc235880d1c8a49447454fe5894a199435095c5039646e42508fe308e63f9425a812f2ce546e6020864f094a45dc28385e308d611a49da84b50c4a1e74b364a4183121a8452095451c96193c68e91b91c363204710843d0c2211b4ad488bf117a22ac4d194990886384c00184cd1196515c70f51b9894a193cb1e88bd2372585c92797451e3a3b4c0999324a49f174c45f9165094a482c78e854929fe493c78a80530a5e580ab0bc4a52372174cb1e88bd116a193c27597492e8a3b4c0bb854f264a16ac09897232e663c528dcd20b1e3d290635095451481431609793249483018c3508d1d218a585c45f88bd105646e403580411446392c3328d1d09d6232cb0d81692d86095c84f96c12bae2904232561790b24fdca4ec46d1d19431625295c5039641ec27581cb2e924314a8688bf105646a40978fc0a18b17242ee85d321da527423990c504a25cf2928c4a50c9e32a409996169fc754b40d195fd1fc6024c3789250801300240069466ac7b21649fb846f1e3d586eb0d813b025e390a8dcd63d1a3a46e2b1ec007004a519c74685491d1546e68dc8072ac3750bc03b82511cfd072e237880c8313347402081891c3a586c35081cb2a8b010403595448397347474b84a90396193c744843d101a11ac5fe84fb2d4e3a54275963d1c8e59a42e485d5293a3a72b53c43d00c64d0c41494488397010468e906d0396586e3e58fa91d11072e68e8e970396586c9128e94ac37094409d80630c9e53fc46c88e3268620cc003807883973474128813b1d12009403c883113ea072aa2fc0411c9608e411f945eabdb217c0e75325a25e268c0079324abb3027c1ad961a8313062477d545fa67a023a7f1c06b0aba068cafe95ed09251f2e48d880c8ceb094433a41898042010432786a11a3a01ac0c48fa922ee141c23584690f96189421d801f012e027c7f1812f00e620c44148909225e576486b945f02de023aaecc5070bc615442e093b502de1e74087847d0d51062602086a100d60624aa2c4ef08ea11542329545253626ec00f831729d2024a36fc475008201acaec41898042018c3278d1d03125d3cb53807310525d2c36f574f83125d3c9e99084ae9f06243278d1d105a20bc456914b0dbe447486b8a311a2641b4ba6c4cd00a55d2e897974b2e9a4d0c7f7574da25e5d2c4d14189ae9a04b409d812f20da0624ba18fe2831313ac0c4574d8042193c68e8073105220b489788ad2e9a1b7cba589a3223a3f8aba6c4eb2e915d2e21e800f264a3f8a36fd0d90dbe2032ba4ce4b26720b4446555c5ab8a4f4a053c0a7248d493e02084650c4a2ff427d84a5118a22f448488b50222493c2d346038c0618baba3c46d10195d16252920aae8711c44064be58a0a2f92ba0c42b253d5cfe9888a12ae7b0084b38573b9d0622f2b9cc14d24e95cde04f816cae6b11ac95257338bde5272b98d45726592f960538be4ae5f4a34228572d83460252b95c55d03461702b92c6cd2e495ca63668ce8ae4f1e3c6f04ce98bde1e1424d8ce927b61a52a57c49b295d53d630494f4ae4b1e1434b57239e4a1e7c78f5721834657f2b8fc09f2c355c762a5813323d147f63b191fca47f2c8ca5d8a7287ff0ffc91f48ed906623b2b8cc12f00e65c0e41588bf10b15c062ee84b6ade722fc9fb56ef88f64d1402d564d84ba59322b3c567088533066608cbd06455bae2ec85cb1dd95b8e25284a31e755b7e09e96eead470634b5156cb8e5e14fab5dc79f161d59d63c7849b2ce93786012882b115601cc2238445025a3782b53c12f027a3fbab3ad5cb0a4e52ba6edc13d1bb559b646289090d51599627584d2a95f1e3cb3a410d8bb20432a38c5db21e946b637591aca8675c0c8365337a86a01d2983c15b05d60efa7add7011eb604ec7c244e389c6028405d523785d6))) (q (ReplayFast.packedGroup 6 0x1846c5824f00ea512c0008c891a1d0ed645f88bd105644c44d341c980c22cac4c8831306220c1c18a81c91b16093c66041c996562644149806106260c441438a9304d60da41678aa715660ef43d087bf03922ab43fa87ef156a2adc37d832d146621fc48b8732839322041b4899105262a4c1688aa9059e2a9c18385d90ba6072455583b512e22adc55c8ed329160f5a0e4c88110ea44c443b882b165607240e18077291232c23d0c99105260c4c1888287060e10e43d08aaa910321d4898887710562cac65c89a719cd0ef64c8829306260c441438ab3077a264414980610dad1e864c88d97081634ca1dec99105260184595831306220a1c1678aa7152609ac1b48ab305461b4435082d115520f3415089450f7e08d444783bd155a1f8c3fa87ef15722ad455b873f0f4228cc4408934911f46e464643bd8f7e1a844c882d115520a8c1e6836915260b3c5538311062a07242ec8a65149606cc1de87a9156e2ae4382941080c3264466a8ce100c2328c4188a0f111e246c1508ab315261a143778aaf0c6a2ac248dc91b1b25299615181c314c9246e1388cea911f3384a0940618cca33641b48ce100c21efc3c386c705a20b3c5678ac315662c841ea888e80c333644c8829306220c1c16882cf0872246c3c783c3025a365c66a8d8f00ee20ac45f882f10c620c45078ce11a6626442ee840b097212dc15381d103aa11ac253823102de037c024809300c2321248dc99105260c44183843919aa34cc3748ca3106220ac50788bf10b234a42538dbf0772246c2ee840b09720a9c321864117e21a1461a491b9bfa382c683891b13ed36fe6998ca3105622fc69484a70cb2338466a89910de60c44360879d0f7236fc6fe8d0713ee024c020846b0b7a118a6dfc82b117e20c445c8a0f0bba102c3eb84b90c860a9a694c4b72aba17746fe4ca39b1e336466a8ca313213386595831306220c1c18a8cc1132234cc66a826d19c257ec43b882b19b2328e1498077025a09946514ce199b234a43c787870eb633546998b2b19c237f42ec813d2ade20bc415914b117e15e423e955c9a5334a46c7c31306222cacacd4d2999b2335416882cf1a5201dc0968265078d34a666c899104da335416882cf1062283c15183f504ca0f0268cc02525e601d4096945299eb046c0b64cd9932234cc6b68401052633641888307086234a43448ae299b326446998cd505260c4418384311ada100454c4cd59656264466a9617049635b266acb2b06260c441838315198226441498249194604b416982cf19aa35c4012942f105a22b466c84470c12085266cccd508da35c266ac2652e652cae53b8b2a996f0b4416a9309010e335468c4ca386220c1c16882cf077e0f1c3c3843896572cac6b8917316561bd437482d3059e328c8b982491922501c6c54b77859e091c1074b2f82a63f8a595cb2b02ca3362595cd6d19ea2644699829306220c1c21886f30dd210046948cb70f3106e659581c103722dda595cb2f037a2caa694c2d1059e346e55e8ac706ee2b9a68cc08702e6343a67ac2672e65336627794a0996f13d47f24ca7890615ea652c6f50dd20b4c16782592b9e328e31182149323359c9928d3319ea264264cc46d007126464c88cea94d313bca704a1d804211cc6a94991894e28745348173025e560c652899108d6329c64c942f00e6326c000800513fa4c646514ca7849258f24c8c4a7143a29a40b9812f1036560c1888315021206ac01c8991193611d4535481b917e206c45e4991ab5226449b68dce994b2874534812f00ee129c0b988292262021c0138311062a04240d5893f144532665348173143a04bc414912f094e44c4043800b021e151c013882b117e24c4ac18311062a04240d58ca52a4e129c259803914d611d46eb4c89894e3f8c0968077105220ac89888bf010e4c240b78c892aba37e2534cd0f14d228747f18c99105244c40968c9105a20b540148d1b2b05326609691a900ee329c0a78251193129a650e8a6910524ac4b1e82570492346409d807699130b4416a95b094d344c4534930925624db46944a69804e288c0368d0e94cf0b4c1678a670482084a533c6f50dd2188a50eca6700d246e465b913114d228742538c89194600a4b369160991328745338a6919b205346444d1ba61233560b7812b0aba3612644ca1d14ce322466a8d1b1a4b12644c64cd99fc63494644925b1a3633562378d8e996f29a45338a1d117a32dc66a8fe31a4a322423995a299ab5d240a68d24996f299c53bc069237129a65338a1d249e343a533ca1d05a232dc66c933900da129c66a96c3094e45848dc8c80943b129c50e8a6719aa4e7c25396a694cf0c4418a8109035601a40b984a70de61ba416982d1059e0b545348a67003e009c0439131117a5d24b26879914ee36faba4c4a72ab95cd68b09723a26222f4aaf56c3a2625a9e45e955ca78711cc9e14a7786ee29da50eca1d2c2d59ce45e950c99eb34cc9928d6706260c4418383152ce633d466096a719d5264601d8a2308ee2642b53c12f2d4e58f41248077105224c49b68d84ac6f05a4b1b56a7825e05ccac18c90a73f44c4897892899eb59cc699932519e933660b782d105aa32c465b817d0256157466c4fe386220c5416882d502464e7c17c4dcd8aae01b4b0d4d0384b658f267ac2d119ea4ce46874cf59a06) (q (ReplayFast.packedGroup 6 0x59aab7cc78511ed53ee23894faa65f00949978bf0a8c701948988889010e151ca3152dd80464b747c351cda7a604f48e656d382fa454a514d131104a5c1c514421d843a007a300c601003d5b463a787b4ad87126c2a8878509b21644266812d2ba133fe7d4847519fe01143019262a2d745ac13956a780d6451ab39c5f32cdb1e142c753b58bc615442839177132a4ed48ccc04323314f8624493e098df05f40bb8f4497b731bc5ed863117b931be31f863918dd3ece7d98f54acd731dc1b0809f0ac24cd2aeac0292713008c9c454dd894e24a4ad1417f896a05fca0254b389d65752a32c65925a14dfe2ec912aa6ef22ac9bf4e0789f612ac09e937697cf05745f340a3a14a4ce40a880a32da52fce0978bf298f30004a844c11804a5c62602d4672ce52fce498882909f92fa6506854497cf03e455388f70be246240f683b106761dce1f184328ee31e6c58644e989d24d2a1c4cbf1026e53721c0c38107120e441c58c1887130e045f9838f17cd0e061c2838907022fa236cc7710db21dca19ec2cf067a0c8a600c3e303c206ca5dac38d06f630425d9cbb317fe2ed42d18c04976730045d9859b176d30062ce859f180130561b6838706fe305263ace0718ea31e461d543fab524f0498453afa6124f0442c5351a9664d42703c79d1c0d30c63e48c309a4717646914e6184ae4eba208ce4b1cc10f361e684108d5b12b43564cb98bce5192303c6170c0d1fbe1a38cb882bf057c3f75355813e4d52652d17319492dbe3848b6e97cb157c5f253a9a75250faaecc6cd2df121c60cd887091ef057447b4d4980c235226f3c0f51bcd4cd603693348903019c240551f8952547aa83d65d2a0d4d6e246935aab631d3c24955a1a976562c049559b88e200e2ac1cc0d2b16319a9feca15285d4dde9bb883f10524ff2aaac18d1245528623a80f909de5692a45c0f909de4922a32c551282d515604f814d0aba05bc0925425894e00a49e294caa83712ac03291311112003498453b98122506c64553a1916a554a9cfc137095a05cc91d882927a2000400293188db71b6c418882b099a27d445f9464a6eb1ecc20b83f2a6a3463483952e1885e5832494c8bf125222f2303c1f90c52181a687c6cd0f0a414c68752b1896a4ee497b52ad88e6521a943c4a72415499e0ac9274a3f300848fc48a3a2ea02444514a2f88e628ba92fc2670d31493e17e8286a48b1af417e91f2a3f7144c5fe517b881641da8a9c4ad26e944d623891faa2271ad44dd40a38086028c23180d922a5159e308864f087a207445584850ace5aba815c4a72a120004a024fe58ec21da483b4ed382de04b40f64e0b87c20fb40f94e0798ea381c63cc7c918f1381e3e08c3898f31f3c63c4c318f821f1c6184dfd85560d0c486433387a60cca6fcc025250e11226ebd3a10111373e027970725ed37262ea879f14de52e45874dbf8aae05442c64d979a2604f49a888e30002363e41993d09a531584aec4d0f8f0a4b82683c5fd251933fe00992ac99fb4a5ca124929909a44c44944cfba51e4b42678c64f23e1339e0d185c299cb17b49224ce1899a03e4ad24cd98bb2557445f9165103a0a1266ac7872929331e127956f106220bc4fa914b24ce120cb3c4883826e46a242ac1532aa9050e16e814310aa220a65cc7f707712ebe0b784fb0b8a16748154b6f86560b7a5accbaf17561f1c5cc4b5796ae2d645b78b6706da2da25b7c37f06e62dba65bc2eb0429033e06680cf011d32c63e08ae6994708f458746078cb6181a646c52d28a9322650383ed011d16be2d78492986b126c3c2949497e304dc0394b778bb659aa595c0292b412ade244848707ca0f7c3ac4aaf922e2abc558c47319212abe235925f00c1288e23b9134922f33aca4388bf117a44c4253806105a20b5448b8d0f00da288c01381452da2021a48bc82b01ea0184a3a8d6d02b6245a555c04108c92a9e0ae80f914c921fe24c917a81eb03d443f8d7095270b3c16a821a9383129c4e04a6589d6030207acd8b01ea299416982cf04b60852532c87f1b1603d45328609152604b49798d0329452a4e6c580f504b601846c580f5152621fc3048a65004a018468194a3088e4bcc45688c1154e04d40a08d0f123635fa553c06127ee3724a438d7d19e12a4e16882cf0846097c1df4a65997a01840ac92ec934f1e3c88940f581ea362c1898307048e59749928313060e091c23682d305a20b3c4d3820f04920994342868f15862b3c5908377198e33c401296929467127c8bd49a785a60b3c133820e9323057ca82493588de4fdc9e092589237052c72249118cb2126c9ff40f594ee018416782d501ea02e4b2f812d099a585c21e846d1221245e16882cf0846095c1df47ef85a20b3c12e87ee911f2b2c5608377161921fe6c5888106260c1cb99887f04b6091a440d2a300c121fe16982cf0c3e084a43ac313060e0b4c5bb47ef88460efa3d0c6412d250f5e16882d5031a052409143bd8542283c462955e839345d423a86ef08c901869928b2b06260c441838315198201844c883bd19ce33fc12781c9117e20ac03b944b025a3f8c67241c983920ef4673885919fa1e8425c89f707ae154467d47a1a6da11cc64243d78b9217747038d068393264448d81c8877b129c69983bd105220ac89888bf196e21640148d8526da32421dec9911a66) (ReplayFast.packedGroup 6 0x41b22cec59d0b3e2c125bec33f00e22d925b8c071067e0f845b2c0f908612d0e047828684530f8411490d4854b01141524b41882e435258ec13b026a3ed257ec1f704212bde6c48bd694b72a741bc8aca93df1fdc50649a189125bda4bfca49149e0dec530492f925e2b4c1bc8aa4925f0e441be8a96922b3edc83647e5961e2bf42d18a6e8dff1ca439587fc8ddb1bb486590728ddb1d943b190e28c77094483f441996fa2e242b68b7e845b117c3c940718ae602d419f82cf00e21ca450685390a6e02c420c842f08561fdc3f6858f01560bcc93a86ed045a3b2c7ee8b1c845b2e145a8822d0c762e9a376ced113051a9e5c48b7106f62d7231bcba9189a18dc3218bdc856b493431741dd975652045a84071968615cc05a807117aa0ad437f871b016249d448a86a70dda0774ace87e512fe24bc34080f9299e3b2c1f2852313de25ba497c0b517aa1bfc38d80b1122a1a9c376897f00e21f940ee92750ae60ad45a1892f17f626824bfc58f12fe1bc42aa94210b1926863cd959d134227beace80f90a463b2c4d5cb410c72296a4d0c0f90a463b2c4b7c5c5166e41c2497c31715ed1f9638d80f90bfa533c18b862f0d921f92376c6a70dfe1c6c5ea86cd0dda17f43f2c4750c451bb637f871b17aa1a9c3668419067e2f445a182cf08ea188c376930b230e4352353c9150dfe1c6c058857317a22f5415a8071168602d416787e50f3a24bc4b78af70f7e1fc4353496f935249d418d83e3082e1064ace89a11d96163c95a896f12fd26a64d486370c862d3a4d0d2a117661142497c9150dfe1c6c1028bd5016a17f449789ab062e18bcadc86c91342118a4d5c0b5122a1bfc396871b015627bc5ea47e5922a1bfc38d80b1015608142b98bd5056a01c45a180b50fca1cb449789ab13df43542fe80f90a76533c366924d1343268431149ab87c60f944f795b8925f117c29d47e5925e0f943f28af693532d1431c8b82922b1bfc38d8bd5016a07a43fd94cf03ba0c5c1f28535122924be57a86370c862f7a48ac51f125e24542fe8460922b2454311492f88a227f424389a8922b1b2430d479389961d6437b46ff8ae62f445ea82b500e22d0c3c980b5059e4764058821124ea07dc5fd8b1913562c1c56687c70e8a2e745a68b6517160cdc31c86ff0e662e7c48a843b125e1a84a0f4b9d856a2e7483b8379153d2e76217842b0fe2163c5ce4bfb8e560f9486a4bd597a22d0c15e8793041a2c4a5e8c07116860abc5e8964715152f461f0872d045643525d4cc4d18e618ec5f040718ae62b445e8807115452e1e58e81aa80e303f40384b53970e2d4c31d8ba880e315cc05880ab24ea02d40388bd513fa2fea5eacbd517f7297c1bc8e6520d611c45784bd588a2121c0948a5f06f23bdc7df813720dd01c6058807114bd112e341844b094101c6235879301622c54055927501be0de477b8e6500e2258c9958027009a208c455844708ea41aa5e8cb430f26080410682b512b22ebe5e8946a9687082c15b8b130f2703e43c982b10ae60aac0fe8239056e02ac0589413168614d42918bd5067a2c7439581ab175d2f561f183e5175f2f5452f8aa316162c0c53a8ad1037a0de45d74bd58c62257c91e8b1a96872c7c31e8aee96731b0424692cd23851e4e5a1847516861e4c3048b3904020ad45e8caed16bf1174adc4b39968614d4304821103ee2d0c07c87930ae62ce40ee94cf06360f941f096d901622d7a5d9c6cf09121b125afc60923b202549629667042202d4167927502462ecc5af922b17a12ece235843b0a461b245ea8bb31df218448398bd79db604c47774bb38b8a00e46c48bd717662f6e128906a97af41c409d903497ab171459b8bd5007241f25eacf1f0c223ce25e8cb5f27c248042c6849b0d8a1b3a5afcecb20592ce65a1846b01f218242b980b5059e10ac3968aed01621b343f892750b1e2e745af8b39199236ec5e5c80d20e52d0e5ea8bd096832f2c5a18b5506f62d025e5c5c51ff22ecc1c8837917952f56320863d15192f46578863f15052f1e5a2863f170d1e4e304801b01622f1c108825b056a2bb439680b10922123c24580b5067e0b3c17880f91da216342c987f3299e1e4c18b86f12dae18ba5e7c0b1178e03e47684bc7930a18fc4ba4b5f96c218c45af4bc5975218d45a94b3996720dec1c88b430c7e2dca59ccb3906f22d5431f8bb09673309c31a8bca963b4194091422d844e08b257bc0f9299d2bb65ed911f18e108b611695b88ae70f7c4e3833f01622ce41b08c77235a047c92645718ae615c457b46a7978a2bb431d8639170e302c62b8c41188a2fec62a857107b61a9c3818cba95db2bb43218b1c978b2a345448637178e2f445a28bd517ae2f145e783db0d4e15bc37d8cbb872250425cecb9d1976335c09f8cc8973b2e746e0813b1aa12e7609e81411a7d2e5623696c8971f4c6c90a4b3987be59ac90a8c76966f2cdc59c8b8f0b462e7259cc59f0b3a2e5259bcb39166e166c59f403f807e09e404a4a5595f6295c2b68a5495f7298457d856f1619431e3278a308443431c126824f1e290876110821ca9b7008c255933300e620b441288292262536aaf6c173126257b2866c0212199363e6c788e2ae9f0004a1f574b8ec2468aba4c46108c617f411686f725361584b99c66109255c66326869c98f331e49d7566b890e)))) (q (q (ReplayFast.packedGroup 6 0xb3c02089230ed61a0433c868307820bec249935f2a26046c0d742a986d2057c159806b14961bcc37482d1059e504c15782a917da2d5c6f386cd0cf61a1c2bf879482bf0acc525815f0ddf0aa4a09415f8cca292c1598d1d1546277437986e905a20b3c36786ef1446299c030815f297e10bc3cc8a9e94cf528c3278a67101a48346404a6799965cf464d4a2394960acc68e8a231b951bbe15989dd0dde11d4555492192423e1a159c2b31aed288e5518a4b0d9a3274b468de68567288c55180f514962abc53382b30c124d1c4fa96b285675974159934894cf32949344a239496288c07a866514ce292a551c9dd1b252a7e5f68d6c9523173caf74a89955a2ad43e38ab8950f193c33888fb120644c44199141000201d23a1c1b503d50f4e13884ad1bad0cbe237953e805f129432788fb116e59dc481887b226209c4356914101160a8c19783d30012168401787432a1529ee16782d52289292e4ee8d7701ea199436849dd9356292c65289dc9497292c64889dd1496359c36b83070626091c16882cf046a29ec53e8a7f150e098c836836b06ee2a043f88a8e950f08d403082d114fe0b3c53e86f30dd2361c03e8799151e0ddc6b64a778f9e41da525ca7713b927be0308d7693bb4c946758d7713ba585c4f784a701ea4b946b8921926da35fca8b8d8493df018416782d5117e20ac03b812d228927761898311060e0c5466089a91aee277418383130526091c6488473214600844188d5313de27d49fc49dda64a27745258d9d19da330c64a8a55894e2872525c9dd264a32f44f9cd771562245a4eec9dd1bce359c65e8d7700c2041c5118d7093df1824b2e49dd8cca1b2407a8d9c935719944d4c0f51aed2616123965c92fb58e450f4975951a2a243188a8692df2b141b58ad28ff311bc19f47f7805252aa3c9c5d70bb640c22dbc5b723e51c6e5858b0d0f822c3a388d0211706407a224c02513ba1122358ca4b0e2229221eecd1d07ba10e2353c55d2e3d177e3e08a908b672684650459f87c20abc21c457387ca1ee22b8c24f20c115b63a891428a6f3c4c3b08f0e88972a8c54f863f14f51066b6f96e887bb0f8c1f087f6867f129c958422d80ba42b20eec7cd0f86301a0dec31f1fb903262b88a54816b122c248869c80e311bc6b0405585d6015202bc73f0b3e0f742ef4055867e01c402a831716c901560de80b100aa27bc52e4055816202ac0de807100aa106424580572656533202bc0b50ae62fec5be831b037a02ac05881dd00e2015420c848b090e122402b80c90a6e117457b40c9816a15cc5fd8b7d063606f405580c90162077403880550832122c243848900ae2dc438d820d045a14d42c7844b159908b65a286a716c62d7414a905a80af0b3c2358b8913521c6c99585fd045901568be805500ae082c0fe856d0b6618f44c2801e8b67256400f456d92fa007a20cc0b1037a1064a6645378a6e2f145d145378a6e2d343188b4e8a6f18e431f8b9e88331fe406480b103ba02d4038856d1696163c05581bd16fa0f8c18d8bfb0ae6083420c86b10b664cac22d896f135614da2d9c9850b6625d2358c71b059e17f494d845d08b21ac4995848f0f25106638d820d00e2077405881bd016a11444d489cf2536525420c456d816202ac0de8b7d06362dc405a856d0e362b322b6d46b03ba2fec03885350ffa10620eec0b516e22df418d81bd015602c438b807113e62b3459b946b03ba2fec1678b3501f215b421b81f90f0a2d7c5e78958966f03f48be4b35816a2dc45be831b037a02ac06480b10e2e01c44f98acd17f60b3c0ee91930ada46fcb334acd97f60b3c10581dd0bfa15b24f9c0710fe210623fbc03501291c4614a8a468a6f2dcc5d8837b16c103268b680c901624bbc3cd87f1037a14da2b6cb390c5d14de0588a5c819301c4064841981f210da064c0b516fa02c44f981bd07c62dc45fd807101fa45f406487110a7214dc29287f725de171459b84191742273c2304419a11e10643208b50819302d42b6860917122bdc29a8523159a2cdc59a8b8d167a2ec45c9870701912cd637e863f168e2cd45aa80c9169115b605a89f305e24bbc2b689a9139e2cee5c48af6935326a45a9456d816a27cc29a85230ffa2cdc2b68623139e17fc36286d08adb2e8c59d8b8b174a2b345c886fb019315b40644b899712190496b4b899746190c5a64b85962e2c9431e8af28ff302c43fc4b838b9e172c80e4b818aae162a5a5c1e929792bee81985d321ad2bde5e38b8094b340b452c4acd97362e5c31f8b4a8ff315cc5be83e32b3906f65be83e30ae604b40de87f90246147c00a853508c51fe60de81e914f21fe4096807a8ff3083403881bd03d210dc3fd87f9040e14d4a3541bd825a2df41f1857301f256740de8a7994f22b3409881351dc12b36766813b1f6129e677b8fbf025e402a1becaf720e506f62b98b7d07c603e45b88bfb14f2024c096959d016a163c4f98afb0ae245e4977807b0b3a08341be8611037a2c1a1bed073209204c47fd41bd959a29c458b837d037a3eca4f9d60b041a27ca53cc07101f210dc3f887ed14f12bee835907b027e04e47da4a79825a01a403d820d040e08045d74571825a15c457d4a6d9c92387c09a8e808fcb416c0a081391d9d167624385c28b371f942ce8a790b3629b25bfcff920e12c1683b90710ba2) (q (ReplayFast.packedGroup 6 0x6260db81889237246c63e4dbb895259426cec13f27f5340e68191549b27060c7d8487387be0cec1ce843290bb21744394d8b8762453a6c4c3e12da936160a6814f02a210d4abd83df252d35fe1f082868c773be431d906a851b0fc41464c7398e63da26b8cd712142102c8134d718806101480d4d6d81ea372a6b3c30b22dd273619389cc856f0adc1a1859f0d891e4e3c990d70bba40ca6b0c4cd1aa303e405e4d3f82fa4c02155c343055530fe396831b063e1cac61f49298bb224a25a3c235168d1c4e38986229a6f01ac699c55b2e652de6100801e8b03031c19c85810e65278618689e096eb2de41b5838316e9342e3d38758924f0bac132815b124d1a7eab9869e89c703e4275815d09c533ee011846f2c31237e2a485cd11bd33b62518d0a99d71564a904ce78ab6548266bc99b2605332e394853a999341dc12590688fb31f6446883090519330e11a8a8a8c2b185424b845298d710ec94d8212953f09fc50143d3849e0f4c138800122b10d261a48c6a8b0f161c93b42b786860adc4b8402f805e4cc2421c55d19cd12f61a283e1153e0c8c06885c687a303141e8840c81cb12f4072884309ad330637d87cd0e650aae1f082ab08711b663f68aae85bb1b64a4182dc997b4b4c2d54cbb818e03a2652c5f514190ac61a182b10865326e0f191a6992b55cc34b47ef8e1a1fba4d2d49b00ed235e98584688a031c9c18288d70a010cae19589a4812b4c7404a49a58e02269202ac0eb00a9320635e822b0d81089e19182f3230e089c1074929894e24a425b44db8f0a126c366825b2e521a6c829861d25b6136c2694c73a0ba09c48404c71a9ce4ed210dd5210142086a636c78705d60994a954c6b843e2a7a62bc64f0fd1315601294f28b671e3c65084f70b6531362aa8592988b06640f74c41899a309e17595291745302e30495d8980f129c99b4bfb98c631943e78c2c97bf11e4314954297bb2c2c3e78adc97af50d4a794881899a22025ead1310c9e2224006914097a3322c7dc95e4979f1cbc3968460978f17d43674bc5917e09246f04bb398d631b43e78c32976318a46e24baf861a0c240d94ba986920d2c2a1467d8cfa1a3424944e3acbe480424d84e3257e164a5d3c78f0b65185630a9464974b0cec1a182129747099465b4ba18a921d849784b9f893e55925cec74922592e6e24e80808b3322fc45e8485226216640434b9787c606ca233c79f109e1abc24186250b4a13ec2334b938c0e4b1c37b4b918aa255f25c6c8ad1182521a5c5c55d02492e262ee85d720512e0e2e5854929a92df68a588c327e90b0617982c0950f093c5434b73905651ba5b8c1510aae42949aa81b296cb16ac136879d0d812d869629440967b129c237946c966b08d4aa0492b898e11a2176c24f05da4052270d24d0c050bb617686090c3e4034807802508da57d49798447202e22b446084b5290e128c7a8901300d6244459a901085db092c12482ed2022402c495875b0efa1e343c39019201e175c59e901716c2403401284e10a8e4a1409b8fb108da014c26695e096c3175c9528497254211ac2668b37117e459490f85751f62152497f9012967b175c69b8d3313de22fc8b28cb7243e07e47d886f700a6157c27284e12019268e12391d89257403c05a95111a6e34cc270900d19f64a82270c4e1105a20ac41288ad117e545c80989a3099a0baca6b80fd1ca211bc49549a3a9fa4db472844e1804a34dc6998073286204b47d892152c064d541758cb705ee4ca2176cb3d20165b843c78659202e0bb45b28e5085db402c3c786972dc2197469b829309c2055ca5789a30dce0bb4a8383c9078e090c3fd83570871268e3c7849b2b9634dc699933e89ef123427b44e1a0165b842468d371a663ec4270812d2c2613de27b933e89c3402cb708659202e1934012843d09c2404c4d19282967b34cc8058d37167a4032270cb611a66402c69b86590f1e4db480b8e5116ca403427092a096cb11c46f088bf2be2403a5b1c5e52d852d86b70900a96bf08d4ab14b5d991206ba5aac02324c251da5a9c309051d2d3e022862d08c92d368ea84b0969711b4ad94b498c124aaa5a3c02928ee20d48a04b458a1206aa59ed2a109c25b8259cc6590d92345a59bc5d709712cd6096813723ea3ec257bd3f520252b363b49284956b1b1c8d74ab1ab92447202bc7c300ad2abe1a383b895470f948f94a9f87da583a4e6c70507060b72074cb6f139a03a2533c55b0b7d160e2c185f694971f7c1d8843281b704641d640d581b60352072c0c701c9288eb6888c90d3527ce23993f693df1294ae949dd82d654124d5c0bb017a0bac0b64917894e129476348bb885e339237ac6f30de9220630484488de71bcc4d4484ba7c620a23b5c64f095a22ea37ac1c91ae11bce4f78d67020e212c65e41c9839222046bb46e9831a278a33dc62502210ace8998b2a8393359c0e482b28cf317a4450457f825e05cc52242b393e60aca168c52d0a4e201a0e4cd6700820722159cca519790aa61898307048e59120afc9ab0552359c159815f049e362a159c31306220c1c18a89ab1bce0acc660815f049a09246bb8d6d2a660182159cd6705530aa40af82492c7a3242154cd7708e60c4c1888307062a32946609325122d057e0af8de714960acc4ee82a901ea41b412f806b0dea0c4c188831505a2) (ReplayFast.packedGroup 6 0x5dc636482810346569e2ae939b1272569a9e4c5d527915dbe07c9762a967126ca59576d82723b52bb5c7750f4e1ff2bb4c83529815d9e1348ca09b2705f46c9576595461b02440c49b0f1e57dc440869497d317c447b8aa701f213ac3c28be8aebb5d7422b576384ca5b2c00e8cb685d313c417480bcaec30634166575f833646cabaec74925195d6e2438694a28734cc8a157598816176c0e857578b9a3cbabaacbf127a23ec2b8bc18324d549ee24b865924f61a6434e86c72e2d26264b58988a72f04f4ab78831105e283c4319396aea70994ba9539788160a8c9cb81d0aea70baca6b56f7a23e25acb7b5751a05a22cc41981bb28924212b9dc0f301ce0824a0157378142027c2b147dd8e8e1f743ca49eb80da27aab99c7dd2801493e92786be8dcf1d24373879490a341b4a40885120394dc60119370ae3f02f4b9b8d8094fb29f454757178e921e5253eca7d06ee29fa69bc49f00fd33aeb538d3719d55c068ef9520adef0cf410a56e984a241baaf2c0f92bc95a460369690adc356a47535691813e0a4c0e4825705d65a44b33861928395b7e720813714d95b56b6a8e62adb319744cd56d7aa3639bab6ac24b1cc95b4e07c9602ad83095cb6056cb85d6056c05c56c3ac023f62b59c3590eb15ab612789a488a31374228564584ae5912b48cd29251a014a83ad0750282424ab46c13d02764342b3bc24b20d559b61259074acd7092c837565f80ba3dc2b28c12d285d335e66b86f6ac975204b23c43715c557de24d95f6ac8b54bc0b482eb2a5158f63c7816904ca0bac1e383c907be0d9ab18c2652dc158a632c86c70d791d9e3b3860f0cdd585e391872728115176132945cac23184c2688442ac1f4a9429392a0ac174a343d78a669a071b2432c94791a054aa624d86c725514f069e09516abcb13bcb1855d38efa0f229c9c2eb02b602e4060801d099a4e4c5d154518a965142ae5c14906b6049aa5ec65d2979572632d8dc4ab73389468e8ec6ab6304d4838485d84ea21740c2557d9d0e34747c453b18bea4ec2a2ec6c728b93f362f7966c997f3f3473a9601215110364208cbf0819510e12f9442aaf744c4b834d4fa8ae353aab1c5d9027a202aaa0d6e120b554ce44293f4aa570504b7f4ab58cb22ad2a8dc24f1aa5544e126906aaa1715242e591d32a2d541e24e88f2aa0b3e347b44bd18be22f42a72c05d20b908b61168f7ea63b4c749fa49138ed2093448954dfa41639aa9ccc05d1c5936066c09398a9ab32942a054bf9c5a017473354bd8ab6124aa55c2652c2152a6395809f2d0624e48cb805309825b3aa51c3f12735526e32693a6a92f1574b5e5495804631fa51fc321063606ac51f548da14a3b72a41c5dd0ba63cf2954c659255133a63c286ff19d152068bd9069080a416aa3fc49d00d24ffaa3dc7c5164551be190831b0356476aa36d3db0b1551ae2ee85d3222913a63c584e8a8cb03f404f814f14795106a2084872ac90a0e3b485d92aba22fc8b2881d050551060a6809f26e6298292dc15324b550f63cd876516194cd60a6809f26aa4cd2a10c4cd2c5d5046a3d8a16a7f71d248a1517b880245ea8a1d4792286124a9fcc13f0266390a9d3c067274d4fae06f9608a7bf04b405d53b587a6190454353ab804a11b46a946db8db601da9b1c6c904be1df4a01535b8b761ee29a3c55d2e2e2e2a826cd2320994cfe9f39372a2d33b2c8b45337a87a110a5a6c54916993c4eb9d93f68b1b5234789877713361632998c271280900be0179038a6534f049fa531d926222f2981c7650bae474ca6149138c22244c0c352f193de1d942eb91d2a4d749ac49b43658eae0d9296bc5490b9615e2969c4c92a414b1e39696aca57f5bac77552b19eba17447b152ab8fbe5002903d33d012936f62a893de9a33050490346e78dce158a5a4c54523c2150a404c82b117e27ca38ec211042e07e438e86f6859b0514ace42cb85960b34404481f8f0a126c40f82491b7a34642468b48965b060c2558137260106ee17694a6837306e40e181bf03762cb28e3c06d0ac2471a15ac4c5098e451c15a51e18e32478294cc16727ba01a42ab80d6a4ef22fc9bf526988da2cda1afd0ab00ba3df206bc09f23ca04949aa81b3019a035c1af80b8a4c31f143e48b249b93165c0be8dc8a47b4f04b69522b893657dc97d4ad5a75631f21c7cacb15aa1f1c568438b871e0e2c552437586ee0dd453049e5959e29741ba8ac28f7347ccad887b887a30cc41e889e4a43f592c58949f9931e04bc4fc498f931e3ec233dc041282609b433d8468a3270e0c8c9520d884e201a297c0bf0a5e02e28fac13b04a201da69fc13d1a7d332e3978cca8ff3008c3fc51cf843e1afa8dfc30d239d46d67268ea11cba537471c51a7861e0c6c21951938e0a27343b6d4830ed9461e8ff906ca2df0c3c18d8438a2b31ca4b6551558e8e1c2c94c46fd8dfa1cca8a7c05d1f0145163808732a2671ca439587fea25b417c1388f6aa23f0c34a6f4733865a46d4a72433986721cca865c48d27d5376e0db8dda94970f9452548bb8d9622ea5c8c5e5172115b6395856ca14300ec2315065867251fa5dac387176940b601284469043178c41046d98e161b627fcd6952d213f7601194a89f6b0104a8d4f13890e525a6ebc5532c51372e9ac93629b8312249ad4d0f8936343a63ec4a52e01))) (q (ReplayFast.packedGroup 6 0x5bc0ed81d92b2e1c0416182bf08d211ac11881fd04da1aec50984cd0a5a201452d8ac9090217442eb8f312ba24382240cd99169a172c7ff8f370a9e12025a6d0031e7a5e5c8864a5ba0e241dc97384a30ba22d3238ec25b2596050c364869723064a4c245954b0cb251e414986f518462744117930b21a65bf4926801f16fe52b438081fd1b0214b429384df0e3a1dd4b528a5b0ba2172cb1a4edf82723b7ab52d0770ba22c1c542863f161558d67ff81351e6d4b9eb528f8493a31b2413f939b0f562742869c25b18464b2c0a186c92526122caa5865928f20a4c37a822f26165bf400f924d295a1c040fe8d810a5a2eae5a896351755308e9738c22970f1af422c85c68a23050caa594cf18ee05b476586590d9251e414986f504b6434c11797d12f9e096c14986f50cb21b24a3c94cf045e27a45c3930b063a144406682f70e0226ac102820b26564574be59576afa306b4be7422f802a007404e82f3041e0b94191827b045d5f3e14986f5127a5bf460d82e505860d1405c50d3aa96533c0a1816d0cb21b24a3c82930dea096c94992cb0d2e4f9c245930b21a6493400f96fd064606b43809605019a0bdc4d581fd2f970b0c29392711b15434e04e90d2adfb493470154cf84b65f2a701c3232616142c98880dc984702e4a0e80bf17db146429784628287050c9e58bec9833306c1614c158a0e171a5f6c1432dfa01b432c86c928f20a4c37a809f249a1fdcb4f82930dea1964364947900da050cb7e809f249a1fdc60d825b041e005c25e4bb5982a2fb45da8c1906e6308a25ec09f0aba0a4c37a82c3057a12f4a6780bd1c064a262939176897b15743d4842b097a067c94457cd80da027c92692ab2f574c4405c47f7813e096c96587f6adfb1b2413f81a52b4d1fdeb7e93ac82871fdc0a154a388e611b4749549d84161a5a623c45d0a89306e11f930b22452fde60d8bf7071a311a99fd28106451fde32c86c928f20a4c37a825b0c0e027c0a287f724fe09fc0c7861d29524e6a93fd33f0d2d050e93f8142972b1b2413f8b94982b0fd460a8bec9dd73bb497990348287528c036809f249a050c32c86c928f20a4c37a825b0c0e5f2c3fb812d1dd6096cbe586590d9251e414986f525f2181c57d846b262202f432584df0dee52744cf8ac913865dae2e98e58933f1964364947905261bd42fb85130eea1e9c231899f008610aaa51c06d013e49340a186590d9251e414986f504b64be430397cb0fee04b42398afb1dd70b9405880b726160c8c4f5932b03fa1a5c9d682c301b2362c36c87f30a7d2bee54d9311017a528c266852717062b2457d85d32ba23baaa51ca9b017a192c26685270a5a137c37b8ac92ed65eac69195d11e612b265608a9d071a0dcc586889f15952a6e54d8abf071a0dcc579889f15911fde04f82930dea096c95580bf017214bc28c8463002e010c179820e82874be4aa5814324fe1fda5cad39b07ca0aea3fbce311c3239fc72a8b951d01050e12d954b2f964be4239907114a601b432c86c928f20a4c37a8607013e050c09694a3275a1fdcb4fd69f26555f2e364827f27360f9415f47f780da027c926847314a6128c32c9479275a182425997cb117e037c41591a91e2a1fdc75d54a3825a128c0b784b3117e22f4415913123522cac75d4a538ba6172c81447018cb21b24a3c832d04fe528a196d6052616118a0a1c09f20e2042495580bf017214ac298852f14a62bac55f8af10ba6172c380832d02854aae04f806d05e20b9463d935526e64c2c9958696a09b0a0404986c927360fc4910825b1afa01ac32c947905261bd482687af240e5c04965504d87e2096c0d7926f05ee08140fe869725560aea086c10d20995f2e25184730966221404f80b92e3e04b42668b8323523c5abe4c79321bd20d66c98f6a811300a42559477106a0222be3c4652f8b145423457c38a4211a2be0c78d0d395efe3ab8360af7b008c59a57bb8802174c7bb57a9899a5ea2bdcc5d91a795ede014943eaf6b24e4ac38360af670104555851b08d15ec62368e74af5f066c3d985c4af5b10dc53f8a8f15022a143e8837120ed16e6020941312461ad42dc57ab821a1e4c81d49c38bb2270abd4c47529c12df65be92d6af4f009c23457a598f6451abd1ca95152e0dac54c57a18c521af2baec4972eba1a522d4d0d7206243642a485cf0b515e7e0be813b27915e76014808702de2082bcdc8bf105613f269fc4a70052008469f85cb08de532c4ccd4e3117a55eca9f47a1805211bc01092dd0f424b0a422c4a3133212ca13ac0e3108a09d2bccc5bd08d15e5e09b854b09015e5627d85a4af2717dc5424bd380822aac5e997918d6a281a046c15b011918567d4847500261852a44c54b027212c25b2c4a7226222d45b29488af1f2214895578d9fba220abc5c0291a7d5e260c185cb28495e1e3a887fcaf0b128c9d54b7396e651225aecb5d011d360e1188d82a8c3218442f884d22625182bc1c47908c55e0623c9542aeff129c0be85d30b4d5df60059300aef715742ce893919f954cea99942eaef30654944519ba33650c2bbbc141101522ee45d8ec8a3ab172c2a491d52a2d5dd613f8417057d58a62f686590d8e46bc3d496290456382c14351d3828204dc7a444b18eca474c2eb84b0920b04e44824c8f84ca323abb9c6092df54eb634b93e72759) (q (ReplayFast.packedGroup 6 0x1964a3c80890c0e03e41ba809d01420c8c37b82a5169e32043d384330a3607d21bac08901f60b3c172821b0cb251e49859323059e0b941ba865928f203e400d81f704025bf41438697273644a452581f486eb1964a3c8375013a0c8c9a0862d0d7d0dd6035924d13f65bf210dc659011203ec16782e504360b5688f899f048d086e07d82e5059e1964a3c86070436027404f83231d9618b452c421b85ca0b3c985821b04024aac158cecb14b9086e4f5801f1d9624f207dca9b01f5050e5268375149d03ee044865928f203ec10d8b4d223e06dc0a1906d0c0e199454980f92dda474405c80c10e3a005400e80a1191a31dc10a82b111da1a4c38a87490ded03ee07d823b04861fdc19182d52dcd1fde01d881481f75974109801d03ee02e407d930c84371964a3c87f72cba086a5b6c41b121a2dae1f2939a96d341dc4c188ec96cf24343604b4daaf2084a0a1c14315370c2418b8089246226da1f6c3f107da1b024dbc247262e084c00e8227aa522fb405c41438cca03d432c9479044e050c10a4227844e199407a865901f202e40608015003a027410982b1136d27464c19076936f26b40fa42b1a8f20ac42168a2d133f449c8e7498393063b7c79b4983828204d47ff497b900e41dc2e88bfa92f31c548d548ed96ea2dac5b48b6d079a2d9a113c66501ea1964a3c82270fee00ecb208815813a142c07682f701b91fde0448a5d1d963b4404f80b9249a45f2113c66501ea1964a3c821b8426050e00e81f72f550226364825b0112050c5ca89d12939050e04482270cb21b24a3c82930dea096c11780f905ca4c2c0a187f70416086c9ba82bc8fef0a4c37a86590d9251e4172930b01f2096c117929309164e3492681fd06464a0410dc1d90585050e14986f50cb21b24a3c808905ca4c2c11380f904b608bc0a1906d0c0e4aac05d8c8d0e3a086c4c1932a84370a4c37a86590d9251e4172930b04b608bc949848b0436007a38ed3a52eda3c9a044c2270d92096cbba80888e031a5c2c394d68113089c681825b02861964364947905261bd497c822f14b6051404480f9017a1c04118823f05e6306c9859577191a52b494087750e8e05bc0ed88151e5e43ec86f8ff71d3a11c4bcb470185261bd410782c3057a005c21481d926e9022611392f904b6196436494791a06296c0a2812d05261bd41178d7d02864b2ca0e8217046208e41798b4d1f72535c2668c8d2502076c0ec95970e020afc234846b04da1aec40284bd1e363a247c590d90042022225ed06d1592574428842278cb21b24a3c82930dea096c30394cf044e05b4036809f249a12f405b80b105e20b9463d930b26561a5c9d687f72c0a280437b8775141a17dc29f44bd844e05b4036809f299e1964364947905261bd438e8c1b113212f23efc82f10c650da2d4d2f308863c9c79493691dd112f6113825b05261bd432c86c928f205b404f94cf00da1c7460d820f249a5cfc12d86c905261bd432c9479044e05b404f94cf00da1c7460d8143025a16a415e92f9041e005c926861d097a181c63d867d0c12133464694ad11da11ac3ef8f1b21ae3e2c8188d9721b123b697c84cd299e41b412d86c908ca267c54d86bb159225dc3fe97c88b5301b430382930dea196436494790c3a31ec12d809f299e306c10780170cfa1824926906d25f20a04bb8809327360aec0b788cd033a1e7421583452e3e13342d4846b0fbe3c6c74490d7206243649e9914d25151f7e9798f271e523ba49b88e1c8b53182423184fb0fbe25dc78d8e8921ae40c42d488ed27a525de3048df92a291f7e2fb8bf70a224bccbe4471d844e05b4036809f249a04b4a67814320da1964364947905261bd412d92f90c0e1a5c96593ad0fee0c8c38080cd08d65c7c32584df0a4e133437b8ac90eea1444ae897c88a233c9cbab8f28890331ec0924227a99e050c83686590d9251e414986f504b6181c117822709024aac1728fb718ee4c2c995957712f225dc1b6897b1b161f7c4db8c811c05120612d82930dea19643649479045e02e42978b4f2621089e12d82930dea19643649479045e050c836929324fe4b2c2458fb7209a4c2cb7e924d003e06ac06687011b020bdc296821b83fa2eaa0a1c6590d9251e414986f504b6144438e861d0436050c05680b7040a082c05882e5172a4c2c995915d2aee2e4c3ba8747141a320419192810a16076c29f41438a221b2412d97750436144432c86c928f20a4c37a825b045e050c21481d903c64c2c940827b044d050e12d82930dea196436494790286086c117871d0a22340c161823f04720bcc60d930b21a63ee4abb80bd295a1dd428580f308c60374293816f169a41dc118812d09022b22a56c4df2a414dd6940827a84371b2438e85110436081412d82930dea1964a3c820b172a08bc172930b2647257c00f52e788e611b473f50d3a61611acab35003a646118a13fc01b041d086e32c86c928f20a4c37a825b14b609fc9cd87b10435296e14986f5045e02e42978b4f1f711c7628881430cb21b24a3c82930dea096c94986970916460c38e92cb200608bc9268a5b0645400e13f819b26e92d3611c82f314b73ee4bbc471d8d92096c28897750e3a096c965929309161b2428881432a961964a3c82930dea08bc985924d271a0c8c7dc92810cb21b24a3c8fb9261604b4681825b25f2) (ReplayFast.packedGroup 6 0xdae2fb979315ba0a6c54e422985ca04740af906d20ee2e2411481ab1d960c7404e80cd14ae0cb429389aa845341b483b8b8905ca0bc421b806d013e31ec9268129064624e40cf85f7194504760af941301221ad4b104109811203b40af86070cb204244b5811d002a004c020941d008a30fc34585b9228d0476044810912d603b4363843702be181c32c811d124630fc114812d02da01b404f9117249a49ec8be89db2e3e13341b585f70d262b2432594a92d06227c3ee810d21be3a7423884bc8fbb08f4b0346938bee41b4a1992e706ea2a721b5d2892ef644fa114c437081256747658a51149a293c428836b045110261b08c770dc60b6604f84808453416c21b959d1d962944a408f511caa54f4772411d8112042488f896b01da1b1c21b8659023a06cc0d5806d013e44fc92691170d0e45f414394d725d24a2406d87750452416c83b8b8902432b74556829715390476044896b02be392ca0980910d6a0d2455584690a2a5c7a084c08901da1b1c21b8659042e084c98b868b0d12007400d81f7228e04841e5869302da0474084913f0eea17dca19905b20ee2b745658ac1161a102416c887d2b191a4e18489b68243451c04486c702be181c32c8121187e16e6988864b017231ec0b64121886e057c04794130b72048435a86b70bee1dd4555846920da58143fb852d234103b691880ec8a87150c1b994c48a872aec1bf8ac686eb416c8388b830d25046e99295be81f741b483884a323aa269478b40ed81da196404486070a8603ec18483ed12d6046c17880ad0162086c0b68b6d03e63294466421b87da51e4b41835d2f69046e04480fb0cb20fb44b5830901da4c5c109801d02362db46a880b3135a07ca08dc08901f625ac109801d262e150c0768607043602f408d85392855086e0b6865907da51e410d86c107ce5a0c94b87152eb5086e32c87ab12721ec494b85872eb5046e04480fb12d6233207dc0890a8603b432c94790c0e046c07d82f105ca02b4058930b043605b41ba85838b061c76640870196861b022c1ca4b0fba07ca1bac6950d2e122c5bc421b85e201b4b418b79241d03ee04485430cb203ec07c897906ea276c10d94c886eb1964044854312f203b407d814518ee0dd4a3c80f90236160c0578923050e4e6c38e96290f5e161c34a8487132a079c29387008e3b31dc38e896f11d925e618581f705aa084a4b7c043250123b61919163119b487c545471d83ce149cb9987018eea41b49738aee8d2759ac78b45bd80825f14555458381da03ec0a28c770112150c32c80f9036e046c33280bd2992535c00a801905aa0d0c185916316864e6c2c186930b5e5cca2c1cacf163e2c841e68ae2823702242a180ed0cb251e42c182f105ca02dc058811b02da076c38085bd054a14fc1438a0d27361e9c8aa9485172516f6b0295970b7a3202380c0911915046e2a1865928f20b9498580b7015a0bc4036811b249a2de44668697050e2e4c3a3939a8b0702242a180fb01f2160a2a1c3130a85160e04485830e02145c152821a8e03160c07d80ed03b2051463b80890cb21c740ca81992c521c0440acc81050e1b02380c0af06ea1964a3c85bd0f5e0a942c387010646493c34a8775069e122c83692e7222e1f6e22e8aee8e3b03b42c180af011203ec0ec81db028a31dc32c94790c0e1c7488f82d5036a50544c58041222e1a5c3bf88050fb6417c8368ac90a22092cbd147db900a1fdc55087db15c51fde83890770ba2328a3edc37f06da304a3bfc6bb12f212fc234471d8cb251e43038213069e07dc4fd828709be4e6c4bc871c8b07022407680fb028a196405e94c9013a028416a830b0696160c14381b51a5e4e6a2c1c1d903b653ac4c08c770cb251e430386bd0b06500438ec71d0eea41b238ec71d0eeb346c4b7837107062aea38ec97b20e1160e40387a70efd03ee076865928f202240b6806d013e49342a180fb1246160c98880bc8b0705b404f806d249a181c143939b2b4e24e4a5492970e2a52148f940fb811203b40b6809f00da49342a1865928f24c4432c80ed02da01b4044809f249a150ca3c971f043603ea2a1c3071309086e4ed9317191903ee076816d0112027c036924d01f60a1c9cd8659249e51e4b8f821b223e06cc3d785b50f5216f4380911708ba150a10dc16d02320224143806d0236451c32c9479042e1a4c10d9571156a3b5a10dc34f065a149c168921f2f5903ee32c947901da05b404f806d249a5c7c08d914725a20464044860700824c94b908c8d119a5c7c0b6809f00da04b432584df0dee03ec88b83430d2e25e43ba85830452086c57d9433161108a6836885115322af41b98ac684374b9c564810d047a2c8a07dc659042e0d3c3498d0b2ae103b6076865907da03ec17282f1059e51e40448607043608a405080ab0dee07ac38e8ab70d2908a607d865901da0fb4044821b0fb608a43f9c0f903d508a618c865928f208a45b547db8cb20b9417887f316f2122c3ed86948fe70b9417886590d2e1f6e07c871d83da07ac3f987dd16cd086e076865907da03ec17894790c0e086c04f82b084370b3c24082b081db03ec32c9479043603b444c46bf8e3a41b2076c2e5059e4c2c0fe9641040e03b434c848b013a49bc94043758cb251e4303849725425d7434a84e512f21f6c360421b843603ec17282f1059e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59f486f4059821203e407686c70166283404480590d121a1c4eb87470e92006c1089231016b45c44a1896903ad016607686c70166283417282f10212057c04486070cb208a405680b7028a01640ed81fd0d3a02d4a88924d048e04a429f834908662adc5c9434982524ee40f983492b2e0fc422541fd816608a4056805903b602dc08480ed0d8e2834172815f0112196409481fd2616382c31c83e50bf518e670581f307e217ee62386c483fb081c5068b7912b2250431f896280b300ec02c81fd040e02d400f41db821217ac08482292a3a02240f381db016602dc0a280ad025a03b43638a0d05ca06dc0af86590cca24ec0098045048e476409482490d164c2c8a3836510fa254c2fd83f30d6a25d431f8639162117ee1b289530d6e1acc3d88563098a31744b789790f9e1d743af876515be2b1c56c8ae115b60b242fd811292df41a44b78979951e18fc58b496f92de25e456f863515c125e614c8371155125be53f83cd1501254e5688b2506e22b9249dc6c7141a16ec31686b3048e19045bc844b889623b6b03926119622b92225c1d70895190649f896312a624ec4b48d68845348c404480ed0d8e042405982e50ee608a4320477383da1dcc0fa422985ca0bc40af86070cb24f2c11480150026011405d824723b204a434591471a664522114c6c702be181c32c8245069209140af81eb045221cc37e86f68c8302cc17280890c8223b402289a291db16ec3168247135a4ada320c0ed0d8e02cc50682e505e204240af80890c0e196433282070d1604a4320801500264c2c05d914709be144c2938c7b0ac61ec4a6688ed16fe27444b78b850bbe18fc3e0864318951906076868b0166081c10086c70b922834084866513d616ec35988ed299a1afc5bf89d10946039c25b9147117a151c45a86410a36177c4b7863f163229c42d18afe92df2c9c53a85a31605177e54785df151919062318b8509f616943e08a8d162a190457848ed836e0eb40f088ed13a2581c9308adf15ca18fc54048ed949e297c53083cd14a116ee234851b08c90d261d6819b032a1bf419186f70a1a0a92114c50d0ab211a435985c6816748c405941df8ba2175c798966b2171075e6648f048167042404481df03ae25ac98b80b303c65324646808903ae25ac07682170212077c059865907c20f9436286c713be07641fa86890b76141cbd740b38112075c4b5931701da1b1c08481df0426085c3458689028a006c8a38365191204b44768349016607cc1f88c8d04510d26109801d1aa1075e08481df028a04b404480ed0d8e31dc0eb834922e2248c07c81f311da50744d694d691db0924344877510fb022482d906d0b92508c34946fd8ab658b2349d2e7097222fc41580771c323c54bde8eba8b0f17442eb8d991e62287c85c434983ae04240ef8659011204a407686c702be085c10993170d161a2400e801b03ee451c7dc94c916860d241fa89df08660d1c2c386c524ba16ee10b82490b761c6c34985d10bae3664798915721711a4e288905f22ae39a22ddd069042e09242db86931b3216ec8ab84590b363cf2349d0691d3a455c28845bb945e36622dbcb0716161bf456045878d6616dc234434983e614a41a7933e83af04240ef814518ee03b404481db03b2075c1a4911f0d2606d42c389db0a0e0a922c3c6c70b76507410a94d700361fdc11486870e92161a3fbc6b32f3116ee36386590d161a2411487750b7641dc4cb84928d27077c08481d703b2076c07686c70112010450380910d6a1adc4ed86930b7a535a349c68904531dd4114434983ae07640ed814518ee1b1c10b8213262e532434586890036451c3ba907726b632343ee41df811204240ef896b1699050e83b89830285077e0ef8659011204a408480ed0d8e057c1a4821322e21fca1a4c01d03ee578a0efc10901da1b1c044834912d60fc41f483e30336085c1098689003a54a43ba80b920da077c29887f686930bdc32c80890252042407686c702be102463b85b9042a084c345868922e20d2439d80f90b6313c4060434982be0bdc20481b70d8e19945b48349036a25b48a385bb0b621f721a4c15f0082504c35a834908d2030428981f48b730074a87440980da027c9268dea85b32ecc6188c690f8a30ba122c72f048908a63ee9076821348c408441299c9630fa084c0ed0d8e057c04486070cb2042417882e5141a08a40098041008a091c8ec8c3f0d16451c63d836502da04a2114c0ed0d8e042450682f10112057c3038229063625ac20482d902da02b405b8c7b2d060d745c942d985b216e2204c089045225ac18d80ed0d8e042450682f102be181c32c83f107d204a40b68cf5016e01b424986870eb22e4a094c5b9013e31ec094422982120b9404480ed0d8e10dc0af86070452447c0fe8207048e27ac8b4831f012205b40d58ecb08122944527948106da402a114c0ed0d8e042450682e50112057c30386590452248c61f869302da02b4058806d249a4cfa349c4092b3a16e676594cc84531b1c50682e50112057c32c811d187e08a40b680ad016e02c4036924d2c0a0c8c29f819f0bed08a6172811d0d8e10dc0af86070cb230fc11485b918ee06ac765809d14a2293c49e8b7906da45a22dcc2e505e210dc036809f18f649345bc937302520a1c1918939033e17dc3ee90690d620dac08692b30a21) (ReplayFast.packedGroup 6 0x10b4107801b0715046607681db0cb2022408b88750562086c6c4947900b2500c245969f01da076c32c8089022e21d4158821b2806122c92690530256362464d812d28f2016430f820f017a005c26694ad023205b40fe81d903ce1bf4940919f111e0b7c0eb81df20f225dc25e42df954a2a541bb8a96823336240a284370f4e1b043ac8119168504ae07681db0cb2022408b88750562086c6c48c9b025a51e402c861d0c3e181c095868d13020e8c0b6842d03b2079c16f421b815a58fa095c1db2806122c829808910ea03b408b86591b1251e402c924d02560764491969f00b2187c1ba80890cb2045c0ed887501da362464d812d28f202f414384cd273652b43d780fa8257016430f83750112196408b81db10ea03b46c48c9b025a51e421b91bf21aa02f426694ad01f61ebc33c411783b603b432c947900b21874044860710ea045c17280b1015a04ac10d868d130207f417e894b129a0db44a142fd8112076c43a865928f203b430380590c3a1a344c0816d2656493433e93fb00864c2c37383ed233d086e05b80ad01620b9432c947900b21874303940309164cac98582fd07da086c22e845f02da53540f9412b8cb251e430f837512be4cac98587db05f9045e0ed808910ea1964a3c80590c3a181c08b868d130207f42a18059022e1a340ed808910ea03b430e861f0c0e19641ba895f0cfa4fec3a497370c0e016430e865928f21a344c0816d025a02249fd8d6101f5045e0ed80ed0cb2045c5da812b028a07f2095c1db022e2ed4a01848b20a602240768659025605b208bc1db2806122c829808910ea03b402c861f0cb20dd4196811703fa500c24590530cb204ae04f8119124604aa08bc12d0cb251e402c8089022e339407d84cd07c2493405e81e501d618fa08bc12d0cb251e4044929702da0fb408b924d071a5c844c98ab4871b03ec26693112e3d0e2e32c94790c3a181c346867d27f61d24b9b94ad0179076e076812d0cb251e402c861d0c3e182404486070cca0924101820d0d221a3c4bd898102da07f40ed81e303b2079c6c4892305be0e348a3914307163624a3c801f249a010c1438a2d2ec90e364a5894706ee259216fc37505be123c8a180fb099a02f41c5c0152e6e1d4438e42df86ea124c00c80bd099a265407d41db8cb2181c02c861d28f21994304861f049225ec348898103fa1a3c10687750cb2181c02c861d28f21994304861f049225ec348898101da05b4347820d025a02241ba895f228e450c07d84cd1aa25cdc3a8960d20ee2b8ca3d8b208287050c1c58ac507222a520a1ca4d14920e3453040ed81da196402c808910ea050c0ed82df03fa10b617286591b1210c402a947927724c2c30e842d14961a4c2c1442d8cb23624a3c940320a6122c1728659261610cc99583e18142342ca9042df80b2076c10580ed011221d40a183e113aa0b7c1b7c42d06de0e141bc8ac686df2a5c1b78a98885b293c524836d14a10f8602c81db041603b40448875028619640fe82df125e293c528837114c10b7e16f905a83b703b404488750cb2076c113c2b1041e007400b8226856325ac1a182d483b70164076808910ea050c32c94790c3e0ac40ed868d03fa2d5c1ba837f2a421e5c3a4437f814202fc29784c1129e19f20edc05901da02240ed832d07022564528837f14990cb682d875f2ae60b7e5718aa105362a2a0edc08901da016443a81430cb219940ed41438cb251e430e860718f64d54be640ed8c0e016430e86590d221994304861f049225ec106820901120b7c1968d67155e050c8a3914301da5d940208d7e828700644a089630a5e2552076c2df00b218741968aaf0112359c106868f0c0e1964a3c86910cca182430f824912f626040fe82b1228e450cbb28aa304da0f845a181e101da050c5ac86bf0b0e319460f837718490cb616f86590c0e016430e94790d221994304861f049225ec4c081fd0d1e08341968015017e02e429887750ebd0cb602c8209041a181c30e865928f21a4433286090c3e09244bd898105621964a3c80f903ea07ac060852707da0cb216fc6590c0e016430e94790d221994304861f049225ec4c081fd0d1e083410487bf05be1d0420d842d01f203048e885f5228e4c2ca568c8d2f0d1d063328059041a1a3c303861d0cb251e434886090c3e09244bd898103b707f43df8ae3159e2b0c0ed8b2085bf3b2c5268a61148e293c194870505be0ddc3a0876c81db41dc58280ed18c626163e08c66930301b4bd2497b81ea35b46678c9d08e24b7208ec08f191204724bcc8ed20ee075c4a983cd95322a941e68a9692df23b44b7405b807611e402d8525214125d64ba8ae28e672c7c3998ac292eb2c7c3e48b2292df41dc4b4c1d712b32a64b438aa4927741dc5828bdd0bf521f64ed82a50a422d3a3d5ca5114c20e1c524475fa0ee1d765908b1f0f9e2b8a3a3d077160a1c6a349cc8113261b020c8c12d023206440c6877520da416c5828692865b16ec3168463065a14741a745438a865e8a345cc21182e0ddc61c4689969e0cb231fc803100e1eac8e445fba0da41c4a85906e889700949424375a5ce41b207dd06d06ea03ea1aec4b920d90d2626284c10a7d04ae926812b12725ed4360835d050d08a61f6931e83fb24e4ac38c7683b71d048c941098082281c35a97b281db2c1463240b3a946)) (q (ReplayFast.packedGroup 6 0xbee2ee8d230ba2411a17cc6590d9251e414986f501864a4c02c93632a42028432c86c928f20a4c37a8265299e0b0c17b82f3091e143c06842f78cb21b24a3c82930dea0994a678c1885bf11ac29d42db9366132a168ca0d0e76085a0eeca89052a077455242c987d24c7a163c96b223e091c893821f0d890a5e14b85cd0bae42ca14bd0b90ba242c210dca8b04362a82113caa115c60a5c55941d783ae11ccbd8421b852a2aca0f1c7110ba6595a07fc0ff1611076e58f8b230f822c820ebce7708e2429a07fcb230f862c8206ed30b2005030e24b849f090e122c02c82650cb20bac0eb81db02b6030c0af86c70d921a0c34385f7295632dca0e812910fa447c4b581f716ba0c8c1a183c1110e1f742db810d0a223fdc880904521be2fcc7cd40c380b2121c13286070cb251e4061878d0efa1a3465b9349003a1bdc28280d189be132a061c65928f201640ed815b025a0bac24b849f090e122c13286970c12034423580c310ea03741d08d890562086ca97924d2622284c2668527295a1d643d381e281bb127c02c81db02b6030c1328875092e034423586970c3a1824096848b090e075c17586070cb20f0406e911f12d60b540d7830b01fe0d2c16384cd044d0b1e32c947905d602f45c980150ea61c0206ec05905d609941e0849f03b6056c0618875092e034423586970c3a182432c9479025a121c2458607043654bc926801701ba13346468227844e0b440f1c2db161103761758a1317260d6498840c3892e0344235805904ca1a5c304865928f2076c0ad812d0916121c0eb82eb093e0a4ca6786f5045e493460d93112a5e0b0c50980170742107421284cd0a5a52b428a852706461d6446b80c301ba1aec0d6808303c60b243908337058e0b6e16d879325e616a4a4192be858f307c6128c0d058e0b7a164cb331852317c607833505921c9c16fc3d5043245aa0f1cbe317922f640f18be085b704342d490de83fb043484641e38f9a4512068c05904ca1a5c32c947905d62d3c0f1887503fa3624158952f002e118c16d8a13068a034419142db80b2099432c869703c621d40fe82b12a5e005c231851715de2c7c3218a8a83fb01640ed815b0916121c0eb82650d2e078c43a8b4f0c3a0bac3038659078207f44b582d513b645f416d8015014202bc2318465232e51a43ff85f685b7187424f848b0c0e196489189ab044e201c44386bd08be2ea2113c5f70ffe137c8cb41fd80b20bac13283c103b6056c245848703ae1a5c0f18875169e1964a3c821b2a5e005c23181fd0a4a03445ae851f100e221caca86c083fb0bac24f89ab0a2e52b41a783590a1646b20f1cb4f0cb251e424582650526533c37a822f183654bc00b846305861074344832301a24a020edc0590916121c0eb82eb04ca078c1e383c907be076c3648683295632dc1b3911f068607dc8d641db80b2099417581e3078e122c24381d70c0e196434b81db0c3a320492680a1232d078e02c82eb04ca1a3461141db8cb251e402c82eb04ca0bec1e4822700b2099417583c9078e0f7c17d8a5b045e107482681ad1c05075e1759603013e053cb67805326aa493429782f905ee14645e78689245e2ff45d74059a2e6016207dc4a32e465302076c03b048a46e400f92d3228d02269a2803b048a017c23181ff01aa590202cd23101da1b1c04480fb234e022407686c701f610dc8b880590fde1a04341868502be187430386591302076c4ef821b03c6075c17280b7086624341f286c50362311c99541b1928606c44a082951289075e10780bd003652b48a387571a661d443a382df03ae0e3c1b9837b1589076e8b8811905ca21cc219890d07ca04ac82d90770d62177c11a96df1c3104ae497897e823358fc08b40fb81121964094808900b203b408c812d0d021a0c34286c702be1874303898102da04ac17280b1015a02dc50680fb129a250c4b289630f9e075a07dc08901da057c3638a0d00b206dc303861d0d06260434086850c12196433291472656151c1b2930b12f21ec43d986390f3a1acca9085c909761314230846b01f6254c1e681db15ce0db456941db86f60e1c56340fba0da41c42fd80fb108a5024381890b11a60b6c26b84d525e633ec70c412b80b203b4341815f01121a0434286c70256006405091472a421d440ed412b8c0e016430e80ed0d06057c4c086810d0a19640958bb512b20d942499195129904ae02c80ed0d021a1436390770256006c409820f03bf55cc4b1412b811204640b681b700b203b434086830d0a1b1c0af861d0c0e19948a3812b002e083c4b5957306ca25e42b691f2825701640768683228e04640b681b7011204b434086850d8e1874303866506ca04ac1dc8c8d234104ae0af89790d6615b423284690a3624ea08cc05901da1a04363808902321ca43958e4b11da41a46578df719c654f4684411980b203b434086830d0a1b1c0af861d0112181c33289810256006405091472a421d5c3a881db141a04640db897883b758fcab9896e8257181c02c861d01da1a0c0af89810d021a143638089022e283408c812b06de1eac49c88ed130504ae34086c720ee25b434086c720ee23b4172815f26564c2c1f887f282333b2c3d58a6114a229dc52f4117817e14bc05c8b4f22fa083c00b926481db022407681170cb2362464d81db00b221d415881190746) (q (ReplayFast.packedGroup 6 0x6c20efc61d04ca181c32c82b10d36450c1d8827e82130b1c06180d125fe01641328cd5014a08f41138109045e51bc340822f0cb208a424981df05fa250c4a68317236641a44c989be858f016413280d119aa02940618659047a089c08482b5825208a4baf81de845f392c67541098c0e0422113c6070cb20c3c185830919d60424340822704531564673422789260bf44a1894d050e26fc83441098c3a1964079c95f2285034605280c300b2121c068945d021203cc0ee843907c646ca0eec343191d03ce08480d100b2029411e80c3144e121c13280f30d0e07740ef896b29550776186830905c2507420786b50d66504c2ce8e05035503ce052805904ca034411e80c3144e121c30386590d2e1e343be86f70a1a17041f680f305aa52aa079c0c3090e289c02c80a5047a034413286970f1a181c3be86f70a1a16fc152945d022e323c170917d283a14fc3bf80f3044e41a2084c059014a034411e80c3144e121c084975f03ba077e98585070b821fdc2df41dd84ca323c1709163283a1fdc4504117941a21f410b410980b20344052823d0186289c24382650c0e1a5c3c6877d0dee143415285c12f5e06541918c8f22fa5d8a079cb09163e1f4c57140d180b2029411e80c3144e121c06885bf0f5e5c02068c5070185029606180590c0e196414986c90dea51e406880a526c64a4ca90861d0a1a15648a1801900260b6a052c0c305261bd406886590d9251e402c82650c0e121c07986970dba1e343be86f70a1a0a94a67930b06464a2405284ca81e7122c06182930dea034432c86c928f20164a6780f3083a4c2cb478507251214d4152832302121ebc2da9521014a4a02084c41d0cb21b24a3c82a506461a342438b8701a6132ca9086fd07423602079d4cf0cb21b24a3c82930dea099411782f681a3016406186590d9251e414986f50c0e03cc9b192932a42187428685592286006406840f380b2030c14986f5299e121c32c86c928f2099430380f30d2e1b743c6877d0dee143415285c10646034c06840f381861964364947900b20a4c37a80f3083a533c243848b04ca08bc60d8507057a380446b40f385261bd4a67848709161964364947904ca0b0c17b81ff05e6034c06a85c081870424079805904ca030c66a81170bee107c20a823d03ae146c152824703ce08a20ebcb4f179e037208cc46b179e434a08bc0592b260424079805904ca030c66a8659047a045c34e877d076215cc0ee8216822f0164084823d01e609940618cd50c0e196430e8aaf022e1df434083b10ae651e46c482b1041e320435e86f7102a006c15a96a7098214fc1a28fb90871045e02c8265018633540798109047a19640eb8117228e2a8c175811903bb0d0c16341d783be042402c82650186500c66a80f30c3a2abc30f860906d21a8409683a1075e075c8a38aa3059207f414b879305f61444ba88df908d613345a78545068a45f42cf81dd0bbd0b265878acb0e36225a0ebc96303ae45144a341df8212016413280c319aa03cc11e8659082a107c0ef81170f720b1c114c2eb0231045e00c82eb022d077e0ad805883af205c4b2410981e6016406186070cb20a4c364936325262fac209841d0dea51e430e83b70762434c1bf86f681e7016413280c319aa196417c82d3045217dc07986990d3a04243be82c90ac61314152930707560e9c10b896b223e45f43a140f38452016413280c319aa17dc07982df01f24c1cb6587572e6d03ce30e805905f208a413280c319aa08f4b0786070cb2077c3be868101e651e48a386f7248a132426284c101e6075c577853508ba079699580bc83af17dc2358463002e07941a483bf041628344ba86bb0436075a1a4c3a7110e083c19bc98712e9077e30e805904ca030c66a82f905a6039c8a382eb0782221c1a588ec81cf039c40981de8453030c17c82d300b2099466a865904521a743c6877d05a20b242b184c5054a0d248be94aa85931964249801b174508a617c805904ca030c66a82d30452196416f82c90efa1a042b1924509921304316906905d6045c05e815b22fa07f41b542c980b2564c02c826501860be4169822905be335430f80b30c120cdc17583c10eae0b241b3433785d60f241e0812d02b61d5c44381ad0ac613142cd8eeb2202443479e8b7321d90b7e02c82650186335417c90690cb2124cb53801b129a250ca978989137d0b4e02c82650c0e196403691470252157c2b0823d18f65484be0423d84ca0b4c1838313048e54ba114c2f900b209940618cd50cb208a434c869d0f1a1df416882df228e158c26282a5069245f48ec84690d6647ac11e8ca30fa62c9a16fc01b089a08444b5940084530be402c82650186335432c82df0efa1a0443a94792e7654848a384c9248a493419b804104524cac988838a86df17542e6903c866f1a041328659066e2344184836d9bf6205219bc97528021aec4b5821b052e2c2216fc2df00b209940618cd505fa451c17583c10eae221c2b19737066e23b426089f0869728341dc83c106121d5c1b3433795e62bac3e88ad685bf0be402c8265018633542358bcf066e1df434088752a425cec8a384c5098211ac16f95470a790cde2358bcf0c3a016413280c319aa500c0af82fd228e0bac1e08757110e5484b9b88ed098246841dc42fd80361a7c4cb41e58776079410789870a81) (ReplayFast.packedGroup 6 0x16402d8911014a02dc02f849b0aca1964332836904ca58c466a80e6816f057c4af405f80b2016c4888013048a0064303878b00bd029602c805b1222004c12280190936181c149929317d61bd430e805f8ef6335a02dc0590cb203b402d805f014a0c1c188815f0862099465040a580b2181c32c80b70d8e4aa4a3c80a4816f0164076805b00be196421b8265194202c4054830f0b3e523a054c65900be10dcb18861d04ca32843c78607240202a4b0d859f036102c64f0896b0686449c15b405f89361964364825b16724a4ca3c8d89186a187421a823f0151016e07680591b9a199402d805f062a0c1c188831301ea1bd464e8de31a3e35240d78247046a05dc531405f80b2181c02f86c725521e1489980a58c3a029202fc05b01da01646e6849b0c0e196408b805f01624aec91a893f129a5204ac880b59f62060c80940b180b2045c02f860701da016c32c8119016248042aa849b0d2a266c08080b50082047205ac05901da016c08b8dcd00be181c0589201035a0bc402c80ed00b6045c08c8dcd00be181c32c80b1240215544cd810124521be405a83650a8e123c124849b0d2a199438f877510fa41b4838905b160a0dd498b84a306ba231445e8a0f116a02dc084879d0d66553c2d241098eea41dc1f9826d0d6a57ec2dd8108816f1ee40eb85330a42166a058cdcd0936586cb53923512ca253449f94811f62272c7d9813507060dc449e89471296283405880b7224a190208ccdcd00be126c303861d2402586cb539235127e25944a694811f660e0c1c38947041a250a08bc05b01da01642b286070cb219941b482652c621e3c30e81172402039cb0d4117861e0c6c394872b1c96091408c88ed004e358c7068df7287e3422073c22f12ca2534073820b128e1c1419382dc80b7016424d86590d924a4ca3c805a821b362440a40ed80b203b43c588f682131dd45828a8515822c3c56e8b0d06522292080c73705ce1c7a076c05f0c0e138a05ac0590cb258c402f849b25264aa430386990d3a045c0af92bb003601a4108896b280202d202fc31b00bd02a630383070676480413f961a814b48044af961a80bf196418f8e4b28f2523c364828680b7187424d86070cb20a4c5f586f50ef64aec9009521133600649664059814a4db4054805900be517405292a704ca0da432c86650d4217dc079805b03ba0f74a5582410556278421c8b9707960f7c1f28a9d14de2b2c3628b0f0e8a0d4c44a889110da24cc12a82530f4a0bb42cd817d08b23dac7b480d188da2baa02dc0a508f2016402f945d015203cc2fb80a501a2090401d805b04ca4d2412286072a86118c080869701da1ad4090906880b7016c05241018f1a1df408a40ed8d2e1acc16c40a9a4660292044c03b2521017e052936d00be0294044805904ca335432c85f701da0344120820b048607fc21c831107be0f946c48681078e187401d82450cb211e423185052a421d648ae80a9015e5c32079c1fd05f60dbca38903e81e303c47c7903502e63f9a078cd931eae05dc7a540ed80b209940448cd500be17dc052803b01a2082c0ff957301e203cc0768019246a461449f894d12c6070c3e9810d208903ce3be8359078103c6078823b04860402078c15f12be46e2068c8990149017e052936d00b2022405280d101e2340c01d824502361054079815f00be08ec080c03b048a11e406e405f882a0994b66847900bd03ce132865906da1a6a078c0a5281e03ca02fc03b048a2d3c078805e81e70164132808919aa029430e803b048a0994303847902065c3423182eb02b629ecae991e081a3090ca16824305c2107c080834e8187318c4c28c648113029402c8089007628ac3468487048a196423c8b4f01ba118c28295210f625aca044c0a506120c2c01d8a2b0916091423c8088814b016405280f30186034428382a5048e52aa068c05901e6034405280c304ca0c2c64782e122fa5074944975281e7034405280c300b209940848cd5047a03cc0ef8681025217ac4b8843906360f8c28382290b8d04a61328cd50cb20c3c20f83430452124c4de81b081e7016406180a50212564c11e826519aa187430f80d10c0e196409483b901e61a04113846b0bd6141c1528247045e451c2d7822911da358c6718df71bb22dcc6ff422f928625344a080e7053641a2113c65900b2099406180a5021208f40948b4f179e091c1148493003654ba094c22f04ca335432c830f06160c2417082290926006c4a1894d050e083c4df89db20d2258c409868112bd042606880a50186196424386830212362409485eb08721f9c33c41298cb20164052823d05620344061826505c258fca9791a1002e4a22084c6830d1a121c30e80c30212141ca2c8059014a08f432c80c3044e0a94123826507721d7483481290435089e1f687b30b8d04a615294790646235c69586bb1029042605280590d1a099417083c106121964341861d01a2030c303850723be465c40a8bfd0a661d7458f8b210df61cca068c0a50186016413286070cb2034408486990d3a057c3c6877d044e04a437b42278a1a15642e084930b7e004c3fb410980b209940688cd5014a030c11e810903be089c15a843906360f8c11491b2856b016406180a501a208f408481df044e196415a42278d0208bc97f82650cb20c3c20f834313d208a42e184930d6e)))) (q (q (ReplayFast.packedGroup 6 0x50c073823101aa4fdc45f882b1ce65c144c1812a81cf085c08480e68287460c44f83e924a504ae8d48f04822b423405990770c1246ec3a6874b2e0a260c17b82e72bbe008c739405b81fe096c21195230166006400d908d00b652ac11880d527ee2304739882500a2037cbb140d59e863ebc8798eb1004a54fa02dc77d0c12096c211952300b64fdc46088251ce6056c175930701aa249415d820f07ce49f202dcf43222a444402d90f281ff096c00d8019119203fc1d1842302564f9c08a86d905a904ae00c80ff0846096c00d91bb0e96108c36c83a311920b5408ac1e703c2049c5508b2314ba29cc567837916fe042c3cf8fe081ff096c00d8019119202844ba40e78576509c57640d585d64c1c05c80c12dda0d9c261831b2a41029607c89268143261cb8888d080bf18bc122811508d1016602c8ab304e23dd202ccd911e8644547d7911121e6383c69f8eb080ab2a2c5718299156500de24d848d0aaa154ca908694803323dc8b99233003607fc02c805f00aa096c8b888cd234e015412d805903fe45c46b3801b00be083494d863701f2006429381e7018100660ff805900364de402f805504b645c41068d672536028430f86370c1203e4b7689d10cfe1a441018019002a116c05e852f099a07642cd82de803341dc6b3801b2536187430b917126f211a428286f7014a00642498757006d02968ae801f138e1d62050d6490bbd015600d81ff00b2017c34b86090c3e01545e780a10462082c0528d091bee376413f8cae814b4de416a81e703d24462050c30f063610cc18f801b05220af202ac6970c2e01640ff801b00aa45c4abb841701a9015600d81ff00b24de402a8d672bf2086c834905b01fe04ac439814280ab01642148417261655dc34b861d0c2e414c00d937903fe0294102805513d6028496d91c4814b01642148417261655dc34b8617003658fc15e942711ae142c112405f941a2abc372861d0d2e096c02f8d6722e218bc98b828e80b307fc02c87290e5631d46848ce31bfe37dc7069077094e05042e5880b23aa009426692a11bb10166919805880bf022439d84790dca2844aa1405980be096c0ff8059040e25ac88f80a50ebe1dd42048c76814b006c12d896b0f76092433289db0152088c02285bb0149016602f81ff00b2233412d8249003619945069317064a02a405287bb0f6a0c2437183b8814b283407380a4815302a495240a5941a41dc3ba80b3014a14e40f981f503220eb2073cb0901ce0a5a02cc05f003607fc348867f0c2e083416e875f00b21dd454582f9062e18bcb2442f9af7e124a16ec05f041a187430f81ff003619941dc830d06121eec2048309069a25cc63b81f30eea14cc1ba80a480bf0be434b861d03fe0cb402f873b04161d744b4405f8d2e07fc17c832d0c3a185c00d82fb0eba017c1f582dc85f70be400d90690516086a16ec3b905ba0c2c5a942f98d2e187430b861f03fe006cabb9523058608c411f873b0416035418c82f918ea469415f42f98d2e1824829907701662ed41c083e924a6423417392f31c4e09fc76442f79b320b9c01192f32bea3d0a173cf9521da439c98e8fec85bf43b46fc8f3c851f11a4290846481ff079c07f41ff84ca414c0ff828f0936058c3f5428f84ca1a5c122803b0e560c7c18d861d0c2e006c8f78101051e0b9c16e41ff84ca1a5c30e81ff1942058c4d092db09860994829849b02c6164465084911342006c29384e12b5507fe13286970c3a185c00d81ff09224b6c8f7828b05be107c20a930b05ce2844495912283ff006c132869723de0b7c20a828b083e4c2c9bc869b0916187430b905305ce07fc508912308d211942dd84c70a461bdc3ac83a106b604840f642e780364de4132821b20d203fc0f4892685bf47bc13286970c3a185c00d82df062e18bc14582e72f0225aa173c2dd253a4c1a16fc2650d2e187430b801b0f760a2c16e820b02b60f2216ec21b20d231d414b83b916120c2c28e85330c3503560ff823f14220bcc06a88d685b717a428142d9811e078416acb09163e1f1c59142d38aca5ee2164c06f2dbd0b1e2379494856f17bc67442b580de27e2158c1451b0907eeb1b81fa855751ac693429bad1a370a143c72f23c109fe2378b5482bf0c4c0af42558c2e5722121c06d2e9108f62548466847712ac2cc422f89364aea089c727022508a60328bd4844f185467f41fd8bd63ed20fdc1690b6507962388ab083bf11b481541dd894a58920dece4b119506d63df86ec836301943b5415f863a06f2094c31f06360a1c9634121a4de06d2050c0a109be079208ed07114a641b208dc549004a172c08cc1412509045e26f8a0082131bc44eb4101861e0c7c12340cf893e497a01bd64914f900d601a808f191201ac1868321019e49bc0fd803681db283416c40e7960a100c05b8c39110e1f0c61d40b788061a2a058c72b0ea21bdc26284c10a8102a629692a0814b2bcc55f8af515ae1cfc3e2919280bf28345578bb480b70094b0c4059929a25941c18946803748c433289a9016e016402d8911014a004c122801b0032181c32c805f0152271c37e8cd70c3a4aa45d2843710e210ca054c9110026091424d865904ca58c466a81df243a02c405440b780b2016c24d84e901ce016402d8911016e017c009824500323734303865919ae1bf41d6882081cf) (q (ReplayFast.packedGroup 6 0x4aa107c4050d15049e2e887bf024d04ae24d87bf0f3e006c0954191894617447788ec7096e4ebc0be88c7004e219c0c88f19080a4f240e9812d0262037ca468edd246a5bec04f81ffa65602e20c8ccdf032105aebb3816b04d24f6c5d341e784c24f720dfc437290230b2093cc67014a1eec94e93790f6a232420283fb07e2309439e8bfb177a05dc0df83551662224c292853111aa316c4858c588237128c2e88019003600dc08d81e703fe08140128db3204a12dc40588bf027620ac82d8127294d07fe04185d1003608140ff41e980821e7c25185d103d107fe01284a3202e050c405813b025e55f47f09773058d079e08d80370946174400d81e7215e1e7c0ff41e78946174400c801b1a3a079c102c79f094617440ffc041096e07a645e81032a3e22d41368625012616b423441e7a07237547488021101604ec864819184be07ea08dc0370032046c0c8879f0936128c2e887bf003612dc45f882b294e0924095414384be009425b880b117e04b445581428323006401b811b0f3e17443df801b03223de480d8b0903c305f491f41918946174400c8191201a12dc45e88c7226222d443381e11f0604ec9e4816f214a03c20f0d5b7288e5e7cb618e7e83231e7c24d87bf0036097c095ca231645046e25185d1003604ac012811b1f0236cc812880b180e04ec12481fb20b5046e01284a30ba2006c80b84b7101622fc45e812d027604bc41588ab2262529c12481431f123f84adb96010235050e6ba957f174d04ae25190391f26375425b93af02fa206c000813b180e4324093c24903f5046e71d8e8700bf5e7c09d93fc806f00643df85f70ba22c2200cc037210e0064aaa80370032006c08d812700be41c420187bf05262b8c6b3944c80bf00dc08d805f14663c3202fc03700be046c9e68efe824f264477f411b806e006400d811b20e2049c201824b20fa04aca534127a0e241f484c81271cda3474831412788de4fdc45f8fc5105604d48d4411b9f76017e01b90870032017c0a380371dfe00dc83e812720e2423c012811b094a0152093d6d300bf00dc843801b003200dc093805f14663bfa02fd07100de2dfc02f8403049601dc095c831141e58e4151405fa0e2017c84c908f094a009402a405f80de2dfc83890ab21c234743b2805e824f00dc4c88eff003200dc093811b04ca04ac2eb908e82571294012950d101622fc09688ab246e11ac23795c11cd9049e8708fe7026e056c52e411b8036426205bc8c9016e083434a410380821744254879f118a22f4a8f8909116a1894427846909065e5201bc0190f7e006c081961d006d040e3dd958b283103fe1c883850fa900de08480ff0032006c01b84a30ba2040c08d91731e05046e25b88bf105659b4a534103a192100c8b98f23049612dc45f88c51056283c7c382a71b063a4201bc9910946174433280f500364204081849b0f1e058c08c8cdf006d04663c784b7117e20aca53824908da3782081c01b0032174425190811322046479a811b1c4a5704081846b19da22fc45593928237045467d411982324dbc7384119896e22fc41594a704920094405812d096e22fc455846f246d03fe00d80ff2115042e237891c81ff006407f810b0036420408c801b20cd046621e849b0946174400c808300364f3408c95b904b6008c2378ced117e22f445584470c121a64453864d13b23b7208cc0191a3a006c738802509361efc23794cb123a22fc4608249115620946f08a23205a1e2c30482d1257a0b644ba410b8036420408590bd20b604648b98f1082331d9408d410b8106042c51995b908de008c25185d11e6a3c643b288df099a52244d78edc8217347425185d11ce2532c45f882b20ea46a201bc0370fd503fe00c8991003603fc0858f1102324dbc73e4119804a128c23781152529042e4c880830f7e006c12f842328860b0cac5846d19da22fc455810b2b72008c22381158c125dba085c7bf205a182419b869681ff1bd400d90af1cc2104200cc0ff0f7e35dc00c41098036422a07fc7bf0cca03d400c40a985162aca052cc6726f230b202dc2b31f0d01663b2811880ab175cbbb4019a2e648cc02d801900aa1e3c0ae85f1154e03e4172877280ab016c00c80a504ca1a3ca11801b0516232402c811512ea1c2c4c38a0d0f2a01543a68b5b20b5029602d801b0516006446480a50c3e125c95080a92c1e1c5427282d525b241a4080821a814b016c00d828b0032232402c80a50db203fcbb7810881ff006c46480a507461b6416a81e703c2567416a81e103ce03fc5678a5d14e6082c085821b1f7902964ba898711a2283410d8309014a416c44f8542822b1b64084d17111990166145906900b2423207fc1b705aa079c0f081e913ca2c7c5618a731486031419540e78292049a050c021004a3a2202fc5d701424a1423e805e814300840128e7f1b624bc4748405f8bae202a02dc01900b61e2c3bd849b04b6006c05086990cb6039c11c805f002a1e8a073d2c50f45028630b80a081ab30ac62787c918a502863c585f101f213ac8ac84e280b7508c02d80ff04b6006405080e725be423405086d904b6006c46480b3021208c46fe80d5156625744b08b23094a4fdc35288bd111242542a4909a82133f7c57640e7803646ec3758115082e10a4b5840a1a0ee096c00d9523014202cc846811527ce) (ReplayFast.packedGroup 6 0x4ec039882f10c606f20e6c4050bba3c7c8758c7d118e219c0dec1cd286d049e14986f51a2e35d4afb81270cba196c143872d2cea11820a1c109018600dc00c801b1dda414481a8025094a06e4096809f2df6182494a846f260a396a093c2930dea097c093410981860a4c37a80370032006c084814320e206f484c81fb027604c476c41fb9dfe076e0128ad4837b10142ee8f1f21d62c7456a8c7d0042231c74688671a3a03c4a1b41438186097c0a1812d09d62e9a0a1c01b006e030c00c82930dea042412f81bd03b612942ee81431dfd0786237929483b735d430494931e7506f66e881fa82133bb482890351aaa3ec425281090b92048c8388135037350bc0b5c82b025722fcaf8412389361e3c12f8d1720a651b2084c025028656c440540c380321efc05bc5f701e62c22052c019006e404a02fc46d188500de00c87bf006e030c052805f0212046c21b87bf290241b424d801b27ba422c3cf80b720bd046e3c78e1b02d61ca40de41098236017c052849b018600dc00c87bf0036048c3cf8109025641b421b9481037202dc0ed8f08816f1efc05b41dba0da04ec3df9481086e126c00d81db253a5b44464820c83b71efc21b815116f506e624d87bf0036288c61d412b8f1e57dca578529025609240de8efb1e3a06e20dec7bf061e0c6c395843918e904aea5795f70f7e14a478e878f0936006c511812722de31d2084c0370032030c052805f0236048c77d84a90f3e417c0848fc28247006c0918f2c816f2ba494e96d1016d048e00d90b702463fd42058def1bda1efc09582492c8e06e6afb93db110104ae20587bf024e41b421b824b17dd049e24d878f2bee055c65086971bae1c6496d4123ac4e285427e41098baa589c2a781772bd6217a02fc0a503ce029400c80370186046c02f81230212126c4084123821241b420285d5122a048c1248ca91df600943ef80788247042448a801b20da048c254879f080a126c2ea87bf144606e40938ed50a9e05dc2d5812b11ce534c4268b7b17ea0e542c2837b1879049e3df84a90f3e04248368405087a175400d80631f86126c5118177024e04ac32694d30d3616145bd41b98036288c61994d3177e05dc7e1405f806e030c052811b003204248368efb00be3daa095c49b14462edc59f85850d362f0c3aa837b1771048e20285d51e5a04eca17882f10c650dc0b78177214a3fd2084cd751a2e196c32e864d09361efc00d825f14460a4c37a85d502121e7c2548123025628dc21e81271a4207ea095d5f72cea0a1c5fe41278a9e05dc65e41238f7e006c14986f502121e7c68b865b0cba126c12f8a23024657dcb3a8bcf1335048e41a81ad1781042612f801b1bde07ea052c0c30baa00643df85f7014a06fc061803700321efc2fb812304c21efc00d849f14461754b5d81088247046c0618037014a41b420280190f7e17dc2ea801b037a175400d90f91e5a152409f87650895029601b80c300321efc2fb812b0036076c091879f0baa0294205905e8247175400d90f9216e1524ac98f2d027a049ca24875b105e218cb13975916ee3fd40b780df029e027cb6781b902460e7c82941db8baa1efc85390dd081606f63cf80a4825700643df85f70186175401b801b04be04ac3cf90f921ba06f4ac98f2c837b15243cf85d5004a04f45cc81bd1f32347474d93d3250a20bc3e28863029e07440bb8ff4837b2fcc0a78ff482571efc0528c6707ea2324ac58bfb192a0aea093c02529dd046e01b907881870064807803780321efc00d806102360a4c061812b081600dc3cf81270bee06f40ed84372b4230ea0edd76702d65b44187831b087230ea0dec5f70526006c4ee843718764a74a5d8bbb2bfe31ba01bc11b0256102c0618293003201843df81bd006e392c0b59646837b046c095840b01860a4c2e880190f7e006c58485f713ba10dc0de8bbb253206b20dec17702fa4a647a7412b8ba206f409581bd0f3e0064061811b0ba201843df801b03b607842fb89dd0436100c7aa8271126a395423c950d118a22f448488b50479086e14984371876562c60482711ea1078624f87bf014a319cac18403144609c41348f5483b70a4c00c87bf00363d5c6a282712b0617dc0b584371ae230ecac58c08837b006400d90168187046c1498019003600dc0f0840b03b606f442c81e90185046624d8025294e50bc124812d0d2e414cac040c390b222fc41582930816076c25185d10036046406197b30036032a061c7bf014a06fc616879d0f1e52bc0618edd068e05dc21c83e317790466a5381192cd906f600c811b052600dc00d81e10816076c03081bd041f07a442c41bd80d6126c7918dd510b2231c43396271fd6155c0a881bd09ee124a0edc5d10f7e006c5848ae313c210dc9bc8c010f1e076c5918a730a3a168c58041e1894617440f0820f043604ac778421ba86a06ea107c5d1025640e20f0c4a30ba21efc0f084b7117e20ac0dd8ef11d6a1e7c1388b232b162aca0f0cee71eae40e41768271076a5432095c1e92a19046e00c811b006e04ac0f0900909361efc00d906713ba1e7c82d8437290230ec94e96d11192288c106c695041a083a0f0c7bf00363c44771879f024e081477181e11d7104ae01b849b11e6046c0958205042f006c781412b806e079c0954191a27a13fa095c0370236006400d819104b6))) (q (ReplayFast.packedGroup 6 0x567a16cc837011507ee0fd900e85a32c848d887132cc1088e2368aee814348c40508091044601745a58efd0b96545c45f88ab05a2128c0f2846d29323844ba78e1485a3172c2518b090bea0794713422380923be404880a10092093c2518223143a3a2a111c4a30b962f5c0108e66828f051c11440a1a462028210fc5f505a1028602480910142087c11182d905ba3874aea8ebe85bb0b64b1d95b285b33c6c7448f8b20620b5625581288143012405042d1828a07b2050c21f05a2093c05094f3154220b4456826b01f239a40ad911d2876437a168ce1d1d7e575478d4223a1ae3a54aea8f96843f017478d8e89049e25f2024cd250091043623a94e122421c6426e8069093218640864049a44a48c402441d38076118c5ef8505043d04a6010978a80930124094822303a6024483984a3096e22fc41582d11e663a841258f8685a341ccab58f00856711d42fa8c428447074c09480490122088c14884a3096e22fc45e882b22620acc2778053035a106453991a91b2638e2159ceef1c4656dc7624291852217d458442919e823abca9e8fac8447074c02480910252128c25b88bd08ea22d4aa98aef0a9211cc75041d38252012404885cb2121000e00180071a9d051e35685a122a5012669281d3028e01240948091244a0acc11141d3849e012401d847724e649940e94147a5460126094809100920a440a3821b1c4d051e4ae8961094611d410d8e150ba6216458488bf117a17bc45a8e1f0a92051ca2b95531c4a1934708817d16c90ace2e992be853300845eb4291812204a4024847515de11d412784a313fa11cc14384b7117e20ac03b89c50522396452096be8523093c251828fab863942143c5cb2ed501260248f05009204a40488e7309460084239951a84ff2ff468880928093024409484750bea06dc21f8b0915de172c07c84ef1486115457c82f5119e20644248b6f01c22b0c024820b151509a62398e34844b17cc0b18427032e4b24a4f4223a81e2c220a1c4750bea263427780f9169e12242a291e70e720372094d0891a4a050a086c1290dee470c3d38749021a200a058ce4b264a02c20a1c1431cd211d406d823515422bbc5458209162618cc31e8b1b163e088c4ed421f8ef23fe2106c1412a4a34620cbc5f30f124832073c18f06ae039a0a1d2a3028502c60208bfd1556323428985190bfa02c45a44143841a050c27791670932065c6618e68841b050c101c499237a459c104924083f705f4aab41438122050c0fd84ef1c3a08d4545847508aa082406d8aa083f713bc912824f154211d422a820304122a2c0fd82351cae3a54719884b2add07ee4af8bfd0082248c644850b2412007a0a1c1fb1dd2024490c8f270b9e08340a19272841b036c0e941fb89de093c0e9c47708aa49041048aa0832f082422b41478c9e25849a140db849e3bea048d063210e0894134809121d20834753409184d2089404881d301b641f473695d51edd036e02e814703f6374474694131246361c7f390e1046a064c0cb907102722a2c52e821f03b2036c19e8b5a83a709a411281d3210d09a6843822508ea2bbc2398e6c847b470c5d84225a46602460489096841b01740118b351f4902460489087041a404c112907d047a127403f8249280e39b211ed07d08da2bbc30883932bbe12e45848023117e14d4299851b1d3e22ac5218b1f160258442c04225841a421c0d7907c841b349404841438a562c22048d097210e02440a181d3841a3c7c0e992871c4108361278b4b1d1a54f450f96391f1d050e048908702863c7c0d7c46d08f22bba0a1d08701222d2c83e4091a10e050c0488225035e11d457784731c6e4ed475441af849e11d4a098aab03fe26ec72d8ea909ce1294ae18e9e8123421c0a18225049e02440d7847515de11cc71b84a72b860832112ce21043711d4ad74091a10e050c04881ff08ea270c106c9fd1d3d07fe127823508e6287c99d92c28123421c0308143049e2a840488b0903fe3aac23a804112462ff464485132c0a147428f826b08aa1084104932683ff5e3c85141af9eba54f472d4143a10e48640ff820d248208c477f824f02860f4c82881af2215083623d8aab09de279caeb889883ff421c90c803b08f601845a78463179e141493996ef281e149428c8b09242e279c0798489248e1e9c6c4880483f7020c02e950483cf47c483841d39e3e017476141cd829a027c9bb41bf84e20442058c7490a261ff43a780b1092506f62f7971a835f093c0a184a72b85050e7ce8fa71eba3b0c25295c28237193c13884ad150e0f4c31a86aa806b3f2c03f937b26d600d40d74109804a093cb3194f2814b1e643029226806f508c00cc037210e1efc00c80c30212050c052811b2c95050e05280c3021200643df85f70bba1efcac981be818700dc84380370286006c84c80c320e241f477f81198276076a061c01b006e050c84c80c30f1e06f463e88bf105622ac08c8efe837b00dc83e41438032042401b801b1dda4144810903505da12949d541098186079c08441278c125612084c037210e030c01b801b021201b40a185dd024e41c420281cd037a07ec096813b013e5bec852816f0c12129483884050bba31f4463886703a6037c0f08e21007607fa0f0c02303c107ee01b81430036030c084812720e207342ee840503f606f68388f3b004a) (q (ReplayFast.packedGroup 6 0x4a8c37a8063084e128c2fa84792d2a074c97290af215215242e581ae81c303e4b4b40db805e417a02fc02f0122017c07080db20be48942518f071cea463450e40e181b648649b78f0701b6416c7bc8089008e159465f40db81d6036c08f8ee320b63c2c09f80e120b5047e82d80d3203e5c0c8fa40eba0be1bd4251905b023e33147858f070a921da42e584b72a1622fc09687e522ca15d4266924901d6102498d9354823f128c82d918d01a628749198e78823711bc90940e18ed2542a06dd05b21623c2480e8549231a173c106405f805e024402f905e81a74634050c5490b96083202fcef509464b92024c76902822df2017c04900be41fc050916d00be0284024809101c2046c0178f2505ee3b9a017c0910092028402f80e10236036c4af84a3049e2a840208923005e2d7406680d901a62ff423596ad025a007c10080b8805f0244024805f005e038408d82990142036ca0989230082093c725818700c2128c08f944d03ee27aa08fc19d023e4d0214cc4a320760a64749411f85c22b0c0ab8aa106d225844af895d0aca1e242108b2107862b8c4e68705023e206488b892d15161dbc39f86530a9a2c8c44586bb13ea2c6c31a86708533174c14c40db81b6061a0d7ca251809046e02f80a10092046c0d741d5ab76428a08dc225210503c6484811a806b4d5416f402f81c2028417c807d00c2127401a80a105f255b403e80e10122017c024802f201a174c42c88c710ce41ac9db8fc0805f038405082f900fa018424e809100be01242ab815527de092401790830bde07541458c73181900be03085c90ba6164481d8d411eae1d6c0ea802e81b703c40ab855701b50be60d7910f014108860978b1d1fb106be024805f030f08848c840f1835a03c453940e18092017c83c4089a9b220a4a3a405f80ba017c7b8808900be06bcbde8e6e80ff008c197405f8112017405080490122038424e805f030e0be49b5807f035a092453994071c5605dc71442f982c22e6c1249407297d017e070805d014201f40c3805f1ec655b4b25405f830e022407080a10122017417c85d30bde11e402f42f980fa3d420c3c1870122028404480e100fa128c63c9018830f0244050808901c201f42f784a30c2211b40c39509117e22f400088ab2262110c04384cd06c6364a070c0890122017405080e1035e0bf418382f91d910c1e048808901c206bc17e80a1060e389c7798029275d0c1e2f78b090ba6575470a42fd8946093c0128bd700e2174c72842f99d6a0bde2e99652835f06bc04440e18112024425180e105ee3c1412780711ce50bde02e80a105bb5a842f9815d11ee13ac07c91890fda14fc0f6841b2b2d0386050910f01c20222084c001255d0386487847904d611b45fc40db84464292044d089014248c4044916d00ba38cc0118ebf049e01d441688ad01c10226050916d01b602440449231201e05f40844223a6aa488cb0141098212016c7344209a42a4d54b2181b283ab00ec2f78bdf048a1632044c08900ba0b747b54109abaa3872070d11d1c650226846808900ba3daa044c0a100fa3bec04485f3049e04240708c030412184463040e1836e15942f088f111ea24640704109a93e1334308844881c3093c118802529e620c450782a104de0a9c40789f507a641b41fe861122a204243288cc10c4e1912050c0490122028407090e321e2436c0ea82231f22010417b90371d1e172c2518235225611cc45f88c1118e4f548b2882510ce3c8402880df05f23fa40bb95db2c5e41cc17dc4cd2ac10be6b01814d20e64ba409f8b5085ef436c168c5f50b962c22111d0db03aa3a3c0148223206e0a46239943e8447436c87185cb03aa379c2fa8e8f1ba608d48958bd9117a447c4b59131081253047f441d5a1b607547c890db08f2438c2e584a30a9212dc0fdd3a11179075687185cb09461524919903702fa0a4487784b705ee22f2070c0a121220174050809103f6128c2e580e105a2088c71c8f5f08de532c9ea88bf118e3b14455886729fa1334b2d9073027e10049db81d527d63d32111c5cb05f205f4a12846d04462c245b991b50a6a149cb048e2285f35ef472e42d1835e07ea148d23d2a19038604881fb0b96128c02e80a124660a440708e391f5a11bca6588bf118222ac41285f529fa13340ac80f92c1255847a6907302722e62070c0e10b963abc011846f2f122cf49e78445200e037c266960881c317d42e584a32f7a06dc236818700be22fc455961101f22cc407088411092462c48f833918c614b42908c5918b6133c06384fe8523017404885cb052107ee84480a180920b4483d82d103f60124050809105f60be42519517117e0bf4460882522ca172c8358e67201a11cc11a805101be5584b0184cd2c5e3f0217ec24d0506403217dc1fb05a202442e58049161217d484142f985f24dbc7b442f9aa2e22f42a485cb094608a4806908102fa0bdea0d864d16c90b460fd809100ba0b4417b8f6d094631e480842f785a207ec04884a32466537a168c1fb0122028402e804905a2596c251891320163d9c17ac4a318f10b462e58b091b0e17d47f282d085cf1e6c59042dfa622580a0fdc04920f201747b581fb05bb575473441fb809241e4842805d0142024491981fb2cb641b20fdc24d0ed207ec7ac94ff027e1004aab88e102de20d444e839706a2) (ReplayFast.packedGroup 6 0xd4e11896aa846f34941a982371b220d647788d5d0653008401484a708e60ca49564359894e571478142758a0e17a429d42379a4a0d4c1ac835b004200a42538473255a51cca9d88bd067e08dc1199131010e0f64062827486b7129cae243599dc211cc9df816f0bb2159423984752b5e2bac36585f70a0e498c35985c7090e26321a9cd2506a50d561288eb686a73d4418a8eb6869f508c7d5434d88ea3ea4890834ba4c6011494d434788ea5384890849900d2498c6998d06868b3d3c00d8f4c866f3d7c00d8f60865f157499a41cf839e399a148c33917f9073e0e792670522073cb9c832f066e403219cc0410a16141c5ae4337a6a63f04928907e865f40340e79739068a3da2148c2911ccd0c96118969c8523073c1928291065e0d1c19b90391f260ce44948fea86730ce481c433780363e4481b833727863fa219bc01b0aba0cdc7c84347839e0c941978291068e0d2c33282590aba01a404f814d242a47949aa924d033e0d8437186f1235a188c965434b84b20d260a9807a868f3da48068345a7863f0219cc55d1f260cde23993bf02de4f5a197c291064a42049e58f691b0e0964479807b091204b47e0906b0a9611cca39930304da280c8414291864a499c83e8f6900520a44806432ba8ae22fa193c01b20fd0c66aa5941328be1b8421d89bb0421073e0e786f51df2399c18a8319064e0cac196c14106250cae25280211b723e0c6db8375005227cc194d53b063f0cfcabd88bc86330c9c18f801b0c760c647c3431fa192050418f4327862a0c943508e4b064e403407bc25b008210447fe9413085208fc07b82e513760d3cbe18aaa864f129431d8a1c864b552c840431fa3520c6641588bf255a3da213fd3f508d609fa0e7c3191df1069e4638867117e21348b281332c5e54040e784cd034d0c667338319062b0c549e943199df20c6480696d31cce0c7c4f988bf1056220c7e0431f82b6420400d96c104620084239953f1ed10c66806831784ae47bc2119555260e1d34ac49412862b20ac93b4313901246a2111c2232d9d02de14c80b6862333c4138890310f6478a184c55d19f90c1e3b48831105e27d48a58ca723e10bf63b1876521750be6b498d5305ef12947c040918946024217ac24b23ed0bbe1278448815702aca6342e7894e545c2a4822911790b7e12780f100e90b762e58efe85a3243c9a88f0085331b5c00d86d48477175c2e89108844b129c2518ec2836b361c3df81b505cd081e30895de8407107c20a832283cb04dca5a80052ef903c6078883083b344e49ff81d90b1233920e9c48d035f0b6c8e1418785de16c2048c4a72de900ee0c1802f9036545a001c003005e0244058803b244a02440178003016200ec0c39023025206bc73d403b830e408c85d8d25216a08b485681291cf600ec7ea819788da537201dc03b113203f40a692e8830f01f485d92331a4a03ae73d90b50b96128c11690ad2f1211bca6580231faa034645f93cf1156037cb4c94fc81630244017800320d202c481180eb01a239ec9128129a16a174c11681872159034685a90230ba6486485685ef08f20342075c02f000642d478780b1204602442e984a3217615249188e7b27a64f54094882908d64e847bf40b1800600bc83480b1244a08b404182dc816302440179069000602c485a90bb0b964a8c73d90b508ea17d42398aea816342d485d85cb036e3c3c6d68daf045a42b407c85f5246639ec23794251da6536a001c0031a4a00bc00180eb016245b485440b1812200bc00180b101d6417c0e9805d032e0174048802f000602c4075905f03a606bc0f2420189f6036a0f2c2f51ef5074e80f901b094606bc9058e52835f059c07e889927ba081c53240eb805e5394048802f000602c482f80eb2cb6416a0cbc4a305ea482c71740eb8ed203ac7a9810d827e542a075c7690b96128c2a480eb29fe23648a59131116a230c984977f2b52009c27d846b08c503ae032901b087a301481280eb03ca394a075d01b08f22f7c236861118a21c4c62440db80765e0a018c4ab0b9e1524a7f803111b2193ca0d403182fa1524a7f813f11b2238c89888b52836219c9848179011616ac32981d10062507c1ed83fe8163000c01790690122036c24c905f094601a437a85f5040603ac91284751cf24484a7084ed01623dec032802908e6065c25a8a0b04760434b2c40eba0be1bd42e580eb032f11cc15940eb88ea53840348499224213b405882031c5e01942e585490bea06bc0868e7c81b748cc048802f0006036c075807d215103ae82f84a32bb9036e048802f2466417482f85cb094607947314003805e000c77a405faf6e3ae2001c0eb0122036c02f802f20d248c4001418782fa5092001c1bd030e065c23a80032b5e39e20cbc4752b5e394a0c3c1970946000c0c34197a036407c729802508de047a001c13d0ba6128cae1880b2a1619ac00140eb8122036c02f802f20d20894075822505a23c2a075c02f01d6024406d84a3032e39e42b88a1c832f0b448344187a5ca42a208fc6112c3103ae04880db00be00bc37a906901d6047c90c93a908ee3c2c75c85490b96019466284270bea074c5128c051e21047e07586f51e0e017475c80650076331421385f508f2074c788864f023e527c6468196823f3c1c21e8f0b08da5cc2075c0eb032e527c01d8c8c81d7))))) (q (q (q (ReplayFast.packedGroup 6 0x502c3c383c480931e1c0244315a44a3bf2166cd931655023627a8dbe805f00bc0468e6283af068c2ae80930b8e09b4a8c408d811a00bc82e4143828a03e416681ed03d617d443996ec811b00bc0eb82e308ea2ff42858a090082392c37a84ef011a504c4918c89268253a48d0408d8082281c07c948b09de11d45348bfd0a162aac504801b1c961bd49a086b50006050c2eb808d20b61d9418a41a7834e12e211ed203248e13e411e928c86ab3c440f48f0c869f41a43b08537026e3f521a6c13f02723ec21a5c0cb08d10a4623a8290862b15943f2879b18ca54745d642e388ea0b8a159d3292981075e0178d2503ae0d2c77a82b3062a3d4a159c4a72b8a1a8469c82b286973bd40eb81cf2b8a402217bceb91d9e086e9e094c083af075c35081b71dea3d946b282b283af508c368821a839f129c17b40498d9a4b82017c1cf009200bc0eb432d90562134b2a93d0805f552c01741fb9c46062470a41d7839e0124113802fab9e00ba050d2470c42471a01dc47503ad00be37a802f007607ec71680a1063d07ee37a802f0076385c71680871cda545c45e970f1c82028664996908077064c01d80a11c3238c48398e55094e5b1cae140a19c2e39bc518825108fe0a3a01dc193007638447188e3904a202840438e36807700ec043c35903f500ee25385652916021c70c8e4320e20b2401d4087a9160d2c1968141094e3a9c0438e4c8697388c7108e130ed204e4a85432d84a202847364193803639c2017c02f03261a841a64193893245e40968e6d2f524752017c6f5005e385a0b8d7092e2500be0178171065a064c1a585d91ca10d2e2b289c5094a202c25b8007117a0c7c7148e831c710c7e72089291ca1064e0c9831e865b0d3cb48417182e20c7e19689c30aca0d546d889c50696508c6d88e39063e3a9a1aaca41005d0cb6af2802e863f018c25285cb2a2e079445e80072e1e519c72642838b963a9a0f2c4b7117e20ac5f88e4082e31a840fd402f9c2e0c7c0f28e170d42159423a84ef28460a0c22a8e391cba00bc0b88ea6805f12940be802e83cb07942b2948b065a431c1648e430a960d2c2e594a120e10d2e03184a5180a001c405432d9c32384c3b481392a165284710431fa18e39920f2d48b094a1594a118e391c4641cc7268d8d010e52847534087a9b2060c41488d903ca01cc96b800106f65c5a024c1cf00920c7c043432988220414046431f8d42089ea098475155611d427789bb08a9021e6928086834f23f4337417186963ea2043c087044e069c01084a502e250a4ab1900a8507508c74241a7894a069c75a8ebb28463b141aa8282834f069c23a864f0d420c7c16e8efe863f01946a7847312a10b7623a8fa924c6011494d84ef08a9089e04386f502e2089c16e802128523d9a16ec02128521294350802903f641c42e58b2d101604b451c8fbe844f3adc032864f0cca1a8423a81fb044e3bfa13fc4e5236d05c60b881a7a8463c020bac47508a105c60438475254a0cb48394087abca09fc18f80871d6a193c4f988bf103a1d9c4608825196622f42ec8473196a5a441758eb30a9607740d381710012001c4a481750e1e013a043c4a500523b84aae93af118a22f44849131010e05bc77f864f0cca129435084752b5a0b74ad7431f894a0084ab18f51094a0084ab18d351a620ca213fd5e504fe0c7ca118ec4863f11d495280290d423bbc2ec8473275e2bbc5758f3905bb17a4367427fabca0084252827f2ac6508c7af427f80421294ab19423004235646ab84732abe0c7ca9f42279a9e11cc16e8bc7141507ee23a8fa90a0e17ac9318bcf008a4a6c31784530de2121c4ca85bf03361edcb478fb91431064e24b8475044d00fe211818d2d4600fc7dc8db5002a571a024c1cf0092064c13f8367202e176423a8a0906ca573cb71854903f64dfa1b3c193062a405a1b2ca092b9e3cea13fd54b009108de2e584a3105220ac45a88bf04fd064e37a954b032621fc78141939c960104a758923082255546da8193213208fc01085650946172c50e880b049204b471f85b92a5d029e4418fc88093073c69282370092029c6c88f03036e0ace239832b0652172c2a49616844f2f3c11340a7856608dc37a80a706b211cc00d909700364fd445f882b23520504af2907286b711cc01084a70bae266459b40a78052129c0db86f508e64ab450e832b117a09442e585492c2e5c3c8988329010e34346b5816f014d0d661ac834f88ea2f3a195c0210052129c23992ad28e622fc45e833f2a7e20ac89882331106021c1ec80c510b90ace11b8d25069e0acc00d8f0085671bd415942dd8b964fd4502832a85670d6c365847305ba0aca1adc473094e12d445e913106b63bfca608ecc86b711d45e784a7005211cc25a88bd2262021c0b788bf22ca3bfc782974b174204b42668b8e814f11d45e7814906b618643108c7b0902572c053435b88ea1b7422981d7090e039a1a7c2370dea129c0148473096a22f4898808702de17ac8ed83588093073c11b8d250dea01241a7801b1d8a11cc00d8d0106b23e949fa88bf105603e4277888324923d32024c35b1d8e11cca508fa7009257947c4420d84a208321aec75b0ec222ea1adceb70dea11d45e7835900423dbc25185cb101604dc07c84ef24923d121acc475169e17ac28392632f5e18a47dc960b2b49) (q (ReplayFast.packedGroup 6 0x8c23780e301ee04147628f3901f6172c9fa80d11db50416112920a81ef089402a801b005e008ca848f3281c7015401780a70036008c23780e31d8a129c9e585072e463b6c8b0816f27663d042eb9489252a01fcb4d907281c7482c23f84a706ba53c2053c055003600bc0118ec12d123cca02ac0e3062a00bc37a80f7020a043402a80a708de2dcc80b40a788de01542798e4b008255542088db504e6044c45f882b014d044e9fa9269222901562378023094a4f5402a8233022657c445f82dd060307a480942dd9156111c30495d92031044e252846f022605049ea900a8467008c119816b82d65d5202ac4a508de008c725804129d655542088db504e60154b3f84cd06510156252802305ba27bc0f4805520e10b764e881b8822711bc25293d5285e20ac45f8af6821b4274082846f0046129408695f1117e59fc41584cd285e5d540298e84821b0414aaa81b9026e3f1a082d09121260414011846f04b6404408695f10c1222fc41588ab285e04b40899237027604b46ed820f013e41dc366927e822704b491b8eca821b008cafa4105a1261294019802308de53ac2089413124610a4136816f020a12d494a967f117e231445e87071056242445a942f025a07d42e497b30c4a509c35585f90906195c08985a7211d03de0718315005e1bd477e8f0101ee3c0c252802308de096c16e96eb299622fc45584470c123bfc77081e91e0a1b34aec86971dee1d6c08642dd84b61b84a2f843b004657d4304821081ef038c37a83151e02392c07b427386160c342fa873905b908ce0208c9681c700bc071823304e63dca17fc0f9004611bc25a92952cfe22fc30484cd10565dbc92491d3285d09ce3d08249094e008c23784b5252a59fc03f87f9117e1824266823101be20ac96293df285d094e03f97070ff108ce0718315005e008c23789171e6a3b1c79f802904b608cc7788b8d0bb24eeca6e93bf287e111422393cf11823b740b78f3b099a182406f882500da027c2ae94ed2bfa141c95e96670c96465c2e34233922e3b1c6c881b70052337403f87f92e46061619a823322c25bc4a5240e3894a0c54017802308de10f40718063007200ccaf895f50c1a184c45f88c500e259fc4158909285e0c9c9ea94310282133c2b78569090a195c129886b10d2223442b886f0e461c9417f83010606585c0c286af284a09ca193c46f2be222fc415942f094a008cb3f95f50c123db409684cd094a01c4124807f0ff208c406f92b681c73adc017831508de00a419380e3287e3bfa193cf010a0e129419340e3894a00a403f87f900220cd4119972322c252941ec80c5081a038a193c25b004611bc94a807f0c1208c48ec8fdf08d10c56017831503965d1479a920b2dc653ac7788325a23a256c9bf4315805e072c48b920a8247010424e806928fe141c19f8dcb08d21d3c3158662805f00bc091905c805f4894017812320c109a618a82688247048c7338123005e0c769128e6a83f738440fd8e2482eb127403493ff1a66178c32f899b06c5028624c847502ea44845e780a08247048c01795cf22da41ea18ac1550aae2f9424e85070bc644fc1d48a1726c23702134c49d00d2141c2a88a3f10420cfc24989e907e2235c0d5831d0c05089e2f191df2622350a091c1232a96089c091802f04d23da41b983271ed241ec2398a550be2129c5ed84232a9109a61138123005e48941344313a02a56dc84b426984d23db41b8901084d348947b6801b2122008452a82492dd2108c1924227805e0c5477c422189de5ada0decec51e725edc7774123805e1bd411382691df241ec8408e4b06ee06f41ba822102460c4c1bf8379070359d4a5791fb2bed0dfe0109545025e2b5487643799fce083c7f64313894a40d481d81e92abd048e36685ef0245088624d84a51c960084035900d0442155c5f284930cb6197496d899b0f1626845c0812d0b92202a110c22106250dd624d8374837b0de41bf900d031243a410781bc86ff1294010837f031243a483985d30276202a1bfd037204e094450e4379894a0104a9386e1067e12d4312879d118a2424354864f20fd0dde208842923110dd60358551297a124c32d85e30a0e266c26c90ca84d3089c77c82691ed20dce806837188e60d9219fc5e32aa106f60de90f084d3089c84086f5005e089c83d8ef904d20cfc67c822e867f17c440491a9025a11cc01484a500424fdc19f88bd01be44c498781ec84d311cc7b493f7117a44c401084a51aa60924a9f8231138209b413484232a920aec2f986ce84d3129431d8d52845f17c42758be902ba23dc55389b101f24f847e68a0d0a7e08bc95a84591b89089e113826886df12949f6436d894a202a1b5cbfd08d65ad433d436783123c0a16ec6cd2e8109a616e826886cb4334a434269805e09a41b242bd892a13d427394f50b2509a69128f6d1dfa09a415e82490cca1b3c2398029004254fc9c59404857b00846ca8c0684d309a477e8021084a0af4124832588e651cc192953e857b024450e42699dfa008413482bd1f0a3e847d1825118ad0af677e80910cca1b3c239802900425014a9d8d5304da08c412482bc84d33bf41b38f851f420944134973c86cf3bf40488473004212d419f8d53117e22f486680df04a220ac898902920e246a4595842f0bea04b4b3d4365a84648948484359a53a) (ReplayFast.packedGroup 6 0x20ac3c7942f09fa04ec4088fe0825711bc095820f023231f483888bf04be5c9a095c02308de04ac41588ab285e1114223812d02761334304970b20ed089600d86cd044a1294117c4a3213106be0fa8185003606bc781801b2dc6520ca658eff03d23c120fac01b06ee405c0c281f5045e0ddc237901906024fda117c01b0d9a081c11284a509464142112c78508de207c2e494cb178a042a0fac18508de07d2103c0411c96006c2088db504e507d600d81af06ee3bb47788ef3039707a467641af9c96136a0c2c01b01a3392c1ba40ab8dea00bc00880fb0156034423781851e02425cad488bf105650bc09d9073004622acb624185a5c6072c77f40d181a240540208e4b2a9610446da830b085217c47dc81f5025a3c04a17882b117e57c484e410382064fda0bac1631c962f42068c023039603440e588a72a963c0c3278eff1d9a10f44ec92fc815706bc07d86f528be392c0ba8011005e081c05586e1067e141c41083f1213a0a049108629030902ae42d8041036e01ac011846f0d421294275833f10421b8421d9645003e0df4979942f0c12084c05580ad1a5e1f64a2942079e0206be0ba80fb031200bc0e586f51c9600443708f030502488447c8629240e0cfc28387af044d06163d78227240d05d607d802f0dea13cc80a81cb1dc103ee07d825900224f7407d4105942e05d42f18551132a4d648cc833e81ff12740b0896719721c542f3855100d24ffc50b81af173903ee008802f08de1bd407d81050072006c0488185040e089407f8f612b52174c45f891d10560924a178de102761e3c7c440ff88de00e4112801b0122126c01195f52be2182445f88c500e259fc41588b904921334a1797251bc21e3c11780ff2a8a04ec97d8f4881ff3d8c7aa879f01fd08be2e992b0844b006c048846f1eba3e9caf888bf00e220ac124942f1bc204ec3c79070840f5c8c8b0816f040e4294166420786e2404a0c2c46f0072006c04880232cfe13342f880f922b208ba082c0fb002200bc011846f0dea08940c28ec3040e3ad416395a90ba6182445f88c5117a22ac48488b9116a111426681051d8a006c24d8ec704b65c94764879f13723accafb8ebb080a1f5c3ea86310eb65c643544207996a04141178ec4830b03ec0178185005211bc77f943f1dc1061607d8011005e061424d8029044a008c23785f1096a59fc45e84cd22624f9477f92af1d990616780802f020a03ee008802f004611bc07d803900362d8c0c281cd040e3d847d785dd245a578445f84cd105648ac27e8f4e840f11bc24d85512be222fc2f18906839b126c00d85510bce241c45f95f11ee503ee07d8011005e008c23781cd1d8a006c24d89172cfe133426c833f104207ae146934a839b061400841bd82de5cd20c2c4a72e465e7208dc289117d044e43888210a0e34bc1528fb881f700bc0e580fb1d6d043628686f723865e82064d10b0036442202ad0910036424a008c0112a96015400886f5022603240864113a4ce0152086c06901ef49d40a6804112460ce45ae8469087649ba064c2590631004600880c901ee006c7b840f7819203dc02a802f021a0c947a8410d9436199a064c0f70022015401780fb0052006c23780c9021a046ca6e95a3287e044c800411b805211bc82782b327ea3ec4089c8bf039a2302086c01b08de033c08694dd1f8d0436067801b0046129c2378fb10a0e5c8c8b0816f2766415c2eb8b3729122304b3f9073104a0bea064c023003611bc0ac9537014e111426680f901764ec40608015013a1e6c12280c90b9216eca12862d02de2d040f540fba50e00ba07bc01100aa00bc7b68029094e006c011846f01f6499ca8480f681f7129c00d9267019e4a1c8248ffb2e464d32067c4a7004611bc9ec816f29a2458406f8837273a5822053c4a7004611bc45688ab11825aa408d4011814e01540178011019e02440868261093e008c2378a33173e4bb40968185117e044c45586cd088e03cc30480fb1e8906169fa93bb1eb9044e24f843d117e22ac22386090d32526c7a2410d8122008ca848f70819f033c7b940fb887a532c07d88be819f033c130926700461294034846f25da3d449dd88bf118222ac41284470c124af49c68507264103ee8b2854b272a4e9a067d7451ee10046053805524ce033c014802f08de03ec008943f29ba2e7c7e240fba50e129cb918312819f00bc02a80a724ce1bd494380fb021a098424f802300d211bc5cf92ed019e5374ad18d2d1182141c8ef8825297a548495e93212719033e976812d2b26127c253806908de357c8178fb12e46141c8ef854b297a4584a90930302de416436685e913da033a086c46f20aa53749df9455200903ee0178055014e499c9438259004601a423795f3088a111c266860901f64bbc00885d92b464f3c46080df104a535c95e80ad249a599c9af40118052129cb91807f0ff2004469a818481f711bc80a94dd277e05bc9ec8fc681ef4124a1f9108814f00bc02a80a722e64242053d20b094e12947d04055805e0154053846f0036552c01c40a780aa552c05340e3804611bc10340d1853e3bb2053c055003600bc23780d1014e04140de40a781a200bc21f805500361284011846f0dea029c0718cdb1d8a3bbc2ec94dd279e3b6c06f91df013e192c98a40e3805e008cb4483251d69034602a801b005e))) (q (ReplayFast.packedGroup 6 0x30e06180110036034c0d78095005e008c23781672cfe13347e640c38022006c06981af012a00bc237843f0186038402f80e301ad017e786805f1dc5038e3c2801b004611bc25a8bc505f1038600d843f2df2035a061c0110036034c0d78095005e008c23780c301c65a042f787852826010424d801b17020382071d41304da006c0d7802308de41a40718f11204a0aac11940e3803606bc9fb81032cfe22fc1aa9021099a20ac27e81191fa657dc82d40e1a6ca2d7206bc18520d1030e00880d30036030c8608f11035e0254017802308de057445380d71fae41a42e8810b101659fc0f08249026a1334304961320b5030e008801b01a606bc04a802f004611bc21f815d114e035c83480c327ee59fc0f081e9117e0d5426686091fa620aca1794a729ee04d4124954081af17cc3c2968111dd034e04a80cf803602ae2a8849b067e2084b3284eb03d502560698095002200bc055805d019e42ec9438f7a819f017421f80cf03c60894a6588bf01ae11bc01188ab088e10fc112805d087a03a47a980eb1e8d035e034814d2aca01ec24380d6819f008c21f80e10bb2046c06780e28237176421f811b094e038e071822c8237008c237843f087a4eec45f88ab088e046c075d1650bb2152ca6e8133274e060411640e180ba3d4cb44902281a7004483080d3002200bc011843f01c20894a84802f087e03ac85f40e981d210fc112811b804654247ea40e9805210fc112846f2f12369c6d4817f217d0386519809481a70254008802f0156034c2f58597036e008c237843d0dea141c15297af01c201942538029023641a414c85d72822532c9e79425117e22f446080c5115644c41658825088a5294a3b84cd04320f6419a80e90a023ee429f8a0d1839046e25381bd276503862f585072f5e0a9402e8023087e1bd41168cef01c6542488e86110bae11fc458906913ea1ea49d9866f032a1d6c1918a2d23b9034e23793cb01a6141c02e81cf0bd6008c237815901f212d4b3f88bd099a44c4060853f22c228340b785c50fc207ba069c05d087e10f4116914f1e263d1a055d173012b004477a8011012a02ac0f1802f004611bc069901f2172128cad4810b117e092441588ab285e04b409d923720b5034e011846f087e034c00d822527aa408c08f902081a711bc0d793d5201102ae0088095005e02ac0088ef4815711bc055901f01a6006c02e90bb1ef615c48fc40d3a03e42f406983711ef5034e0208c972be25e6c7e840c7856a50ba055c02308de034c02e80e1039e02ac9ea85c90bd2031a070c05d08de10fc07096c9027a4bd411640e18d42165c1958f52815711bc0e780ab27aa34e2069c46f0046006c01980ab0b9203845b9902506da010464b898e815711bc06980ab01c3073c9ea94cb1a763d4c45e88c1005228a4a7140ab804611bc5b980ab2049034e23780230bb2409469d84a501563d4c7ee942f0ade59fa055c5072e5605aa04ac011005e02ac8348095052e034c7858f0d01c2017417b8eb902565092070c01120d207f401740d3802202ac8348095052e00bc011846f01a642e425194cb117e22ac22380e103fa41a2069c011015641a404a8297036e00bc21f8203044a532c069811a844b129c251835e81a7018c011846f087e10f408594cb117e20ac455942f088e15a42428669045a36bc6d6835a818f1b4c0698aef2bc214cc29a851b099e2c7c5218b01018e274c8324203805e00440559069012a07f621f801b030b1b5406140e18c2242ea04ac011015600bc011846f012a3c2c83485d70bd606dc28380f905322cc462d95e1018e1334074853f141a307a04ac011005e025407090bd003627fc85d968b1ef503866d18da1036e11bc25293f7118a22f4484913103fa094c7bd40958bd600440559069005e10fc2eb80950942255c0698d330bd603849e580f902b6061c52b8791069e2c32070d069287a416a069c6d3161102562eb802f08de0044011801b012a073ca6588bf105622aca178445088e04b40a084cd0c12309c82d4095802200bc01185eb0332034c82d91db0dea03e4695815b188a080c20a841f012a08ac37040d38bae01642a38994815703840088ef50022416c01780ab01a6061400d8225217a06e409a8fd10bea03e495c97612bce5efa112c1af08de050496a41af894a128c860418581a602ac00885ed0332006c02085072826171423487ad1201034e0558011005e0384069801b039e11bc82d81851ef63ae47be81412a65061682d81b708de061401981af028250bc4158fdd117e4fd46d441af805217d482d80230dea369485c81af1fa203e40a195e703eb062c20441af830604d4980418588de3c2c78685cb05665094767812b82de050a069c5ed0256006c9e580d31ef63ae47c091d30371034e9e5905b08de034c3f293131de9034e7858fd1026a4c4a055c011005e02ac0db80d301c3109c2fa80e081a70174237843f20b6034c85d8f0f045a36bc6d690bf0282536a069c0232d12416c7bd8eb901a63df2055c5ed015604ae21380e08157004401781b7087e4f2c05590bb1e1e08b46d78dad2f1a3f52055c02f002252c4a034011802245b405540fb8d9a1e14b9285ef0d36414c37f858b0bfe5b62055c0fb002200bc37a80ab03ea061400d81af044a04aca35822f0467126c00d846f0216532c12488bf1bc2) (q (ReplayFast.packedGroup 6 0x44732802f002202547288e171ce204ec0dc40d7a7d238e2068c06722da017c008802f01a204c401780111cca385c07180d681a3017c008802f02520342095d2e70255047e236811e82572f2c70c40d1812a0044017812b00ce025402f80110dea058472a8e8703120344839416180ce025402f8011005e1bd404180d103f6038ca17882b117e0584406846b18e10586af88eac820b1894bd340ff8ed22982033c05f00ce5ce404a8011005e03fc72c8e1f004a5afca17882d115a041400d94991d41041670f8e591d465afc0dc40ff80ce025402f8011005e03fc08281319c2e042e00d8c98820b0a040828e551c32512402082372e5a41c2082c1051c2e04fc140801b026211b408541318346024a082c2811c2a04640a0810481ff0254008802f087e058407f8e551c325afc97380e081ff00bc00881311c2e04fc00880ff005d058604a8011005e10fc0b08e551c323a1c01284a525ce4fc20b0c067012a0044017816102d6385c008802f289220ac45f846d020505ae2ae81a30612059e49c8c1482c3385472f8141037104c670a814101ff11b40704067802239ac0088e41005e004402f809501fe019c72881971c59019e9a9954b1ca23904738854b00ce176421e8c051cdd04ae7288e411c2e304473640ff805e004402f809501fe04a600d846d1c2e047e4068e6e8233006c70a87cb1cb903fe07f8e6b1ca211b408c411b894a4fc208cc5d91ce2044e25284b3117e20aca178e16821b38a471c81dd1c75042e406942f1d4208dc75341059c2a396c11b942e8207270c9fa9381096503fe07f8e811cb204c472440ff869a4fe472a40eb9c22537470a40e183723a8c71d96c91cbd025604a80e10296155c99c935506c21bac48d40e1812a45b40088e6501c2025402f8011005e1bd470b846d01c603ac01c801b01ad03ae0838e6f0326096c24d80fb1cda072c73940e3826a3902070c09500fa00bc02f80e10022041c70b40e1812a0044a598e6e81af06e473840d3aa9638b204ac05f24ce004470b8095002200bc02f80c3820e39ba056c0391c2d0256519805f002200bc37a846d0129029e0a2899c812b02540568e171cd6009400d80c320e2172c05395e1025a027c47240c38036050405340ada796025670b8e6b1cca02b400d8095015a0b2400d8e711b6212941038d99096239ca056ce1700360b2405681b91d4502b600d81b9195a3a1c727854b09e617ac07c8e3b25e657449818609099a3ac412d94d7085e1b349e393b1015a07cc15f82392ef2066cacc8170814f50bc0dc882b1d464cb475440959c8202540538e1f1c224c7471040a7a85e06e44148ea31c765c3c754409594da04dc09c8e1880bf398c008c011005e008c21f80c3014e089406b802f087e004406180a7044a017c83480950046034ca848161093a008c237843f045a42fc2e894c3284a22fc0c188ab1faa4b3c22240d3805e10fc00880c3014e089402f80950046542421f822520d23c3c85f85d1021610fc112846f096a22f4898824903c2182411690bf29822cac03f8fd502de08c45b040a7802200bc061805d012a1bd42a880a701c201a424e85e3020a017406940e1812a178c01780110186017402f9069014e038414c8b090bba3d4cb458ee281c311bc21f8f0f045a408c25390cd0bba532a053c09509d6004404a85510bce029c50b8871036e017c37a8507067e0a641528b0102262be47dc8a0d148632ec56140a7812a179c2a8801100be00bc061805d004611bc0e7967f096a133445f8cb910560384a17812d0b1e2654146833e80bf004401780c3004610fc053805f044a035ea8480e280bf0254008802f01860174053805f093a01a437a85510bca03ac06b91391b7a1ea49ff8a1701b212fc28b865f271e20046e083e323d903ae04a85e50aa2017c24e80690dea162c3c080d727fe285c0e940d7812a017c008802f0186017405380d38dea09a202fc011005e030c02e80a70f7e0254011846f087e034c112800300be59fc25a81e100e2133445f882b285e04b406b83690f12163c3fa87e30ff6038c3368ae716520ccc59240e3a04604a485f40d3812a03a40538011005e030c02e802308de073c07080d3099a53f4ae888ad1182532c07581c7204a5d1481140d7a0b6463409d902281a702542f2802f0022030c070805d014e008c237843f01ae163c3c480d305f20d948c6902281af00bc00880c301c201740e7846f025a4b52069c0d701a5029e3df8011005e030c02e8095004611bc21f86f50be6029c0b080e3044a000cb3f84b503c2133445e860906c6505c9f0858f22621e0407f920117621b4207fccef1b56530468a40e3893a0174011846f0dea32e45c884cd01fe073cb3f40a7812a17cc3df8011005e030c011846f087e029c11280032cfe133447787f123120252053c02f0186004404a80e3099a03a4a7e88ad1182017423780e12ba204b405380eba7ee3e02071c0950022030c07186d101d3141c6de40e38022025401780c30be61bd407187810eee03a46de87a928220432074c02f00220254061949f0aa217cc02e802308de10fc0e780e1096a0be445e899526ae035a071c5510be60174237858f0b1604b4245848903b2073c96a80e19e225d1478740d79d72463411640d39d725cf47c040c3818600bc008801b01a610fc83486d50031) (ReplayFast.packedGroup 6 0x34dc75b4091812245cc03f82168123004425281e10c1200b41248293003601046449413289a472c57e402d805a02448b9807f0022008c00d8b351d8d0246008802d00fe45cc49a8eb6805b006c064909301c200b4064807f0036564c008846f1de2504c4fb823504da3af2016c0c9008201ac03f8011004611bc00d80e1005a3cd4868904b0206366c2838235012211a2081c40108de21e425a402d81c2032403f8011004611bc00d8103046a0414251810913ee17644608f77104a0fe4203840122f6457c6e390710bd200b4015850104ce141c5ff41098036004406480e100fe040c08284a3046a008c020806b08de414437080918c4a10ec25786090121041611a802308de12d4b3f964f117e231446084cd04da2134507882501260a9c8af913502de0f3c005802d0056037c19881052a065404b048fe0820b35746ad9136820700442378f191de210042ec955881c3032403f8a33042d03262378011094a504c060c23504da593a048d2ef04ce4e3203fc0110036030406480e100fe0384011846f003619947c3882b117e5a4c04883372b523e9c5b1922d1f5d024623780232d26006c0e6809100e10386011846f27ee24d4b3888bf0492092c6f0878f1ecd032606080110cca03d400d8e4b019203841ba90990946041408182ec820b008c237801b0be259fc26689a72cd9040e2e9823281c325f400840c99c9603040088293004611bc33280f500364fdcb3888bf0492092c6f0878f0f0a33240f4837520e10306008801b01820324070807f9ee611bc253948700fe22f414a96dc81c3008c237801b2d263e8423780232d261994082810308de008cb49866501c204165b9833681c306dc2378f87105622fc9fa882d104a20a489780330046199400d8f891a0a3e9c0a093cb068a152c11a915722be44d4ab480e08193008c23784a527ee24d4b3888bf049620ac8d480c908de4fdc45f882b23521294011967f099a078430480e7825a309a064cf8505fe3d6a060c0110cca039c060897d05da01542378b728183032408182490036056c07c82eb2d565dbc06095d70b79040e23792dd28fa1824266815b184d039e064802308de4fdcb3888bf049220ac45591a901c704b491b40e1af2e00b41e840c98022006c0649413124609b40b780e101c60a6c8d4882f1056218c45f80e7023a03ae1258a1e81cf532c2518d9b20e254c482840e3804611bc252967104960bb49ea906e81c3004414980410036513a064c011003606dc07080e3019259b4bc240c9806611bc00d866520e20324704956b049608d48ab882d25860ff41fb8825005a00ac18288472269038e011846f2ce2092c838846f27ee07a44608825118a203c25280232cfe59c412588bd036e0104031823522be44d4015940d0c92189423484fb20de10f49a185cb0a921a8ca0440e180820044149801b2826066428385eb0b8a11a41f78900819f02b4033805f002200bc06780951c2e047c70b878f04be0384236801b1bc222fcad493f71d5103863c7825f08da006c72f8de12de502560088e17005e004402f8067015a033c04a80e101c611b408440e3805e033c02f801102625122070d7471cb9025670b846d004a006c073809101c204b404a80eb1d3e3a8c0718e350f7e17dc6e440958036025472f40e7804a006c72880e701d75124442810281cf3a7c751820f01c73a7c7528c0b18fd033e056805f002200bc37a80e70aa2141c410816f019e03acb5e810508da00e40718e151c22389c00084a7278a48b2082c507054a0cfc3d7882107e21cac020933d2922089a075c0cf067e1e742f18507087a03ac64c8e231c4a07ec48b864f2be2231445e890928c6041435440eb8a0e020c020972b03f6549c4068e5d1d5a3934bcd93f681cf02b4033805f002200bc23680e681bb45dc0228015179e1a9c0a7835711d60372073c507087e039c250810901d6042c01c81131c2a388c3089497227e1764713864d0ec2069a089c0391c223854a6e8e12821704645b98e1681d704240758e151c4638940fd84a500ca568c2b388be81d700944068e5d02363ab2073c0e71cd654b470b801b01c204f472840e7803603ac72c8e1f1c923a8c09780e681d7006c0858e4101d62714070410b8036141c02084690876006c0858e151c4a384c2ec81330225042e12f89c525e6182465b41099c3e203475040e783b64bcc6058ea481a30a0c75040c3894e030a056c06700be593405640c3894638da056c06700be004401786f501860344236801b2aaa02b2068c46d01a255540a4843d0072320c7088e251c460194b1185472a6a039c20440d188da385c12f95550292108c9e5809106b2012408588bf1156045481640c3805e11b437a802f0022017c03380c30212006c06880ac821311b406880ad02c61e3c90e825f1a1e11b40488e41021622fc45e88ab1bc244c4b8a8e1102123882085d5f109663aa42e88eb081a30104a098c8904f205d2061c05f002200bc094805f002200bc06880c31c2d0346033805f002200bc2368e4102b6385c12f802501a23a8c5f889b5246d038e01c8e112d12388a068c4a5004a0256afa967f0c123102033c067012a017c068849d02aa4fca04ac0e30036034404a805f002200bc21f812b1c2e042c02082812e5a394470b801b027650bc098c82b117e11b440696e081c7)))) (q (q (ReplayFast.packedGroup 6 0x24016866504c6556c175844f11822094028956101be16f405c8629003a460465b405580224dfc83d40358932556a004c02d002200bc1498009006a015c02a84a52ada31cca8982350779015602a8057a44a002201ac009005a1994008802f05261b4469280352ada048c001805708e64fdc10288c5206a41c4507857680af0044017802d20724324875823508e60934bdd40098012349402b805580224202004c02d0cca004401782930da2349401a805508e600249fb9033118a230411a8a0f104a014461b80df2186098cab0961f0b7a575c21d8cb680131294008802d0cca00bc14989f3117e231445e88c112122094004807d0006081483e407d8a0e1b8431281d71f81015600890e500aa40e201ad4eb006a000a02ac01108e600bc11a802d0bb24dfc45f88c122ca2074412828500a2432406f960300a90026252802d0c9e0044017854b274e0024003915e80ab3faca109560805b01540168e6e80ab508c02a4071896e543402fc4a71c75015601680111ccd00b60169225005a01f4038805f01ea11d47b880810d4202845e7834700aa3f1c10d90968103017c0388f7108e600a4008802f2662427203ec011005e017c0388f712a7a3c02038d4230059017e0168d2500bd01963d491af0d86123422c927080bf00b4020807100ca0044017805f052611d45558b4f00fa091c4ed83432f2202c423980d50d76281a03ec02d00e20044017847508e608d45e9407180ca0044017805f005a489414986d101620dbc11d84b7213a07a484b406784fe121c2ad823c80cb00440178293005a006c171405f941200b202bc011005e27cc45e913124b23da2016c011005a41fa01ac07d036900b68b98011005e00b477c953d1ed100b6008907f0022006c840802d094a00440178ef920fa11cc11a955f143a22fc46288c103d259dc4158a0f104a420c8d4805118da4034a0981c5058900b600d8011005e0a4c06586e0802300448b6809508da0344033805f002251140674011802239ac2368065005a129c04a80ad00e200447288cd92cb63992016c067015a025403284a7002200b407384b3117e22ac30884432e9a0c7a016c02d00ce02b4030807100ca004428382a519260c7c0b2855d006900b6033807100be0974056806100ca004402b802d087e32b472f94dd1c9e054c04f8081090e5b04b019355024a033417940ad802239ac23680ad00ca025403884a7002212d445f881d1156056430884430cee1334ae68e64812b00440704071812a01c423680d180ca129c00884b5117e20ac62a8e1680e301942538011005a388c7508025019e01c472e846d27e101c60168011004a019475084a700e2034460381e52da60bd2038c02d0022019425393cb23363932032c02d00ca0a4c008939880cb004402f80d30022015c73840118046004459a802d00220a4c02e802300ca01c4a8484a31edd03262f8815d231213ac07c89b1017607b451a801d07c60482038c46f0046141c9c48611046a009c5e64065805a01c4008405780ca015c149802d00ba0422053d17724c6009c3129141269e06fa032c05701ae032202bc06700ae017c12e94b7014e39ac07180650192193c053843d1a9e39b425280a7015a019c02b810301c604142358e512aba22f4898815322ee0054013930f1715041606480e300ca0412071c0e30213029c716410388da02b4071810300ca029c73580c9020b4fdc45f84a50acd040e05386a1005a10f4715810d1c69038e033805700be09741a480e281cf0a1c4e18e9e81c702b4064833906d5032607080a7802200b449a974500e30a4cb2f405780e2385c01680cf052601740388057094a10f40318025014e193ca8d94f317ae11ac41888291212519c2a380f1094a38ac2ee85d31c7a38dc33c923924c5029e0168e6f00e31294016846f002224d49fb8293117e017441588ab00e2482c762407f8aae01b40a8809f26aa49346438a352c560c8a038c02308de01c48d4807f0492038a02bc02d015a0a4c05380c900ba015c7118e1101af09c40ef40578aca06dc252802501ae0384127864f29e62f5c3f488311052242489886ad00ae454a070c02d1cdd035e016829300ba035a064c46f27ee22fc455893505260174064911d1d89032649a802308de0a4c02e84a52a363dc2053c02d015a0a4c02e80c901ce029c7118e1f1c224f2c1738e20814f039cb6980e7004a00b405682930192017407082f504e2529c60388310b92029c507919c81cf02b401680c9087a039c7118e1f1c2611b478940e788da0094252802d2dad03867088e391c6a431c71840c988de4fdc45f881d01c210f4149805d004624d441580c9094a5d34b3f40e1926a0a4c02e84a500fe3b047628cf11d75032606494f323525b6c7cf40c99d823b147898eb280ff0bd4038402da2e6006c016807f1ce1030669e82d32dc902463cf8ab880ff01fc0168e1680ff11b4012807f094a4fdc94a967f117e1824266882b01ce50ba03fc46d019e00b470b8293004a5b54b38402da2e601fc10b9173005a004449a8090805b004401680c9018209249ee40c988de4fdc01184a52cfe13340f08609005a01fc06482491c96199407a801b06ea3bfc0f48f050f0a544426940c1894a010423780c1140d024603f8eb6805b024401680e1049201fc69b821681c301fc00889350492) (q (ReplayFast.packedGroup 6 0x9a62fb80f314dd08060be84ab11ce0804548422984b608a2131d3832b6d0986ba1810281c31ea436586c1190209ec2158739240902d607080b484bf48cc06741158ec61da40924105822a5754082425d8186094eaea80cc848f1da412881f3144220bc241914b1a310916919805e843748cc08e404f843622cc0118029009e4ccc411812d105609147c3421b9066594410d4245849248dc17a421b804620cc4138f8728ee4bdc124821b05e9090e3b0866e847b08d40148023271251dcbb4904e847701b4aa642378aae01b424993db245506ee14981ba826704ccb8e88db2eb108ce127802e845f575403e4217825e035a0ddc26b042e2a62052c7490149044624486610cbe4a3422b40f18206058408880f1037507fe0cb802503fd02a636880a8845b04cc09e819281c305cc070422b820609c417689208453157c2b0952127cd089e0b78351061108969d388372779088e1268b5e83fb07f40cb421b81be0d4a040c4ad010108660a78222807f0f5c01f421785260b4201bc597006d023624a808c82bf0c2c0af420f979e090a103c4ad04510816127816a840703d4b4880e683ff017c16f817083fb05c4083811a83f705ac08380c283e7094403c40e182fa0382000c0010d7d07ae000885083d300041cc41e7800244b20f2c001230d078e00092b283c300048ff41df800232720eec0012205076e0008c9e83b3000469041d7800237a20e7c0011bbd0736000906c8397000466641c7800233420e2c0011e5506fe0008de2837b000482141b9800237ca0dac0011aed06be0008d46834f00046a5419b800237c20ccc0011be9065e0008e1c832b0004774419380023b520c2c0011e5d06060008df682ff00046f24175800235320b8c0011d3105ae000908882cb000487e4163800244120b0c0012081055600090b482a7000485841478002367a098c0011e4d04ae00090f6825300046ee4125800243ea091c00121e904860008f28823f000481f411d80023a5a08dc0011d11046600090da822b000486c41138002437a088c0012061043600090fe8217000487c41098002441a082c0012165040e000901c8203000482240fb800240f207ac0011af5039e0008fc281c700047f940e180023fc206bc0011fdd03560008ff681a7000472340d180023f3a067c0011cd10336000905e818b000484240c3800241e2060c001210d02e6000908c8163000480740ad80023daa053c001211502860008d7880fb000474a407180023a72030c0011cad017e0008e7680af000478d405580023c22028c00119a500be0008efa805b1b349e3402b893603ea008d05b05fa41a2004c26f227500069188000800f32dcaeb952e8003000400880091ccd0006912800700120004028805500ae030a000c007094611fc0158009005a000402b8e9f14625794838400188ea001c2518001002200bc015802d049e0024149866500be030c74f8e5b00822aaca0993970d6a000a02fc007094e00ac0048a091c6a38ac09e800708fe11f4008802f005600b412786da800f4894003805500fa015e004805680ab17240008475179e002403080c101ce1ea428392630cf2299c31484872e5d0146504807c800f12dc003948b002200bc016802b049e22fc41580091c82495c02a400780560154008802f005a093c004828e800300240508001094a017a000c0a1000e0004028922500e1014623a8009002200bc0168051010d000600384750142000401589fd002200bc016824f0012039c0538e2b2b8638d2003c001001200440178293005a199465580ad1cbe021c00340ad802200bc016802b049e0024ae192251d45028623a89fd141201c603e8000800f3aa42e88094800300240008007094a128c5048ea8800f0004008802f005600b41278009096e02b445f88c50906151c415881d141e2424338867300ee15ac09680a12c7202c2000c011005e00ac016824f001201c445f88bd10562074898807500ee0004003812d0906151c339856b0142450415e8e3481430af47514007802200bc016824f001201c445f882b00ea001c03180a081630044017802d049e0a8431a8110815b0044017802d00562f5c0038063001202866028e70812b1b440014081a262051a03ec0091cda172c73540579922021a02ac0091cd501460538c848057349470b800980aa0044017802d0012093c01090a3105a20ac41288bf00ae08d423991572a7a287c8af89f300a20cc467b8cf3079e00ac13b4057805a004401781ff0013015400480111df10156008802f052600b4332823508e611d4ad78a830da20a644b5911f02022d3c3df833d13b62afc8a28af0803b156416d40099a4a0024008802f005a199402a84a700ae06dc11a847328e612d413788c5117a23045079131104a35cc6b781590b2a014406283d1054e0924a8980f90039015e02a84a71a4a0044017802d08e612d44628a0f201a596c03e401dab9a5b2c0c38015003a32dc31189cf29221454232405580aa34940088f6880ab004469280551f1a4034008802f005a349402b808100223494004805508e656a4925907c80ab34942398011005e08d401680572a260154a75941304da0a84b27887708fe128c40e81e721c10156692805700aa00448064055802200bc016805501032314507807d8aee41aa02bc1651a4a11cc008802f046a) (ReplayFast.packedGroup 6 0x9c39794970301009e029805b0022005c01881cd04a255bc41889f50ed2019414981c9009a009c3269685022101360388199009900ee8fe82271b3900c600b801105260724018830f063600ea018c0310021018609e822e80b7014c008801700360a4c0e4805b039a0194009812b039e01f41288f871062227403081a508ea08843444061839a006c09582510aba01bc184915b00c101969b6801680c304941a8824280b7005c00880c50aba178c0ab917e80a70044692802e809f004400b802f24b6004424c832e8063027c277855d00da0a4c0e486a7029e5b3c1f48c87147a02fc0cf827b26220e741d2821d0571009e10c9496804b004c06240178162030400b801b0022020c0be8027004a06b40298031025e489406b403189562914027803080a70b54067404f803605a40e6816b0956022493680d2804b13bc041809f01de009409681e3017e0bac0e6402582fa12ac277803105aa15242e78171041a0092018d26d00f9009e00b806f002248640138031009e08b410b40318022486400d80310255013e00892190062035c4988829289622641208152804f004493c848709de279c23d80fd002e006c041809f28ca082405e81cd025a082c8c78027261220dc415807704a205aa018c01108f6381c06d401780223494009801b0d42020c0ca8121038a071c0e58131095605f42a485cf002e064c0d6822d009e065c01495b704d249ac41d87bf11d200c4ade404f832a04c400b822d0326011c2e7854902fa12ac008843f12625184af6820111b20744426962f2b6a0cc4a8087030016039441f4017803607140ca801109de005c0cb95b7106e4594a7f802580a6073200bc01b038a0044a3281cd29fe45941004013a44a0046061801700220194041801b004a004c0328011002e006c012936d2796041c02781172baa4cbc068404f81d22f9a012d36d00de013c0b882450c2256cc177846b19c1005e03280250022020c00d807f0052005c064805b03ae379c0b2812b165a0184071405b80fe005c082806500fe005c00880830192016c04e8029004a2cb4073409d8246054c0ea80d680b7050c0b7818f0316027402d817f037e102204ed6d32319005e032807f0036005a03fc01b002201940378083009e091410d923303be076c0b880c918aa01f4414970f01a601860a1818f03e9013e91981fc80230044061404da7a620bc8a5882d104a20a48988831113a04f4010802904a21da4518847f090649b40bd8179041a15ec0e181c10736012c384870e802f020cacd401180ca48c4008801b02e2020c009c4710072013c0aa401180ca48c4041801b00fe00442358039002606ec28384eb0bc603a419f88210f66563c0d5853f013a283405e4013810600e400980611f6208f40814013ab664bd409780d0802301fc918806500de006c0128bcf169e036425080b523be498c8bb8629002a004c00b80271a66028c063882d0552209437b84f10c960bc408e80df22fa02fc0d9801105320134109952f076602cc389870d0eb9028e8ef80250526203405186f32eaa1bdc41784f12296047405981472e3a05d20a3d74301a5047639a8274816b036403f9231010601940d680b514d6051c0638829022e04742388060828f020c0d680b514d6009414980a32eaa20a40ba811da7c611c408e40d9a462020c03f8c71035a02d4a1c8a6a80ff01949188083003601fc06c846b007206ea06cc01b00ca01bc041807f09422f3c5a780d90aba141c89f926322ee525c35c80430b8e06940a381b90de604a46638d48828f477c04f931506464c4417440d981060194918807f004a03640e681e303e620c44fa814703ca069c0d780fb00c2047c08194db03d619da0f2c02503c607cc417914b022e53fc082811c828f0a4c0a3817584c2018206cc0b1003601940378083246201fc250806d01b2124c2af814f03ca2d3c0a3811700a6580c09e84f10a6245f428c820f1675051e0519449105220b49f188ad223a0472051d74300f901fe04f801b004a13ac0a893391fc60d44051846b0072014c03f80bf039a46340ba814705ae04ec200889a814705442ab93551fc642942758bcf169e028c3449311067e34bc1a08a64848704ec8fe422fa3d2120c12141eb88820c1a0ddc1172b66040c09e92f48367017c0d9817080231e6c0f5843715ce06ec00840ef946a03bc5b8404f846a013a10cc50901c107960a78fe2818f0094a7980c68367018403e8cc700e1045e117815280cb019408b9233003605ac12e80ce822f0194933802e80cb019406140ff890e0862032c01b022e01940b5825303650216b5e8b4522b5019608b802f04c605ac05889c901fe0314b2681cd03ca039c0b980650d96447445788631b3a02e2032c507039a1da4073854b02e6008c88e861108e222a445788b3266e44c4431914b104e13340428d9d28a24bdc13680b90b92037c032853c81ff0a4c379814d013e4f640d2819f01fe075c13740ffa7b2067c0d2809f029a0a4c37980ff02ea09be28382a504dd03fe9ec819f034a027c0a689c905261bcc28382a5292e09cc13f81cd0f3604fc07f427f813e037413bc2eb0a5d09ce0e7826fa622490a131c11703674db4067418791ba5c7208bc01b016209ac060826302d503660a78fe3091a5b3c9aa81b324460c8406c8187022e470a135d231019d))) (q (ReplayFast.packedGroup 6 0xa048ba8093114600f40d082c0804b044c14c8018802f015411981c4800b00140564013823e0624086400f8d4a0a8a002c031000a45b4062400d84aa07e430b862b2dee0842005c00d11fe4472002c031000a499c0028029001604b493a8004801702c401c876906d25104009800b01cd003630896ae8017002c00684ad001e002a002c013019a09c42568005013e0534012803527b205bc0458837103a33c40e68277002d00d60128005010601140e6803501fe215201ac025008a0734b698004804b00145cf816a800b00e40028035004a030201ac013019a193c13884ad016200d40734045819a004c022831101610016073800522e6165c00980cd009620ec47484ad0306007404a404b84e249648a992eb01a648cc6c9400b8a96193c25682250362002c4299538808b004c67888fb226222dc103808124b2454c3568547043605bc3ce8c14806b00d4006800f801e4c6200bc031002e020c59780dc807305ac8b98030806b05cc9d382d8802f005c0178025804a499c0664029ac9a0732012c00504be0094238802300522d1c0ac938925de0772012c0c304be00c424c88f3004a004c01a81cd04460332012c0250063005c0174025a2e6379c0434017806248c4012801700261a8405580c4806348c40678013095a48c40128029004200c401c80b1027a4c040b780e70aba57f4b678166807300c49188039004900c60108bf1105244bc9088013095a00a409b930102e620ac00b80a1006211ac9528471018500e69e580e6802f005c026804b246200940418155009e379c01c846b0089005e91880cf0026014c91880250096193c01080c30bc613ac2a8849509ce45fc9a58609025a05a43ad8073039a005c4184053a462009402585e300a501162f184eb199615442839177132a0cfc29e804507e24c42029c43d0052004c32784ad24620094283946325f901360268013095a09c41278921150e18241499231009601bc27381ff02350136918817100960134027d225023101360099259106e22ac41580211f0e50bc12482f5025a009a025c0130106012c02682710d4202a2026c0cd0097031491880cf02d60a4c02586f5020e48c401280870185012e01080130106566ca1481cd0026193c05880c3273e080a024d35d0039010e12580cc807708140664031804200a441188371b9d009e2389236804b030401280cf004e008407383890189009e01280e709d6030401280cf004200a40098083298220dc41c882b104a009c01881cd213e58cc0b480df035a012c2bf8231244a59140784031a8ea05aa013c4eb2846009c0e68135285e030a013c49b02d258f43c78c4c804b030404180252d4213ac0774025818a033c16a8025039a02c406782d502820084039882f229654ac013819b0332522c08980b329b5009e06782d5002612b40a0926d02de0084039882922624964417914b2a5600c40a284ad24da05bc0134031820641a407c821e804b033c16a8013095a00941158013013e020c350814901f2571ca1d87bb0d420a2c05c81e70121009600986a1019e0b54012816f006202e43cf85cd2da617dc69487b5161d00c60588149004f03e492a4025819e009416a80b0804b004c06784ad165620ec474801d01721a8404f8d292916571c3de804903f500762a495e8802f27d433a4013800a029a008c1cd02d609440174009832a0d9c0e24005803605ac0088005294203040048017039a0224009401780225794002400980120044a50800480130014008887f0011004e00980e68013001400b92330026004404181c70396064c0908055032e530441b883d103a213450780c9026208d400495e5039900262558183049a009c482867723e24e8c1fb83fd01360264305860f0ca6002200bc0112b9e00ba00ac87f005d004e002948b002100160588013003a00c400d801700220014071815502e604bc283922502560cb4430898d2eb2121cb5e8162800b020c00b8013004a00140188cc7017217a4a3787a9002206d40338678800b00c4009801d002e0044068922502a600144c6945b20d1004e05880650062007400d8017002200ec0aa817100263ea4283802102560054a4b93d1027a058c14c882f0bb6102c52e886316122b8c0e889df02de4d1a01dc01700ca007401880110076010c66380b90a0e525a021c13d00be4f4c23a8507106220bca4b89f5229641a49b38a3b045d00ee0328031002e004418e803b2146093c4188a0f0a0e4894a4b82352aea049201dc01d0026054a018c0b1006234940084031809e007400d8031002e00440e280550326141c0b98133030a263424396bc8063005c00880130262073c0948346804f0934153401d8162014c00880170036020c013801d004a05ac037856502da29e449e81cd00361da4530879b014a121c2448030803b006c0b5801700a6009c012801100ca00740b7817301a64f4c23a850709de20c441793b308aa27d48a580d50c12018200ec02500220a4c0e4803b008617a400e87a90d961094a0888030f061de40e980e10a12446a021c005017100ee09e8011052607240ec80d327a649b47d4898d105e11f40218489229659e407080d480632a7c04240058a9604f42ed87612cf24a1446c8005225e54e2013c01b02d6005c01881cd00a6016c09e856500de0944ab78831105e2274431803b002e) (q (ReplayFast.packedGroup 6 0x3494004400d801a031200ac015018501162759672801300f40614005801201140024035801200d2012c0090049005e0048016809f002405b404b86720012024c00901960012001c0090005011e3708004808700246644041801241a201fcc89000900f6002800900b900e6004944d000900ce02d924c8063002414c402d8012040a015c00920b9009e00480cc803f016c00f401d81260012009ca07000900460c6800480172aac0024009800a552c0048005062e004a004c005039a004c14986f5082210a401d8d1d019e002c010806f0012462400080c50182007441488d900f25bfc00880270171007600280a7002600ec06084a90012039c491816f05261bd42088429008236d445a923b003a193c05c816b0d9a17d4033402983d2048c2a780d6804f001412d801305261bd436685f5085e5a5401680f9047208fca7c4013816201940538013000a00241484013800a002c037818902d60a4c37a8027018600a400980c08053002c00484fd01cd004e00480e7000a20bc8a5800b0186018c21e88291b7622d4254803301ea0a4c37a80271a3a033c010812f02ee00a439886550132026c050802b0172004c01c80c509a2173c0c895ee805712a43cf85d51371004e14986f52e5218240094029825e0152013c0050016030ca7386e108d620340b5800500ca539c21d846b001601bc004825b28be009c30492f3000e29e2013c25b0421004e002800b1a3a5614067400fa8260012005c013001e00bc933800b000a057c14986f50082392caa59413004e4e1c15682e118d61b82005d267005205ac00281cd2b9e030c0048d1d019e1da405880e70016029c36581870171002e0028d1d0016033a014d5070189003e00480e7002600bc002800f1f1a0314002800f02b23e34a9b81cd02d604e43b480f927621e6c5d6400f801e009e02d80052a9603da007c00500b601940af80f505261bd40078d2b0646096417982e5259658fc8eb860126bd004e1498053005d0026b9c802f000a00c4b9c8027039a002468e80cf0042004c00d80290186012c09d8073105e218c015816f03465d0c0b193c902c900ae00289e3002500a6374800480270014b9c82930dea01840c680f50056004c01b802880270014015803100c2063406180f5034605bc68e80cf00425ce401381cd05261bd401b8013009604ecb5c93c8806f126c11b402b806e01840028027039a5ce40c6802b02de029c01e8049018900f600281a3018100de00480b880630014aaa92252846001401380090f360734b9c802b1a3a033c01b8031038a05840b1812b008610143b2854714c22b9c8e682b10676037c04f9390806f001400485c9008e03ca018c0050012009cb9c81cd1a3a033c0188189006e17dc0d180930502029a01bc009004e073408a8770806300ac0ca80fb0042091a015c1e300620652013d64d005e0014aa580270056489403480c2805700141c08027804e54b40024027801200fc2fb80f300b2009c3ad802b024a042cb5d8122805702c40028d1d019e4f4c09e882f22965d342be4027800a01bc01f80f504ae3474067802105261bd40158123023e004c9e9804f105a030c456814f004d00ae0028059001201bc01f80f30bee095c035802b024a00f4028803680d700140048101037a1e7c6338051924601440768e048057001468e80cf2e9a00aa02cc0050012562ca5c8092807f001407a803e80530014004810100520422028c06b0009010e0108141159a01640b1403d80da04aa015c021008500a60c481628027001400981648013001401485ef26d600240c6814b03e1002601485ef001202340614009800a00a401e87810eee00ac14986f500ee014400486cb17ca1bdc8e18629243501de0158069800a347403480ce807b00a42f7803c8097001468e80cf052606541308160807b13acb37402b80520a4c37a86cd093600ac15b867f047500a60029555000a012c36686cb005200f468e80cf01860024034d74302d5012e002807b007a00bc002802900ee012c0b5825b05261bd407a8d1d019e030c0348093033a068417982bb258210ac0e681f703c6049c1084069800a096c14986f50452006c13e827900d218bc4dd86f12bb20d8403e82f308560b0a03ec005033a5852034c00504f209f402097b308d2142c034407b8346191a03bc029007a001468e80cf01865d0c0174029800a01dc07a82930dea00a203bc6df000901c6504800480db001407d81890215012eaaa8004807b00f4002814d0dde01ea01ec2930dea03d401e806d0856001412c9385009501b60af800480d70abca094069864610ac033c739253d0196aa58004808f068c0498281008d00f6002803d033a023a024c765095201248d140619246001202fc0410009016e035800480ab4314941404f892e099430f92a1251e1a72025c2f3058500eea758004802f00ec00b4047ae420fac421400f83523f6a006c26700a62e7c0028a330096039c2a5801b014e59a406181e108024d4c21e849f00d2003406081770952173c8e0886110ca217c8b2884d274e283c45a8579126e16ac1bd800e801b06d400d80f504d6011ca5e91df2a42003402786f680a74d4c066404f85e21b8421d8214809b006405c404bab260732022c0410695010e6c78d128073031468980c0806b010c0174031827604fc09840298d96) (ReplayFast.packedGroup 4 0x18001007a01c40614003800200f400380c3000a000c007400780120004003805f002e48cc0678027143e09b40094007800200f400a8009001e000401e8057000a01c4001c4ef08ea013c00584550f7e444c001400180be000400d8061007e012401c804729d200ca000d423001200bc91980cf0002056c0e6805f002609b407580268003009c00280f9000e00342fa9233019e00240618023007631b405d9249039a025c0148001049601cc414912f01ce043c0b78010801b00ec018804c800f48cc01d801b0012133400f800d0062009400c818501660074a3e843b0492001c021401f815e017c00e843b003d007602f97c6801b13340064011a466033c11a802100ea20c450781ef07ea0a74136801c801b17d407c81ed287600140048011000248cc067802f004201cc41688ad29f6030a002c00d244a00ac01e8005005a00ec0ae8045005600f4018801900810036006800581ea00d400281511c8a00da002c01b036e001201ac03d244a030a002c04b0009003600492252462033c061803d001a00d40ca937d001d00d691284eb018600f407a815d0be203e455388f717d259cc86782cf141a1c5c900853f08b20952006c00d1f7600d40e6400d85da0652004d16d001228cc00680b08013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41144 : (runProg 6 (evenMask 217) (s41144,get4 s41144 0) p41144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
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
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h56 h72 h74 h82 h85 h99 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s41144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3313,Z7389,(R u1 Z3 1)⟩,⟨(R u82 Z914 82),Z4558,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1620,Z5487,Z1620,Z1620⟩,⟨(R u121 Z2523 121),Z6677,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z298 u66 66),Z3566,(R (R Z7595 u21 21) u85 85),(R Z298 u66 66)⟩,⟨Z1184,(R (R Z4788 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u37 Z1881 37),Z5954,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2790,Z6833,Z2790,Z2790⟩⟩,⟨⟨Z608,Z3816,(R Z7811 u104 104),Z608⟩,⟨(R u27 Z1375 27),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R (R Z2195 u35 35) u44 44),Z6160,(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,⟨(R u57 Z2950 57),(R (R Z6968 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z738,Z4170,Z738,Z738⟩,⟨Z1512,Z5151,Z1512,Z1512⟩,⟨Z2367,(R (R Z6428 u21 21) u85 85),Z2367,Z2367⟩,⟨Z3196,Z7116,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3351,Z7429,(R u1 Z36 1)⟩,⟨(R u91 Z970 91),Z4654,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1645,(R Z5659 u56 56),Z1645,Z1645⟩,⟨(R u82 Z2587 82),Z6726,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3615,Z7633,(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z4809 u8 8) u56 56) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z1957 u104 104),Z6005,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2806,Z6871,Z2806,Z2806⟩⟩,⟨⟨Z660,Z3866,Z660,Z660⟩,⟨(R u91 Z1392 91),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2257 108),(R Z6264 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6998,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z764,Z4254,Z764,Z764⟩,⟨Z1529,(R Z5179 u56 56),Z1529,Z1529⟩,⟨Z2398,Z6469,Z2398,Z2398⟩,⟨Z3233,Z7161,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3432,(R Z7465 u104 104),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u82 Z1027 82),(R (R Z4746 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1726,Z5758,Z1726,Z1726⟩,⟨(R u52 Z2663 52),(R (R Z6766 u21 21) u85 85),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3691,Z7680,(R u74 (R Z511 u66 66) 74)⟩,⟨(R Z1252 u72 72),(R (R Z4831 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2096 121),(R (R Z6052 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2856 u103 103),Z6895,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z691,(R (R Z3986 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1424 91),Z5073,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2273 108),Z6309,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3112 57),Z7035,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z784,Z4366,Z784,Z784⟩,⟨Z1548,(R Z5309 u56 56),Z1548,Z1548⟩,⟨(R Z2430 u103 103),Z6512,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3265,(R (R Z7322 u21 21) u85 85),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3470,(R (R Z7572 u21 21) u85 85),(R (R Z193 u66 66) u72 72)⟩,⟨Z1137,(R (R Z4766 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R Z5839 u56 56),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u101 Z2740 101),Z6792,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3747,Z7754,(R (R Z587 u10 10) u44 44)⟩,⟨(R u82 Z1344 82),(R (R Z4854 u8 8) u72 72),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2148,Z6098,Z2148,Z2148⟩,⟨(R u57 Z2929 57),(R (R Z6933 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z712,(R (R (R Z4035 u8 8) u56 56) u72 72),Z712,Z712⟩,⟨(R Z1495 u85 85),Z5099,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2322 101),Z6345,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,Z7080,Z3172,Z3172⟩⟩,⟨⟨Z813,Z4466,Z813,Z813⟩,⟨(R u91 Z1584 91),(R Z5412 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2461 u44 44),(R Z6609 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3297,Z7351,Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3317,(R (R Z7411 u21 21) u85 85),(R u1 Z8 1)⟩,⟨(R u82 Z922 82),(R Z4574 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1624,(R Z5538 u56 56),Z1624,Z1624⟩,⟨Z2541,Z6683,Z2541,Z2541⟩⟩,⟨⟨(R Z323 u8 8),Z3574,(R (R (R Z7609 u21 21) u85 85) u104 104),(R Z323 u8 8)⟩,⟨(R Z1196 u85 85),(R (R Z4794 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1892 101),Z5966,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2794,(R Z6840 u104 104),Z2794,Z2794⟩⟩,⟨⟨Z618,Z3824,Z7834,Z618⟩,⟨(R u91 Z1379 91),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2203 108),Z6168,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2956 57),(R Z6974 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z750,Z4186,Z750,Z750⟩,⟨Z1516,Z5155,Z1516,Z1516⟩,⟨Z2375,(R (R Z6437 u21 21) u85 85),Z2375,Z2375⟩,⟨Z3200,Z7126,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,Z7438,(R u1 Z89 1)⟩,⟨(R u91 Z979 91),Z4666,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1649,(R Z5702 u56 56),Z1649,Z1649⟩,⟨(R u99 Z2632 99),Z6732,(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨(R u74 Z486 74),Z3632,Z7646,(R u74 Z486 74)⟩,⟨Z1231,(R (R Z4814 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u37 Z1972 37),Z6021,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2827 u56 56),Z6876,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z669,Z3875,Z669,Z669⟩,⟨(R u27 Z1396 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2261 108),Z6274,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7011 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z770,Z4274,Z770,Z770⟩,⟨Z1535,Z5184,Z1535,Z1535⟩,⟨Z2405,Z6475,Z2405,Z2405⟩,⟨Z3245,Z7166,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z161,Z3439,Z7476,Z161⟩,⟨Z1095,(R (R Z4753 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1737 u38 38),(R Z5775 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u52 Z2672 52) u56 56),Z6773,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3707,Z7695,(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4839 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2109 121),Z6060,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2889,Z6900,Z2889,Z2889⟩⟩,⟨⟨Z700,(R (R Z3999 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1428 91),Z5080,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2278 37),(R Z6318 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3136 121),Z7057,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z793,Z4402,Z793,Z793⟩,⟨Z1552,(R Z5348 u56 56),Z1552,Z1552⟩,⟨Z2435,Z6526,Z2435,Z2435⟩,⟨Z3271,(R (R Z7330 u21 21) u85 85),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3527,(R (R Z7577 u21 21) u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1141,(R (R Z4772 u8 8) u72 72),Z1141,Z1141⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z5850,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2760,(R (R (R Z6810 u21 21) u85 85) u104 104),Z2760,Z2760⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3754,Z7760,(R (R Z591 u10 10) u44 44)⟩,⟨(R u74 Z1349 74),(R (R Z4858 u8 8) u72 72),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2155 108),(R (R Z6117 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2934 121),(R Z6938 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4058,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1500,Z5116,Z1500,Z1500⟩,⟨Z2336,(R (R Z6404 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3178,(R (R Z7097 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z822,Z4494,Z822,Z822⟩,⟨(R u91 Z1591 91),Z5441,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2467 108),(R Z6620 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3301,Z7359,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R (R Z7417 u21 21) u85 85),(R u1 Z18 1)⟩,⟨(R u82 (R Z932 u66 66) 82),(R Z4606 u56 56),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨Z1629,Z5587,Z1629,Z1629⟩,⟨(R u52 Z2553 52),Z6713,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3591,(R (R Z7620 u21 21) u85 85),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1200 u85 85),(R (R Z4798 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1903 101),(R (R Z5978 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2798,Z6846,Z2798,Z2798⟩⟩,⟨⟨Z642,Z3840,Z7842,Z642⟩,⟨(R u91 Z1383 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u99 Z2214 99),(R (R Z6244 u21 21) u85 85),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 Z2976 121),Z6980,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z754,Z4214,Z754,Z754⟩,⟨Z1520,Z5166,Z1520,Z1520⟩,⟨Z2379,(R (R Z6441 u21 21) u85 85),Z2379,Z2379⟩,⟨Z3205,Z7134,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3378,(R Z7445 u104 104),(R u1 Z100 1)⟩,⟨Z989,Z4702,Z989,Z989⟩,⟨Z1653,Z5736,Z1653,Z1653⟩,⟨(R u52 Z2649 52),Z6737,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u74 Z497 74),Z3639,(R Z7661 u104 104),(R u74 Z497 74)⟩,⟨Z1238,(R (R Z4821 u8 8) u72 72),Z1238,Z1238⟩,⟨(R (R Z2032 u38 38) u56 56),Z6030,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2833,Z6883,Z2833,Z2833⟩⟩,⟨⟨Z674,Z3881,Z674,Z674⟩,⟨(R u27 Z1400 27),(R Z5038 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2265 108),(R (R Z6297 u21 21) u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3052,Z7022,Z3052,Z3052⟩⟩,⟨⟨Z774,Z4294,Z774,Z774⟩,⟨Z1539,Z5190,Z1539,Z1539⟩,⟨Z2412,Z6485,Z2412,Z2412⟩,⟨Z3252,(R (R Z7294 u21 21) u85 85),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3447,Z7481,(R Z166 u8 8)⟩,⟨Z1115,(R (R Z4757 u8 8) u72 72),Z1115,Z1115⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z5784 u56 56),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u37 Z2706 37),(R (R Z6780 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3716,Z7721,(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4846 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2134,(R Z6071 u104 104),Z2134,Z2134⟩,⟨(R (R Z2908 u104 104) u116 116),Z6921,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4011 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1447,(R Z5084 u56 56),Z1447,Z1447⟩,⟨(R u101 Z2304 101),Z6328,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3143 121),(R (R Z7069 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4430,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1559 27),Z5375,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2443,Z6552,Z2443,Z2443⟩,⟨Z3280,Z7337,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z264,Z3539,(R (R Z7583 u21 21) u85 85),Z264⟩,⟨Z1158,(R (R Z4778 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u52 Z1834 52),(R Z5857 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6816 u21 21) u85 85),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z596,Z3760,Z7767,Z596⟩,⟨(R u82 (R u74 Z1353 74) 82),(R (R Z4865 u8 8) u72 72),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6126,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2939 121),Z6944,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z725,Z4110,Z725,Z725⟩,⟨Z1504,Z5128,Z1504,Z1504⟩,⟨Z2345,(R (R Z6410 u21 21) u85 85),Z2345,Z2345⟩,⟨Z3182,(R (R Z7104 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R Z827 u72 72),Z4522,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1598 91),Z5461,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2474 108),(R Z6625 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3305,(R Z7372 u104 104),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3339,(R (R Z7422 u21 21) u85 85),(R u65 Z28 65)⟩,⟨(R u27 Z941 27),(R Z4634 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1641,Z5606,Z1641,Z1641⟩,⟨(R u82 Z2577 82),Z6720,(R u82 Z2577 82),(R u82 Z2577 82)⟩⟩,⟨⟨(R u1 Z417 1),Z3599,(R (R Z7625 u21 21) u85 85),(R u1 Z417 1)⟩,⟨Z1206,(R (R Z4802 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u101 Z1938 101),Z5986,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2802,(R Z6860 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z647,Z3860,Z647,Z647⟩,⟨(R u91 Z1388 91),(R (R Z4893 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2253 108),Z6250,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2980 121),Z6990,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z759,Z4230,Z759,Z759⟩,⟨Z1525,(R Z5174 u56 56),Z1525,Z1525⟩,⟨Z2386,Z6449,Z2386,Z2386⟩,⟨Z3209,(R Z7150 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3385,Z7451,(R u65 Z117 65)⟩,⟨(R u82 Z1016 82),(R Z4718 u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1657,(R Z5748 u56 56),Z1657,Z1657⟩,⟨(R u52 Z2656 52),Z6745,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3668,Z7673,(R u74 (R Z506 u66 66) 74)⟩,⟨(R Z1248 u72 72),(R (R Z4825 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6042,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2843,Z6889,Z2843,Z2843⟩⟩,⟨⟨Z681,Z3891,Z681,Z681⟩,⟨(R u27 Z1404 27),Z5066,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2269 108),Z6301,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3097 108),Z7028,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z778,Z4342,Z778,Z778⟩,⟨Z1544,Z5257,Z1544,Z1544⟩,⟨Z2421,Z6495,Z2421,Z2421⟩,⟨Z3260,Z7301,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3462,Z7488,(R (R Z188 u66 66) u72 72)⟩,⟨(R u82 Z1133 82),(R (R Z4762 u8 8) u72 72),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u99 Z1799 99),(R Z5798 u56 56),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u101 Z2729 101),Z6787,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3742,(R Z7743 u104 104),(R u91 Z557 91)⟩,⟨(R (R Z1328 u10 10) u18 18),(R (R Z4850 u8 8) u72 72),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6082,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2915 57),Z6927,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4026 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1477,Z5090,Z1477,Z1477⟩,⟨(R u101 Z2313 101),Z6339,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3155,(R Z7074 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z806,Z4450,Z806,Z806⟩,⟨(R u27 Z1570 27),(R Z5399 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2450,Z6568,Z2450,Z2450⟩,⟨Z3291,Z7343,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3550,(R (R (R Z7589 u21 21) u85 85) u104 104),(R Z272 u38 38)⟩,⟨Z1180,(R (R Z4783 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z5871 u56 56),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2780,Z6823,Z2780,Z2780⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3799,(R Z7806 u104 104),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u27 Z1368 27),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u74 Z2163 74),Z6132,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2946,(R (R Z6961 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z729,Z4142,Z729,Z729⟩,⟨Z1508,Z5146,Z1508,Z1508⟩,⟨(R Z2353 u38 38),(R (R (R Z6419 u21 21) u85 85) u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3188,Z7108,Z3188,Z3188⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4538 u56 56),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1614,(R Z5469 u56 56),Z1614,Z1614⟩,⟨Z2488,Z6654,Z2488,Z2488⟩,⟨Z3309,Z7383,Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3314,Z7391,(R u1 Z4 1)⟩,⟨(R u82 Z916 82),Z4562,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1621,(R Z5490 u56 56),Z1621,Z1621⟩,⟨(R u121 Z2525 121),Z6679,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z300,Z3569,(R (R Z7596 u21 21) u85 85),Z300⟩,⟨Z1193,(R (R Z4789 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u37 Z1885 37),Z5956,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2791,Z6834,Z2791,Z2791⟩⟩,⟨⟨(R u108 Z609 108),Z3817,(R Z7815 u104 104),(R u108 Z609 108)⟩,⟨(R u27 Z1376 27),(R (R Z4880 u8 8) u72 72),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2197 108),Z6162,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2952 57),(R (R Z6969 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z739,(R Z4174 u56 56),Z739,Z739⟩,⟨Z1513,Z5152,Z1513,Z1513⟩,⟨Z2368,(R (R Z6429 u21 21) u85 85),Z2368,Z2368⟩,⟨Z3197,Z7118,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,Z7431,(R u1 Z39 1)⟩,⟨(R u91 Z971 91),(R Z4658 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,Z5661,Z1646,Z1646⟩,⟨(R Z2588 u116 116),Z6728,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3616,Z7637,(R u65 Z443 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4810 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1960 37),Z6006,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2817,Z6872,Z2817,Z2817⟩⟩,⟨⟨Z665,Z3868,Z665,Z665⟩,⟨(R u91 Z1393 91),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2258 108),Z6269,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6999,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z765,Z4258,Z765,Z765⟩,⟨Z1530,Z5180,Z1530,Z1530⟩,⟨Z2401,Z6471,Z2401,Z2401⟩,⟨Z3234,Z7162,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3433,(R Z7466 u104 104),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u82 Z1029 82),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1733 u38 38),(R Z5770 u56 56),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2667 52),Z6768,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z512,Z3692,Z7691,Z512⟩,⟨(R Z1253 u72 72),(R (R (R Z4834 u8 8) u56 56) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2100 121),Z6054,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2857 u103 103),Z6896,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z3990 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1425 91),Z5076,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2274 108),Z6310,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3117 57),Z7036,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z787,Z4370,Z787,Z787⟩,⟨Z1549,Z5312,Z1549,Z1549⟩,⟨(R Z2432 u103 103),Z6513,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3267,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3472,(R (R Z7573 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u82 Z1138 82),(R (R Z4768 u8 8) u72 72),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),(R Z5847 u56 56),(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R Z2748 u85 85),(R (R Z6806 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3749,Z7756,(R (R Z588 u10 10) u44 44)⟩,⟨(R u74 Z1345 74),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2150 74),Z6100,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2931 121),Z6934,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z713,(R (R Z4038 u8 8) u72 72),Z713,Z713⟩,⟨Z1496,Z5105,Z1496,Z1496⟩,⟨Z2325,Z6348,Z2325,Z2325⟩,⟨Z3173,Z7081,Z3173,Z3173⟩⟩,⟨⟨Z815,Z4470,Z815,Z815⟩,⟨(R u91 Z1585 91),(R Z5413 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2462 108),(R Z6610 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3298,(R Z7354 u104 104),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R (R Z7412 u21 21) u85 85),(R u1 Z9 1)⟩,⟨(R u82 Z924 82),(R Z4575 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1626,Z5548,Z1626,Z1626⟩,⟨(R u52 Z2542 52),Z6686,(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨(R Z324 u8 8),Z3575,(R (R (R Z7610 u21 21) u85 85) u104 104),(R Z324 u8 8)⟩,⟨(R Z1197 u85 85),(R (R (R Z4795 u8 8) u56 56) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1893 101),Z5969,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2795,Z6842,Z2795,Z2795⟩⟩,⟨⟨Z621,Z3830,Z7835,Z621⟩,⟨(R u91 Z1380 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z6233,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u121 Z2973 121),Z6976,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z751,Z4190,Z751,Z751⟩,⟨Z1517,Z5159,Z1517,Z1517⟩,⟨Z2376,(R (R Z6438 u21 21) u85 85),Z2376,Z2376⟩,⟨Z3201,(R Z7129 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3373,Z7439,(R u1 Z90 1)⟩,⟨(R u91 Z980 91),Z4670,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,(R Z5713 u56 56),Z1650,Z1650⟩,⟨(R u99 Z2636 99),Z6733,(R u99 Z2636 99),(R u99 Z2636 99)⟩⟩,⟨⟨(R u74 Z488 74),Z3633,Z7647,(R u74 Z488 74)⟩,⟨Z1232,(R (R Z4815 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u37 Z1973 37),Z6022,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2829 u56 56),Z6877,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z670,Z3876,Z670,Z670⟩,⟨(R u27 Z1397 27),Z4910,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2262 108),Z6285,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7013 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z771,Z4278,Z771,Z771⟩,⟨Z1536,(R Z5187 u56 56),Z1536,Z1536⟩,⟨Z2406,Z6476,Z2406,Z2406⟩,⟨Z3246,Z7170,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3441,Z7477,(R Z162 u8 8)⟩,⟨Z1109,(R (R Z4754 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1750,Z5778,Z1750,Z1750⟩,⟨(R (R u52 Z2673 52) u56 56),Z6774,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3708,Z7696,(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4842 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2112 u97 97),Z6062,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2894,Z6917,Z2894,Z2894⟩⟩,⟨⟨Z701,(R (R Z4002 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1429 91),Z5081,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2285 37),(R Z6319 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3137 121),Z7058,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z796,Z4414,Z796,Z796⟩,⟨Z1553,Z5361,Z1553,Z1553⟩,⟨Z2437,(R Z6538 u104 104),Z2437,Z2437⟩,⟨Z3274,Z7332,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3530,(R (R Z7578 u21 21) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1145 u85 85),(R (R Z4774 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1818,Z5851,Z1818,Z1818⟩,⟨Z2762,(R (R Z6812 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨(R u74 Z592 74),Z3756,Z7761,(R u74 Z592 74)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R (R Z4861 u8 8) u72 72),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6118 u21 21) u85 85),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2935 121),Z6940,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z717,Z4070,Z717,Z717⟩,⟨Z1501,Z5124,Z1501,Z1501⟩,⟨Z2339,(R (R Z6405 u21 21) u85 85),Z2339,Z2339⟩,⟨Z3179,(R (R (R Z7099 u21 21) u85 85) u104 104),Z3179,Z3179⟩⟩,⟨⟨(R Z824 u72 72),Z4502,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1592 91),Z5443,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2468 108),(R Z6621 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3302,Z7360,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,(R (R Z7418 u21 21) u85 85),(R u65 Z24 65)⟩,⟨(R u82 (R Z933 u66 66) 82),Z4622,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1634,(R Z5594 u56 56),Z1634,Z1634⟩,⟨(R u52 Z2555 52),Z6715,(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3593,(R (R Z7621 u21 21) u85 85),(R (R Z350 u72 72) u103 103)⟩,⟨Z1201,(R (R Z4799 u8 8) u72 72),Z1201,Z1201⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R Z5980 u21 21) u85 85),(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨Z2799,Z6847,Z2799,Z2799⟩⟩,⟨⟨Z643,Z3854,Z7846,Z643⟩,⟨(R u91 Z1384 91),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2250 108),Z6245,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2977 121),Z6981,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z755,Z4218,Z755,Z755⟩,⟨Z1521,Z5169,Z1521,Z1521⟩,⟨Z2380,(R (R Z6442 u21 21) u85 85),Z2380,Z2380⟩,⟨Z3206,Z7135,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3380,Z7447,(R Z113 u35 35)⟩,⟨(R u52 Z999 52),(R Z4710 u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1654,Z5737,Z1654,Z1654⟩,⟨(R u52 Z2650 52),(R Z6740 u104 104),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u74 Z498 74),Z3641,(R Z7662 u104 104),(R u74 Z498 74)⟩,⟨Z1240,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1240,Z1240⟩,⟨(R (R Z2033 u8 8) u38 38),Z6031,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2837,Z6885,Z2837,Z2837⟩⟩,⟨⟨Z675,Z3882,Z675,Z675⟩,⟨(R u27 Z1401 27),(R Z5051 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2266 108),(R (R Z6298 u21 21) u85 85),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3075 u44 44),Z7024,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z775,(R Z4298 u56 56),Z775,Z775⟩,⟨Z1540,Z5214,Z1540,Z1540⟩,⟨Z2414,Z6488,Z2414,Z2414⟩,⟨Z3257,Z7296,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3449,Z7482,(R Z167 u8 8)⟩,⟨(R (R Z1117 u18 18) u21 21),(R (R Z4758 u8 8) u72 72),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z5785 u56 56),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u37 Z2708 37),Z6781,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z550 91),Z3718,Z7724,(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4847 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z6072 u104 104),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R Z2909 u104 104),Z6922,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z705,(R (R Z4014 u8 8) u72 72),Z705,Z705⟩,⟨(R Z1469 u21 21),Z5085,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2307 101),Z6329,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3144 121),Z7070,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4438,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1560 27),(R Z5378 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2444,Z6560,Z2444,Z2444⟩,⟨Z3283,Z7338,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3542,(R (R Z7585 u21 21) u85 85),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1169 u21 21),(R (R (R Z4780 u8 8) u56 56) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u52 Z1837 52),(R Z5863 u56 56),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6817 u21 21) u85 85),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3763,Z7768,(R u108 Z598 108)⟩,⟨(R u27 Z1362 27),(R (R Z4866 u8 8) u72 72),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2160,Z6129,Z2160,Z2160⟩,⟨(R u121 Z2941 121),Z6945,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z726,Z4114,Z726,Z726⟩,⟨Z1505,Z5135,Z1505,Z1505⟩,⟨Z2348,(R (R Z6411 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3184,(R (R Z7105 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R Z828 u72 72),Z4526,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1603,Z5462,Z1603,Z1603⟩,⟨Z2477,(R Z6626 u104 104),Z2477,Z2477⟩,⟨Z3306,(R Z7374 u104 104),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3340,Z7424,(R u65 Z29 65)⟩,⟨(R u27 Z954 27),Z4642,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1642,Z5610,Z1642,Z1642⟩,⟨Z2584,Z6721,Z2584,Z2584⟩⟩,⟨⟨(R u1 Z424 1),Z3602,(R (R Z7626 u21 21) u85 85),(R u1 Z424 1)⟩,⟨Z1212,(R (R Z4803 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u101 Z1939 101),Z5990,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2803,(R Z6861 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z648,Z3861,Z648,Z648⟩,⟨(R u91 Z1389 91),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2254 108),Z6254,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2981 121),(R Z6993 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z760,Z4242,Z760,Z760⟩,⟨Z1526,Z5175,Z1526,Z1526⟩,⟨Z2388,(R Z6461 u104 104),Z2388,Z2388⟩,⟨Z3210,(R Z7151 u104 104),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3386,Z7452,(R u99 (R u65 Z118 65) 99)⟩,⟨(R u82 Z1018 82),Z4722,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1658,(R Z5749 u56 56),Z1658,Z1658⟩,⟨(R u52 Z2657 52),Z6746,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3670,Z7675,(R u74 (R Z507 u66 66) 74)⟩,⟨Z1249,(R (R Z4826 u8 8) u72 72),Z1249,Z1249⟩,⟨Z2064,Z6044,Z2064,Z2064⟩,⟨Z2850,Z6890,Z2850,Z2850⟩⟩,⟨⟨Z685,(R (R Z3974 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1421 91),Z5067,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2270 108),Z6303,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3100 u116 116),Z7029,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z780,Z4350,Z780,Z780⟩,⟨Z1545,(R Z5264 u56 56),Z1545,Z1545⟩,⟨Z2424,Z6496,Z2424,Z2424⟩,⟨Z3262,Z7304,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3463,(R (R Z7567 u21 21) u85 85),(R (R Z189 u66 66) u72 72)⟩,⟨(R u82 Z1134 82),(R (R Z4763 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u99 Z1800 99),(R Z5819 u56 56),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u101 Z2732 101),Z6788,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3743,(R Z7745 u104 104),(R u91 Z558 91)⟩,⟨(R Z1329 u18 18),(R (R Z4851 u8 8) u72 72),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2144 108),Z6092,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2917 57),Z6929,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4030 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1483,Z5091,Z1483,Z1483⟩,⟨(R u101 Z2316 101),Z6341,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3158,Z7076,Z3158,Z3158⟩⟩,⟨⟨Z807,(R Z4454 u56 56),Z807,Z807⟩,⟨(R u27 Z1571 27),(R Z5404 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2451,(R Z6605 u104 104),Z2451,Z2451⟩,⟨Z3292,Z7347,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3551,(R (R Z7591 u21 21) u85 85),(R (R Z294 u66 66) u72 72)⟩,⟨Z1181,(R (R Z4784 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u108 Z1859 108),Z5890,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2781,Z6826,Z2781,Z2781⟩⟩,⟨⟨(R u74 Z605 74),Z3810,(R Z7807 u104 104),(R u74 Z605 74)⟩,⟨(R u27 Z1369 27),(R (R Z4874 u8 8) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2170,Z6146,Z2170,Z2170⟩,⟨(R u57 Z2947 57),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z732,Z4146,Z732,Z732⟩,⟨Z1509,Z5147,Z1509,Z1509⟩,⟨(R Z2354 u38 38),(R (R (R Z6420 u21 21) u85 85) u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3192,Z7112,Z3192,Z3192⟩⟩,⟨⟨(R u82 Z910 82),Z4542,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1616,Z5470,Z1616,Z1616⟩,⟨(R u57 Z2490 57),Z6665,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3310,Z7385,Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3315,Z7395,(R u1 Z5 1)⟩,⟨(R u82 Z918 82),Z4563,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1622,Z5493,Z1622,Z1622⟩,⟨(R u121 Z2529 121),Z6681,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z321 u8 8),Z3570,(R (R (R Z7606 u21 21) u85 85) u104 104),(R Z321 u8 8)⟩,⟨Z1194,(R (R Z4792 u8 8) u72 72),Z1194,Z1194⟩,⟨(R (R u37 Z1888 37) u38 38),Z5958,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2792,Z6836,Z2792,Z2792⟩⟩,⟨⟨(R u108 Z610 108),Z3818,(R Z7816 u104 104),(R u108 Z610 108)⟩,⟨(R u27 Z1377 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R u99 Z2198 99) 108),Z6163,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R u57 Z2953 57),(R (R Z6970 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z747,Z4178,Z747,Z747⟩,⟨Z1514,(R Z5153 u56 56),Z1514,Z1514⟩,⟨Z2371,(R (R Z6430 u21 21) u85 85),Z2371,Z2371⟩,⟨Z3198,Z7122,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,Z7432,(R u1 Z42 1)⟩,⟨(R u91 Z973 91),(R Z4659 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1647,(R Z5689 u56 56),Z1647,Z1647⟩,⟨Z2594,Z6729,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z447 65),Z3619,Z7638,(R u65 Z447 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4811 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 Z1961 37),Z6010,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2821,Z6873,Z2821,Z2821⟩⟩,⟨⟨Z666,Z3873,Z666,Z666⟩,⟨Z1394,(R (R Z4901 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u108 Z2259 108),Z6270,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7000,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z766,Z4266,Z766,Z766⟩,⟨Z1531,Z5181,Z1531,Z1531⟩,⟨Z2403,Z6472,Z2403,Z2403⟩,⟨Z3237,Z7164,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3434,(R Z7467 u104 104),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1032,(R (R Z4751 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1734 u38 38),Z5771,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R u52 Z2669 52) u56 56),Z6769,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3694,Z7692,(R u27 Z518 27)⟩,⟨Z1254,(R (R Z4836 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u121 Z2102 121),Z6056,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2858 u103 103),Z6898,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z3994 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1426 91),Z5078,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2275 108),Z6312,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3118 57),(R (R Z7055 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z789,Z4374,Z789,Z789⟩,⟨Z1550,Z5317,Z1550,Z1550⟩,⟨(R Z2433 u103 103),Z6522,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3268,(R (R Z7327 u21 21) u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3473,(R (R Z7575 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u82 Z1139 82),(R (R Z4770 u8 8) u72 72),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z5848 u56 56),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨Z2753,(R (R Z6807 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3750,Z7757,(R (R Z589 u10 10) u44 44)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R (R Z4856 u8 8) u72 72),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u74 Z2152 74),Z6106,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2932 121),Z6935,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4042 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1498 u85 85),Z5109,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2329,(R (R Z6401 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3174,(R (R Z7095 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z816,Z4482,Z816,Z816⟩,⟨(R u91 Z1586 91),Z5431,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2464,(R Z6612 u104 104),Z2464,Z2464⟩,⟨Z3299,Z7356,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3322,(R (R Z7413 u21 21) u85 85),(R u1 Z11 1)⟩,⟨(R u82 Z927 82),Z4590,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1627,(R Z5568 u56 56),Z1627,Z1627⟩,⟨(R u52 Z2544 52),Z6688,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨Z343,Z3578,(R (R (R Z7611 u21 21) u85 85) u104 104),Z343⟩,⟨(R Z1198 u85 85),(R (R Z4796 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1901 101),Z5970,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2796,Z6843,Z2796,Z2796⟩⟩,⟨⟨Z639,Z3835,Z7836,Z639⟩,⟨(R u91 Z1381 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u99 Z2207 99),(R (R Z6241 u21 21) u85 85),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u121 Z2974 121),Z6977,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z752,Z4206,Z752,Z752⟩,⟨Z1518,Z5162,Z1518,Z1518⟩,⟨Z2377,(R (R Z6439 u21 21) u85 85),Z2377,Z2377⟩,⟨Z3202,Z7131,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,Z7441,(R u1 Z91 1)⟩,⟨(R u91 Z982 91),Z4686,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1651,(R Z5734 u56 56),Z1651,Z1651⟩,⟨(R u99 Z2639 99),(R (R Z6735 u21 21) u85 85),(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨(R u74 Z491 74),Z3635,Z7649,(R u74 Z491 74)⟩,⟨Z1234,(R (R Z4819 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u37 Z1974 37),Z6024,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2830 u56 56),Z6881,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z671,Z3879,Z671,Z671⟩,⟨(R u27 Z1398 27),Z4914,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2263 108),Z6288,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7014 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z772,Z4286,Z772,Z772⟩,⟨Z1537,(R Z5188 u56 56),Z1537,Z1537⟩,⟨Z2407,Z6481,Z2407,Z2407⟩,⟨Z3247,Z7171,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3443,Z7478,(R Z163 u8 8)⟩,⟨Z1110,(R (R Z4755 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1752,(R Z5779 u56 56),Z1752,Z1752⟩,⟨Z2700,Z6776,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z544 91),Z3713,Z7718,(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4843 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2117,(R Z6069 u104 104),Z2117,Z2117⟩,⟨Z2900,(R (R Z6919 u21 21) u85 85),Z2900,Z2900⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4006 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1430 91),Z5082,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2290 37),(R Z6320 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3138 121),Z7065,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4422,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1554 27),(R Z5369 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2438,Z6546,Z2438,Z2438⟩,⟨Z3276,Z7333,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3531,(R (R (R Z7580 u21 21) u85 85) u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1148,(R (R Z4776 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u52 Z1830 52),Z5852,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2771,(R (R Z6813 u21 21) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R u74 Z593 74),Z3757,Z7762,(R u74 Z593 74)⟩,⟨(R u82 Z1351 82),(R (R Z4863 u8 8) u72 72),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 Z2157 108),Z6122,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2936 121),Z6941,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z721,Z4090,Z721,Z721⟩,⟨Z1502,Z5125,Z1502,Z1502⟩,⟨Z2341,(R (R Z6406 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3180,(R (R Z7101 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R Z825 u72 72),Z4506,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1596 91),Z5452,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2471,(R Z6622 u104 104),Z2471,Z2471⟩,⟨Z3303,Z7361,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3333,(R (R Z7420 u21 21) u85 85),(R u65 Z25 65)⟩,⟨(R u82 (R Z934 u66 66) 82),Z4626,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z1635,Z5596,Z1635,Z1635⟩,⟨Z2573,Z6716,Z2573,Z2573⟩⟩,⟨⟨(R Z352 u103 103),Z3594,(R (R Z7622 u21 21) u85 85),(R Z352 u103 103)⟩,⟨Z1202,(R (R Z4800 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u101 Z1936 101),Z5982,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2800,(R Z6857 u104 104),Z2800,Z2800⟩⟩,⟨⟨Z644,Z3858,Z7848,Z644⟩,⟨(R u91 Z1385 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2251 108),Z6248,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2978 121),Z6982,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z757,Z4222,Z757,Z757⟩,⟨Z1522,Z5171,Z1522,Z1522⟩,⟨Z2381,(R (R Z6445 u21 21) u85 85),Z2381,Z2381⟩,⟨Z3207,Z7136,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3382,Z7448,(R u65 Z115 65)⟩,⟨(R u52 Z1008 52),(R Z4714 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1655,Z5740,Z1655,Z1655⟩,⟨(R u52 Z2651 52),Z6742,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u74 Z501 74),Z3661,(R Z7664 u104 104),(R u74 Z501 74)⟩,⟨Z1242,(R (R Z4823 u8 8) u72 72),Z1242,Z1242⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6032,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2839,Z6886,Z2839,Z2839⟩⟩,⟨⟨Z679,Z3883,Z679,Z679⟩,⟨(R u27 Z1402 27),Z5057,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2267 108),(R (R Z6299 u21 21) u85 85),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u108 Z3090 108),Z7025,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z776,Z4306,Z776,Z776⟩,⟨Z1541,Z5215,Z1541,Z1541⟩,⟨Z2418,Z6489,Z2418,Z2418⟩,⟨Z3258,Z7297,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z175,Z3456,Z7486,Z175⟩,⟨(R (R Z1120 u18 18) u21 21),(R (R Z4759 u8 8) u72 72),(R (R Z1120 u18 18) u21 21),(R (R Z1120 u18 18) u21 21)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5786,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u37 Z2712 37),Z6782,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3719,Z7730,(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4848 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6078,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6924 u104 104),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z706,(R (R Z4018 u8 8) u72 72),Z706,Z706⟩,⟨Z1470,Z5086,Z1470,Z1470⟩,⟨(R u101 Z2310 101),Z6332,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3149 121),Z7071,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4442,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1564 27),Z5380,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2445,Z6564,Z2445,Z2445⟩,⟨(R Z3288 u56 56),Z7340,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3545,(R (R Z7586 u21 21) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1170 u21 21),(R (R Z4781 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z5869 u56 56),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R Z2778 u38 38),Z6819,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z602 74),Z3787,(R Z7803 u104 104),(R u74 Z602 74)⟩,⟨(R u27 Z1365 27),(R (R Z4867 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u74 Z2161 74),Z6130,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2943 121),(R (R Z6959 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z727,Z4126,Z727,Z727⟩,⟨Z1506,Z5136,Z1506,Z1506⟩,⟨(R Z2350 u38 38),(R (R (R Z6417 u21 21) u85 85) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3186,(R (R Z7106 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R Z829 u72 72),Z4530,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u108 Z2480 108),(R Z6627 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3307,(R Z7375 u104 104),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3341,(R Z7426 u104 104),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),Z4646,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1643,Z5625,Z1643,Z1643⟩,⟨(R u82 Z2585 82),(R Z6723 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3603,(R (R Z7630 u21 21) u85 85),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1222 u8 8),(R (R Z4806 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1940 101),(R Z5998 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2804,(R Z6862 u104 104),Z2804,Z2804⟩⟩,⟨⟨Z654,Z3863,Z654,Z654⟩,⟨(R u91 Z1390 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2255 108),(R Z6261 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2982 121),Z6995,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z761,Z4246,Z761,Z761⟩,⟨Z1527,Z5177,Z1527,Z1527⟩,⟨Z2389,(R Z6462 u104 104),Z2389,Z2389⟩,⟨Z3211,Z7158,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3388,(R Z7462 u104 104),(R u65 Z125 65)⟩,⟨Z1021,Z4726,Z1021,Z1021⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5752,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2661 52),Z6747,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3689,Z7676,(R u74 (R Z509 u66 66) 74)⟩,⟨(R Z1250 u72 72),(R (R Z4827 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u57 Z2067 57),(R (R Z6050 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2853 u103 103),Z6891,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z686,(R (R Z3978 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1422 91),Z5070,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2271 108),Z6305,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3105,Z7030,Z3105,Z3105⟩⟩,⟨⟨Z781,(R Z4354 u56 56),Z781,Z781⟩,⟨Z1546,(R Z5294 u56 56),Z1546,Z1546⟩,⟨Z2427,Z6509,Z2427,Z2427⟩,⟨Z3263,(R (R Z7320 u21 21) u85 85),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3465,(R (R Z7568 u21 21) u85 85),(R (R Z190 u66 66) u72 72)⟩,⟨Z1135,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1135,Z1135⟩,⟨(R u99 Z1801 99),Z5829,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u101 Z2734 101),Z6790,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z560,Z3745,(R Z7746 u104 104),Z560⟩,⟨(R Z1330 u10 10),(R (R Z4852 u8 8) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2145 108),Z6095,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2918 57),Z6930,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 Z710 74),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1489,Z5092,Z1489,Z1489⟩,⟨(R u101 Z2317 101),Z6343,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3162,Z7077,Z3162,Z3162⟩⟩,⟨⟨Z809,Z4458,Z809,Z809⟩,⟨(R u27 Z1572 27),(R Z5408 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2455,(R Z6606 u104 104),Z2455,Z2455⟩,⟨Z3293,Z7348,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3563,(R (R Z7592 u21 21) u85 85),(R (R Z295 u66 66) u72 72)⟩,⟨Z1182,(R (R Z4786 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u37 Z1879 37),(R (R Z5902 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2784,Z6827,Z2784,Z2784⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3811,(R Z7809 u104 104),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1372 27),(R (R Z4876 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2193 u44 44),Z6150,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2948 57),(R (R Z6965 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z733,Z4150,Z733,Z733⟩,⟨Z1510,Z5148,Z1510,Z1510⟩,⟨(R Z2355 u38 38),(R (R Z6425 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3193,Z7113,Z3193,Z3193⟩⟩,⟨⟨(R u82 Z911 82),Z4546,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1617,Z5471,Z1617,Z1617⟩,⟨(R u121 Z2516 121),Z6670,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3311,Z7386,Z3311,Z3311⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3316,Z7396,(R u1 Z7 1)⟩,⟨(R u82 Z920 82),Z4570,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1623,Z5507,Z1623,Z1623⟩,⟨(R Z2537 u97 97),Z6682,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R Z322 u8 8),Z3572,(R (R (R Z7607 u21 21) u85 85) u104 104),(R Z322 u8 8)⟩,⟨(R Z1195 u85 85),(R (R Z4793 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1891 101),Z5965,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2793,Z6837,Z2793,Z2793⟩⟩,⟨⟨(R u108 Z611 108),Z3823,(R Z7817 u104 104),(R u108 Z611 108)⟩,⟨(R u91 Z1378 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u99 Z2201 99) 108),Z6166,(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,⟨(R u57 Z2954 57),Z6972,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z749,Z4182,Z749,Z749⟩,⟨Z1515,Z5154,Z1515,Z1515⟩,⟨Z2374,(R (R Z6432 u21 21) u85 85),Z2374,Z2374⟩,⟨Z3199,Z7123,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z88,Z3359,Z7434,Z88⟩,⟨(R u91 Z977 91),Z4662,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1648,Z5700,Z1648,Z1648⟩,⟨(R Z2620 u35 35),Z6730,(R Z2620 u35 35),(R Z2620 u35 35)⟩⟩,⟨⟨(R u65 Z450 65),Z3620,(R Z7644 u104 104),(R u65 Z450 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4813 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z1962 37),Z6018,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2824,Z6875,Z2824,Z2824⟩⟩,⟨⟨Z668,Z3874,Z668,Z668⟩,⟨(R u27 Z1395 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),Z6273,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7010 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z768,Z4270,Z768,Z768⟩,⟨Z1533,(R Z5183 u56 56),Z1533,Z1533⟩,⟨Z2404,Z6473,Z2404,Z2404⟩,⟨Z3239,Z7165,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z141,Z3437,Z7474,Z141⟩,⟨(R Z1040 u116 116),(R (R Z4752 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1735 u38 38),Z5772,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6771 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3696,Z7694,(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4838 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2106 121),Z6058,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2887,Z6899,Z2887,Z2887⟩⟩,⟨⟨Z699,(R (R Z3998 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1427 91),Z5079,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2276,(R Z6317 u104 104),Z2276,Z2276⟩,⟨(R u121 Z3132 121),Z7056,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z790,Z4390,Z790,Z790⟩,⟨Z1551,Z5330,Z1551,Z1551⟩,⟨(R Z2434 u103 103),Z6525,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3270,(R (R Z7329 u21 21) u85 85),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3475,(R (R Z7576 u21 21) u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u82 Z1140 82),(R (R Z4771 u8 8) u72 72),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5849 u56 56),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2758,(R (R Z6808 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨(R Z590 u44 44),Z3752,Z7758,(R Z590 u44 44)⟩,⟨(R u82 Z1348 82),(R (R Z4857 u8 8) u72 72),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u108 Z2154 108),Z6110,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2933 121),Z6936,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4046 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1499 u85 85),Z5115,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2335,(R (R Z6402 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3175,(R (R Z7096 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z819,Z4486,Z819,Z819⟩,⟨(R u91 Z1590 91),Z5432,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2465,(R Z6618 u104 104),Z2465,Z2465⟩,⟨Z3300,Z7357,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3326,(R (R (R Z7415 u21 21) u85 85) u104 104),(R u1 Z16 1)⟩,⟨(R u82 (R Z930 u66 66) 82),Z4602,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨Z1628,(R Z5581 u56 56),Z1628,Z1628⟩,⟨(R u52 Z2552 52),Z6711,(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3589,(R (R Z7618 u21 21) u85 85),(R (R Z348 u72 72) u103 103)⟩,⟨Z1199,(R (R Z4797 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u101 Z1902 101),(R (R Z5977 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2797,Z6845,Z2797,Z2797⟩⟩,⟨⟨Z640,Z3837,Z7840,Z640⟩,⟨(R u91 Z1382 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u99 Z2211 99),(R (R Z6242 u21 21) u85 85),(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u121 Z2975 121),Z6979,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z753,Z4210,Z753,Z753⟩,⟨Z1519,Z5165,Z1519,Z1519⟩,⟨Z2378,(R (R Z6440 u21 21) u85 85),Z2378,Z2378⟩,⟨Z3204,Z7132,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3376,Z7442,(R u1 Z99 1)⟩,⟨Z985,Z4690,Z985,Z985⟩,⟨Z1652,Z5735,Z1652,Z1652⟩,⟨(R Z2642 u116 116),Z6736,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u74 Z492 74),Z3637,Z7650,(R u74 Z492 74)⟩,⟨Z1236,(R (R Z4820 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2016,Z6028,Z2016,Z2016⟩,⟨(R Z2831 u56 56),Z6882,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z673,Z3880,Z673,Z673⟩,⟨(R u27 Z1399 27),Z5005,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2264 108),Z6289,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7015 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z773,Z4290,Z773,Z773⟩,⟨Z1538,(R Z5189 u56 56),Z1538,Z1538⟩,⟨Z2411,Z6483,Z2411,Z2411⟩,⟨Z3251,Z7172,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3446,Z7480,(R Z164 u8 8)⟩,⟨Z1111,(R (R Z4756 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1755,(R Z5783 u56 56),Z1755,Z1755⟩,⟨(R u37 Z2703 37),Z6777,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z546 91),Z3715,Z7720,(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2122,(R Z6070 u104 104),Z2122,Z2122⟩,⟨(R (R Z2906 u104 104) u116 116),Z6920,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4010 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1446,Z5083,Z1446,Z1446⟩,⟨(R u37 Z2291 37),Z6325,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3142 121),Z7066,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4426,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1558 27),Z5373,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2439,Z6550,Z2439,Z2439⟩,⟨Z3277,(R Z7335 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z247,Z3536,(R (R Z7582 u21 21) u85 85),Z247⟩,⟨Z1154,(R (R Z4777 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1831,(R Z5853 u56 56),Z1831,Z1831⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6815 u21 21) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3758,Z7766,(R u108 (R u74 Z595 74) 108)⟩,⟨(R u74 Z1352 74),(R (R (R Z4864 u8 8) u56 56) u72 72),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6124,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2938 121),Z6943,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z724,Z4102,Z724,Z724⟩,⟨Z1503,Z5127,Z1503,Z1503⟩,⟨Z2342,(R (R Z6409 u21 21) u85 85),Z2342,Z2342⟩,⟨Z3181,(R (R Z7102 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z826,Z4510,Z826,Z826⟩,⟨(R u91 Z1597 91),(R Z5460 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2473 108),(R Z6624 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3304,(R Z7371 u104 104),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R (R Z7421 u21 21) u85 85),(R u65 Z26 65)⟩,⟨(R u82 (R Z935 u66 66) 82),Z4630,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1640,(R Z5604 u56 56),Z1640,Z1640⟩,⟨(R u82 Z2574 82),(R (R Z6718 u21 21) u85 85),(R u82 Z2574 82),(R u82 Z2574 82)⟩⟩,⟨⟨Z406,Z3596,(R (R Z7624 u21 21) u85 85),Z406⟩,⟨Z1203,(R (R Z4801 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u101 Z1937 101),Z5985,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2801,(R Z6858 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z645,Z3859,Z645,Z645⟩,⟨(R u91 Z1387 91),(R (R Z4892 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2252 108),Z6249,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2979 121),Z6986,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,Z4226,Z758,Z758⟩,⟨Z1524,Z5172,Z1524,Z1524⟩,⟨Z2382,(R (R Z6446 u21 21) u85 85),Z2382,Z2382⟩,⟨Z3208,(R Z7146 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3384,Z7450,(R u65 Z116 65)⟩,⟨(R u52 Z1009 52),(R Z4717 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1656,(R Z5747 u56 56),Z1656,Z1656⟩,⟨(R u52 Z2655 52),Z6743,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u74 Z504 74),Z3663,(R Z7665 u104 104),(R u74 Z504 74)⟩,⟨Z1245,(R (R Z4824 u8 8) u72 72),Z1245,Z1245⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6038,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2841,(R (R Z6888 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z680,Z3886,Z680,Z680⟩,⟨(R u27 Z1403 27),Z5065,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2268 108),(R (R Z6300 u21 21) u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3094 108),Z7026,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z777,Z4326,Z777,Z777⟩,⟨Z1542,Z5221,Z1542,Z1542⟩,⟨Z2420,Z6493,Z2420,Z2420⟩,⟨Z3259,(R Z7299 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z187,Z3460,Z7487,Z187⟩,⟨(R u82 Z1132 82),(R (R Z4761 u8 8) u72 72),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5787,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u37 Z2714 37),(R Z6785 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3722,(R Z7742 u104 104),(R u91 Z555 91)⟩,⟨Z1307,(R (R Z4849 u8 8) u72 72),Z1307,Z1307⟩,⟨(R (R Z2141 u10 10) u44 44),Z6080,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R (R Z2911 u104 104) u116 116),Z6926,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z707,(R (R Z4022 u8 8) u72 72),Z707,Z707⟩,⟨Z1476,Z5089,Z1476,Z1476⟩,⟨(R u101 Z2311 101),Z6337,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3150 121),Z7072,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z804,Z4446,Z804,Z804⟩,⟨(R u27 Z1566 27),Z5381,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2449,Z6566,Z2449,Z2449⟩,⟨(R Z3289 u56 56),Z7341,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3546,(R (R Z7587 u21 21) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1174 u21 21),(R (R Z4782 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u99 Z1848 99),(R Z5870 u56 56),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6821 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z603 74),Z3794,(R Z7805 u104 104),(R u74 Z603 74)⟩,⟨(R u27 Z1367 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u74 Z2162 74),Z6131,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2945 121),(R (R Z6960 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z728,Z4130,Z728,Z728⟩,⟨Z1507,Z5141,Z1507,Z1507⟩,⟨(R Z2351 u38 38),(R (R (R Z6418 u21 21) u85 85) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3187,Z7107,Z3187,Z3187⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4534,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1608,Z5466,Z1608,Z1608⟩,⟨(R Z2485 u104 104),(R Z6628 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3308,(R Z7376 u104 104),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3343,Z7428,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u91 Z967 91),Z4650,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1644,(R Z5634 u56 56),Z1644,Z1644⟩,⟨(R u82 Z2586 82),Z6725,(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3613,(R (R Z7631 u21 21) u85 85),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1223 u56 56),(R (R Z4807 u8 8) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1941 101),(R Z6000 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2805,Z6869,Z2805,Z2805⟩⟩,⟨⟨Z656,Z3864,Z656,Z656⟩,⟨(R u91 Z1391 91),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2256 108),(R Z6262 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2998,Z6996,Z2998,Z2998⟩⟩,⟨⟨Z763,Z4250,Z763,Z763⟩,⟨Z1528,Z5178,Z1528,Z1528⟩,⟨Z2392,(R Z6464 u104 104),Z2392,Z2392⟩,⟨Z3219,Z7160,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3390,(R Z7463 u104 104),(R u65 Z126 65)⟩,⟨(R u82 Z1026 82),Z4730,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1712,(R Z5757 u56 56),Z1712,Z1712⟩,⟨(R u52 Z2662 52),Z6764,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3690,Z7679,(R u74 (R Z510 u66 66) 74)⟩,⟨(R Z1251 u72 72),(R (R Z4828 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2093 121),(R (R Z6051 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2855 u103 103),(R Z6893 u104 104),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z687,(R (R Z3982 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1423 91),Z5072,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2272 108),Z6308,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3106 57),Z7034,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z783,Z4358,Z783,Z783⟩,⟨Z1547,Z5297,Z1547,Z1547⟩,⟨(R Z2429 u103 103),Z6510,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3264,(R (R Z7321 u21 21) u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3469,(R (R (R Z7570 u21 21) u85 85) u104 104),(R Z191 u66 66)⟩,⟨Z1136,(R (R Z4765 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u99 Z1811 99),(R Z5832 u56 56),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u101 Z2738 101),Z6791,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z565,Z3746,(R Z7747 u104 104),Z565⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R Z4853 u8 8) u72 72),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6096,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2925 57),Z6931,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z711,(R (R (R Z4034 u8 8) u56 56) u72 72),Z711,Z711⟩,⟨(R Z1494 u85 85),Z5097,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2320 101),Z6344,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3171,Z7079,Z3171,Z3171⟩⟩,⟨⟨Z810,Z4462,Z810,Z810⟩,⟨(R u91 Z1580 91),Z5411,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2458 u44 44),(R Z6608 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3294,Z7350,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3564,(R (R Z7594 u21 21) u85 85),(R (R Z296 u66 66) u72 72)⟩,⟨Z1183,(R (R Z4787 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u37 Z1880 37),(R Z5922 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2786,Z6829,Z2786,Z2786⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3813,(R Z7810 u104 104),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1373 27),(R (R Z4877 u8 8) u72 72),(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R (R Z2194 u35 35) u44 44),Z6158,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u57 Z2949 57),(R (R Z6966 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z735,Z4162,Z735,Z735⟩,⟨Z1511,Z5150,Z1511,Z1511⟩,⟨Z2365,(R (R Z6426 u21 21) u85 85),Z2365,Z2365⟩,⟨Z3195,Z7115,Z3195,Z3195⟩⟩,⟨⟨(R u82 Z913 82),Z4550,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1618,Z5481,Z1618,Z1618⟩,⟨(R u121 Z2519 121),Z6672,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3312,Z7387,Z3312,Z3312⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41144 ok41144)
