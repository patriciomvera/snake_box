import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s27494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 8265096200508301541416) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 7305703363693911605260) (lf 565315) (lf 565315)) (lf 15503777959)) (node (node (lf 11745239175) (lf 107213659177000) (lf 11745239175) (lf 11745239175)) (node (lf 12684992677) (lf 98415418540040) (lf 12684992677) (lf 12684992677)) (node (lf 13758931085) (lf 7305703374689027883040) (lf 13758931085) (lf 13758931085)) (lf 811091)) (node (node (lf 1515673) (lf 900827139937992756) (lf 1515673) (lf 1515673)) (node (lf 12685058213) (lf 103362079621180) (lf 12685058213) (lf 12685058213)) (node (lf 14430052505) (lf 990888681219424304) (lf 14430052505) (lf 14430052505)) (lf 16846250171)) (node (node (lf 122608365609119) (lf 1026915282704957484) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570810909) (lf 6493974564656153624584) (lf 68723570810909) (lf 68723570810909)) (lf 69825498701915) (lf 3375385))) (node (node (node (lf 2483101701) (lf 3195229) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 9371846808334429126708) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276696404162) (lf 1071933684510752780) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 136354744303784)) (node (node (lf 97316510998665) (lf 878287699444989976) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819243183) (lf 135799081926668) (lf 12819243183) (lf 12819243183)) (node (lf 6510223433) (lf 1071944679627030560) (lf 6510223433) (lf 6510223433)) (lf 8121131109)) (node (node (lf 981886983952629915) (lf 1008913531800387648) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466519) (lf 108863664291910) (lf 1466519) (lf 1466519)) (node (lf 1117015867118911640) (lf 891816088902877244) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1139548161054572732)) (node (node (lf 10625756967207516225564) (lf 1026943870007279712) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138589) (lf 792708306576998408) (lf 106115557138589) (lf 106115557138589)) (lf 9371954918371161129118) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 11879653543) (lf 9371972920119112007752) (lf 11879653543) (lf 11879653543)) (node (lf 44535120453701) (lf 6493992588950267789338) (lf 44535120453701) (lf 44535120453701)) (lf 1024101)) (node (node (lf 98966516727954) (lf 878307491057238046) (lf 98966516727954) (lf 98966516727954)) (node (lf 4362477609) (lf 1112492472791433248) (lf 4362477609) (lf 4362477609)) (node (lf 14832804051) (lf 8117414159328276348964) (lf 14832804051) (lf 14832804051)) (lf 16443547861)) (node (node (lf 88521223397517) (lf 1135024766928781398) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639513) (lf 130849266335795) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 990899678751719492) (lf 16846151899) (lf 16846151899)) (lf 8658083961)) (node (node (lf 123705863905425) (lf 7379472334386467536924) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341883) (lf 8191246156226359771144) (lf 8523341883) (lf 8523341883)) (lf 123710025212065) (lf 3473717))) (node (node (node (lf 900812294652559497) (lf 3473785) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 128655344124076) (lf 806221308240166920) (lf 128655344124076) (lf 128655344124076)) (node (lf 876623) (lf 8781532969282489057306) (lf 876623) (lf 876623)) (lf 1144045712428351662)) (node (node (lf 1253401) (lf 1144021519011135528) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 135800692932644) (lf 434227) (lf 434227)) (node (lf 12618104422856248672278) (lf 999889285820432420) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2040053)) (node (node (lf 14832345229) (lf 900805697045331996) (lf 14832345229) (lf 14832345229)) (node (lf 12685107355) (lf 6936606350433440595976) (lf 12685107355) (lf 12685107355)) (node (lf 139103322218709) (lf 1071978764487606352) (lf 139103322218709) (lf 139103322218709)) (lf 3162371)) (node (node (lf 1859747) (lf 8265105201110486532124) (lf 1859747) (lf 1859747)) (node (lf 70922862534689) (lf 8117261023746805940236) (lf 70922862534689) (lf 70922862534689)) (lf 15369789637) (lf 3522881)))) (node (node (node (node (lf 286727) (lf 3244369) (lf 286727) (lf 286727)) (node (lf 1026919682362613922) (lf 9371846803936382615596) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1614019) (lf 7231970430594467725324) (lf 1614019) (lf 1614019)) (lf 16711999689)) (node (node (lf 11745353863) (lf 107214464483380) (lf 11745353863) (lf 11745353863)) (node (lf 97318390243469) (lf 806232303625043980) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 792721503937757216) (lf 5436465223) (lf 5436465223)) (lf 2007251)) (node (node (lf 1269787) (lf 1116999922052169780) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 103362683437107) (lf 516153) (lf 516153)) (node (lf 15101239449) (lf 8191345257408394657840) (lf 15101239449) (lf 15101239449)) (lf 8389615709)) (node (node (lf 122608365592731) (lf 1026922979286351930) (lf 122608365592731) (lf 122608365592731)) (node (lf 95509714816837451367415836) (lf 720650712538939400) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 69825364451359) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3342685) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 9371954901322555981888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768226848834) (lf 990868892426141708) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1007723)) (node (node (lf 1204243) (lf 1144021517937393688) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 1071955127001006092) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 8781650066171335786528) (lf 6107619411) (lf 6107619411)) (lf 8389566549)) (node (node (lf 18143888236557) (lf 1135014321366990912) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023591) (lf 999907980940656710) (lf 2023591) (lf 2023591)) (node (lf 8255152219) (lf 103362683600956) (lf 8255152219) (lf 8255152219)) (lf 115457138711704186634616894)) (node (node (lf 88521357598865) (lf 1117018061578109028) (lf 88521357598865) (lf 88521357598865)) (node (lf 139101174472861) (lf 7305757404690416893960) (lf 139101174472861) (lf 139101174472861)) (lf 53332690051153) (lf 3326241))) (node (node (node (lf 9740205143286557491204) (lf 3309935) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416524453) (lf 9150593983432754987092) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 6936768489915630878746) (lf 13490512069) (lf 13490512069)) (lf 1639378441198141484)) (node (node (lf 116560313417880) (lf 1116999920575774750) (lf 116560313417880) (lf 116560313417880)) (node (lf 106114751783081) (lf 135800424103968) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804051) (lf 8781532974780047196196) (lf 14832804051) (lf 14832804051)) (lf 1040503)) (node (node (lf 12684861595) (lf 1135030264486920288) (lf 12684861595) (lf 12684861595)) (node (lf 16711622837) (lf 12013535312) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 990900775847329862) (lf 1810525) (lf 1810525)) (lf 8658083905)) (node (node (lf 8264866511433774596240) (lf 9150359765465805717532) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575583) (lf 999873890375827464) (lf 12953575583) (lf 12953575583)) (lf 6913040483) (lf 3424567))) (node (node (node (lf 1206980094170578948) (lf 3219847) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538393350181) (lf 1112479277041090568) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695949) (lf 990876586591518746) (lf 1695949) (lf 1695949)) (lf 909361)) (node (node (lf 1261038684137005078) (lf 900827139401121836) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1466531) (lf 98418102501424) (lf 1466531) (lf 1466531)) (node (lf 14430134471) (lf 8781496952580097933360) (lf 14430134471) (lf 14430134471)) (lf 8523849851)) (node (node (lf 1302559) (lf 1134992877669023772) (lf 1302559) (lf 1302559)) (node (lf 16845856923) (lf 8117197971152999383048) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218653) (lf 1071977666184069212) (lf 139103322218653) (lf 139103322218653)) (lf 3383707)) (node (node (lf 55528894308389) (lf 9298167905236374257692) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691421857) (lf 6936696424625011425292) (lf 106115691421857) (lf 106115691421857)) (lf 16443547813) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 6912548903) (lf 9371909854331165917228) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 882782498147827724) (lf 1613893) (lf 1613893)) (lf 16711983273)) (node (node (lf 113261375897744) (lf 116561319952468) (lf 113261375897744) (lf 113261375897744)) (node (lf 1433647) (lf 1112485874379390988) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 8781496943784004911136) (lf 7449731143) (lf 7449731143)) (lf 2056419)) (node (node (lf 85232590957989897477251082) (lf 900827140340645946) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93696104730989123072213014) (lf 891820490371940420) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101141145) (lf 999895882890199088) (lf 15101141145) (lf 15101141145)) (lf 8389566557)) (node (node (lf 1318945) (lf 1026930675867746376) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 720650715760164872) (lf 106115557187741) (lf 106115557187741)) (lf 105785658228184424664121374) (lf 3244315))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 9372062987713613070400) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821735768159698950) (lf 6493974574551758274586) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16846282987)) (node (node (lf 1269907) (lf 900827138327379996) (lf 1269907) (lf 1269907)) (node (lf 16040452263) (lf 891797393312735258) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 7305703376888051138596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7852433461)) (node (node (lf 51129237069837) (lf 1117002671837872200) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 120952453726259) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 891820483728162884) (lf 6376087579) (lf 6376087579)) (lf 140203773386943)) (node (node (lf 123705863954577) (lf 8264852999531353325596) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100905906333) (lf 846751505326768136) (lf 139100905906333) (lf 139100905906333)) (lf 53332689952801) (lf 3375401))) (node (node (node (lf 84122371432583) (lf 3424627) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879653513) (lf 9298167937122211463254) (lf 11879653513) (lf 11879653513)) (node (lf 13490512009) (lf 8191147086930162090010) (lf 13490512009) (lf 13490512009)) (lf 8523735143)) (node (node (lf 5838725143) (lf 878300894658461736) (lf 5838725143) (lf 5838725143)) (node (lf 106114751766673) (lf 882803944261713956) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443416773) (lf 891802894763343908) (lf 16443416773) (lf 16443416773)) (lf 2089207)) (node (node (lf 121508719730843) (lf 1144039662764933220) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416524441) (lf 135804451029084) (lf 12416524441) (lf 12416524441)) (node (lf 53332555767837) (lf 8781641079862801956934) (lf 53332555767837) (lf 53332555767837)) (lf 70926889590849)) (node (node (lf 8265006124671490523280) (lf 8264979100320919928860) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325179) (lf 990866693402886152) (lf 17114325179) (lf 17114325179)) (lf 8634112179769926238370) (lf 3440955))) (node (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702989) (lf 1112496869227397128) (lf 3288702989) (lf 3288702989)) (node (lf 1695939) (lf 8191345245313766752282) (lf 1695939) (lf 1695939)) (lf 1056849)) (node (node (lf 10268893321) (lf 1135014320024813612) (lf 10268893321) (lf 10268893321)) (node (lf 93091568025198314593337380) (lf 1112519961656279088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 8117450194722365145136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8255266875)) (node (node (lf 88521357615255) (lf 1144001176435408926) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026781) (lf 5903651732698609958920) (lf 35738222026781) (lf 35738222026781)) (lf 9298167940976811344076) (lf 3260681)) (node (node (lf 88255274378863047984037892) (lf 9372080982320913285148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557105825) (lf 8191075021639542636556) (lf 106115557105825) (lf 106115557105825)) (lf 1892455) (lf 3162439)))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 9372062976718496792620) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 891789697402585100) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 136354878750888)) (node (node (lf 11879456909) (lf 126456924602470) (lf 11879456909) (lf 11879456909)) (node (lf 1450159) (lf 1112496869495832588) (lf 1450159) (lf 1450159)) (node (lf 1695943) (lf 891800692518862880) (lf 1695943) (lf 1695943)) (lf 1859763)) (node (node (lf 102815008776339) (lf 1144021520219095098) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515671) (lf 1112510067393658948) (lf 1515671) (lf 1515671)) (node (lf 1008923978503880856) (lf 8781532987974186729532) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 139104664395965)) (node (node (lf 53328528777241) (lf 1026937272937513044) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021045) (lf 8781388844198808289288) (lf 139100906021045) (lf 139100906021045)) (lf 140202699579551) (lf 3391773))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218145800) (lf 9371909869724328706120) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486430125394151096454) (lf 720660608143589402) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 876645)) (node (node (lf 12147957907) (lf 1008913529384468508) (lf 12147957907) (lf 12147957907)) (node (lf 35737416622121) (lf 990890334647713818) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879364) (lf 792723702961012772) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16712114357)) (node (node (lf 51131384602653) (lf 1117009268907638868) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543129) (lf 122052099571763) (lf 4362543129) (lf 4362543129)) (node (lf 14832853203) (lf 999906875724660804) (lf 14832853203) (lf 14832853203)) (lf 1148553160883421374)) (node (node (lf 106113677893777) (lf 7822176177757792567324) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592303) (lf 8781532959386884407304) (lf 4362592303) (lf 4362592303)) (lf 70925010313249) (lf 3408175))) (node (node (node (lf 756688309946753158) (lf 3375481) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12550791341) (lf 9372063005305799114848) (lf 12550791341) (lf 12550791341)) (node (lf 13490495625) (lf 8117414153830718210074) (lf 13490495625) (lf 13490495625)) (lf 1144045712696983758)) (node (node (lf 14429642899) (lf 1008913530189774888) (lf 14429642899) (lf 14429642899)) (node (lf 797232803100295312) (lf 98417297195044) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832804037) (lf 90168544067620) (lf 14832804037) (lf 14832804037)) (lf 1693423836756623476)) (node (node (lf 103914654638221) (lf 1135043458626453624) (lf 103914654638221) (lf 103914654638221)) (node (lf 11585104751533025091634) (lf 5682227753418909384712) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839366271999406669852) (lf 1071965571556163654) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658034785)) (node (node (lf 11208532131) (lf 8412616103305648078876) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 5903651734897633214476) (lf 1581121) (lf 1581121)) (lf 55531981545509) (lf 3277117))) (node (node (node (lf 112161729937549) (lf 3539327) (lf 112161729937549) (lf 112161729937549)) (node (lf 4094009357) (lf 135798813491208) (lf 4094009357) (lf 4094009357)) (node (lf 1925315) (lf 738678305187987488) (lf 1925315) (lf 1925315)) (lf 974965)) (node (node (lf 12416458905) (lf 1026927929101942830) (lf 12416458905) (lf 12416458905)) (node (lf 12685090997) (lf 1112496872717058108) (lf 12685090997) (lf 12685090997)) (node (lf 15101255881) (lf 891809488611885104) (lf 15101255881) (lf 15101255881)) (lf 16980598971)) (node (node (lf 10805829783) (lf 900814493138354220) (lf 10805829783) (lf 10805829783)) (node (lf 68723570860085) (lf 8117261021547782684680) (lf 68723570860085) (lf 68723570860085)) (lf 9298154428528259072156) (lf 3244301)) (node (node (lf 125905424130211) (lf 9371846796239801221150) (lf 125905424130211) (lf 125905424130211)) (node (lf 869299194305052832) (lf 738667310071709708) (lf 869299194305052832) (lf 869299194305052832)) (lf 16040911075) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 9298113868637915480104) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 792710505600253964) (lf 581699) (lf 581699)) (lf 9076870067985174806694)) (node (node (lf 11745353873) (lf 94567664214060) (lf 11745353873) (lf 11745353873)) (node (lf 11611185293) (lf 135798813884424) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 792721500716531744) (lf 14832738445) (lf 14832738445)) (lf 111830139851395718072385586)) (node (node (lf 10805780617) (lf 954870335466537012) (lf 10805780617) (lf 10805780617)) (node (lf 16443220149) (lf 135802303152188) (lf 16443220149) (lf 16443220149)) (node (lf 16711868569) (lf 999895880608383024) (lf 16711868569) (lf 16711868569)) (lf 16846119099)) (node (node (lf 10671579287) (lf 1116987275252531244) (lf 10671579287) (lf 10671579287)) (node (lf 68723570745373) (lf 6936696422425988169736) (lf 68723570745373) (lf 68723570745373)) (lf 69825498701911) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3244381) (lf 4630585349) (lf 4630585349)) (node (lf 11745419399) (lf 9371846811632964010042) (lf 11745419399) (lf 11745419399)) (node (lf 1026937276964839618) (lf 76974404534284) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1925227)) (node (node (lf 97317584773261) (lf 878307490654584856) (lf 97317584773261) (lf 97317584773261)) (node (lf 131404458762415) (lf 990890333708189708) (lf 131404458762415) (lf 131404458762415)) (node (lf 1513262256791076936) (lf 87969520812064) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8121131093)) (node (node (lf 981886983818403986) (lf 1026927930309902400) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564839) (lf 135802974240838) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 990895278289190972) (lf 1794139) (lf 1794139)) (lf 139104597278908)) (node (node (lf 10625756967207516209176) (lf 1117015862554853472) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472885) (lf 8781442887394336833544) (lf 139101174472885) (lf 139101174472885)) (lf 9371954918370892693662) (lf 3178785))) (node (node (node (lf 1122313) (lf 3260781) (lf 1122313) (lf 1122313)) (node (lf 11342766217) (lf 9371981927318366765128) (lf 11342766217) (lf 11342766217)) (node (lf 40136939708425) (lf 7305649328194964455450) (lf 40136939708425) (lf 40136939708425)) (lf 827437)) (node (node (lf 116558702772370) (lf 900827138461597726) (lf 116558702772370) (lf 116558702772370)) (node (lf 97318524526761) (lf 882803943993278496) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916741) (lf 846766898489557028) (lf 14295916741) (lf 14295916741)) (lf 16443547829)) (node (node (lf 103914654638235) (lf 1144031966183538774) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526453) (lf 130853897093200) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 8781650085962545086532) (lf 14967070875) (lf 14967070875)) (lf 70927023808609)) (node (node (lf 123708011454617) (lf 7822194192156302082076) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228243487) (lf 8781541966586139164680) (lf 4228243487) (lf 4228243487)) (lf 15101321377) (lf 3506485))) (node (node (node (lf 106507) (lf 3506553) (lf 106507) (lf 106507)) (node (lf 128655344107682) (lf 806229004821676040) (lf 128655344107682) (lf 128655344107682)) (node (lf 647179) (lf 882790197950447642) (lf 647179) (lf 647179)) (lf 9372022478413690945710)) (node (node (lf 18143619768329) (lf 878300894926897196) (lf 18143619768329) (lf 18143619768329)) (node (lf 483379) (lf 891811144321777712) (lf 483379) (lf 483379)) (node (lf 12618104419007622332438) (lf 1071946879858491428) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16712114361)) (node (node (lf 14832607389) (lf 954848892573876252) (lf 14832607389) (lf 14832607389)) (node (lf 16845873339) (lf 7231754255613330292744) (lf 16845873339) (lf 16845873339)) (node (lf 123709890928797) (lf 122054381387856) (lf 123709890928797) (lf 123709890928797)) (lf 3252619)) (node (node (lf 1351717) (lf 9371909845535072895004) (lf 1351717) (lf 1351717)) (node (lf 70922862469153) (lf 8191048000041778364428) (lf 70922862469153) (lf 70922862469153)) (lf 15369789605) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 1026919682631049378) (lf 8265096202707324796972) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 846753701128798220) (lf 1630403) (lf 1630403)) (lf 16711999657)) (node (node (lf 95668115996806) (lf 107214867136570) (lf 95668115996806) (lf 95668115996806)) (node (lf 103915728511117) (lf 1112477078286237708) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 7231970441589584003104) (lf 6376005711) (lf 6376005711)) (lf 2007219)) (node (node (lf 32437673631771) (lf 1135014320561684532) (lf 32437673631771) (lf 32437673631771)) (node (lf 466967) (lf 103366106546236) (lf 466967) (lf 466967)) (node (lf 16711852233) (lf 8781641067768174051376) (lf 16711852233) (lf 16711852233)) (lf 8658067549)) (node (node (lf 14966579351) (lf 1135009370343440442) (lf 14966579351) (lf 14966579351)) (node (lf 95509714830349899516968988) (lf 8117288043145546956808) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 69825364418591) (lf 3522841))) (node (node (node (lf 1105927) (lf 3162463) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 9298185939426093072448) (lf 1384489) (lf 1384489)) (node (lf 98530627489893313900199942) (lf 999876091680899084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449960547)) (node (node (lf 1812127763) (lf 878288799225069596) (lf 1812127763) (lf 1812127763)) (node (lf 1564847) (lf 98415686975500) (lf 1564847) (lf 1564847)) (node (lf 14430150867) (lf 999887086797176864) (lf 14430150867) (lf 14430150867)) (lf 8389566517)) (node (node (lf 33537319477275) (lf 1144021520621748288) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653869361316282518) (lf 1071965574978715718) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 990895280705208380) (lf 6241869851) (lf 6241869851)) (lf 140204578824415)) (node (node (lf 106113677910169) (lf 1135032460087623780) (lf 106113677910169) (lf 106113677910169)) (node (lf 103915996946589) (lf 846751502105542664) (lf 103915996946589) (lf 103915996946589)) (lf 70925010329693) (lf 3457315))) (node (node (node (lf 9740205152082650513412) (lf 3482023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11342749833) (lf 9298167936022699835476) (lf 11342749833) (lf 11342749833)) (node (lf 13490512069) (lf 7231916395095520575514) (lf 13490512069) (lf 13490512069)) (lf 1957999)) (node (node (lf 1237015) (lf 1135014319085289502) (lf 1237015) (lf 1237015)) (node (lf 97318524493969) (lf 1112510064977739808) (lf 97318524493969) (lf 97318524493969)) (node (lf 14832804037) (lf 882795695508586532) (lf 14832804037) (lf 14832804037)) (lf 974951)) (node (node (lf 14832345243) (lf 1144037463741677664) (lf 14832345243) (lf 14832345243)) (node (lf 12953526441) (lf 16576938064) (lf 12953526441) (lf 12953526441)) (node (lf 51133398294557) (lf 999907975236288582) (lf 51133398294557) (lf 51133398294557)) (lf 70927023611969)) (node (node (lf 8265006124671624773784) (lf 9297933718055750565916) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 1071931485487497224) (lf 17114341567) (lf 17114341567)) (lf 7181475939) (lf 3522871))) (node (node (node (lf 1206988890263601156) (lf 3375485) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26941055082509) (lf 806241099449761800) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679555) (lf 999883785980477466) (lf 1679555) (lf 1679555)) (lf 8657952849)) (node (node (lf 1261038683667218440) (lf 954870334929666092) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466515) (lf 96765009854512) (lf 1466515) (lf 1466515)) (node (lf 14967038151) (lf 846773495559323696) (lf 14967038151) (lf 14967038151)) (lf 8389615675)) (node (node (lf 52229017165851) (lf 774706006990356510) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150620029082) (lf 8190984947447971807240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510330736797) (lf 1071978765695696990) (lf 121510330736797) (lf 121510330736797)) (lf 3178761)) (node (node (lf 55528894341157) (lf 9371954881531346681884) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691323553) (lf 7231844329804901122060) (lf 106115691323553) (lf 106115691323553)) (lf 15369543845) (lf 3260741)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 6912532515) (lf 9298167914032467279916) (lf 6912532515) (lf 6912532515)) (node (lf 55531042054213) (lf 8117450174931155845132) (lf 55531042054213) (lf 55531042054213)) (lf 15369576617)) (node (node (lf 113261375897734) (lf 117660831580246) (lf 113261375897734) (lf 113261375897734)) (node (lf 11142328850567662002214) (lf 846775145632071692) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449862223) (lf 846764699466301472) (lf 7449862223) (lf 7449862223)) (lf 2056403)) (node (node (lf 85232590957988797898440714) (lf 1008913531397734458) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515699) (lf 107764152664132) (lf 1515699) (lf 1515699)) (node (lf 16711950489) (lf 1071953476928258096) (lf 16711950489) (lf 16711950489)) (lf 8389369917)) (node (node (lf 18144022470681) (lf 1135017066924834888) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472891) (lf 738665111048454152) (lf 139101174472891) (lf 139101174472891)) (lf 140202833862871) (lf 3277083))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061833) (lf 9372081002112122585152) (lf 31339370061833) (lf 31339370061833)) (node (lf 127008023060679) (lf 6936696432321592819738) (lf 127008023060679) (lf 127008023060679)) (lf 1958123)) (node (node (lf 1728659) (lf 954870333855924252) (lf 1728659) (lf 1728659)) (node (lf 16040583343) (lf 891811142845382682) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 792723699739787300) (lf 1744981) (lf 1744981)) (lf 16980582645)) (node (node (lf 51131384569883) (lf 1135017070347386952) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825639449) (lf 120958292295760) (lf 3825639449) (lf 3825639449)) (node (lf 6107586587) (lf 8117459212916736180292) (lf 6107586587) (lf 6107586587)) (lf 1148555360443678942)) (node (node (lf 123708011454623) (lf 9371657643955939688476) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401697964) (lf 7305793433487435923464) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 70925010329633) (lf 3408169))) (node (node (node (lf 92919001391241) (lf 3473779) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524425) (lf 9298185957018279116896) (lf 12416524425) (lf 12416524425)) (node (lf 13490512009) (lf 792718205402873882) (lf 13490512009) (lf 13490512009)) (lf 7449927727)) (node (node (lf 10671562903) (lf 878307491728326696) (lf 10671562903) (lf 10671562903)) (node (lf 106114751733905) (lf 1112496871106445348) (lf 106114751733905) (lf 106114751733905)) (node (lf 1745093) (lf 990882084149657636) (lf 1745093) (lf 1745093)) (lf 2023655)) (node (node (lf 10805813389) (lf 1117019164512288870) (lf 10805813389) (lf 10805813389)) (node (lf 9150449853405299277976) (lf 122057804218462) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057693) (lf 990900778263347270) (lf 68725987057693) (lf 68725987057693)) (lf 8658067553)) (node (node (lf 1335331) (lf 8412553052910864777244) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 8781650052977196253192) (lf 12819226783) (lf 12819226783)) (lf 1876069) (lf 3506491))) (node (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124849165) (lf 891811141637423112) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794255) (lf 6493992592248802672672) (lf 1794255) (lf 1794255)) (lf 1056817)) (node (node (lf 1253527) (lf 878307492130979886) (lf 1253527) (lf 1253527)) (node (lf 11363716799950966136882) (lf 98418102894640) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101255893) (lf 8191237171017337569328) (lf 15101255893) (lf 15101255893)) (lf 17114833147)) (node (node (lf 10805829787) (lf 783720902826508332) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311931) (lf 6936669400828223897608) (lf 68723839311931) (lf 68723839311931)) (lf 8265136760400524181660) (lf 3326217)) (node (node (lf 88255274414891845003001860) (lf 7895981169550786134046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115288670369) (lf 720652914783420428) (lf 106115288670369) (lf 106115288670369)) (lf 61029808136231) (lf 3211591)))) (node (node (node (node (lf 1597603) (lf 3473751) (lf 1597603) (lf 1597603)) (node (lf 11342766215) (lf 9372080991117006307372) (lf 11342766215) (lf 11342766215)) (node (lf 125908377247941) (lf 891789700623810572) (lf 125908377247941) (lf 125908377247941)) (lf 126459139653800)) (node (node (lf 10805715081) (lf 136352529252472) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 891811141905858572) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 891800695740088352) (lf 16040845519) (lf 16040845519)) (lf 9224480056518695862450)) (node (node (lf 120409073901723) (lf 900827140743299136) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023609) (lf 999906881429028932) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227672) (lf 882808889648119868) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 139105000128732)) (node (node (lf 53330676293657) (lf 1135023663994601556) (lf 53330676293657) (lf 53330676293657)) (node (lf 103916399599773) (lf 738665114269679624) (lf 103916399599773) (lf 103916399599773)) (lf 9371954918371161194702) (lf 3490077))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 9298167929425630068808) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 8117288053041151606810) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1024107)) (node (node (lf 12147990681) (lf 1116999920441557020) (lf 12147990681) (lf 12147990681)) (node (lf 3288719401) (lf 1071955127940530202) (lf 3288719401) (lf 3288719401)) (node (lf 1531287651155091538) (lf 7231970443788607258660) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980549861)) (node (node (lf 51131384569869) (lf 1135023667417153620) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120705081) (lf 122057803939920) (lf 8120705081) (lf 8120705081)) (node (lf 16846135515) (lf 1071964470836330564) (lf 16846135515) (lf 16846135515)) (lf 70927023841401)) (node (node (lf 123705863938193) (lf 8264898035527627112476) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523358271) (lf 882780302345797640) (lf 8523358271) (lf 8523358271)) (lf 70925010214945) (lf 3440943))) (node (node (node (lf 900803498022609030) (lf 3408249) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12550774947) (lf 9372081019704308629600) (lf 12550774947) (lf 12550774947)) (node (lf 1646729) (lf 846761400931418138) (lf 1646729) (lf 1646729)) (lf 1144045712696983726)) (node (node (lf 14429708439) (lf 1026927928699289640) (lf 14429708439) (lf 14429708439)) (node (lf 864788446912544912) (lf 90167940087844) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16443482325) (lf 8781641061171104284708) (lf 16443482325) (lf 16443482325)) (lf 13872528070710259515448)) (node (node (lf 121506840682637) (lf 1144050657881211000) (lf 121506840682637) (lf 121506840682637)) (node (lf 94905178124558541550665754) (lf 5903588682303826657288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861148) (lf 999920069864292432) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658034753)) (node (node (lf 1351843) (lf 9371846795140289593372) (lf 1351843) (lf 1351843)) (node (lf 35738221944865) (lf 6936669403027247153164) (lf 35738221944865) (lf 35738221944865)) (lf 7852564549) (lf 3309885))) (node (node (node (lf 918828892453732493) (lf 107212585435160) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686309) (lf 990890333439754248) (lf 11879686309) (lf 11879686309)) (node (lf 1925339) (lf 8781388857392947822624) (lf 1925339) (lf 1925339)) (lf 1007733)) (node (node (lf 1319065) (lf 1116999921649516590) (lf 1319065) (lf 1319065)) (node (lf 12416622757) (lf 891816092325429308) (lf 12416622757) (lf 12416622757)) (node (lf 16711950551) (lf 8191246178216592326704) (lf 16711950551) (lf 16711950551)) (lf 17114816747)) (node (node (lf 122606352326807) (lf 954857688666898476) (lf 122606352326807) (lf 122606352326807)) (node (lf 33539064438813) (lf 8781343808202534502408) (lf 33539064438813) (lf 33539064438813)) (lf 9298167940976408625308) (lf 3260685)) (node (node (lf 99517413499043) (lf 8412490009113151242280) (lf 99517413499043) (lf 99517413499043)) (node (lf 869299194036617376) (lf 8117306059743079727116) (lf 869299194036617376) (lf 869299194036617376)) (lf 15504007367) (lf 3162443))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 90119) (lf 90119)) (node (lf 810742502202319010) (lf 9298167911833444024360) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 680003) (lf 8781442889593360089100) (lf 680003) (lf 680003)) (lf 16711999717)) (node (node (lf 13892837521) (lf 107213927612460) (lf 13892837521) (lf 13892837521)) (node (lf 12684992653) (lf 806229005090111500) (lf 12684992653) (lf 12684992653)) (node (lf 120960037978252) (lf 8191147090228696973344) (lf 120960037978252) (lf 120960037978252)) (lf 2023669)) (node (node (lf 12416458905) (lf 1008913530995081268) (lf 12416458905) (lf 12416458905)) (node (lf 16443154597) (lf 990895284127760444) (lf 16443154597) (lf 16443154597)) (node (lf 15101239497) (lf 1071953475720052784) (lf 15101239497) (lf 15101239497)) (lf 9372081034554964132026)) (node (node (lf 12819095707) (lf 1135001673762045996) (lf 12819095707) (lf 12819095707)) (node (lf 95507501207548606221221916) (lf 7231844327605877866504) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 53332690001951) (lf 3424537))) (node (node (node (lf 2483134469) (lf 3277149) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 9150593972437638709312) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 8191345237617185357836) (lf 1630279) (lf 1630279)) (lf 909419)) (node (node (lf 97317584773257) (lf 1116999920173121560) (lf 97317584773257) (lf 97317584773257)) (node (lf 16040468655) (lf 1112510063635562508) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 8191345248612301635616) (lf 5839167571) (lf 5839167571)) (lf 8121131061)) (node (node (lf 981886983952621714) (lf 1035935129564659776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564823) (lf 990900781685899334) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 999902477678149692) (lf 6376104027) (lf 6376104027)) (lf 2089087)) (node (node (lf 88521357631633) (lf 1135030261064368224) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557073053) (lf 792708309798223880) (lf 106115557073053) (lf 106115557073053)) (lf 9371950412022486253726) (lf 3211553))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 9372081006510169096264) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120453641) (lf 738675006653104154) (lf 44535120453641) (lf 44535120453641)) (lf 1024045)) (node (node (lf 116560313385106) (lf 963877533244899358) (lf 116560313385106) (lf 116560313385106)) (node (lf 106114751783085) (lf 891811143248035872) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745107) (lf 882795692287361060) (lf 1745107) (lf 1745107)) (lf 16443416757)) (node (node (lf 121506840682651) (lf 1026943873429831776) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622761) (lf 130849870561360) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 999906878006476868) (lf 14698569883) (lf 14698569883)) (lf 70927023808577)) (node (node (lf 123708011454609) (lf 8264916049926136627228) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575611) (lf 891787501600555016) (lf 12953575611) (lf 12953575611)) (lf 15101304993) (lf 3522869))) (node (node (node (lf 221195) (lf 3539321) (lf 221195) (lf 221195)) (node (lf 128655344124066) (lf 806232303356608520) (lf 128655344124066) (lf 128655344124066)) (node (lf 876635) (lf 891797393983979546) (lf 876635) (lf 876635)) (lf 1056879)) (node (node (lf 31338296188937) (lf 864785690951942188) (lf 31338296188937) (lf 31338296188937)) (node (lf 1482931) (lf 1112497971423395888) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248573974) (lf 7231970450385677025328) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2039993)) (node (node (lf 121508719730829) (lf 1008892088102420508) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001394393243) (lf 7305541231908302716936) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218701) (lf 130850474541136) (lf 139103322218701) (lf 139103322218701)) (lf 3514795)) (node (node (lf 29140078370853) (lf 8412724189696705167388) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788228421268288241712) (lf 693631317019148300) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 125909316706469) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3375445) (lf 548883) (lf 548883)) (node (lf 1026919682631073957) (lf 9298113870836938735660) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1728707) (lf 8117414146134136815628) (lf 1728707) (lf 1728707)) (lf 15503794345)) (node (node (lf 113260302041222) (lf 107215269789760) (lf 113260302041222) (lf 113260302041222)) (node (lf 103915460010125) (lf 806234502648332300) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 846764696245076000) (lf 7449747535) (lf 7449747535)) (lf 2056439)) (node (node (lf 85231410240267290920763402) (lf 1144021519816441908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516119) (lf 103362683920444) (lf 516119) (lf 516119)) (node (lf 16711852185) (lf 990888683635441712) (lf 16711852185) (lf 16711852185)) (lf 8658067517)) (node (node (lf 14966841503) (lf 1135012668878323776) (lf 14966841503) (lf 14966841503)) (node (lf 106115557187765) (lf 8191075019440519381000) (lf 106115557187765) (lf 106115557187765)) (lf 105785658228184424664186958) (lf 3162395))) (node (node (node (lf 4764803079) (lf 3211615) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 9371972915721065496640) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217785703672605851654) (lf 1071933685718958092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8255299691)) (node (node (lf 5570256915) (lf 878300893853155356) (lf 5570256915) (lf 5570256915)) (node (lf 16040583343) (lf 135799082319884) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 1071944680835235872) (lf 14698586323) (lf 14698586323)) (lf 7852564565)) (node (node (lf 51129505521691) (lf 1008916280780783688) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 108863664685126) (lf 1515577) (lf 1515577)) (node (lf 6376087635) (lf 999902479959965756) (lf 6376087635) (lf 6376087635)) (lf 140204578824383)) (node (node (lf 123705863954585) (lf 9371846792941266337816) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905971885) (lf 8117414143935113560072) (lf 139100905971885) (lf 139100905971885)) (lf 53332690051105) (lf 3227941))) (node (node (node (lf 9740205152083657170950) (lf 3359091) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 101716705222793) (lf 9298185950421209350228) (lf 101716705222793) (lf 101716705222793)) (node (lf 110514274869385) (lf 792718202181648410) (lf 110514274869385) (lf 110514274869385)) (lf 7449960551)) (node (node (lf 2080579607) (lf 1144021518340046878) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783057) (lf 806241101328810020) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443482325) (lf 891802891542118436) (lf 16443482325) (lf 16443482325)) (lf 974935)) (node (node (lf 103914386186381) (lf 1117018065000661092) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526425) (lf 1071977669606621276) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605853) (lf 1071965570347958342) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577)) (node (node (lf 8265006124671624773776) (lf 9297942725255005323292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325103) (lf 74775381278728) (lf 12819325103) (lf 12819325103)) (lf 15504023779) (lf 3359035))) (node (node (node (lf 1206988891270258698) (lf 3391869) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3288703013) (lf 846775145363636232) (lf 3288703013) (lf 3288703013)) (node (lf 1794253) (lf 1071941381092147226) (lf 1794253) (lf 1794253)) (lf 8657952817)) (node (node (lf 1261038684137005064) (lf 1026927928967725100) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1482805) (lf 135801497845808) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 7305793455477668479024) (lf 14967038103) (lf 14967038103)) (lf 8523833451)) (node (node (lf 52231030448159) (lf 963857191340261406) (lf 52231030448159) (lf 52231030448159)) (node (lf 1548349) (lf 8781280757807751200776) (lf 1548349) (lf 1548349)) (lf 139103053717661) (lf 3211529)) (node (node (lf 88253503491431971867082756) (lf 9298185919634883772444) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557171377) (lf 720652911562194956) (lf 106115557171377) (lf 106115557171377)) (lf 134705543946405) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 6912598055) (lf 9371954890327439704108) (lf 6912598055) (lf 6912598055)) (node (lf 11953868501719538221060) (lf 8781532961585907662860) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16711753897)) (node (node (lf 9731940489) (lf 123158389719136) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 1112492471449255948) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 882793493264105504) (lf 14966972615) (lf 14966972615)) (lf 2056371)) (node (node (lf 85232590957989897410068490) (lf 1116999922454822970) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564857) (lf 135802840023108) (lf 1564857) (lf 1564857)) (node (lf 16711753881) (lf 882808886426894396) (lf 16711753881) (lf 16711753881)) (lf 114852675792889672658288700)) (node (node (lf 35736342749209) (lf 1144024266179592264) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399665325) (lf 8117306057544056471560) (lf 103916399665325) (lf 103916399665325)) (lf 123710025162911) (lf 3293467))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 10920724719606218145828) (lf 8412670170690432434248) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466157489772093634) (lf 7231844337501482516506) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1925347)) (node (node (lf 10403111059) (lf 963877533110681628) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 98416626106394) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 8117360116132747804708) (lf 51132995625029) (lf 51132995625029)) (lf 16712114405)) (node (node (lf 33537319477261) (lf 1144024269602144328) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639541) (lf 120954265763920) (lf 8120639541) (lf 8120639541)) (node (lf 8255135771) (lf 891820486949388356) (lf 8255135771) (lf 8255135771)) (lf 1148555360443678910)) (node (node (lf 88521223381137) (lf 6346436651858344083484) (lf 88521223381137) (lf 88521223381137)) (node (lf 1564735) (lf 882780299124572168) (lf 1564735) (lf 1564735)) (lf 70925010313297) (lf 3424553))) (node (node (node (lf 110511187435657) (lf 3506547) (lf 110511187435657) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 9298194964217533874272) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646789) (lf 7231970438291049119770) (lf 1646789) (lf 1646789)) (lf 110621361574202983892762670)) (node (node (lf 10268893319) (lf 900827139132686376) (lf 10268893319) (lf 10268893319)) (node (lf 7084346957107568115856) (lf 891811143516471332) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 2007253) (lf 999889283538616356) (lf 2007253) (lf 2007253)) (lf 2023639)) (node (node (lf 12684894365) (lf 1135033563021803622) (lf 12684894365) (lf 12684894365)) (node (lf 1531963) (lf 130850474541107) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 8781650087062056714310) (lf 68725718556701) (lf 68725718556701)) (lf 8658067521)) (node (node (lf 6644080675) (lf 9150422815860589019164) (lf 6644080675) (lf 6644080675)) (node (lf 17114325167) (lf 999873892657643528) (lf 17114325167) (lf 17114325167)) (lf 6778806341) (lf 3178813))) (node (node (node (lf 94568470151309) (lf 3383707) (lf 94568470151309) (lf 94568470151309)) (node (lf 4094009381) (lf 1112497968739041288) (lf 4094009381) (lf 4094009381)) (node (lf 1925327) (lf 7231862355198526914592) (lf 1925327) (lf 1925327)) (lf 663601)) (node (node (lf 10805780631) (lf 900827139535339566) (lf 10805780631) (lf 10805780631)) (node (lf 11363716797751741530148) (lf 135801498239024) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430150857) (lf 8781532981377116962864) (lf 14430150857) (lf 14430150857)) (lf 16980599019)) (node (node (lf 105014166282395) (lf 837764098355052588) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504365) (lf 7305604282303086018568) (lf 33539064504365) (lf 33539064504365)) (lf 9298167940976811344028) (lf 3178765)) (node (node (lf 88255274414894044026257412) (lf 8264916051025648255006) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 6493992581253686394892) (lf 869299194305118384) (lf 869299194305118384)) (lf 13208400242012121219110) (lf 3227975)))) (node (node (node (node (lf 106663500726406) (lf 3539287) (lf 106663500726406) (lf 106663500726406)) (node (lf 15503532199) (lf 9371846805035894243374) (lf 15503532199) (lf 15503532199)) (node (lf 954875284611965122) (lf 990868890010124300) (lf 954875284611965122) (lf 954875284611965122)) (lf 1117019166727536808)) (node (node (lf 11879456905) (lf 138551552508028) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 1112497969007476748) (lf 11879702695) (lf 11879702695)) (node (lf 1827023) (lf 990879885126402080) (lf 1827023) (lf 1827023)) (lf 2007157)) (node (node (lf 837756402579759250) (lf 954870336271843392) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564851) (lf 107764153057348) (lf 1564851) (lf 1564851)) (node (lf 1117010369560772760) (lf 891816085681651772) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 139105000128700)) (node (node (lf 10625612834976808796184) (lf 1008923973939626070) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100906021021) (lf 7231916385199915925512) (lf 139100906021021) (lf 139100906021021)) (lf 8265145767599913156766) (lf 3359007))) (node (node (node (lf 1630343) (lf 3539303) (lf 1630343) (lf 1630343)) (node (lf 11342766245) (lf 9371954905720602493000) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 8781370839695903424538) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 876589)) (node (node (lf 14295670937) (lf 1135014318951071772) (lf 14295670937) (lf 14295670937)) (node (lf 35737416605737) (lf 1112519960179884058) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531287650685304900) (lf 7305757420083579682852) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16980549845)) (node (node (lf 10478164998020239958042) (lf 1144030866671910996) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 3825541145) (lf 122053777408080) (lf 3825541145) (lf 3825541145)) (node (lf 14832853147) (lf 107760730112068) (lf 14832853147) (lf 14832853147)) (lf 8658083965)) (node (node (lf 123708011454621) (lf 9297915703657241051164) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341807) (lf 891787498379329544) (lf 4228341807) (lf 4228341807)) (lf 12987084341976450596896) (lf 3375413))) (node (node (node (lf 900812294115631238) (lf 3424633) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 102266259734690) (lf 9372081032898448162936) (lf 102266259734690) (lf 102266259734690)) (node (lf 647235) (lf 882790194729222170) (lf 647235) (lf 647235)) (lf 1076488969238724782)) (node (node (lf 14429642887) (lf 1116999921246863400) (lf 14429642887) (lf 14429642887)) (node (lf 864788446912512144) (lf 135800692539428) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1761367) (lf 990882086565675044) (lf 1761367) (lf 1761367)) (lf 1693419988264583224)) (node (node (lf 121508719763613) (lf 1144052856904466556) (lf 121508719763613) (lf 121508719763613)) (node (lf 11585104751532957909018) (lf 6051162634893771505672) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12839492372788973043740) (lf 1071977664975962192) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926620958785)) (node (node (lf 15235063971) (lf 8412670146501176623132) (lf 15235063971) (lf 15235063971)) (node (lf 70922862567473) (lf 7231817308207136849932) (lf 70922862567473) (lf 70922862567473)) (lf 7852564517) (lf 3350935))) (node (node (node (lf 112161730035853) (lf 107212853870620) (lf 112161730035853) (lf 112161730035853)) (node (lf 12685025453) (lf 1112510063367127048) (lf 12685025453) (lf 12685025453)) (node (lf 1053962173398220994) (lf 738678308409212960) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1007735)) (node (node (lf 12416393353) (lf 1135014320159031342) (lf 12416393353) (lf 12416393353)) (node (lf 134702591025317) (lf 103359462211635) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101255833) (lf 8781541988576371720240) (lf 15101255833) (lf 15101255833)) (lf 17114816731)) (node (node (lf 12819112095) (lf 963864887921655852) (lf 12819112095) (lf 12819112095)) (node (lf 68723570860077) (lf 693629117995892744) (lf 68723570860077) (lf 68723570860077)) (lf 1826911) (lf 3293453)) (node (node (lf 125906229436579) (lf 9297996775047603634216) (lf 125906229436579) (lf 125906229436579)) (node (lf 869298094524989600) (lf 738667313292935180) (lf 869298094524989600) (lf 869298094524989600)) (lf 16040911047) (lf 3195211))))) (node (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 1026915284316102818) (lf 9298023798844391161900) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 811075) (lf 792710508821479436) (lf 811075) (lf 811075)) (lf 15504023721)) (node (node (lf 13892968593) (lf 107214061830190) (lf 13892968593) (lf 13892968593)) (node (lf 103915728511141) (lf 1112473779751305228) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 8781442900588476366880) (lf 1695823) (lf 1695823)) (lf 2056437)) (node (node (lf 12416393353) (lf 1026927929504596020) (lf 12416393353) (lf 12416393353)) (node (lf 9002857885867424759972) (lf 1112510066856788028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950549) (lf 96765613834288) (lf 16711950549) (lf 16711950549)) (lf 2072701)) (node (node (lf 14966579355) (lf 1144008873016803372) (lf 14966579355) (lf 14966579355)) (node (lf 95509714830349899919622172) (lf 7305631303900850290696) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 69825498701855) (lf 3473689))) (node (node (node (lf 4630618117) (lf 3293533) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 9298167925027583557696) (lf 15503515783) (lf 15503515783)) (node (lf 56630687899719) (lf 8781641047976964751372) (lf 56630687899719) (lf 56630687899719)) (lf 876643)) (node (node (lf 792721505079361672) (lf 1135014318682636312) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1433767) (lf 999897532962947084) (lf 1433767) (lf 1433767)) (node (lf 6107603027) (lf 990879887542419488) (lf 6107603027) (lf 6107603027)) (lf 8389566565)) (node (node (lf 1286173) (lf 1116999922857476160) (lf 1286173) (lf 1286173)) (node (lf 2023615) (lf 1112510067527876678) (lf 2023615) (lf 2023615)) (node (lf 6241869907) (lf 1071960072789819452) (lf 6241869907) (lf 6241869907)) (lf 115457138711704186634747966)) (node (node (lf 106113677910173) (lf 1144037460319125600) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472877) (lf 7231970428395444469768) (lf 139101174472877) (lf 139101174472877)) (lf 1843297) (lf 3277089))) (node (node (node (lf 9740061028098481635332) (lf 3285391) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879653541) (lf 8412724220483030745172) (lf 11879653541) (lf 11879653541)) (node (lf 44535120437257) (lf 8117306067439661121562) (lf 44535120437257) (lf 44535120437257)) (lf 8389435437)) (node (node (lf 116560313417874) (lf 1008913529518686238) (lf 116560313417874) (lf 116560313417874)) (node (lf 97318524526737) (lf 98417028759584) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510330785989) (lf 8117450188125295378468) (lf 121510330785989) (lf 121510330785989)) (lf 991351)) (node (node (lf 10537361549) (lf 1117015865977405536) (lf 10537361549) (lf 10537361549)) (node (lf 12416622745) (lf 135805658841168) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 1071964472044535876) (lf 16846119067) (lf 16846119067)) (lf 8658083937)) (node (node (lf 7084274890716363292816) (lf 8412490002516081475612) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575599) (lf 990866690986868744) (lf 12953575599) (lf 12953575599)) (lf 123709958095008) (lf 3359031))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1112477078017802248) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063621130) (lf 891797397205205018) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 909393)) (node (node (lf 1261025489527685128) (lf 878307491996762156) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1532083) (lf 96762392371248) (lf 1532083) (lf 1532083)) (node (lf 14967038163) (lf 846773492338098224) (lf 14967038163) (lf 14967038163)) (lf 2056315)) (node (node (lf 8117414157133615939724) (lf 1026906486611935260) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325083) (lf 630578719991365640) (lf 12819325083) (lf 12819325083)) (node (lf 123709890863261) (lf 999920072146010204) (lf 123709890863261) (lf 123709890863261)) (lf 3547567)) (node (node (lf 55528357437477) (lf 9150593952646429409308) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691421873) (lf 6051252709085342334988) (lf 106115691421873) (lf 106115691421873)) (lf 16443547845) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154452519) (lf 8265105209906579554348) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 846753704350023692) (lf 1859779) (lf 1859779)) (lf 16711983305)) (node (node (lf 113261375783046) (lf 109964250185800) (lf 113261375783046) (lf 113261375783046)) (node (lf 846773498580074636) (lf 1112479277309526028) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 8117414157129253093408) (lf 6375989319) (lf 6375989319)) (lf 2023651)) (node (node (lf 85232590831888008332066826) (lf 878307492936286266) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 319511) (lf 135802303545404) (lf 319511) (lf 319511)) (node (lf 16711950537) (lf 8781650074967428808752) (lf 16711950537) (lf 16711950537)) (lf 70926889361469)) (node (node (lf 8191210140627843104918) (lf 1008916277358231624) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187757) (lf 8781370829800298774536) (lf 106115557187757) (lf 106115557187757)) (lf 105784551419033653416149022) (lf 3195163))) (node (node (node (lf 4765048839) (lf 3277151) (lf 4765048839) (lf 4765048839)) (node (lf 26940786663433) (lf 9298276011418640646208) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821732469624815622) (lf 6051252716781923729434) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943843)) (node (node (lf 1237139) (lf 878307490923020316) (lf 1237139) (lf 1237139)) (node (lf 1958063) (lf 882803943590625306) (lf 1958063) (lf 1958063)) (node (lf 14430134419) (lf 7231916400593078714404) (lf 14430134419) (lf 14430134419)) (lf 7852564533)) (node (node (lf 33537051025421) (lf 1026930679290298440) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 135802974634054) (lf 4362543157) (lf 4362543157)) (node (lf 8255168603) (lf 1071960073998024764) (lf 8255168603) (lf 8255168603)) (lf 140204578693311)) (node (node (lf 106113677910161) (lf 7895918118056491204636) (lf 106113677910161) (lf 106113677910161)) (node (lf 139100905971869) (lf 8781496930589865377800) (lf 139100905971869) (lf 139100905971869)) (lf 70925010329681) (lf 3309861))) (node (node (node (lf 9740205152083657170948) (lf 3391859) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416589993) (lf 9298276022413756923988) (lf 12416589993) (lf 12416589993)) (node (lf 1646791) (lf 8117360110635189665818) (lf 1646791) (lf 1646791)) (lf 8523735147)) (node (node (lf 5838675991) (lf 878296496611885096) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766697) (lf 1112485875990003748) (lf 106114751766697) (lf 106114751766697)) (node (lf 1810645) (lf 8781541981979301953572) (lf 1810645) (lf 1810645)) (lf 2040055)) (node (node (lf 121506572230797) (lf 1135032463510175844) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711688377) (lf 1112519964609069148) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057749) (lf 108860241739846) (lf 68725987057749) (lf 68725987057749)) (lf 70926889590881)) (node (node (lf 8265006124671624741008) (lf 7822257242551085383708) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819325087) (lf 8781641045777941495816) (lf 12819325087) (lf 12819325087)) (lf 15504007331) (lf 3391803))) (node (node (node (lf 9887652997285959254020) (lf 3416479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4094042157) (lf 882803942382665736) (lf 4094042157) (lf 4094042157)) (node (lf 1925325) (lf 84670985928730) (lf 1925325) (lf 1925325)) (lf 7449747505)) (node (node (lf 10805780631) (lf 1116999921515298860) (lf 10805780631) (lf 10805780631)) (node (lf 11363464596172608782372) (lf 1112510066051481648) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14430036119) (lf 882802289357127728) (lf 14430036119) (lf 14430036119)) (lf 8523833403)) (node (node (lf 86441664369572614550798358) (lf 1008893187614048286) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026805) (lf 630578723212591112) (lf 35738222026805) (lf 35738222026805)) (lf 139103053652125) (lf 3227913)) (node (node (lf 88255274414894044227608610) (lf 9298275991627431346204) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557171361) (lf 8117288045344570212364) (lf 106115557171361) (lf 106115557171361)) (lf 1099004218327990436) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 11342766243) (lf 9298276000423524368428) (lf 11342766243) (lf 11342766243)) (node (lf 11953940559313576148996) (lf 882782501369053196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 136354878750920)) (node (node (lf 10805715085) (lf 125357412974692) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 882803942651101196) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 882793496485330976) (lf 16040714439) (lf 16040714439)) (lf 1859795)) (node (node (lf 102815008792731) (lf 1135014320964337722) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515687) (lf 990899682174271556) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227720) (lf 8117450201319434911804) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 139105067049149)) (node (node (lf 53328528793625) (lf 1008922874427998292) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399665309) (lf 8191093033839028895752) (lf 103916399665309) (lf 103916399665309)) (lf 140202833862815) (lf 3326235))) (node (node (node (lf 13355786375) (lf 3359079) (lf 13355786375) (lf 13355786375)) (node (lf 10920724715757726105608) (lf 9371900862525073948744) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7896134315035445444742) (lf 7305631313796454940698) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2056427)) (node (node (lf 14161240211) (lf 1008892084880637963) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365801) (lf 135800021450778) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327672045637) (lf 8781442902787499622436) (lf 64327672045637) (lf 64327672045637)) (lf 16712114389)) (node (node (lf 51129505521677) (lf 1008922877850550356) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543145) (lf 135804450734160) (lf 4362543145) (lf 4362543145)) (node (lf 14967087323) (lf 990899676335702084) (lf 14967087323) (lf 14967087323)) (lf 1148555360443547838)) (node (node (lf 106113677893785) (lf 6862945485923151052828) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592315) (lf 8117450172732132589576) (lf 4362592315) (lf 4362592315)) (lf 53332555735073) (lf 3457321))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745468579) (lf 9298276029010826690656) (lf 11745468579) (lf 11745468579)) (node (lf 13490495625) (lf 846761397710192666) (lf 13490495625) (lf 13490495625)) (lf 140203773452463)) (node (node (lf 10671546515) (lf 954870334661230632) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912544936) (lf 90165322604580) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134705007206597) (lf 1071946878650286116) (lf 134705007206597) (lf 134705007206597)) (lf 2039929)) (node (node (lf 14832378013) (lf 1144040762276560998) (lf 14832378013) (lf 14832378013)) (node (lf 67624059232283) (lf 130853897240686) (lf 67624059232283) (lf 67624059232283)) (node (lf 12839492374438441861204) (lf 999907977518104646) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889394241)) (node (node (lf 10699552943005363372067) (lf 9298023790048298139676) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 17114325151) (lf 1071931486695702536) (lf 17114325151) (lf 17114325151)) (lf 6778806309) (lf 3195197))) (node (node (node (lf 112160656195725) (lf 3441023) (lf 112160656195725) (lf 112160656195725)) (node (lf 3020201997) (lf 98415418146824) (lf 3020201997) (lf 3020201997)) (node (lf 1794243) (lf 7305649331493499338784) (lf 1794243) (lf 1794243)) (lf 8657707057)) (node (node (lf 10268893321) (lf 954870335063883822) (lf 10268893321) (lf 10268893321)) (node (lf 103916265447589) (lf 882808893070671932) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868629) (lf 882802292578353200) (lf 16711868629) (lf 16711868629)) (lf 16980599003)) (node (node (lf 122606352326811) (lf 864785696119324716) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064504349) (lf 693629114774667272) (lf 33539064504349) (lf 33539064504349)) (lf 9298167940976811278492) (lf 3195149)) (node (node (lf 88255274414894044227608580) (lf 9371720695450234617886) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 869299194305118368) (lf 7231862344203410636812) (lf 869299194305118368) (lf 869299194305118368)) (lf 13208400242012120989734) (lf 3260743)))) (node (node (node (node (lf 872488965) (lf 3178845) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 9298167915131978907694) (lf 11745419427) (lf 11745419427)) (node (lf 1026932878649893058) (lf 999876089399083020) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 136354878521512)) (node (node (lf 11879587985) (lf 139651064135806) (lf 11879587985) (lf 11879587985)) (node (lf 131403519221927) (lf 98415686582284) (lf 131403519221927) (lf 131403519221927)) (node (lf 1958095) (lf 999887084515360800) (lf 1958095) (lf 1958095)) (lf 8389599349)) (node (node (lf 981871590655615122) (lf 963877535526600768) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466535) (lf 135802840416324) (lf 1466535) (lf 1466535)) (node (lf 1117015867253129368) (lf 8781541995173441486908) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 139104999932092)) (node (node (lf 10625756950164884652056) (lf 1144031962760986710) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138605) (lf 7305703361494888349704) (lf 106115557138605) (lf 106115557138605)) (lf 9371954918371161194654) (lf 3408159))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824393) (lf 9298185943824139583560) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 720660611364814874) (lf 1646665) (lf 1646665)) (lf 8389484645)) (node (node (lf 14295670941) (lf 1144021518205829148) (lf 14295670941) (lf 14295670941)) (node (lf 3288703017) (lf 1112479278651703328) (lf 3288703017) (lf 3288703017)) (node (lf 1531287651155091524) (lf 846766895268331556) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 16980549813)) (node (node (lf 10805813403) (lf 1008923977362178134) (lf 10805813403) (lf 10805813403)) (node (lf 8120639529) (lf 135804584968272) (lf 8120639529) (lf 8120639529)) (node (lf 14967070931) (lf 8781641078763290329156) (lf 14967070931) (lf 14967070931)) (lf 70927023841377)) (node (node (lf 106113677861009) (lf 7084324429206577840156) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228341791) (lf 8117459179931387346952) (lf 4228341791) (lf 4228341791)) (lf 15101321437) (lf 3391797))) (node (node (node (lf 900812294652502150) (lf 3449251) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128654538801314) (lf 12013535351) (lf 128654538801314) (lf 128654538801314)) (node (lf 745551) (lf 8191237158922709663770) (lf 745551) (lf 745551)) (lf 1144045712696787118)) (node (node (lf 7895918115861830975622) (lf 1135014319756378152) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 1112510065246175268) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 8781650068370359042084) (lf 52232641372183) (lf 52232641372183)) (lf 1693423836756623416)) (node (node (lf 12684861581) (lf 774704907478728732) (lf 12684861581) (lf 12684861581)) (node (lf 12819341499) (lf 6493884492663606050824) (lf 12819341499) (lf 12819341499)) (node (lf 12839492374438441811996) (lf 120954869743696) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8657838145)) (node (node (lf 1368227) (lf 9298113862040845713436) (lf 1368227) (lf 1368227)) (node (lf 70922862567457) (lf 693631313797922828) (lf 70922862567457) (lf 70922862567457)) (lf 6778560549) (lf 3408193))) (node (node (node (lf 10671497351) (lf 107212988088350) (lf 10671497351) (lf 10671497351)) (node (lf 11879686285) (lf 1071955126732570632) (lf 11879686285) (lf 11879686285)) (node (lf 14832738501) (lf 7231916398394055458848) (lf 14832738501) (lf 14832738501)) (lf 1007699)) (node (node (lf 1253513) (lf 878307492533633076) (lf 1253513) (lf 1253513)) (node (lf 16443187381) (lf 103366106153020) (lf 16443187381) (lf 16443187381)) (node (lf 16711868617) (lf 891809491833110576) (lf 16711868617) (lf 16711868617)) (lf 17114816699)) (node (node (lf 14966595743) (lf 1008900884195442732) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860061) (lf 6051252706886319079432) (lf 68723570860061) (lf 68723570860061)) (lf 53332690034775) (lf 3326221)) (node (node (lf 99517413531813) (lf 9371846801737359360040) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 7231916387398939181068) (lf 1597507) (lf 1597507)) (lf 16040911015) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p27494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ec0998bd897df2fbc0978c3a9e03061c6d94eff8e262632770cee10aed131e26383869dfb16e42ad4efb85ce0daa76cc4c71db13be6157863304bd3bde17680c49deb18dc34d4ec18b4e054c7604ef385063bc60ed82629ddf3bb41578ee98c660982731c1271dd230740998e6317bd3ba6093812f02763ba276ec127184604bc76e4e878b7e3a1a776c28f055e390e3198e42909f213c3414ed988c6117c76c4e619cc2275a775c1470162031a774ce6318d13b9e00881249dcb1c4c6af4ee38026081a770c071140d3b0e15786331d853b7e1578e789dbb39b46374edb82562f7a76cc387022235fc3ea44c786aa131a76bc4830e0e05842bb4ed5881211647044ec986d6131a742ced50d35131e1578e84809f061c731404d88fe131a000c04f00020132263c409098e15c226bc77b0f4e068a263c4d7098e3b2240cc85f10313b56207863508f93b4e31b86350d353b460188095011d3b3e1578e889d9b02546d54ecb8062025402e47a98fba1ea2764c47d1d8f18c4317869a9d8b0f6c0d04ec384ca004c0494ec181f6072275fc35504c93af617d832a9aab21346a684931a952136246848b1aa9203e426880e9d7705847474eb98a6e37bc2d04eb78d361504318847c9d6b006423e4eb381c2030a758c1e104c93abe39885a09b6f11fc6db4ead881e1a6a755c5371cfd3aa600b80c09d4f0a0c6dd4ea583b6097274cc1411d3201da3ebc8690fad3a8e2d5855a9d43031474fc2ed03ed3a761a583f49d370bec0624e9988da047a73ec1db1cf93a5e42387d89d2b1f743bf4e9381c20122748c013011d3a3e141807c8f4f211c3d34e8d86aa392631982651c920982745c86910413a26319865e9d0f133c2b94e858c66099400d847c9d070abc0484e819b3e156a73fc63308f939f614182049cf714dc2d04e798122024c73bc031014d39d615786331b7539ce0188095011939be20484811cdd39c606887c49cdf17ac20f4e6d81621c8a735c03101360232734c4cf0185399e1aa8e658c660992731c0b10a86047a730ca0700e2263272fc483012e056c03b4e5d803e01aa72dc6d50da2169272cc6d50da2166a72bc46f054e077c12f4e55831a0f540494e5383b600726c2c46b08d236123c6c0690eea1ddc43388690f1a1db408780070095394604f8e4f854a023a716c17f1c59106e22a86e50a42106c30b4e4d803e012a725c0c3074203123c9c8470f2539260ed828e9c8f076c722c2fd0411390e0ed82649c83076c1034e3f81f638f626980c29c770a1c16a4e398162030a71bce1f104d38d62358e3385d60ba400e4e319c4235d2717c5fd089610e2716c2af012536162278d849c570abc0474e2982e6047a713c17f0b3938160138e049c4b388c121832a9c47094c07e805e9c1311fc7044e2182f205f41954d6d842235b270fc8311089168e240807c8b3f168c239859e9bab1b441e88dd48e6f1b4439b4e1d8df21c7270dc4570841386626785789007200c2334e17804e385603584a31c271dfc3ee880a9c230f2c1fa476f90ae1dba3efc7df05e50d6e171810b06b5383e171835a90e721d44394e0d864a0fea705ce0300d51f9e43487e69c13132c20e4e079afe1dd2702c069082a380e3bf87dd0fdd38063658d6c9bff03fc02d47cd90ea1f326ebcdd705e537f62d285c69bf7034425284e29bd337a41794ddb9bb60bca6fcc10300b537de260869a9bd71b1c19a8dea9be303ec060481587aa19723e2c6c70d4635f436e8df110291d9e3b387c485e70b841794df58da21bcc3994df390de203a6f8c87510b11ede42587b690bb217c42e4def8de61c72430c7b7109621826f6c33f0d8e0b8435281e51bd71b741788de98f7e216a6f3c4cf018d37960cf8de38eee378643487a48fc31d9c3f04ddf87960fea3c2c85f0f09377640d883b909620ea6edcdd701d1213643787828ed31da442686829bb3370c3c04dd78f7e1e0a3efc7df0f7f21bc3df4dd58dfe1cda3e3c7690f8e0c423dac85f0f6920de43a88369ba71a5419547878f6e212c3c34dd18bfe0caa6e7c6d107aa1cdc39c8695053e0caa6e6c44114e51e2610285ee8ecb1d943c44dcb85ce1b4437f869a860f0b941834dc981fe017a1acc2e306b1371e41b88750f6137163d88dc390ea20526e0c6f30e6936fe5b38b6308822d926dec5c501f6055c0e84dbb83b6097a6dcc1d904511c8e29e811e8e3f1c8c343871e87fb1af439043f987fa0c541fc4db782ae36d626c85729b6702c408f4db187961cda6d7c15300ed36b62758436908321043f4c8570fd1139636684e49b57120c0b080768873102c21c4da9890201e26d3c34b06a2073a6d2c28900f1368e14d865c8ec701ac3bc87630fd2105a6d0c77b1b3f211c4124d9d8802177c20b4d9b8802177c01484169b331aec34d4d978fda1ebe41887ae9b2b150c23e47ad804a1eb4035c06300d5364e014823108863646016804a9b1f0a640474d8d8026362e128805c9b130d341fd4d8789c21a0c40b886f109d1fc643387f09b0b17f421c4d83849601726c0c3d70de635ea6bfc8670f191eb60f8877910ae1eb2419c835106535f625284e09af71b442cb87369af31b4c10e832a9aef0f4437f836a9aeb127c04941f983f200726b9c6d10cae08943014d71849e09041954d6f865e0dbc1f24d6d8b9217d236cc6c70db1) (q (ReplayFast.packedGroup 6 0x9ec797484f88023c1a426c49b1d5d212e3668dfa906b1b2c6b64729892a36b22fbc6cb0bed17d636585f4882b100420a44198802106220bc401082d0d76171835c89c31b3427046df8d9a35f2363c6c70dbd1b6e36386da8dbb1b1c36e44e38d9a138a364c6c90e511c9e36487268863100c218411580ca0452086c0650219044e0328112822301940884429880610a2217c403085d10b6201842c821f019408742ef85c20bba178c2e105e10bd617082f48857100c21547fd876e35ba034c06300d101b6031806c80df018c03747d98ffa1f62418c49f1d9d1ff6244884c8fc7125c717478b8fc61e2a3eec85f0ff90c4642f83108f2f1f743cb47ab90d21eaa408c83510211e6e41a879a83af212c0eb482b90de213a400c86f10d91f3e43787ce8f3321bc3cc479d90ea1e723edc8310fb51fd642b87f48ec3219c3b0400f90ce003a3ffc86710551a0e42a86828ffb214434147fb90a61a0a233c80108cd1f263ff84668f571ff423347618ff6119a188c7c90621075e3d581d6801f1d840074e1b8812386a6e0c6d11b8136c63688db0887b102c21e4435881610d2399c6d10e651cd6368873489631034258441d8812107239cc6d10e71180e36986028877102c21d4437881610da2e8c40f0ba1108e2048422883f102420f44f18daa13c26aac49f1aa93cbe04f829902e6024423a8dba9e5b027c423c03d0932363a417c847105d096e00b825b02453cae13d8dba9e530cac07c82fb01813c9e3f3876c9e4b09ec1034f23848e081a4c6c53b13193c8611585d3040d382620584491c1136d623f8db49e3f027c2e28dbd01f6133c1f981c91c4200ec14e808f1e3b11a423985729e37027c0b98723039a004405a83eb07e6022c78cc29d0655212641888489e2f17842f3869a9e2b102426584229e2709ec14c81db04ba36ec23a863706d60242713c49d0a6e17047134f11893e368a76dc40908aa3822727c49f1c9d0296052845b1db53c1e01382770bbe1d8a0adc0331e0d01ee051848302b609fc03d4f07806a0caa3ddc3110f92217c3dd82929b8f371c11a4ee183b63b5a3b9c7dd0ee53b7e2048e089dbb05143914edb820609440304ed98d761c7276bc6330536097a764c7130ab5398e0168e4c80e301c433a8e378ce634a2038c0710cea303424786731ac535de124832a9aab00ec158808e97df0d0c06049d7869a03024dfc1830655263629c869a908b35dc76747d99aaa123c2488d6080e3121c3ec817f181a1224038809109220abc62c47d980e230342448f070fb204d409c8be91b563b223eccc0d0912124462c80710fb221142438ece908b12242488c591e0e0f6c15a83f9108a1c7c4c648458e5609bc78383db056a0fe424385371d0605a40c3836b1db2120c5f747d9981a01c43ec8487091212447678c588fb312243898ec90a6e124462c826f1e0e0f6c15a83f9090e1cac74181870b2e0dac76b8bee8f97116c02d477f9c6e19223bbc2530655118e23181351db5118e5f6812f1871117618887e30f9501c615a846308ba01c40bf809701361c7c606848909223b247318c590e2609bc3bb877f1dda0d541c387d9108e1dec0368be88eff272c0dc8a068eef1224389846308c2117c16083dd18462f34036801f005a1df43bf877710621f74434884510521db4324855d0096174c259843f088634f4210c409084101c622e82b5090e303424484911e0e31641ed826f1d921c4c09c83f90e3e281c4df807113ad3b263398d5e937f0fe476f818702ce26fc7768c711d9d1e3e434878e9d730a0c73a4eb18c6a3ac26f0c32b00760a9c04941a3834620866f08820898f188430f85cd0c051176263817f012e026c2e08c0d0912124462c826f090e14dc2ce8e5b08c619cc6118b49179a3b7400f806d0efe1ddc3ee88690fde1fe43b6845d081211fc0268eb90d7a1aec211445d89122f3401684dd08ba34f42218417085e012c2e985f10456186427f861a898f131c15a83f9181a122478385bf0912124462c826f07b6120c29b84871dc21c1c7648169030e3b640958f0f8ce631ba76cc26f0ce6121c76c8c6e9d93120c29b8eaf0b423ae4395868b0d7a15cc0a78ec89dc3120c76b8ee098b319cc6b244c7981a122478384c7026a2fa63398c22898f30342448f0717d2131c2d38673056a09bc2438463184601b43bb88690f4a3162783c6731945323e359871c98b33b140b48ede898f0ad45f48c0d091209bc29b848708c619cc6118ca300da0f6c3be877f10621f743ed87ef18b2131c611853708ba1c1c3208f070ae234f42598027083131662318489184601b43be88310fb6029c237847f1a7a31642e986410bbe0e1c1c58cd906aa0bb41258eed041931662448c231a7a009c231806d0eee21a43d2877f0fba1fbc651848708ba105c20c843f09663b7c0b48083033a197c07085990a31303633986751a9d2fa63398be9091212446b24be98cd219d46a64bdb98b22fa45ed812d181931666478129026e3162647cc8f026230ca786c76d1e1721a43bb4f0987c61c2c4c64d179a2e1c2c68d4f078a6e13642b84c7185ce35da412c825108e1faa612c01101192f8e6388c2502662f8a638c12f027631c23c6c01f0f193c16155832a9e0700c402c4bef9dda25da1b5c2e7079e0daa5f0cbef026a04ac09c8be098770abc6ba4bef97de) (ReplayFast.packedGroup 6 0x10827e4c171191a16b40b58fa5033e2bf60548eb290db2eac29a8afd1a3a00f47b9886c9f630c540c74fa582d62c06298810e95fb348c57e84431f612bf66918c0b1dbe34544278d2318162bfc5818cbf15fa315c29e8b01024e133c0588db30186048c063818503060404182832b0076076400e840d081e11ac34d86f90af12c060168403003e215403484b30ef21dbc02480e11f6d2bf6605802d0806007c0b88c8d00c62bf4580812910aa01a43ba87791d2a1fc43b787e91cc6012420b833d01c61ab47e485d5094a3f1429984bb091e203440186290ed114d629a8fa49f970cac7e1c1011d3514d621f853508aa219c68a4db5856639e2433cbab1816007c0b88c8d026e01a43bc876f005a01240708e63067a1094200885509661fa420b877b1b3e1dd43f88e9500c62bfc581884f197e3f2426e81d70162031417d8db51a4a12740c385430b4a049443383d11f5300e4776c03b065536d62d6848f0a4a156c31f880290cf2eac605801f02e2323409b80690ef21dbc02480e10eea018c06f81251b6a339c0538071011a127c7d488669b6b32fc57f8b031f86076414e801d08e2024a0ebcc0b080205c4646884f197e007c09b80690ef21dbc016804901c2398c11587e9082e174c42a84b30eea35fc2a48c5702ce14ac0618011002e02a40eb8207021e044c693816906aa127c0468d75058e3bb24dfc185137d14d66da8fa48a6714cc29a8683897620443414db59756348c21f8171191a302c57f8b031f96049c0948c570a7a02c46d984cf030a060c6da8d15109e32fc06181010a220cac2b9803b03b211ac00e4db5899e36d428880c29f97302c0168403087e007c0b88c8d00c62bf458080690eea1de474a87f10ede1fa47318049067a038c22a8d15109e215420b86ad0baa3f242528fc50976123c40687690c5214bc4014fc9884a10ac217849100e23f1e1088dc710693f1625284e1097637cc40b4fc386ce0caa7e0c10101893efe0ef832a9f7b09dc05880690efa1ebc57f8b0303a607d417680c506ce077c7ddc1011f7303cc1954fb7829638e27dac0f106553ece020832a9f633b7c68a4faf81623eb626780ff01853eae27384b09e4b076c7924fa98c4a349a7d3c4c909613e962278d1c9f1b3e340344fa383b63c8a6cac6331b293e862d585569f3f025c6d74f9d84d601aa7cdc017015202c41328c5706aa14ac09881128ba307842e84f99852a097a362c0c10d8a030a7cbc3c707e939ae0bf849d1cd53e5604d8f9380623e4624f8e2a9f1f133c0644e51893e39427c6ce03082d3e2e06080c30d8a0c1a7c4c4b308263e1e74f80c89f0b3a544014f83855e09927c0c7ab10593dfe2a3836902453df613582311cba3c34726462b8a8a1a6a109c09f1bd60a946aa817d02f238846b883f305b9075e201849100c62bf458080a90162315c098852b10aa01a425b84b50eea1fc43b0800f085a18ac316821303ad3d0e0b98f429ef7081c00b80c29eef3ddc0344f7984d6364c7868e5c9eef1de43b780489eeb127c7394f73892e21d27b8cf0b00d93dbe2498d249edb1dd40374f6b811e0694049417588161004031844f0e52349424981749ed3023401c832a9ecf1e4c2334f65893a1682268c4c309a21a6a7b1c5250ab13d8674a80689ebf10fc6fc4f5d8eea01a27adc4d31e7d3d6614480749eaf092c02c4f5598e220c271bc24906a52116381836a82e305c460588451c6e3d4e0518d6e9ea317f421a4f4f85da3baa7a3c6630be210b47a34f4d883e107426186c10bc21a6a6cac49b1b293d2e269841c9e7f115c20e4e8d89d610d2717cf27082d381640f85589bf70a0c03a4d6f84fe01d242bc48100ed21160b88153181505c603388451a4605c422f848710ae35bc6938e2f02fe05cc6928c57091e04c47464d6f892605fc692485782e2215c69384871bd635bc67348578cd2215c6734171908a348c4368e2f1c0a37ec57f8b0302e138166fd8169108a348c3ba817f02e6349462b85251e7d07760ee8e049e930a6c32f4f478bfa34727a2c82b10713d0e09f8db29e83170c2ce4e8d9a3a00f4036817318ae05a43ba8d7f02220abc7288e8c9e7f2114691813100ce018c6bf8f15022218941aa8d27055e399424f8e490026394279ec5f109ba10c2433c49d0932349468e852510cd3cee14c809082eb149440141719cba2eac035806d004e009409381311a2a32fc62b840902ea05c40588f29006a3ce60ec801c9e6f14ac0884e2f84e238bc6734f358bfe1972799c1d303e13cc6232855a8bdb04fc71c45e58bca17b434d4f2f8c0a197278acd7f0a563c540874f1f9afe14ac0898f15801a1d82783cdb318ad3bbe00f80689adf35bc0384e379c6e339a770c47f1e293b3e1578d2690d335c416e48459bf6055c0338aff10d2349c24f81731d9e21147774ecf95fe2c0c78f4ec384e23972757c2a5012138be13382771dc232fa07cc0ef01f20caa6fdce371bf538162f185f90ba137ee673886d1bd7027c152849f012136b624c803d012508a62ff82289afb092c02f4d6f807a17f46b6c44f087121d62fe8438849b00f43f1423f847e0934195486f893200f4046486d9a4e21a63328d2890cf100c3b0485f893e3b0a0ebc1d70ff5215e243809f01220234152803d1a4e124468e485580c638123b1c0270ec5214e3528dea90a3))) (q (q (ReplayFast.packedGroup 6 0x8c0078f21050609fc65f8ff319cd3c860078f2119ce02647fac29900f2023c237801304bd3c8668e8443004601c47908cbf1fe7364c2ef8e2e9e43110c0168023001e05846918401028e315c295806503b63b3c3d587610eda1f940258f21082d3b3e31186251d9e36ea7f8c00f1fdf12047a54fed8a8211f27f5c0290bbe10627f4c4ef086d3ace01184151d6601227f3c5290a4e008c221842b0092033c7f34eb389663aca7f3c415082e10ac21684b70b92361a743c53702c23a1a7f2c203060d3d2e22a8f4a8a6b134c29a4fe39ce60f4c7684fdf893a0634739425b84b600727edcfdb08293f7601b840b08a21ca27edc8250fc53f6638585b90abd3f3e19a86da9f93025401887ca9f5f113c7b94eaf807a3636205844f0e510f4637f83d10e69302e1e7812290db0264757453588921072217c27f00f908fe24084cb08aa1072007c171191a302c007823f001e21b424c8c0b1f9e00940188aff16063ebc69180690ef61e9c7e484370a6a388c217809309de3c1229ac00f006221b424c8c0b1f5e14d47e48c571c4605c40b38fcf004a01a43ba8d7f03c603fc6c64faf801e3f8c43684991fb121b6605800f02e23234436823f824e04a409b8c571f5e348a07ec031013a3a6c11f80fc90db21b40078d1d0806302c7e780250062018c0b88c8d15fe2c0c03487750ef61ffc3d38fdb01623f7469180ff08b610bc71180931e0a0abc06f8d2709ba13b42488d250a4a16b42c6864f0ec13f760588fdf001d3f6e7e78c0b004a05c429a80690eea35fc00781e30062315c7ec816701fe116c7118d8d9b1a3e2a7eccfcf1816009429a80690eea35fc3be87af1f9e302c673826b001e00940f1803102e2323407f84cf08b6388c6c68fdd018a002c0e983071f4a007435f8d2508d611dc7cdc5bf0ae13636007803108b6388c07f805f02e2323457f8b03015202bc7d28f050eee34940c68e7890db12746928471001e302c7e78025006205c46468aff160621b46918d8d016200740e981df1fb2339c13580690efa1dec3d78d9f01fe1f8c2598fda9b1b302c7e7886d1a4611d4007802503c600c40b8816701fe116c02d8e231b1a021c7c5806f1c0e3e6a436c00f1a3a21b47f1cc571fc302c47efc14b1f5921b6201886c9fbb03fc2678fdb88b6017c062822b03db0bb40f6486d98163f3c012827710da3a540374fd98062027414c808b0306061411f832b01fb03f47814535801e00c429a442f801e00c457f8b0303060614217877701c2017a3bbc2430eed3ed60838fb49b1b3f3c0078c0b04ce09ac6738299013a363412f4e058a563e942d68d7f1c093f5e24987609d37023474d808e9fa7104c4914fcf997e3f240078031049637227e6c2b105660caa7e4c45b001d3c161538f049f7b024c7b1c18b1e3306341954e9b87a63c62436cc0b00c6121c24e849f1a4a349c298862510051f8e2d68f628a6b02746c741d7829602c409141759e163bba007cc0b1756007c0b88c8d0a6a21b409b80690eea1ffc0eb800f1a2a110c68e840b093200f439484371d363dcc69284dd02d2349c2d685251f9d003e0eb817518162eac00f8171191a21b409b80690eea1ffc29a8409001e347424c803d0e5210dc69284dd0b5a149474d81690b1e124c3f18d269f0f0bfc1954e9b807a12640b8886f01260a64053400f8812302c00f8171191a04dc034877b0f4e1de43b787750fe21df43d78aff160600b400784d301621074210846d0ba6179c2f082771d36007401c803b1d42011c217822b024a0d9c19581010dca147426e83690d36187c27385f11a4a123c2184ea181c201147504e9b981609dc058801f02e2323409b80690ef61e9c3be87af03a63ef40f88125008a10be0b88c8d02d2061c0cf85ad1a49003e01684031816007c0b88c8d026e01a43bc876f0eea35fc3be87af0a92018c62b81670a56134c20e842108de174c13b842f008e08c46738867001e044c0e9835505320992433c0a90016031c17681f4885f03840228f8683af05d46058bab10da14d40eb884f1a29075e605801f02e2323409b80690ef6367c3d387751afe1df43d7840903ae347401e87291a4a16b4292855909661074210846d0ba609dc21780b1003a074c7de81f5024a0bb40b480c501c2067a217cc0b02e2323409b854918ae059c7e441d783c6302c00f8171191a04dc03487790ede1dd43f88d7f0a9200b47318049045608c40708ce709a61074210846f0bce09dc0eb81670162031418383490a3a137421785f10c3d075e6058171191a04dc4b080c313820b1c7cd4175975621b465f8fcd1a2a05d401e8d1d0886219a0baccbf1f9a34546058bab003e05c4646886d026e01a474a853502ea32fc7e68d1503ae302c5d5801f02e23234436813700d21dec3d387790fd214d457f8b03082a105c25985d301623f4c68e840b09321ca421b801d1a4a13bc0ec85ad1d3621bc04980a705420b2c7eac32b0dca188274dc0b102d206140cf832b01c23a6a7e9ccbf1f9a3454433886c9fa307f400e4fcf8926163a0ebc86d0a6a2eac7e68d151f9e00f468e844303ad3f3e605801f02e2323409b80691d2a3f3c0bac4431a3a3dcc693862502e93f3e2a4817102ce315c605801f191a04dc034877b0f4e1de43f487751afe10540eb88b1096634743948fc91a493f3629a84d30bd6) (ReplayFast.packedGroup 6 0x411e00b80c4a08b08d4430c8610db9410e0ed820aa083129425d503f82523f9281ec03d093210da7a8c4971ea140ee1698620a0730d341fb4eb59d6a048a81bc447094540d623f8422a0670b441fc5031818a005c10449a184e601ba4b0c96112c6104c4b3498f931e265c20989a08db71a8c36d502f8ac21af438d502d8b2e0f5c39c502b8906059403e50298cea19c467550278bca108a6f3c2e505d6379a717c0231c5e4082812cc710cc5408e0ab84d9018d408622380230091407e142800ea03b009c035501b85ca0bac06345d18bc217e42e84e039c0601ba6cbcd9703ed406636a86cf0a353e360138f8c81b3036400e501787a60f3c7324fcf8d4a3f3a705c0271c16105280ac6d30da21962809c12f00d91d8e2008762886713c42198520a02318942468760a01f18ec3b0500d8ba61082805c03d0e514026098852b021d401e6d085588af7169c2bac57508da15ea802c47b02360992801c46f04c940060138baa8433016c02e82191f693ffe14c83f105b53fee6388e649fe7110412d4ff188de11b41b08123002e098a7f3c02d08553f9601380689f8f02c41b081229f07127c76846a18d421b627b7c6f31ecf164c6d8421f803a38cc10f832a8deb1bd437b847c88a70acc0be8090806f114c01b8f729ecb11042514f338802111c3b14f238c663caa790c6f30e353c6e0de83a107ed3c4e01e8499011d1ba637487269e0f03340744ea38de61cda6cec5251d4536163bc8f0b0fd236746c284169e0714dc24d847c9e03076c2f58f229d9f009413b806a9ce721447894289851201f26f5c7070ae1364e2fa868109c13616016876d0fe60124025842d067a3f1a693c02d0a4a3f9a692c7b70f81302e6058db29a4700b401184010eda1fcc40380490856128c07185b1033201a442a87791f8a1fa43568416839f027c0bf81ce9a3b051478d4d1588f615ca673c16100f932fe0a38db2991b315c709825a98af007c5d5c13700d12c0e0b884a295ff14ac2ac49c18d9e186245bc49d02fe0232405c17f03991e4e2f5842284b716dc25141718ee6202a07ec17f1bd501ce0bf8f64801f003c07e8bab00e6049c0b88c8d0062025403b807508d611b42418d23025a315c058825a88cf12047ad40fd80e6049c0078171191a2bfc58180fd08d211ac23684830902348c68a812d18ae02c46d98123079e119c21f84431a3a3dfc0c1803d003a10dc0ef81e109d20cac34d81010d89119e0398171191a003c07e84831a4604b462b80b109023454011846b08d2119c3c98cbf0bbe105c3f687af1fea00f4673801d04da08c4799479380e6049c0b88c8d001e03f42418d2308da04b462b82c39b6611bc161446780e6049c0b88c8d001e03f42418d2308da04b462b8db30902345423784691a3a0b0c65f8ff51e8e339a161c2831bf6020c6dd40fd80e6049c0078f4b1a2a01dc04c8ce701fa10fc2218d1d007a3dcc7ff40fd801e01cc0938ece810b11cc0428db2810f1b0c7f240818c663e0a039c00f15fe2c0c04380731756025403b807508d239cc7688fe31b2603f416180d31e0501ce0408499007a102c7f88d150802021c0078171191a3d9c23684831e02348c039843f086e1ca469285ad08ce3c8403288b718ae13cc27e8e3888cf021c0b88c8d02d205ac783407382e232347b38ff11a2a003c2418d2308da020401e840b0046021c57f8b0300e6315c0588db3030e060c0c2801d1a4a077c7ed832b09660404061407381023d9c01e80730c4a36146934073801e02047b3808700e60194007808109323fd46738f671e023fc468a846f007a102c200826704da32fc0ed8ef31b7600741aa82af0152349c08987931b1a3dbc2334073889e258403989c09ecf020424c803d010e003c03b809919ce3d9c21f84390bfa3ffa7b3c00f010e3b3e03b809919ce01f41338ff11a2a008c7478cbf0bbe08c420b87ed0fde1ebc3b981f11007002402540819a3a3fc468a8401010e003c4018ce700e23d1c65f8ff308d611b42378f011bf6076c1418ef31d9e36ec1aa8083010236cc00e8c57015201947b381129e03003c2418d2308da021c295852518ae3c046924ff39fe2345468e880319ce3d1c65f80871d1e003a7a3c44300463fca401c087001e02646b7408782e23234007808709320584691814718ae14ac4018d15080200f47fd8d2502d616b40328f21889e3dcc21b8d2709ba124c3128f810b1d200e00784810a6a021a3e5c0ff0f951e5e07080c4810f003c4018bab00620254043843f1bfd021e3cb800f010e0a0c65f85df005209fc67381611a463fec6928d1d091e051c62b8171191a05ac2d6852b00ca105c3f28d7f0fe21ffc78a8669021e16443118d27000e1c9424f82af1e8d021e0078803175634740438ff52005364e8008ce69007003c0b08d230f2e3fec6928d1d091e100c0a38c570a560194401849f010e349c141827f0c4a32fc67387610ed6364a043c469001e021c03c48039e421e5e0078fef1a29021e00781611a463fec692848f0806051c62b8171191a05ac295806508ea127c0438d2704c218941aa88030f2e04427fdc00f16062bfc7fd8fdf093a39cc0c580fd2007339c7689001855e3ffe3348d269ff73abc7fd4ffd9b2e07c27fac09904fe3fd27fdcff11a2a2eac24e8f209ff3062c0464ff780220312790cd1d0886)) (q (ReplayFast.packedGroup 6 0x417240ac8150cb12d065a0867116a9330e0a58e6c992700b48104c0f891211148294bb18a6e3e6a587c53d02a215e2585c27d06be0a5c12e4005800a34a2330cfb500bd0016002902880c300c404d8df8800b00145d8809d0062198421f8b0f1616094460780611a361104690810701ee41f2607c4591b1519868148661192600140528bb08cc338e46078cc31a5604dc33088071e164254800806904ce09c468d8025218233aa330ccc31a5616dc0028bb104b63a1c2468ceb0cc234ba661c005176234b471c8c0f109e330c81486671e4634ba743c66f1a5e00145d884a3091200dc6904e399c72001422d8bb09c7342fc0028bb1006237fa6d9c4831d0d34b676a8d1a98b711046cd4005800a34a2584c0b9003900160028c93161e2c2c3339029042634ba31fc48b0b52128a002d0c31a36008c0028c0f001e111c31f84171f1a1fa40938137025220246958c5b108a14f46d981871a5918fe007863f1612431a31fd0c31a36003c2238005181e18fc2e98023100e202478587e70ede01a403590552042012c093826703ce12cc070822b1ef6330a584c63f2186346c00784471c72096c58484a2961b13ac2278f509613430c68d800f088e00146078023161240840cc8fe51e16348c5864e3989122c3669086ed807a3eba31fd0c31a36003c2238005181e008c015802d1a421bb4584800101c218fc8618d1b000a303c011806918ae049c0948d2b18b6133c71c4b098eda1dbc785880900d2049c0948c5b009e34b4422c48b21691bb60168d210056430c68d800f088e211431fcf0b100e1bb42d8863e908b08ac0168d210ba6430c68d8005181e008c5878b0b00d201ac62b81270252099c0f38d2b18b6330c29e80b1024636cc0c1820d079e01060208ebc8ddb128c245863f9b1a34b22a5c5250ab5121e2068eac800b34a42a58d2b0906433c2a58d2b0906430c68d8487206e201c3f390550966172c62d80052199172e2418ce702c202c429e8eeb018615e435f834705060c1a002d0c31a36121c81b80050a96201c3f39055088e008c20b86ad100a1ffc2008b09161a14c40b587ab0b1e16442e584a50dda1a0a243c54b1a56120c243848b091212346968d211d5634ba2a5c5b70c7e049c0968c5b0a96122c422454b816218fc09390c31a36111c2009037100e201440480050fce1dbc82a8eb30a9600ac01687611a423ebc3128d2e8c7f430c68d8447004610045848b0d21aa201c40288091d161f9c3f8876f082e434c002863f0a4a14ac6938d2d18b634846c68147016200ac759463f8ab618fc3b0400590121dbc40387e72186346c2238065000a316c0a380b11d65435625190d3891612246968eaf1a41434604c8e4ea17f42fc04c8cea9cdf115473750cb828e013a861d0cb001e430c04c9028a19f16c4866ce871a59432e8618da9001e09fc8144009808e00240f850c98c6e0daa861d0c3001d431e3338d2ea187430c69084490cce3dcc69750c5807a401a861cc0f003e00b485f8ceb001e111424490c300d61dd43bc8f0b0fe21dbc403842d1fce398c02484a30be2137411580e10cce34bc22a85a7161e2c2c30f85190c361ad42618ec71e21430e133827721833c0466150bf8cea34a285ec6331b4542ee3198f10a173100c292848f0ec142de32e865b07ae18c46bd4845809e34b208dc11b10893ff67fe8416a16b16c425150b381620492858c4eb0a313f5e2928fd68cc300c404e8e4e835706ac81c465b8cc211d432d50578b52404440f90569e7302c408e40418816010479c50af89da1672791c29b1e451c563758714a15b1abc1794bdb97c22f6a185c585061542ae2a890408ca708543298e00a153033c07450a7808a08e2852c20f0469428e35582f2a1430d0c831c6bf060d383e3758e0e9003200442d4e078a56418c703806c8ddf1bbc364509f87920fda84ec3490d720c1a84dc3ad0af13a5e74b877a8f931fa43e44e99912a0072708c34f1c2105060b981411d3201dc0088469011908661e98218a1330d441955097874a0fe284ac13700d9424e1578f8282cb05948414f9d804a3e72848c2671ce91c6638c869aa11f0c04106508d86563c141af825c9f8f05247e3508b807a0072844c2f704920812843c14700ed3aae2058eaaa10b0594241828500f9420e146807ca0df0f748375081893200f4437843702d213742c7507f8c66198a746c4951d19166e275859aa0fb126474d507b86aa3bca83cc47900393fd613f8ff4a017102c8055077879e0caa83ac0ff00c141ce2489052a0e3097400b8122a0df1c3c1c3415982b20a2c03a506d8906053c03b506b850a056403a5069860208127b9c03d1ee5419e0a4804ea0cb02bc07880c4a0c704c408750619b4201b20d8c0930362023a691c4891a45417e19a82f488bb0b8c1df845ca0bb0d841304eb58a8e0d9475a4ff5813201e42348ff4a0b714ac096810e9e7f120479f5059827216b482bc5251d914156011844708293f8e7688fe304313d1601384148b9317243148f451c01414e016842ca0a309c40354f618ab63d8441444b1816e12c2803c40b08921ca2354ce0700d112fe803806c8617034436f40ed8a9e1aa425f40e781da0c2c0734fb3807e3eca827c481083941361eb8124a0970a0c821459b8a6e12542cd4e9d85a63a72581cb030091412601684430091) (ReplayFast.packedGroup 6 0x406e0af901b1caf0a140af807d0192030c72b82f9002e4046057908c903b117440e4fab893e0abc4188fab01253a9e7478f0508de3a9a7fcc4dd0b1d3f8e54e80009fbf19bc5c74fc980ca40427c0c5a9171939060b4811095e3105c2e9841509660a3254ec22b104b0a0c720428d851a057c18080c7002e082a3cbc19f01521e5a014c029104a2a8454e8aec904b00a433a86990cce2bc234cc49f0da21b4c157907e805310ec20091230052300c6418095212634143128fc91966366c3f287eb1b3e1a646818493045a3134836910d1a011a665748031093a3f7c76882a71ff21982014d123087600a48498fc9104a116c34c4825925e0254234849d00f20a14412800e925f19a465048258cd236ac66b8d5d1ac2366c41290588d3300c42088fe30d161a64719892f15b13c6600b80a91b69300603285311f02163a0f8cfcd1aea36e478c4029a24619a46108029006e3062014d12322222fe421d8d9b0fda19a461085df005218cc3f28d7f0f5e2a7c2008c01183e123c22d81f1173e08b45ef4c01a24619a4610845b18013ede2678fb6a25b0eac1044d7d88b635f2808c52b202144962ef8e869f933f248968031012a041c07b82ab2249415e2929056a25b3b4423a8ea6a24b0a9c195828322493fe604a849d1fbe3fe43bb492f8bde177c497512b8912122c67d512985d6449e17280c4a24b38d403c5123a1de4462890c12d033d447e0af8074a0b71e3c82d511d806230ea88dc77721ad446633a91178ce2301a88ac1490245444e01890d68cc3116c33051118062442a87dc1db21f5442e12590d788b63722078c0f1015e037a06bc0d721ad43ee1409068a1c30a0473a4e67937e330a535c2811e3d01060a58cc30162031c0c18185008110ee535843b15aa29d453c8443164529d6223844114e92b5624c90aa887729ac21f803108762b545504a9d8cd2424c5a3443b8daa1b4c21f80310876110454e80950f9537fe3348b42984b12740c38c250249155e29285ad0aad300624e8a9f180107c624f8c0317f209b454f803108ca188c1578e7902d22e7c5ef8dc9045607c400581d31b6b399c08a4b9f893e0abc73c803121f206140c1828f0eee0d8413281df1b691566295855894d72e7c5358a9f1bfe29dc2218b211d97102c01e8e329bff10fc0188ad5812a37fa535c43f088e110456a867514d52b5634c868b082200c48708a9b012a3b2c719824b15aa17bc2ef8896a1c300c42058e32973f43845cf90fb220a4444221910aa2234414887c673179900263d7876f0011426e7758147090614f4673909b0b95443682c814d001d442e3398d4e9d77120c75d5109a1ee110c65fc669179507660a380b1051a0c048418075018211b40808cbf00fe07622acc12d0ab1362e06480c1096602a46c551078022120c0a7872300fe01da882cba1088633e2881c4cf0b950766058846b08da007465f81d9137d44065b38443183143ee87790faa1ff0acc0c68d749f6b077c11442b1893a43fc73c82b305623ed287fc24b006206340418db91f6943f61f185b3034143ee5cf8be997d2300a87cc031093e0abc3198d7504be060c0c281df0eee36d66da805ea1ef19a46a650f5851a41a26bbc23d1aed43ce05a8124980300c41578e79031a062c8734b9f8882111c8708c010cea2e7a878c53d0af1300660090ef812a43b601887ca9803110487086751801439e3bb8dc89b7317fc6dc4db5820e3ed44df8db4a1c3438421f8f7321ce43ae68286651a0d43a63348d608b1f05ac298858ea1cf10fc7b98ff18cd231620a6c285029a3fc403e50e58cd23082871cc210cd2300a116c065045942ce2a190b2a1c310fc7b9844721c219d45d1c6671745438624c843f1ee63f8c86fc6750cce301286ece231e09436e1578e651cf2046486cd017031d435e1e78119031d3f8e01880951fc5435609c85ad20b2208476250d3826a06820ebc53d03ad433e1ef81a0a19b04d409d8c9c82cf42cc0b350c79b4201ba7fcc0391ff1430e29581310ab543060c38ee79dce35d285fc6d10daa05fc2d250b580763a6a855c6d30daa00f421e50a187e2001283ec48909162f0282fc6950e6d16d65c885b51715410e5c790218cd62e42655c5970b32146a3eec039031613b405780f301bd1e162d485b519551766369843c876704dc3f1433989223f9a188c48b045b14c43b041f386da05ac7d290130342067c00580ab06aa1bac1db835907b20ce41d987d105da1e143ee831101d6176411681f2a02714c40b581109ffb0bac17381229fe716c42dd8d669f5705a439285909f3712cc25f4e9780de3a5c1c24f7b8a7a3f1a7b4c0b102920c04063462b8a8e18aa7a6c18719853c7e18090429e3712740bf80909e2b006c1024f078d860c1a780ce211ed13af636a80db0655270636989c09d5b0d0c84f4eaba1722012743c0291ff939ce22a8f4c9cdb019478f4e5580ca3c5271cc6b12155381e0988e069c5f12247f94e05888e38ba6fcc3331e0d362e0968e049a5f09e48094d2d813e39ca429c3431e351bbe170885283570f240d54141812e05020acc0a302b10f061e086ee8c6b1a9482f45d18c6a1742695c27b1e01114e24f84529a5314fc7d5486d893e21b2690c49d1ca9339e2418ce682cb120c0b24d1b874642820eec62f03b933ae292858e8e53102c3944b558536)))) (q (q (q (ReplayFast.packedGroup 6 0x1fac6cf87a70fca35fc3f687af15ce2bac011852b025a044c68185ad1fb6407c2ad84b7096a1c1c0f9411382be14ac6cd87e51afe2bb457484c50fba0a1403e846f029e3c1408082f90182005c054811304c5053e0af828500fa11bc3ea8c86810b32cc5768ae9090636cc6818283189a14f40a7814d1b56172c05880850992136c7bf8e848507366c3f28d7f0fda1ebc2ef802319ce0584133901f02563e942678866834700045768ae91906321401181a31a063aec6808283189a02c40a3814d001e04e47ed84b306ad0a0e2008065025a0a0c0079059103e35fc80983551d723bcc68286231fad0a0e0b585ad0046057c57883011b161fbc070877319d1068e0008c851b6634048658c4d0a56019420081a30eda3abc67c8d871d7234120d1d0cb189a14ac032802308023ae47578d0519f238ac01687e520d9059620b88410c9100066428001153a33f2003c6251fad000664282830046200c0008cd502ca003c13783db000e334c82c81390e2643544138fdb02d61f6c2598c451e9e0e2a003c00f07b6133c0b09103188a001c3b687710f1e1e9c0d141659006335456e8ad90046421466985ad02ca1db43b887e70f4e1054259814d1cae3114070816b224105962d6880315ba2b64011814d188a05ac0968ce91fb603842598e56822b1bb46664001990a0a0c0118001001e05943b68e8b0f1e1f9c20a84170966176c2ea8ebb022a416459b8b3516622ccc1618c690162051c1abceeb01860bec0798ea6858704ac7d2901306ae02b434141a382d604ac57e8fa482cb32141418001001e0f6c13780231d7604540b281a301c20b0c82c81390e263f6c413882309661f6c3f4838b082e0bb42e990471a1d0b0e63481471d1e11b416141a387b60124015802d034631a46a480b10816394a0d1c5ad20b204e40d141d99a4e35220b2c00f02d643547df41159d7243a2003c3db02d614c409587a501c2032406182ed0152043c3ca8d7f0fb61e8c1c58ec50e0e15ea000c02302be2bc441290830fca1fac3f7802b000e00b42378d7f1b3e1dcc71a87d7022a00040ec8ad51645000600084b302ca31a42ab870b18dd04560b5853120f60452693c6ed1ab91f5e0af90831c6a059459f8d5b03b231ac09687d68f4b05ac024819d000e1e943c78fa499d304b4024819f000e416c3d24afd95fa0672141c283190a33a467ec80318f133a61418a9d8cd23ae4650482580462bc4793804b009208ac0708fc88faf14ac80d4283990a200c14187d7219631123ebc283190a36cc8658c691d5e008c632802d0fae1fb43f787db0ee6012402580e104563f24007826f07b61c4c09c838b05da39f23ebcc6500462bc420b800f0ba609bc1ed8713027220943b687d707160bb48254825805a008c54e462988021fc4693876085073214401857d00ca36cc1418cd3025a14ac31487ed0fca1fac3f787db1b3e1dcc674800f04de0f6c38983870aba0d5c75787f110062b6c56b802308023334038802d0ec210ac0248627104933a626288030046100467e815f050a01f42378add15b200b4715804919ae03841578e570fab097c13084d503c20d8c34d462990061f74295812d15ba2b6c56b8ad900ca15f40118401082a105c25984b7096a17547578ccd005a1f543b6876b1b0e1fc466b8633055e321c03887ab0b9210ac314830f19d11f564018ccd005a2b7456d8ad715b2008c0258049045e038472b800f00e209bc1ed87130cd2335c31982af0b921f541c5838705da0d5482382648b9310043f887610b9210b2141cc851fc60a0c3f687e50fde1f6c3b98eaf1afe14ac09680650046100480d800f00e209bc1ed87130ec20e1c311907aa037057c87d9083045611bc0258ef3000e044e1aa8112904b038c67442839d5e008c578800f0e260f6c13784170ba604b43348eb90506076c4128d4d041608ac01682ed00960e2c3eb876c9fc736cc7df4fc982be0c0475490f49f7f3ae4743c6691ab938ae31284910ec1361e31284910f552a7654e804a9a1f0a0c10548038046366c2ef826d04621fbc7438773100533f67578ccc99d312dc25a8d86990f406c142826104be04041af8fbe80030c040af80c9018e038400b8001045643d2642d10f174131462678040989f012402580e1045640c2262c4c520fd312687d800e97d30a345f44ba3893e00ac715428d805210ec88c8675190a0a34246848b1a1e122467e428d8cea32141468c49190e2e8c8974c49990e36cc8958ba3900e1f9c6cd8667196d0a3633a8c85190e19d464291231746008c200912f100e20144048ebb1d161f9c3b79055082e12cc2e98ce9051a02c40a380c301c23f8a146c625051a313c7e48c5120b23122627cd09045a313a674cd0b1a1e41641468ce8a25f21143338d0ea24736cc8918c878cce321a891cba3224644ae12d86671a15448e0f186671b8e33f67578cfc990b19d4891912f0dda44ac8998c851d7231cc6cd87e9101240dc2d78c88a26744ac3258eb9226640dc42285bb1a2144ce40387e71b3632c46e3c023100e1f9c20b88090ede20143f8802d20a6324c0258835906a08440728dc6a25f19d475c8b0d225e19c4644512f9b6619c48979131891233fa897c671225e096c686512f8ce2201c3f38d9b1971448e33a91118ce22e92886c4e70d3541fe0598d28a0db105c02585d31539) (ReplayFast.packedGroup 6 0x2c06283ef016231b23e4c57d0fb2009c828877500c610042ef8cd7199a189485c822d19a6330c622463981fe041c7f880311afa1e44000802720a21de43f4877d0f5e09c40838639082e106425988270f92049c0948c4521ae08ac7c448278062116c0c281830d32435c05891271c491f26828877b0f4e05a487e849f006215f43be87af04e2019c86b822b0f921eb40fb81d305da031483290da8f9300c46be8cd88c73116c01390510eea00c420085df15b2045456e848f21ae388c12189bf188a18e411647a38c820e2a3c8c1070f2244747f847958cd235923c8c0ff08b600c4083879121d2062c0c6866916862d1c8734791806235f4000802720a21de43f4877d0f5e09c4083862d19aa1f2c86b85df1fd6020c11587ad03ee12cc0e982ed1cca035c062462d806235f43bc87e90efa1ebc0c5818d222608ac31685df1fd607dc25982ed0d321ddc17580c48c5b2b6456e87768a5f18b429787608ee31b8434d44a987560a3a1f7c1291f490bde84682f707de04143728e36820f19d441386ed020e110433a867119fd10ae35d85ee8853126421f803d10e9041e00081070cea199c33891111a26213c0138063080210ac21486430c7a105c37687e50fde1fa43b887f10ec21dcc4048c0f1cc6324c7f3903704220cf4067857f095208d46e284e0885719c437691308853009c03586710cce36143768cfe805f199c013806308021d8c0358e0b1c2e176c2ea86390eea1d843f884a70a5e15fc415842b085220e401785f48ee3424465845958912361225bcccf1d5e337a158c1570ae90446097811083e30d0c1954107810a041c33a86ed104d041e01880010cea041c4278667221632da0d4c6671a25041e018802700ce213c0838cb119022b94571909100d63c2c22d8d7d100e360c42282b119f5041e2448067109e06a422d810704ce07c2083c671109e1d8c70b85d31972041c2d88c8883e339d45678acd21f231020d4c84f021207c40d4426f8ba61d8a0f8c671109e009c0318401025201a47c687750ba618e41888cb9020f00c41258d7d1382041c07b8d1115e607c20d4c1a918e5095e37285950a3906a615781db0f910006420877121d61dc400084b7028221043d18771000206a425b8841087e018472f8cbf0886025c41290f7081600f424c8ad5087221bc7898e33044a05a40be80f90cd241ac007826f0046335c6ae82310a5604cc0a9807504ae0074054810f0f2a1e443d787e91f123faa3b8c0010ee212de42090e3108206a40008f950dda440220ac62503a3124c11641a983a200040d488410282313425b87a283a3019400081a9012e074443788411cbe12dc43384150a562bf4835800f02661c4c3348cd71b361fac6cf8ec10ab52bf62008cb31a0a33e46cd8e2b0fc9219e0008825035112de00081a9012e074424f8e8283a30004420817303a212dc62647a38cd231b225bc1731e1d0746000817f035221042008e5f03a2105441284b71a0632cc682849310cd12de295816902e6025c6d780fb02a611a4235846f00ea41ac00781330e2612dc0448257003a02a408787910fd2366c331c66919ad12de768808f0022004c33480c11f1609945e58cd7068a0dac11886f9137910567438d0083a300040d48841055e2bf401184b70a56025c6aa849f02fa023c0088b310cc6388407c81530186030425987a305f2074420a46638da61b44331846f1b5d2cc617280fb02a6030257ec4b7055e14ac04b8d55093e05e40be8ed1011e29dc53c80111e0203e40a980c301823ca425987a305f22e4c7f581d183a2003c3f585a702661c4c74044b7812e355472f817d1a022cdc59980f9096e2f1c15780231cbe2ccc04b8d55166e127c0bc817d011e00440a980c3018201d479484b305da099c66984150bbe08c46cb4af1893a05fc04941a99082300c87282af108206a40008c03010a2d9c7c8801315e2307c24f809102d205cc5ef853115fa2fe46cd826d046244943f2800b1afe36d257ec0010352127c04881731f22004c3e4c6331cca1f2412f4af18aae00020d4c8410002300c0428b6715422a7c208880317f206a40088015007200ec03f8afd10062fe4084885f0f9239d254eca9d090a2bc257ecbdf1dba12140ee849f10be39fc1b483670a8a1a6c1958d770bd2391a3e4c2811ea906a64208001180602145b3880317f20abc5508a9f1aea05f40bc81af0352040e6bb81030dca1f22578c0fb098a3adc182c4d5060a031254ec03b0072004c2e1817f03ba127c713853709ce1684426872b065635dc34d85e91c89210600088412231219e032853106af18941ab48418cea1dc4413c6670ce2344a412c09702a637ea411c16910dd1f5e26e816919d51dc604b81410ee2004c157906b1ff620c23eac08d002203041a181c68f930bec1a947a58daa1b442cf47a39aaa114c24f82e506863c023b8c0971f21172e17c83528af7025c2abc2af1e3512de04b8f92896b026c7c8443b855e19721abc7c91b350b0e0ab80c2851b1c4c099855a85073c6406141f3893235b20d1c0cf0dbd053e24e8e2c822705cc76e41039b7238c2042c09b21d900a604d803102063d5a000c43b00520a345f48c850002320c0d18cb31b36177c3f687eb1c3e367c0428d01022609d409c87130c9211942ad85b91a0d044e0078113029a3132089c00f1b36)) (q (ReplayFast.packedGroup 6 0x18e400e80b1189905e65768ae9004e018c200806b0eea1bb47578d051a0618940e88fd7189a3144680410f8a5614ca014c10f020e01c45768ae9000200a4133827704f208f46594029821e041c0388001005232cc4278085220900a6000802700d61de43f4876f020e01c467c8775021e2bb4574806700c610440f18029220a2e843b18e0b005a0ae42ed85d500920cf40be8d051b0a05e424f81dd091e004400a8a9d1a0505f63f88ae715d6100431284911c5641cc19c8629094e17cc26e8d01046a389c3d88d030a5e1da20bcc001020e01c40878cf9005244145d0802700d634146c2848f029e340a087c10700e243ac08380710002043c13382771cea32ca087c179055e043a0bcc001004e01ac3bc876f020e01c45768ae900ce004c0158039007600c48828ba10ec6213c72685d3196608ac354410f893e00040338e7902d2041c038802700d61de43f487751afe1df43d78c8315da2ba45738aeb011e029c22d80ff21ae388c6be822b048632cc4df85df1fd631343d681f70252002c0ea86b11c0e14cc08740718cd201c408386ed18b104460ed8f1f20d2181c0f9410384b227d2044c5c5099e15d2038c089020e43dc08881030322000401390510ef21dbc3ba8107011209c4031840108863d1c01682b90ec6382c0248233045e174c2ed85d502f212440388a6b19ad05e63f890531fce129406780e90f021e0c41b8dc31be617d436f8007097504460448253020e32fa081c0010112094c08381032212213c331410384a600040838089197e43dc01390510ef21dbc3be87db04e2110c01687631c16174c2598a6b189e003c176892f04e204d41ed87a28113040c044849f0c9600041388107004e41443be87790f5e1fa40be80fb0d320abc3198179164233342ef880304623fac0fb84b302220bb47fb41798002009c82887790fd21dbc3ba827100ce018c20084431e8e00b415c87631c162b5c56d822f096607640d88011002603140bc8eb283b3176c01684430fe211842328fe7094a17220d8caf1012633540b9848f045a31120bec001004e41443bc87e90efa1ebc1388253020e019c53c8a7717260abc319884f1fd612cc07d81110022004c06280c302f312a412f411181f612cc21f82af093e06c47b580930a423e24372822b1f6a3882081c08901f6127c325800104e2041c0138067082241443be87750fb61fc408881030022005401583050586121434c82af0c66390c73a82811cfe0b9c1aa800f00e21c0c0bc81d903ba1c4c09d869b071212b477b417988860d42081c0890d320abc72182e701f6127c0478093035e05f40bc81028223000401390510efa1f6c044827104a6041c5de811100220abc7218e7505020d5400782c3178e04ec8378bcc858703ec26782c286a3382c21684b30be217b481241118002009c82887751afe127c129810708020abc7218e750502024c1a88355001e05a40b9846502222dda1a8caf101262f240b987c916ed0ae62218e62811300041298067014e3554316808904aa0d441a282af0c663e4400880130182399412f839b051d0226000810704a609c4316802720a21de43f4876f0efa1ebc03380a70f220044009802b00720d4c15c884f011231e215cc443199a177c1188feb008e12cc7504089807200ac0088001004e41443bc87e90ede355413880671c16213c72680491d6612cc56c8add01c2031425482b901120acc4b5832b032a0d0c4bb42b992e60ae44bb83a107f10d4e000810704a6019c0538d55093e29e453b82af0c66399412f8e79079e0a3c19582f9071e1b9408083528f23000412988668c5b0004083825300ce029c24f862d0f2221042218b23164220e23c8c62d020e094c000802720a21de43f48067014e35543c8844316462c847c88011002600e435485d3083212cc7e1832b0566041c316879108862c8c129800100ce029c6aa8b21004e41447c8803900221de43f480130d52174c20c84b31f860cac24f88268d53127c3544791820e094c000802720a21de43f48067014e355424f8a7914ee1e442e984190966219c0088013007221d473c82b31f9521d653b8a791cea405c1018fc10655219e03380a71f2118b608382530002009c82887790ede019c05382710ec6174c316822b10822e8c726484180ce029c24f8a7914ee20e67c88013007235dc1598827a02e39e23e4c48f045918b60538d55093e3e44009803904121a641578e6505ca18b23c8c0a71aaa127c53c8a771f22004c01c86a984120abc732862d85f641dc73c423d801e076c07d8155060243ec84480c1047a4042129c085020e18b412986ed125d094e3168107000203fc1294451937e36b2129c451093200c421c86010dda10dc2778fdd15aa37fc354802720a200c46be90e90eea35fc1388401222608ac12989bf082a177c33487ad18da002c1f7441599ae105462246a9a1ba36b231cc1290d520fba316c1070c7224bc07f8639020e00040188d7d18f23e7431c8107000200c43168c9f1afa31e42ef845b15922b1c138802700ce1df43ba87790f5e35fc3f48419055e18cc2598d75173e05a461c85311e32435c062822b1d3d18b60188271004e4144157862d1ae918e63c8863901fe000401390510ef21fa43ba8d7f0efa1ebc1388031020e35f488e87c9083219a42598cd721ae08ac0fb87ad05da) (ReplayFast.packedGroup 6 0x4544278b93048e009c0c38b77025201bc3bc87e90712105a0b2c013004e081410482870ba6003c20b81351c05045608c810f04ee09e42668b92821f1054087824707121d8a087c11902ca105414c884f004e01ac3bc87e90ede1dd470587630bb6043c6d68ccd005a012407181150672335208ac11902ca009c20a806b109e0a640878dad199a1dd415a8063080204540ec82db0c4a3f5c6618cd28673009c4278dad199a00b402480e115ba2b6c56b8ad9096615f424e87dd098a024c008803b018a0ce466b90bd1062217c2fc87311f0e372a19cc7f100c6189424883390c523f1208ac027082a01ac4278119056a192c08a81d9804e0762087c84f02322b7456c8027082a01ac3bc876f1c1612cc15a810f19ae127c85e8831022a17fc0168d850092123c0708cd519561b947b1410f82ca213c08c8027082a01ac56b8adb0eea1d8c2ea85db1c16100431284b7021e335225bc06309263f5c3b0852f0a5a1a0a20ac165109e0464013826704f2003c20a822b048e09041278299096e36b466682b90eda3c2c1b580690252311225bcadd15b2018c0b489bf1ec6311466a81290a621e3220ac11904f2003c0b290fb04f2003c133884f15b22b7414c8415093e42f43198ed710621e8c2ff826100260fb47de8dd4882b213c14c8279001e099c0138cd7082a12740878dad012633340098b0b04be097423d863706c21cd462285a502521374034833909531fc43ba410f909e2b6c56b802700c610040c38eaf188a33340948f8d00d221542ed85d50eea043c715441584f2003c133884f004e100466a82db06d73f1c23d905c85b7311420a81291eb9059616d8f23023200bc0b28ca085b70464017884f18f109be14c8dac82cb00bc3328ca2823304640b241dd85b63b5a0ccc26f06a5046608c884f004e199c15a806b03ba0664338836b19a1066608c819906d71ca47994199804e04640358f0b100e066442282b50cce077442786ed096d066608c8f330ba6199c427802f0e061bb463d4119856a099c13c84a9048e04641b58667033239d487d8d1e86d7091c13c82670cce00bc73a90fb1921046625482991b5a00f420582670a663cac0ed863704ba0dac08c801c895309e442782b5095212ec3338199199e209c65e4199909e12240168dc703ba40dc777864303323812413c267109e18cc5aa8c430252190c7c644bb84ce213c01782b518ee00b433381dd18f63bbc24f90bd1dae049c2f88017181e1fcc3fc87e70ee63aca256c83b0ca512a6333867103aa12a21c5c67118f90bde38683df0715059642784bb095900be052809f05323c4c017816505bf0b7c6a7844317990b7e220844717890b6e1528e65106209f437f836a805f0b6c24f8827013e0a9478d8f1308a6059443386310e6e196c369821305be2cb45a48b5314be122401742db813e0a6417b81650952027c14c82db05ef091c49742db85320b6c04f8f131e361f6417b496b85ce0ba413243f3827604bc63442f78c4a0594013840112d625cc2ef8d9b0cce1f9417b8b4b1ac607446af83f318dd25ce3338b4892d7199c66c42db84f2099c0b2809f0532428416d4165814a0594332896b12ee110c796897292ef2f2c53b8a79042525ce6a68b231642084a4b5c66502ca0294796844708822f0c53a8a73042522de590844314ed073e04f8f1b0542170c0bf87a5116e00ec24e81ce82cb0594424c27b048e0b52317c33f20890fce2e28d1c839f03e478083f3039d059604f802708221994420897312d60a9424f845310ce188c31786310e6e196c36982130d1617bc42485df02ca1c343aa873d0ce2003c1f88a2c909325ac338884892d71994427896a92e709dc413896b8ce2335a497cd2d07e238ea433c09f054a3c6c229901510ce197a43ace5100260a9434c821305ce3992433d05f0425212656e8ad90425210604f883985323c6a16ac09f05aa34b2413c2671ca2004c76b42d587e20a6416a480395762af419547ed850e0b5a3d1c29b04fa0b5a3cbc27d1dad1e463388bc48e53174c381c27b1f451aa63328bcc8cc7199c32ac67117ad18b62f7861c8c5719946a745f3830216722e4c6930e3508ee11d829505a91656368865a8b130be41954581895a2e4a2a6c6710009152e18084a68a67091c87d44cd848e312225dc6670ce23c8c5eb44ad8ce22e6a254c84f19c5129e7549068886f09ec13143efa1f600121c4c5d31e490d4e143908e86a318947918bca85ef018c3f687e50fde387c3b08e950c92153403742918c560492129c667175d08f611786bb0c4108be310861f0b9a17ba0eec0270b2907662478d8483ab125c2fe90bc8363040426a852082fb13346fb4179807a10da0a2c13702431c2c77e411187de05ac3cb410784ca3ac477a410398e2217a038c5ad0a9500a62a190c080030004083807115d22bb401481110206099c13b82791966003c0ed8499007a07cc2278601086e13bc17b4103822200a408380710002009c031840100d63abc68186ed1a0a124c312803d03e617c43be877510923f5c0e887611a02313429185c502e605146d68121052219542c0858902050446014803d020e01c4000817904ce09dc13c8cb30222003a0bcc10700e2320c014803d08160004013806702f232cc2ef884f087e1ca4681817d014e3e44875417d9b9208ac3d6800b03a6))) (q (q (ReplayFast.packedGroup 6 0x307c300817909261374277822f17be210c0208101049e1b9460e823d001e0fb42e5423d8b5a124c82c881f0ffe2cd4675422f958e3002020c4cf0932113c0bc84e909de00f40f985fb0c02304454f8ad50296330c0eb8e67008206140808bf90192177c17c81d905fe308c00785ef0d360f7c38686f9145506c61638dac82cf3f5c3ba41659d5e007c31281651c12059c38c80690ef61e9c24c8449007a10e42698421081638cc70486010c0a199438c85c7093205e42778ad50a420384080832b054236b40b485e9033d059e24c844902f213a4277803d0872134c21085cd0ba614d4237846d081638cc7048ad5016200740e982210bd6179c421869b02020a647e383691efe0314130800f024e0bb413380690efa387c3d7864903ea1c4c6694165803e018c3128165090a059c38c80690eea1dec11e8d9f18d6356c29581211881059e00f816700d201ac09a82671576003a0b3c1650ef6367c31280630eea08bc2e3803d03e6180456a8499089e05e427788430dca13a42fd80b1081606c434d854708fa1c0488a800f0cca059a11ecd7f189208f47eb8c68847b35fc62481d0845f2cec5898b3308023f5a0b3cd5f20b2358a0b2c4cf0a92007c117806900d6049c09a812904ee003c0b38164845f12642278179007a10e433284cf15aa18943ba823d09f613f45a48c410c02052c0208e670192093c17f822e989310040068fa518b908f6227823c988331046b1423d8cca189411e8d630eea31062498d3d18de1004116423d899e052c2ba8ad5099e075c17380411986061424c817909de00f421c86011ae208f43728e6697471b0c34d4b3582d209ba563c5b3184517a66b185ad1abd054614c827d02a10bf62748ba2841b0bf42f4820c908726fc19582a101250dae7fa80d7013a0dac5c4809d20410dae3338b35003e018c62480d708062b1c56482991a5631e413b8c41001e09f4421836b193a30e462881311c563db2620c2770c4a007c76d8c9d219a1c4c037877d1c3e31043244c518a4a14ac64f906718712cd606b8b3517d9312633380d717da3254621c443071131062e98ada8923058c2bc43578922100c1ab40d78cce035a5f8c4410711035e06b86a9813a1aa206bcff501ad2b9614c82f695b7134c266c4550841035e33380d682cf0a1c123830117e1035e06b8adb02ce3b6c312801f00c612442018f4b09a61154236846f084217842f3829904fa3f1c4b582610e320d541b180690eea2b9473690b9156e13346354ae5966e31a434d81d1098a356a0b3c0d7001e2b6c76d8135003e09e4034877d1c3e199431284d308aa10842e98ee50c91035e06b849108062a8454f8c11053218940b3827d06d62f7c0328843183a04b42958761103e0484611484382c63b7c26c8ee108fe17842f38613131a0b5c2bc83a30e2e02cc063416781ae30446958bf9001e09d46208c1d001e1c4c3128a9f1542100c7a584d308aa11b421085d30bc2179c324883f1086367c82c8c1f098a1a6c572804f030e0da40b34c4181ae3b6c6084bf1818e005c83444a7803e0c040168e63009208ac07084a686a7091c2f5835297d309f442a8261002e077c1af80c701860be47dc40d78cce035a5e2c023088601ac7858d22974702dc7d344f38b4213cc2d24b9f830e024a20cc4190ef12e6e05b8d28972726346f54b53887e096a59ac66b17e52cc614c827d06c20972590c46f0c6e39ca57ec36120ba097423a8e9095e32ec4694871695d7061c8594ae38162445256dcadb01af3fd404e8ae301ad2b9e295812d0241035e2128b6701ae199416f4ae597be01942958e2a95c7110c1c4866518452b6e3328d3c904f1c344134ad9853209f482e470f867e08d20a8c53d02a21c3a16ac27b05a92b5e22b8060959f10fc8404acd828e215a55ec4091c652aee14c836a8c9f04bc4d043118a6205ac0948063092618e4034800d0eea1ffc188864f0b21268601289a0953b238c0f488ec950f0a2c88f4a759b3e416252fc671185928b65438a85065510663f4841892ef16dc2d48bf092e7058c7d64719825204dc63442fb85f638ba38bc7170e3118b636786d30d0a1a3c316492f8b6e3fca433c5b91ab5215613e825e909f1a346e944c9899202cc061482787be0e1a3c6c3ab01891d8e2448f648e53144c310470f86c241c2341c44f0d051c0e3878d9c8d07170c8584629a13a14822edc47b0af117560ef82648a5f1c3c2af452d816204fc06044cd898a1a6a25dcddd061512de13d829705b110561e5865e8673116c83a429f853e0ce21c4c0d7013b027487643518da61b3c30f433985460caa17dce1320010bde13e836a83e327040f842db9ae23f520f8c20903b30b940f84199853639920b2c279001e334c7bd8c4482330a6c74441159dae004c6ba410f8722030206bc10f02320a6406b8dad177a00bc5c4811503b22e4c1a8824702ca2f24013806308020664007813500de1dd43e490b916ee330c5e340d78532043c08c802f171204540ec8b93048e059453b8a7904f63cac0ed825d1e4a43ec10284790c6e0f3c77d80d71fa20bec0c18eec83b3009c6cd87ef1d2a01bc09a8129026e003c5bb8f7b178d059608a8119021e00bc5c48027093a213c5c982470532076404981650ec601ac17685d30efa3b8c3ed8287001e04d417b8bcc83b3043c08c802f1712) (ReplayFast.packedGroup 6 0x2c1217dc0ff006215f4689808519120bec67b8b0589a63b5422b8e1b0b8e3724308852085f70bec0138d0d06223f846294aeb9546120424d8aea960700b454d4afb9d8e28aa57bc27708312bae2048fed1ce52a8e2378aa2828f051c2104a15856635d21f7c27907dd28466ea8e64868b0d148314a0f85ca0d1419549f78e92296a083c369020d27d63528de91f9d27ce4f98a0f13ea162c50a49f3942227cc2c189f6942316142c38a10959b00841188d9081af064406b4115855e045211dc27b04751f2620187c885530aa47da47858b6e1e1221bc0b118150bd635882f4841b092410642fd8a8a0bf2078c1db086d00ce01980f083e700f40f94a938c662a4a563c49d217d2b166f18fe4958717ac70d4abd9b76432412e4ab981f6134c2f640a38146054c6b74ab3893e025c6aa84531e012abe2018e2a831306241b390b2955320b45e24aa781320002551c6311ce52a7e2a6800e8237127c08d4a9b891211145814a9787c6001208dcf910c660abc009801508fa024408d8e64952709f45aa4a8d8e161c4c0024a8985023bc2543c9850c8226024d0c13b13412a161c8826294ff44b41034a5d8eb6297253dc7410e921cf45174a5d8eaa297253ac2c906963e5a20cc027083201ba3eac08d0122088c07c87d51e0129ce74a8baa847b151c11e470189e2146a044cdbd02ae1c0468d808894df3fd4000462b893a061c3158259012129b60bb8edc94cb04c47774a6380da1df43bd8e1f1b3e3cc4324423785e2349411b42f586660bd252cca6314ca28943a48a5894cb1d1c3af8a3094c71d6c3ac874114512986180820a81ab034c06a808c9457102423f8f0290ef023c1e9808c908704c4034482d888a12246464803815a2c4a3fec3cb078a1c12174c2e905ce09ec12e47df8ce2199c1168b568eff00f424c84388e03055c07d8f8e823b0b9c1758173027e0472378c0e11f1d1aa622785fd0c3d1a2e04e800082870b9c17581428cd7025c2408dae8287050c08e453585d20b9c0404429893e35d473b8090815b19d4056432187b6239a117c4d3209d0666240853482eb09fc67341478c0a14720a2c5eb15b502b617f80ad028a3fd45444145813a29940a28165158505167fa809d14ca0b941758a89003e2af4015803d158a11142698429225102b617f80ad028e05d420482e905d6422c0cc843f045e111459481451dbe2c920a2ca9b18ae1dec6cf804116560a94190814516590c8617385230a5643045594199833208be116822e83330c842048e33005619ac17480d703322aa2335c2e505d6007c26980c50853031c07081271eed0c862048e3300560b9c54d8b29003e2bac55981291dde1de43b7804901c2134c894431f888e37320bac147015a0bfc04e82e702ea075c18f8a6f152e2abc0948eef1e16201c1908b111d5e2c6a190c09d14de122422284a30b762c7218fc175013a0c7c1908aa714c21aa454d849d01ae2aa415284cf005a008c17284290fe61fe43f38773082e366c2e98c4f151910a62df84cf0a6e1a543458c0f0be219742378bb10ae6058c38e4321813a05946e68388863f0c7c04e804102ca0e242148a7e863f0ba41738041105905d604e804102ea2c5c53d8165154505d604e82e702ea29bc58d8a9718ae2bac09b877b155e367c2958121163905d617482e7105a02740b2838905f629fc21f8f7314e5051e7fa82fe815b0bfc18e83210afa051c0c78701015a0264436886f1b562d3406b8b24815b1c0418e83210afa063c2d8848b05d20bac0ba80ad045a1dfc117422d85d206661738198815b0ba417380ab108636b41528aa90cd62aaa055c53102d616c4245801f062218e4094800d015a02ac77787750ef63c2c6bf87ff045a1e9c40390130b1e164437881a1108a0edc3a48727088a21dc40c84e282eb2ae404e8a63150a0c7c18e83130642010440182a51b5a2acc22284a31bce201c09381748e03027417482eb1fea1f7c3bf87008fbf3fd404e82e905ce035c3ef80d709160ba41738445191a20b2380c5b109160b945398a9b1566323409b8eef088e1dd43bd8b111afe1e9c2698110845f027453f80d714e5051e17f8701028e1ff431f8807045e3a2c04e82e920b22cc4536422f85fe1c040a387fd0c7e201c745848b0afa0ba46468a2b20b229d4598822e94eb02645668a8715ed28ae17f8701028e1ff42458c8d1d9618fc40387e705d20b9c172905509663bac421ca9b01ae20b60cc8aa88ffb0ba417587fd088a111c3bf82e505d62c442698eeb018e2a6c09381491dde2bec53a877a8ffb027417482e71d9629cc06b87df833229fa3bfc40b21151c662e385188e030b9c0eb46a9887e0274530844515363dcc0208aa8828f0bfc3548701154602640a3807708da3ff2380c09d14f616c424582e9003e128c4038f0b00d204d45988b048d53027453d84451d962c92315c5431849172e0188abc86cb0cbc1b787df0ff90c26184835885ff19c45794275862e0c8c1fb40418cce0102117caa71546416454941798b8e14820b2c447071101061b5862b0d520594020803d09321894704900709a6112460e8c1f084205e424985d309ba09d45ef85eb15ca2fe4117800e84eb16b40b58c010b1e003482d882c847b02c41b29114845f416438982750efd01060b28c1108022a7c01e849915aa18946c681f3089e)) (q (ReplayFast.packedGroup 6 0x346c342869d10c206ac1688099044d06ae1a383070d0a2184390846903560242430c3c7044607622edc0130e4211bc4f08a9a844f15d40d5850101f640e41e58a9f044e262c4da85db10c227441be89c48bb727bc4e589cd03ce176a430c59f12ca271c2a789c8852b0a540ef907904c91c8605e834710c23c1c2118d1b213a02ec39081f108c610fc0d585110a0203ec81c83cb13d625942cf8c2b071235124c6c74d13d121864f08af513651c8603b82d100f9178e4f080bb03563ce21a2c46f04c107ee09a812f186907c61a2812713c20d1c0fd8f070bd607c419385e3035640e479c81bf1eb21c840178af902762c62390c329064e2a9451681331529178e1a281fb0d8607c4317868d024e02f438e857483fb11ac23b857283e30d1c1a281fb0d863c1c2f181fd03e2049c23180bd05ca1c844c6886105b20f1c0ec8223161211ac288857290c30d1c1a281fb10c23c1a390c345068e07ec783872110c327840f88af28e4302e40f8812713c20d1c17282d9078e076407d8ac0868b07c4093846313c202f41a382e505a6091c1a283070a221a142ba8075136e35c20fdc46303f6145430c41fb938207c44f0822505b206fc0fd80990172049c1a382e517b63ce409189bf08ee08820fdc34708c614440f88127017a3c742ba90631dc606ac04941f181f6049c4f0872108da07c405c812283e307c413f8bda83e31c842358469058a0b3c168812708c602f41a3862f0aea418c10181fb0a2a186411081f107920242390c2d1024e1c84430807717b61c840938463017a14442ba4861824e02f4878812713c20d1c17280b900ee26dc4d789fd03b11c8609389e10d7e02e443081d70246151c3904861824e0b441a390631eb218bc35f80bd17b615cc37b871c8c5f144423145db841e18ba19fc20f0e1e0cfc35188608a9b191c4b444b788de176a231c9e1017a12dc35f86b90d8602ec4ce81d7160a118c2a6498b9386273c1be89de8a9b26c431082d3150e190c4b344638aea070c31082d3059e118c2a68b0713160dec4c24b0787060dfc4ba446388c6003a582cdab05a2339a4cec4b70d861ae481d899c95ef35c431049b1859e18824cec4b70d8602f421080bb0d721a144f082e50c420b3c6b88075079626dc4b089b0896f03ec25b496f934e26742c5896e95eb0f1c4f8c27b1d4926c638f89b113e227ce3868d1693e327bc3a089f093631c7c0028d411362305a4f5c9e90ea61cf44f549e993de1d644f444b7868e2bd481c83c713c20c1c4f984b681ab16e406a4af5a0720f1c4f08347060e0b3c7524af3859a3a92560cf5917b627f60918473216927ce1688ea493ab107476f846908da37f24e9c6d1079607624e4c74f1acd08961e386d3044a07624dbc3c907d63ce45ed49b5939226dc4de837d136927262cf8be313e60e0c1bd89fc938f27244ea837d153d089e5f089ed13a60df44e342218442089a54dc2c904c9278e00d8264844f089c58449978aaa154c4cb49e1878a26ce07d9038936309e438989ca935f26bc5458aa502722a524d7c9af160e04d456549af826e04ec560496592ca26bc4f0858b13d526be2c3858513c525964d889af0b0626ca4b1ca7312ca153c4b14a7392d2266c2a889a494d7299467a866719dd299633a86691a75215e19f87c48d0727144e5854f138519367e88f06842f086c10b45f394e620a2038c63b00e117b63858d9c8b1f40a400744d78c9a414a06acc57026e135a02dc49f0062355402d805d10ee035484c44b585363ba2226c1ff0689085e10b801c885b177c57b43ef88de34520fbc56907521c7a0f7c021008d000e0fb800303dd0c4634386910bdd0bee2cb818e845f109c5e141f986460c5412a4061800233dc7f78060833313ac24a80fb0b8613142278d8d0d063a3428f84d50bf61b9434d8fb30a8217ca030cb1103f2301c0cc8d0d19fe01846888af315ea127468384c51e96115456d8f1708da11bc1178c8902fe170c2d086670e56344a117c0611a221f7424e8af315ea20b45d280311b92199c3038777102a344a0fccd0700c234443338b0d1a2506660308d111a0e199c68986331455057e13c806c80c3057c67f8061180e00040cc8cf680c307e45d2822f1a1a341c2d4848b02be33fc0008cf7089a40f403084dd19120bec40388051e163a2c3ff8ecf20b20ecc2c78cb9000a12cc7b48c5283f3057c67f803d045e3434205801f05f6201c7858a651dde3b3c0358c53027632e4058800507de07e453542fb845e3434683815f19fe18fc333843f1ee6344a117c15f19fe382458842198b62009c18841a982d604a46f2903e82bf341c0d4815f100e0bec603848f15e62bd4683822f174a10b46448f75012a3e0c0188dab04322d4c686442d85f617b4603422f85f6301c22288450bda32220afcb1108aa1f9c17d8c07091e17b4644815f012a341c5d285b1088a00b4251880510121fc43b7842d0be208bc67b8023082e012c2e9822b0c35057e17d8c070bda32246d58d0d1d1612d40af9059000917b60a98097096b000442b8cf685f7341c17d8ba5005a007c25a8c890b6202ac4168a9b18a634340708fb6896b0bec5d28445000233dc2f6863f096917b607d84d30bda314c4038f0b14ca12d676d8d0c85f70bec2d8808519110bee01882fb096a00c42be8b051623000467b4b0581fe) (ReplayFast.packedGroup 6 0x8040e181f904820d1c03e81ab00a208040e181f907ce0b241cf838d0a22142436181d90d1e0c8a110cacb169e035c593407d8a2206ac18081c30a120144361834706a201f41fd83c907960c242e685ef09fa275203ec1ab00a21b0c18083e703b201f41108308868b10242f7432384c217bc237841c861303b430f4225878e0b341fd421f8d861a3c545830102dd086e1de835882df168c2f740ed81da06ac1cf8051017a0c0428a838d068a1b0c1c6841d1d6217ba076c1ab00a21b0c36780b9060201f41a383c710c2087a03ec409081e17ba028c0bd00a101d62d5816e80a703442c2816f0f421e7c40c87cf09c219fc1ad405183560e841cf834700ea014402981bf071a0fec1e3864c80a706ac1cf83a100a201f423580750782108418082d30c5a186a028c07500a20f040d5830107420e8c1a3805301da1ca434240ed868e01d40d5830100a601441e0842101da0e7c1d083a3044a2fdc394821a844b03b40d583010782108403a81bf044a0d1c02980510e52177c1cf83a107461a0c3238bfd0b7228ec2098a4a84371a0c0f385da80eb01441e0842103560c0405c80ed073e0e841c683a3068e0b9403a83090d3e086c191854d0a02191c25b454d97ba04b42a685008d3f06ac1d080510746259c4cc855513550c2618481ab073e0e8403a80510782108418080ed07462fac1128bed01fe2d6c22389d9146a155451f430983560e8402883a3038618ba112cbeb0bbe2f9a10dca8f0bbe2a62028c3c1084206ac0768225073e0e8410d805100ea0c2460943239e722b8c4df847308ee0c8a184cc1d01fe2da4223899080a301440768225154e085e61486711839014610d83c1084206ac18080b901da08941cf83a1071a0d1c6098b1900fa11ac23780510c362edc6638cf104da08c44fd821704a9086e1e0842103560c040768225073e0e8410d807500fa11ac1848b191a6e186c30ec67519e1186e1e081ab07ce0b4c0ec82210c35014658c805086132a9c03a405180a2267210dcc130bbe2fea0f8ca570aa2293a029c1bf00a60b4c0fc40ed83e203b41e081ab073e0e341a380b90602188402982d3043507c61e081ab073e0e841d181f103860c2428080ff09fa0c04210861d026e40f4138827718e631d45bf8c4318ed18764b4864712cd14064c2895f0aaa25ea184c0ed00ce06ac1cf838d07460db42808277044a06ac1808971061114064c18981130a1d3436c41f181da06ac1cf83a1071a0e8c1b681f10d06260c4c0898512fe1d3c280861c83e306ac1d083a30c5e07c2280c8010d410c264c98cb483e30f04112830904ee10844b881f0861303b41e081ab07420e341d1836d131e258425b8647135226644c4874f0d3e1bac4b2887110d621743e683090db507c61388cf081db06ac1d183a10782144c280862f0a061b3c112839f071a0c0421081f112f225f44c0898512ea25ec4bf86cd094a1a9c17186eb082603b4663880d0bae1da20f8c1ab060202e40338225073e0e344c9822313a607641e483e70b3e07c468445018d9e06ac1cf838d017214041f387208a0303fc0df8067014d0f0628a81ab07420e8c288896d0c5e1c544b685010a2225c40d580b9073e0e8403a83e7044a0e341d1836d0446274c0ec83c104ee2a924b8c1ab060202e41cf83e7044a0e3456f872092db1c540d5839f01720e341f382d313821c8611181d881ab2afc5708a6901aa2a3a38ac1ab073e0e841c683470e2a06fc1fd83c70c9a1c8238ac1ab06da0e8c1c6839f0a2214041d0862f12e2274c1e08715044a01d41808992878325f44c2897512fe265c30e898710d6160c1e046d9930a260c30e86a710e2217436c471583560e8c2888225073e0e841c6834705ca262c4cd896d008602e44cf8aef08aa33c438a86671a163f34774499f8d061a140f3821b0bb5266e2888cb50d06190c342498b860206aa4b6c0010a2211545ce8cf100aa18ba38ac5df1a021a16342896c8447262c0ef822304b9086e12a821b13151a0e341899b0e2a284a4cdc5550aa6282a2edc99b0bb6154c2a789b89337280c50285511379265e3a7873f1431264e138826d17f5262e0ef907904c5176e2ed89ba8e2b1544506461d930a25d44c1869f0e2912de4cd89ab0826264a112c1ab073e258c0e185110a260e341d183a10a1212dc4c58997044a18724cbc34704a2265a4cec261078e087a112c22504c1265e1fd83c704c1262e17283470356258c0e185110602144c31081f907ce35e430b41f983f20fea4b1c1ab07420e8c05e8574864700ec191462f8c5e258a191c3230652087c0474971868e0c8c07d83fa92df070c1fd496d93da27742a789e4910f221c15d888086b70efc1ad496586fe1c52458c8b100391c8602a81bf014d0f0643983c08d3b005c13246858d0a15442a98a4c8d0b291c2aa8a528c9b0d1403e41ab835603ec1fc462f824e265c53945e396f22da40978bac8bb728042aa8a0488c711a423685a083e325bc0f889710b0625b2113cbe3153d07c62c28587133d06ae1a384630e4211ac05c8515035619340f882c9044a18620f8c1f1064626ca0f8c9e10e4211bc0f882cf04c107c64e9872108de11a432f80b908c611ac1a381ab0c9a145458486190b9e113c30141ab8e4211bc4f080f10bb6118c28a862f0176178c0f882b513c202f41a38f07060e))))) (q (q (q (ReplayFast.packedGroup 6 0x2204119837f11361b1c4318765106642a407485bd1126032c2be84f086ff220415a801b00321b94285860f0186221c53f82c11f2e22321bec37708b6223a1bbc0151ebd0d762078409081a2c7458f871686470c64706430b8032047c1cd812485ff1b3c28b42f184f20012177cc2917ca04b45f942e1818a170484e42b78d3a048a045c29901150ab6156863304ca097c1af828e85270e245ae42158de6323a03ec56d07f901d637983a90645014e25282ff101e12f2028c34f00a601f40288a1d078e0b141fd405180fa01d40298051135a0d3c10a89ff041e0aec34f833d074e0e941c7839f148a276c5118a210c8e1ef43e087cd0f6e12ac11a89f90792265436c83fa842b01f40298051135a0d3c16786110c160fe41fd8a4114860e3c1cf83c90d9608543298a23144227e441e833308b901f6504807d0c22190c520413d878e0b241fd407d932a01444d689ff069e014c03a807d1412089450e82930279097635581e504ba0bc2149c33d074628840f282ef04bb349415b413d94121914522407d87f20a4c1fb4075827a26541688a0900fa0db40298051135a0d3c84f83f713f20f140c981971446276c51e837d148a15a403a413d86da014c1fc407d86da014c02889ad069e0fe484f83f7056a27e41e380cd143a01f4510909d03c6091c4ff833d041e03a43c3823480fb0d3c1b6805307ee0f1451183750d3e282203ac36d0e3d014e02889ad069e1b840c88995037206bc1bf805306da01d470e8a2280eb0db44fc80cd13b60b8c1bb837b077e042c5108a09089a0b444ff8f97067a2874074820f0f021f3403e867d06b9014e1bf86e100a226b44ca81af13f203340e28a3d0372276c0c88381000a0b845108d1b1c3a288c1df810b00a601d451c80e909ee0cf406189ff002e07fc53a825c80eb1e043c1879d0f3201d409e42e180a226b40c889950372276c0d789f906fe0e04066834f05c20ccc07487810f061efc17982ef215a19e436c8a4106161a3a1c0c0cd07460e4c5108a23066603a43c087830f9a1efc33d437f80a226b44ca81af13f203340e28a3d0372276c0c8834f148a154c1c08a2106fe0e0c1c68a23077e042c33f4383869e26540dc89db148a0dfc0e28a3d0ea600121bfc36d07060dfc5048a2305a20f141fa438186661aac1c08dda86170fd47cb83b5143a083c3e340518d4e0c2c51080f300a10c2e18584bb13fe0cc42898a3d069e14341fb8503146e0db451c86b105e61f0c4088e392082276c2a783a914890c2e25d89ff0662144c51e83c707920f1450e89f91446083c28685030d4628dc51c830b0d9a207225dc513147a0d3c28686110c16140c51b8a41148628e425d868507f512ee1e383c9143a27e425d86528db30b4c16889ff03ca2822353c1bf13291a8e06680d1135a140c51c444d875a113233dc2f30cf60d6a34fd03313291a3e30889fe85270a4c4ff868585a62652149c3c7078a0ed450e820f141219145048a1d1446001415a8a450cca190c1498a410f721aec3e7871d0dce086a15bc2b721491a0e22b805e8cff383c3e9879b027919367d48092806700cc88d46478666428a31bc1bf1b111176066845c8c5f0064060426186860e7c1fa40ef81de0982316c02504e601aa28cc5210a321b84886452f8b7214ba154c2a90cc1186e79180008bb70a6c42a45cd8b9a2dda29dc53b0dea15e20e5c17f039517363388b7c886b1b5436984348b831e3406145a3878e09922aac39704c5153619a89f48a031d3449344fd8a4a1c2c7d044cd8912111412d44b7841e0aec387411390e6370c393867f09c5022e04f811302e6004404544ab8dd60d6a1e1c3a507ed0a462f584cc816f02dc14843638c6e0d8c54443c190ee063a050cc3901420f0461840a189fa30e40508b71096e30cc00f8279078601aa050c4ab01422f641288037053618cc61b8bf1186a3d6c86b84690026046419cce6510aa31c2050c25101420ce225bc4b709fb3fd45ec44b78a6630bc1e18ece8957199c61e43c38eea1fc43338c3d0c66075461b8c0f0be23c421e0c677187d0ef63898f6086b30f141c983f6864715841fe419586761a8c0ca8dd71bf1081e103909c8613129425e40dd87423ab206cc0dd01b10c061d183f485ff033c07542eb819e12942718dd901d50ba604c8da48573110c829422d8a4a16a47b0421f843e08b43ef821e845b2d24332822d1685088e14c82e8844329ec52e8a32843f0bfc57441f18ce201820ecc2e505d6408a0d5c49d0b8205fc73d416f803e01ac78682b881db1a2c2e58b1281ab16641eb80db0e6e1a4c27840b988963d442378631083a107c2558f1680fb0f0c06687c680a30d1c0d5805104c202e4180807d03b206fc19383fa80fb03b413082cd035603fc0df8301017202f4191807d00a20e7c1d083a307b203840ec86d30da2196c06a8ad504410356033868304ee0352076c261035606fc18080bd064601f407680510d860e7c1d083a304461a3c368821f02de2a9455685b906120d640f8855514910c26184898d13cd0d663a6874114b50986191807d01da06ac1d083a301f602f431782230da22b2c5a88b370b76268c4d2873b134d088e0d580b9060201440ecc6c3073e0e34172822303b20f1c7588261164217ba191c07d12c50c263ac875313dd07e6382848680fb03fc028807d068e) (q (ReplayFast.packedGroup 6 0x87403587750fe234f4020830c843b09e413b80050a66332a0b7c05502de03a202ac0e900aa006c76b8079185a199c61140e980f203a40308675184503a603080e700aa01e4065827101d104f620580791836102469a813d00c20e2420584091a6a039c16f413d881601e460d8271019601e415a80e700aa03a6053888481cf015403c80cb081e102420580e91836326c69a809d00c2039c1b6813d19a209ac2ef88ed0bde1b0c35a88e30a9a23ba09ec40b01d2015403c8c1b0196326c04e80e70036092c83440e980f2032c2048233027a001410e825b182e110404e806107f20f6c074425b827a087404e80e785e2039a10ec0cb043904f6065813d043b10243458c96827b01e4204813d0d16305a09ec68b0466122406580ad0812005400c8b1f043a04f463189731a8214ac12d80252216332a12dc5b700c60ffc0348f61201e1dd2119c4090d1634f2073c06100aa032c0738004827b006407f8149047a1b1424340e787f20c82066c34b027901560668079046630a42058c1b01962fcc07380550032096c6118e2f0b82202407080ff0ede324c5b7425b8966039c0668079046630a42058c1b155a2aac0658bf300aa308c2db8e2f09aa201c2438e8b047a2f941778afe846701540b18055081e103403c80cd155a2aac38b847708d63862066c055019a0c2c259847700322b8c0a48395018d033611980cd04b6099c0738c6f15521a2c5be4233846612cc185c0e704ce40743bc87e91e8a102c34582de8467039c0138267203a1de43b780cd003201542e080e1209211dc235840f081a0c2c1878a8317a22a04119430f8032015407f85c0861703fc0738267203a1dec3d3825b019a009c3bc876f01c2412418785a708e211dc09485ad061639643ba8d7f08f2006c00a80f302020d0404981691d7e3cda1a0ca811e090c3e09480e108ee0054238819f035205a4049830b1cb603fc54080f302023c12185c0ff17a9033607380550032102c066830b0966170407f82de8617096c205830f1aa604dc0738267203a1dec6cf80550766355c1858c670a5612fc2db8d4e8617061c185430f899e0154207840d08162cb4597871708ee11ac24842338e2e1242066c40b1a9e096c20582331aa604dc06642338816099c073805504b6382c259901d1e16201c4228d57165e2cb4119430b88ee0c2a12dc0cb0816326c0738001013a310c5c840e780aa08742048079182e032c64b8d3d019b0334073423388d6103c00c8af0843b102403c8c17163e032c64b8b1d08d604dc094821d1a82318c243835d09b62c3a10ec40900f2305c0658c9708f211ac238812702523ad4631419b8a562aba0cbc21d0c05015e44c8651113d0156065823304ce10240cd8055192e40743ba87f101ce032c2058c9b08f211c404e836b172232b412d8c0e80ab08cc0cd80cb00f20014133840b026a01b43bd8f0b0f4e201c066806107f20f6c44680a7061e19bc02b8083118201543b182af1ab10156250819712360154451405787b6223400a847100ad0c3e20482330336032c03c8267000a04d403680cd00c20fe41ed888d014e1dec3d3801508e219bc6a382af00af024c479816905763b1446984a100ae246a066c26700da1dd43f88479081211c4205809d019a34d45dd80d7061b303c6a3825b8be2368a066c40b0199066e0658079046611e4204801508e2102c60b8bf318361224220830d013a035c5b78c2d0046393c15290330126368c32f85f101aa303c3f987f90fea1f9c3b9880920aa105c649876304b6211435680e303363f1448f430d881201e460b82330816306c22080cb17e6001403083f907b6223448d845b014d0c161aa90128467102469e8001081234f403c8c2302df102c04e80cc80f308cc553846b00f209fc235807700f205bc0658ca300c2425c44683db203d0b0e1ce826284b33f4c48e423382de102469e416f8cea05bc03041a386ea0de4478416f88d600542388099011e01e403b82c504b20a2c446888b000a0dcc44e81610e3d03a622d891a819b0b7c1c440cb819a032c04f800081cf19d403040cd819a018420486751a79033604f80cb8196018400a84711b1d032e23580cd019636bc61140cb88d636bc06680cb002a1f2c5b740cb81ce223c0668191019605bc5fe823101f62204074887a82df11ac6d740cb83c6039c447819101f621ec07488810466032a073c40908160ddc07340cd8812102c1be816f019a039e16f8d35088a2eea066c37d02de223c0c8801b002a006416180fb10f603a444080cd067a039c5e887810f16370c43286c71136143c27f850b1d32224c44885a9034503a630986150c1a225c44d88990d420d04337885910c620dc3b28e01061e03a2066c87b111e006c00a80190816220411982310196334466e80cd019e03a43c0878b1b862194363889b0a1e142c74c88910b521b7a066c489111e006c00a801911263f9c27c84f50fe63a644488f0b0aa23bba065c87b081a0064205830506fe226c363885910b6218c43987bf0eca18d485480e91112224c065830d019a0b9436a84f509e221fc243857d19561b9c364889e82df0df40c884090036005400c840b1a7a353c5e682df1ef2223c66c80fb10f605bc440837f070208cc44d8e990d8e13e443188930eca42a20b7c22b0c2605bc1338a6105e10e0643d840d0816) (ReplayFast.packedGroup 6 0x64101813d03fe253c3ab89450ac60e0a101c40f081215a4101842b128a1d744a6420383fe1d7c4a241e781be0154207840903ce080c2f781ff0d7604f2101c0df0406248a103c7431255080e07480ef01be01541618479081e006c206856912421d1c3ac892b124e1acc10a8dcb040d079e077801b03ce080c17a83af0762082a101c20305eb037c0f3892305871904494420381d203bc06f80550ad224843a387591256085449341e781d203bc06f805503ce080c2b486bb0e3a248437982098e8e24aa101c0df00aa102400a840b027a1844185844d11a5079e07781e707620a1c06f80550812102c33983b507ba33b20f3c0ef01be11e40f38203040b0e5c544420380aa006c10286110279079e23c839d151103a607780e908f2037c0f382031251079e204805504120bd416189f301be0cec0ff8923077e234c0f481e707550efe3058615124a246c3a983be8757239c1d588fe8413015438380df027a0154161840913e61c1c06f847900361d4c49084fb123e08242a7c3ab0aa9082606f80550036153c1da891b0c2a08222a7c01b07ba109c104860b124903a615e80e886770154383830981be04f217ac70b198d0b0e204840b0e1634ca15ec75500a903a623c80e901de080e38f83b100360b0a074c20301d20152101c0ef06760af4029805500321d7c4a485130a0e0b820ffc40f0812153a029c055081e1024206801500a6080c30886b51216237c30782331b961d7c160891712920dbc289816f00be2e9c1438b9c80a7078c4a7805312161abc05d89490a0e24ec28988a705ea1f0c40884fb0612250205dc75f00a9014e02a81ff0176237c05f833712761ab402984db8ebe2522029c8a70a1e13ec0b7805312810af619d88f109b60af42a8c643129d0af60f188f100aa103c20686110c0a1ad446f895504660cdc15e82110d96372c3af8235122e25243d882e3076e144c27d87c7114e033c4a044db881e102426d854f8d6a17ba26dc33b129e190c478433b81de11e400d871f0d661c6c37c82078762098a087c40f081217bc3088f1481df037c02a88af01de043c45d82070eae1d2c45e88bf04531acc7904207821e22ec45c81b38a2600640cac5070185043e07780df115e015419d87510eba1d1445e88b9117e1c7c7908d8106da1af435f88ab116622b40ca88a1021e171c2be85931ce222d2087c8b9038221f2077c0df115e0154077875b117503be06f88af00aa03bc3af88b881df037c45780ef0032158428980c281df015423b846b0aee22f42bc87510a0e22ea06fc4db021e037c0de801901de0f2c0e181b317de0fd20d9c10f01be06f400c84770366047c26d80ef18e211e400d8265021e037c0de801908ee06cc08f84db01de31c423c801b058a098a077c10f01be136c07785c50e3d03be08780df037a00640e184db00aa102407789f312ba1d04061850712b103be0de846b038a11dc2bc85070195037e077820701be136c02a84090e3e27cc4a4874712b903be087815701dd081e08780ef09b6015417781570e3d037e02a840909fe043c26d8e11056a087c10a834f079611ac07781b9036e069c02a84770812037c27b857113e6227206fc6d108ee006c00a84710032167406f8dcf065635c411440ef89b6043c02a84090032081c27f83c70aa20d0c0778f8b1e460fd2103c47909b6043c00c81bf01820d0c36282e500aa102400d84710a9e1b441e584871d3a0fd437982d1059a0bbc27f8f2f040d153e1a18055081213fc26d83c707ea11c408c44db821e136c23c801b150a153c2a8c4bb021d153e23c801b0719136e1cf83a5074e105602a80190182031c0e1850d05dd0c3623c801b06ed043e087805508f2102400d84ff078e0c341a78414861b015420484ff08f2043c00d85db00aa102427f83c708e211e4186810f0036005400c871f0aa60b44162865f1d4616fc44d87591d310c36087805508f2102400d830d068613fc1e384158bb60fda186c05509b6043c1868552878f11e423883c70829136e26d810f00aa10241a784ff0aa2153a2a9c0550812153c27f455188f211c41e182c50829153e087854d80363b5a280c2d1092113fe33886651a75136e02a862f0032031c28684a105dd043e00c83f9021e425c1cf838f09b6275c1fd44db88f2006c2d1410f88f2006c08783fb078e097a087c3f906860d3423c801b0032043c13144bf91e21d3447744bb803237c2255c5971ba9128600c80c10a12031a248c22504bd0e361c6826288bb04f402a444d876a183c45183dd00be01145d943ff821631521feca9d03ca079c48343dd9252015409e86050ea624941dfc921084e13ec48f43b59236183c09e416f82de24ca1c9c75f11b10e0e28980c48703087402a437f86fe33941f18c8a86ff0f741ef8c7e86fb0fd41bbc39306eb0e9c131437391be1d3446e435d8da21bcc24343418a2a0162190c61104090c3e47d874d11f90c3616880ca861711dc235850d0a2615c2178c47908ee0d3c3fe83f685df0bbc4a3874d12910bbe3a9875912b1096e49687531265092e482874b1219087610e87490eb6256a119c7490eaa257210ec92b0e82249a0b7c045114d04f60748501125103a63ad875512b1039e3ad89468197226c3a6889c80f3431c2ad405580aa03a409e80e700f2032c23c840908e205bc64b8bbb003e))) (q (q (ReplayFast.packedGroup 6 0x141c0bb834f0d9e01640b7805300a20bc41fb831d0796121c35a850f035901460db850f00a105ee1fe88db11a207ac4674051836e141c0bb816f00a605ec0f38051035a24f448686110c0a13ec28988e112ae250c4548331041105ee02c8177036e0db41a78ddf00a60704283817b03860b140de81b702ee0f2c35a810f10a606ca0e1c2d9050e07fc0de417b80b205dc1a78ddf036e141c029847708d60054238822505a2024c8168597216e171c302857901ba070c0f4841311d223d446a817b120107a647c88db11da05ec48341c391ae23dc475817b1205070628380530c220b4c0dec897111e104c44841b780aa01640bb816f05820d3c1e583f7036e143435b81bd081a103c6e584790036006406083c304c506f6206840f0d6e372c23c801b073e098a0dbc055036e096c02c8177069e05bc1608ddf07960fdc00d81bd03fe0a1c3089068837b014c02a875301d303a449b41b78a2a05dc1a7850b00b201540b782c107960fdc00c81b7037a0e8406141bd8ea624120dbc2ed03d105ee198825c82ef117409e805300aa1d4c490850709f6144c287891d123e228c48d8413094a033c49186110c0a0f74469892509c60cf4108881b10761edc2fb866d214d016609e805500b2081c09e80590496016409e81fb0a0e0704105405983f601640de80190a0e070c061405983f605bc02c831d07960f140fc83e912321ae44868379153d016602c81fb069e0fd423c801b02ee098c1c8847900360e3420a417780b207ec1a783f5074a098420a405980b201540b782c107d607ec1a78015003205dc39a873902f60a54427417b88ee11c40bd90ae82ef11e42a682c513c6016602a816f05820fc40fd805308ee006c00a84710032102c6388dd507a229b40bb90bd1dae047c16882cf036e016415e860904b50b063a9894a857b1c34007870b08820a262238bbe849706ec44641fb83f61d3402a423385de01520fdc055027a249c11982ee82df01540b781fa8467071444d420b8032030a0fcc47908ee0c9c1e281f8840b07141fd41fb8e821cf44ac416f8e4a01540b781fb0a0e08140f3820b1216014c27d850f0a26250449988a708260ccc4a786110c0a237c104895483cf141c17281e684171cf402a4209808a109c17542058e7a24ea0fdc73d0e8e25220f4c0190189079e367847908ee006428986b9090e1c141e28853018505be09e80550e7a24a209ec055027a1c94119413d80aa0f6409e82bd12ba0154207840d03d2184435a860511be372c4aa81e7066e0b0410889170d9613ec28982e3076e250445380cf0f8e1ec411c850f02dd07a615e805300aa253c0f3850f1266104c283893a835b24d44a88413127905761eb8d7a81d3104c4a240df81e20822029c20508f2006c06f820b00a6057438f405381d2014c093847708d6006426780c30a2615ca06fc05503d208cc0f480df00aa24ac494873f035a24820f4c0df00aa07ec0f48929035a081e3a98920840b03a4029812704070064063850d018107ee0748053024e1acc379835d1bce1c6a0f4c055035a079e3aa84da835b03a40298127036503a606f805501d204f2091c4770032048c255811e81d303a4102820b00a6037c02a81ad01df03bc38f41ad85ca1afc1ae8019024e11dc09184790036079c495890f0e8624842b080c302ba0d1c490812708d60c1c7478409035a07040fd8beb02562f720e0c1c1111906b62048c551812042c09488c1035a322a0f3c2e50d7e0d7400c812708ee048c23584090e8a080c48c856106e2030c1a380ef18aa07a418381e71199081602981270032031c2678053024e006406386bd01be015438d84a10de6080c103892083d30dc41ff40e980a6049c06f80550032249c0f480e90ac2031c02a805301be249c0f485610416049c00c82050185082e35f86f907321c72102c3470d7e07a4093847708d6102400c8123122a0dc4077830718aa042c46481e7835a0dfc645828902523022077c47900360572074c05500a6037c49381e9024e11e400d871f01d240bc37c815d094103a638f805308f2006c07486f901de05761d6826281df049c00c80c681d3014c09380190e361afc063405381be015407780e903ce014c09e856902ba07a63af894682bb01543ad81e680a705740f380e901de01540298569042a03c63af87491295014e0f481e701de0154029805503ce08cc0ae81e901d203bc23c840f0812103435c8dcb02ae03c41bf415d83ce0154077815d03d20814029c20b0eaa014a105c01b0642082a102c0ef03d211e410241e981d203bc0f4824b02c64272125c1e903ce03a407780550586092c2b486bf1bde080a161c4790036153a125c30900a907a606f805503d204f40f481e701d203bc02a856901cf1d7c07342038406252c3a2894684071d743a5895a83d30b0c0f4815d042a03bc074856903ce015423c840908e20e4c305865909fd057636780e901de103c204840d02ba200c38b41e985861acc07780e90ad2080c2e981e700aa10240f4869515a21c741d883fc83d31acc367840f0812103438b8487042a1be412581e919760dbc489874b12310b0e10182c312161abc0f3832f01d215240778055081e103417a8563127608cc27d8941094a12e440987670dc2372c48b836f05e50bd626d805485870af40f3420383ce03a407780df00aa) (ReplayFast.packedGroup 6 0x5bc09e8501038501de03a801900ee39a436782e5081e103435c869b0df203ba03bc07508ee11ac28685130ae601d436782e5081e103435c869b0de6015438f83a300f901d603a8057002a11c402a821d00ba071403b82d3019a0d2c10283c9012501de03a807700aa017402b821d038a05bc23c8471081603441fc82cd0cbe09d40bb40d18d76103c204801b074e0e8c3c4407780ee01d41c0407780ea015c23c847101a207143108077019a197a068c07500aa0176117805d12b5021e043894b03f22332043c087118e160c46240878b0e162c49f40778c42065c30b407581a2021c03a862100ae04f403b83cb05a60812073c31f116d034603a823280ef04f41a5862080eb1bcc068902f00aa01d4043875b00ed034603a83d9017a015203ac6d10de6037c04380bb01ce034448388ff0826240c03a80eb00a901d636886f301be01d425040df881e103406f40eb8eb22412073c08700ee050c0de40d18de6021c05d80d1037a09641e580550eb203a47b38057038a0bb428e903903d20db41d382d302f61bba068c3350d4a087c15a831d06260b9c05d847900360154068837507e9034618e86f3017a1cdc6c085930afa230448f80d10dba1f1442c8863123a370c3b284e50a12110c07588a2810f021c073814380aa02fe339821e810f021c11980bf0279048e6b9825e82170b2c12f40bf80ae0f2c0e2805112b20cd405f8917024640cc74e88f10346042a091c05100ae07141e582ed06da01640a18db102ba048c465414388120c4478a8249048e0fea091c335081e15f42c9894101a21bbc3e281e312761b041a240bf80a2103c20686ff1b9637542558f670d8215f446589411ce224ea02cc05100ae07141e582d1212e0e3c31b8323117a048c48b88a700b20bec465408780a2242c09e86d1046e1bfc48b86c312b2103c205834302860db4183808703c6080447888df0c3e0dec15f8d73117a23f405f833f1275050e1a183cb0da208dc37f89170dce1b0c4ac8057081e102c02a814305de35cc0e2830f07f60b4c1a288df0436078c3e887b5096d050e1a1805700aa0bbc0e283fb05a6187a085cded11bd039e35d835c8177042c48d80e7017624b2085c0e7125a015c00d80150032072407881c1079601540d982e70626087c48883fb07ea19dc0d781b902862ad4461810b1161070649a80e7038224b2078c0f100ad079616681e683670d7402a86b30eb224c2078c2cd03ca015a073c0f11262039c49a874100a9039e07380f11262015c02a875b12360b4c0e2834b1bbd03c60d9893500a2141c499851301e106ce028893300aa1d240d9891a81cf039c0e4c0511265039e073893100ae11e400d851300aa141c07889350e92246c0e2834f044a0d6413240f18d6644a41ae40e78dae188402b805500a21d6c3a08933123624d435d81c507960d74189821f056a0fea03bc0771271032e5c38441171101de49884131299015e02a807700ae0064065888d0eb6226c28383828197032c17286bf06ba015402b888d0e92227a06fc2e50d7e1a6a03bc07700a902f607389210eb2249a03bc077112901f606f80f1124101de02b875f1119015e0fb824b04b60d0c1fa81f70196096c1a181eb113e092c02b8891017a08e403e887d08d601dc23b840d08e2102c19283c9086e13cc0e4887f09e21584104889284b708e403e84ba84970c340654239819607dc23c801b06ee0fe2117c7470e82251a0fbc22f03ee01543a38894845f0ad410f80cb045e1af41ae889e83ef015c448807d0196158425083a30e3d01f606581f7112a070406583a900ae227c379807d112108be02b8890837b1af41ae41b788862f220d9c1f7036501763a087591295015e0db80cb081e006c20680150032015402b86d10de60f2c0de8e9900ba1d6434d86b3113506f606580571b0221fc7b7889301a20f2c751857d0de61b440db840f081a017434d86b310ae226a02ec0cb0626087c15a82bf07ea0e9c442405780a601540db822b096611e4238840b113e070444a87411136144c02e850f09f621ec0de888f1126011430286591132015c11741c18e8e01520dbc4b3019622040db81c1113e015402987411136185430881bc836f220425983c7036e0d2c065847900360df20dbc47908e20b2432e86070c1a06da11bc40f081a0b945d14227800229aa104c58b044d065e207840b032d04f609e8051125105be028816f12b9081e3f083e483f719142a8405d802a0d0402e41f98b0a250a06fc5a701bd043e35a810e83d70f2c18041e9869a25ba0d3c74914b903760d380dc83870d3c6ef41c187963702028c70700a104460948110832725ac5f4417786a2131a020c1910081032e44e805180aa1d3402840598326042c050405180aa01440e1830f02ee0704028805900a6032c02a417780a2226c0e1817703cb11e400d81e6838701440bb81c3059a226a0e1c05100aa016402981c30197010c0658aa7014d070e028817700aa05bc0e183cb00b20fec1a189090d56102c2078d7312a60d2c1b98211069a229419683f906da08dc0f284bf212e0e3c45d89150dd6191c3de87cd06b6232404180ca838301440bb805502de070c1e5805907f60d0c484834d114a0d2c1b9832d07f20db415d820f047207043d941e785a2097a0e1c74d12b507063df8646836f06f40294051836e)) (q (ReplayFast.packedGroup 6 0x64c11f8dab0132068a09ec4830c6604f204dc05514de199c338809a83272a9c6d5416f86d60002074c19300c20f7c2c740cd847e2e7204dc23f1a8d02563338a5e80eb2b6c26290b306d23c5a02ac075012a015433a809d0cce05bc602409580aa01d4345809d02e101d601a807500aa03a404a8675013603340cbc67116dd026e2db8489014e2d7c5fa8a911aaa11142668021100a2c0c3f8845501c23f9c26e84d30e321474372809a812b02540668b5d032e2d8a066c49f019a1332074d0df06d6297a05dc66716d9025600080e880eb01543388c2880ab02ec01a8075012a01520d2c6671991025633a81a5032e025404e80310cce3e4467a41a58d16027465740bb88ce015203ac055015a02ec22c8675013a2bbc33380751a1502ee345809d0c39015601a805514de02ec7f781a4835b0a9407341a58cea3fd45ce40bb899a20143f88c0f0be2069405d8fef1fea199c67a849f0c6610ea0d2cff51fde068e33a8cae80ab29bc0d18ff5006a02b402a8fef176d015622280550ede202433a8667108a2bbc6858cf115d6342202ac0551fde33c20d1cfef198d012e220802d00462c0c607804b106a105a0cbce2f100e1f9c62d40e981d22ffa0cac1390a5d064e1ed8a96823f0e4408f415f893e057a0b8cbff0cee305a08dc5bb1a8103a65b18bf7017713340b88054813702b43ee811a80eb025402d405d827204b45b9403580ea01f404d8f2300fa026c07480bb00ba1224056803482f7018c0c9403588b209441a88aa301fe372401a80110056099c71e817b024e3dc43f94193845a18ec85c417b88b209441a88aa31eb6134c07f8dc9006a11a400882e1217a3cf428e40bb80fa026c79180e908aa3b7c02e80bb16fe09dc04d807d01d23d2c0bd8469217905ee05d807d01d2026c14d863314ce017456d84d30ba6181c0bd8b830f4609f40c98391096905ee5c5813b0e2616d4531405d80ba02ec5ad8177813a01f208dcfcd023505be22b8031093e3d6c56d8dc908de057e303843a802b005429d40d9802a03620aec0151cfd056e00a8d948287005437a413d802a3c0a091c01508f9007600a801c821f04c405040e981d2043a08dc0ad1ec610a2074c11b17e203a208dc0010cea31fa087c05d01762d6c3458bea82171e14653403584a2116c6e48013006a097c76b829702ee1b940ad40f198e2046205fc777055101767fa80f10216120402e80bf1b51017605d80f10216025400a8a670902127c056805c821703c484980bb00022e12078c22708ce02ec7ef8b8081df0a9424f80911c9e004c80b863304ca00e46b8811903ba0b7437f81871b61037672780130f2e046a05fc285023502ee03a807d0176026c24f80bf006709dc01940bf817e03ba066c0dd100900ce066803281df19c45f940eb98b61f9406ec7f101b903a63388c9681cf1b4c2ca40df851640aa04dc6670135037660780cd8be242f205fcff500f902f67b1864c8177199c03e838b1e46026e3388cac80fb19d40f8407782763b2203ac6711935016600a8aa309020a9424f805880bb0abc319805988fa120473986fd0cbd015e09f8f3880ab111456640538a7a0ada028c265072a097a019cc0f0952397200dc13502bd006636a82fe802b014c019813d00a20064019801b12b2142c00a401b8dae006c00c85070a0a01d200cc03300ae01741e5801901e201dc0e28059040a0fe402a805111e20d0c1a5837306da25646f6890a80ef006400dc0330465006602e805708f2006c0f283cb00ae384431b801880b301641fc405d806605ba00cc0191c9500ce019807700ba01f402a405d80ba0ea402b81b901e20fe202ec0770066005400c805500ba142c28a80c280ef006403b80150a22141406140778066015400a856900ae06ec287807708ee11c427c85c70b4a037410e4077802a144400c8505018900ce01980770002015c23c801b021501de03b86b306ba087c043c2b5000101de01986d10de6037c78a807708f2103c00d840b0246186203bc40f081210aa019c6f3002a00cc35982150e360ec4285850f03f900ce00080550da21bcc06f801500ae006415a82d1043e02f40de851101890056019807500ee144c00c8015032a01d203bc01900ea102c05d809b002a0b7c03b8057017e034403e81bf035e021c27b80c2817f015c23b84710b4206bc03e409b80ae026c03b403380ea00cc35980770176015c205835d0136039a00ac07500661acc03b80bb00ae005420581b9036a06ec02a80bf0c22017c03e80e706b902fe03b8057037606940dc803300aa01d435980bb08ee11c403e835d063a3a8c2ce84f701d100ce09e847700ee015c0dc81af038a06fc03a86cf01760054238840b00a205bc4a488cb079618bc172820b09ee00cc4a0859d0b0a034203bc07500ee014405f816f027a03bc1e5834f11e20fdc1d0810f03f502fe03b807500ae11e400d8143017e0d3c24840bf817e03ac02a80cd00e903ae03b807501d608540ae40eb875e03aa0aec05500fa15a438f414380aa01d402b83b120661c7c10a856900f903a6074875f04b103be02b816f027a0b440e140d181a211042238bc081a306dc6a540bf80aa01d409e86b3017e0d7203bc07701a103ae0ff810f050e0002066c07d0a0e0332068c20300e9033605d82590e9206b203bc07500ae11e400d834900ee) (ReplayFast.packedGroup 6 0x42e08581eb03ee219c64f41e58ea60792085c10b0bd2328a0fbc5b30b5632720f5c5bb0f0a16bc65241e79f663fa419541e58eb21d7c51741cd839a295c3ad8a26839b1d543a9874d1449072639e87531451070626a80c8827b1b542ec400f827a003a0d3c3d707a6197a09ec3f3027a30720d2ca7b0442069c3a68a30821724bc08541a38b6e3e020c9c3d71d4506065498a9e82f7166421e41779f5e00fc7d98d710dca1aa20b8c3c1011905be21f863e82c32b3c31f415787b6434a0a8c025083207d42598ef681e303c425a41498b66433a09ec13317bd046e0c0884c820b171c28f40cf8eee1982063c3e30b720682056c8431756028202ac0b10292031a00ac15701f611fc26c84c90b8a406478e8015204d006e056801a809704c42e6401b80aa012c0b78675003e00b422280630036078c24484030eea1de478587f10ede201c7f390531c9a012433384a3067a084406782350f6220dc6e185f50d02189c0e484e080ab012c0b78161088a0154031801b0912100c2128eef1cba09e4082876d0ed61dbc3f888091fce199c25184dd0c7a1eac2bf811b027a00d47918e271a8504f60948f231a320544630411b8b1e43845354105809605bc72e8eef003e00b4222801b1c9a012411580e1023604f40828d2c827b006c025816f02c23bbc72e8445005a007c02480e104f2099c0938055084a00d409484a71f6e315208dc127027904160b7804b1cba099c7778127088a129c00d407d87e2076c14c8b0b05aa08ec42a824508ea3c0202ac01b00fa21240b0805500fa006c1b5817080ab012c03e82b502de041421284450912323401a816102ee027c0988127094618fc2d3811b07e201540e6817318bd05de03e842502de1114244804b191a00d4016801b10121dbc726822b05a90416025801f005a1114031801b03c6122477787750ef23c2c3f8876f100e3f9c8298e4d009218fc108833d019e08d43d888371b8613843408527020a17d20b7c16100fa0ad410f817714e2079c0bb801b06d63c8c5dc416180fa2fc4025413d84ce09e42a5858e823704ec54f404b8382006c791804b01290396295828c815b051400d40a5813a2db2038c3d71429015604f880a80671154290401b8cce01f4212801b00aa012c33882b5043e30b45568212803701f45f880a500e220b403e801f005a1114019813d056a122400d87750ef202b43f8876f0afa414c7f380491c9a199c06780e5042208d40b087b080373974777801b04ce04a476d8cc11576311a056c4451e16201c338884519c101c603e8033014a04f40388191015a027453480d7093a3d2c56d84c5173211bc2f385e10d360a940fc40719db6046c0b78667013a2e644188071212a099c6ea84b480e304dc03187750ef642e46cf807082df02745cb411b813a2e52052c11b00fa0ad410f8425006a00cc0528671039e3382052c425006a0ad410f817b04f2099c76d80a5088a018c0c9863d02dd064e04f8fff198105ee76d80a5003e11142448e150b52199c0d140a5814a29a410986671731046e019807d15a60ad410f8425006a084c0d2403380fa079408d8033084a20b401a82b5043e07a415a821f084a20b401a81cf088a009424482770cce19c470a85a91ad500ce075849f006503ae33380ea8237046c0f2807d032607dc012809d032207f40bd81eb0d320a9424f8455056a087c41885d1217a1cc439585ff09a202f418c86e515ee3c5c2738d290a2e00442cb8c3a83fb0dac04e865483f71274120824f017907de03e809d0ce22f420bdc137175605ec3ba4193884a00d405282b5043e064c15a821f039e029433381e9004a3b3c3ba8bd302f604c455c85cc8327199c0c9411b83ca01f40fd8025091207dc222882d04ee046c70a41fb80fa109401a8277014a07ec2228025091201ac3ba87f120a617c433386712176351a0fdc2b5043e29c40f3c66703cd079613b81e483f31cac32f41e59db607920f5c67117a90796012806b0eea1fc40f28425006a01f424481f91c2a16ec0f590530be242ec1b58d4683f311140fbc67103d702745dd41e9854a039c10941e784262ee20f2c07d013e0222082c4030209040e0818830839315fc3b041058ec21fc426b40f5820a03d46f041c582761c0a0e1c4b11e2d070633a804b222d06fe2688518837b1cc432f41b98ce2351a0dbc355096906ce2db80348347336c56f8212832729f41098bce82c320dc6e18d928097012c24181610326397c02541939d1e1094033805482e33c8c69f404b80ce109402581531ea601f20b7ceab0c7d033624e8b9e809701540258f2300f9012e01a819300aa03340a2804b02de01040b8404b8b6e078c60a8e2f00021a2c403880510120ad45b687e70fe21dbc025419380aa0334613816f028a304a066c0cd09023fd411340eb8ce235a2066ce6f05d20334333867519e903360008aa71b49026e24f815c80ab00d402a809b019a03ac76d8671182d03ae0c985bb17fa1a2c5b78001093e03aa0c9c64b0ec6201c3f38c5b0ec620243b788050fe2201c3f3868b00022d7415a804a819b025404dc055019a026a09ec6711995033601a8193034604f406641afa20e4342066c23f099e06bc0b084830cea10bc76680cc835f426c0b08483004219d4217844519e6312c2d88845055e05ac2988b03100e03843c782828347)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee00d8095022602541298059012a01fc0f8807b208609bc0728169026a3f943bd87a700822f4c0a48bd680ff00d402e814b016206247bf873502cd00d60f8805d02ea006c03d81f1012a016410f80a301d6075401a8b7516ca2f0483e903f0a6216c43ba87ff01de040c03f8faa81d7006c0bd8790814701ec0f8809500b2028c00d80eb024a00d45ba8b6504322f02075c40101ca03ac0208b7b17a640fc1c4848b0b621dd421f87ff1ff240f2075c063171e2e0c0508b8d091a189429880cb9f0a34ba051c07b03e2025475780cb0069017602e80759fea07c202ec05d03e2025410f807500362efc10d80ea80eb017403d81f1012a016400d8411014616dc07f849f090a057403a81d5175101d629181d500e903fe051829901ca4004065826f02be061c0208bd28197010409240ab9f760542051c29916b62e0c01a813b04de061c055405d812a01ec0f8805901463fd420884850532006c065843f00ba026c29180ff1ee607f207fc43f0036068c7b98ba900eb03fc5b2405d80ba01d45c58041179d01d6055804100e9032e1c48b6916d603944bb848b02ed02ae5ad8035171a057c7f240a3812a07c4051866304fe126c078405d80ba2eb45c5812b16f10176055805d1705028e03d81f1012a01645ed81c300b210fc0f880950822028c6df8f7301c9028e02c8441087e02547f2877b1b3e402c0d980cb05be2b9c5ba407b814607c403d80a580b207c404a802f032d028e0f880a303e2025402c821f03320294017801b0cce2d9410d8b6c82ef128c40387e71b3605da0ccc02f16c105de7918292814b016404a81f1043e076c0cc809f0822121420081e716b22dac032817720ae037405241e780b200bc0f841db805e2da20e1c389032d066600d802f03322d920bbc5e3026204cc5b0409583e23fd404a4165853209ec87d81db157a09ba04ac05902ca006c04a81d502ed025602c8165012906e60ed83630502083484640338dca00ca02cc05903e101f604f807d1a5906ce00d8bbe81cb03945b640eb8cce2f3a05cc73d0e82285a02cc0eb042203ac02c821f1db602e400d86711aa505be23f816d8a7a026a075c0eb0cce06e20b3c5bf0b3503ae02c80eb1db6006c3338d5081d7016470480ea82c3409c2f284f5083d02ae09c8133014101660f880590156006c3c8412580362f0a089c667178503960208b5a8157084c02c80aa80eb01d45d740ab843e199c05c865480eb2db45e9827902cd0166333821300b201d40558ff514bd02ae11080ab18ae007c3388449218a35ac81e84dd1e16201c3bd8d9f0eea1ffc09b86710b6e018c24c8ad5043e122c292815f045a089482c81610b1a191414e82a1059a0b1c31d816d0dd2079c3b08879065a081c47240aba18a32a42d4852501fe3244055835318f502ae767829902bd01d610e8059842609341098075043e006c15280e700b205da03ac213044200d40d982a5043e02ac01a81b30ce2006c10f807518ae1dec6cf87a70eea35fc09b82a5093e087c0738d5718ce03942ac80050966044c6ba90ff02d207ec804819f034202a407083d90b820b5a089c0e708aa00446948aa30842197c3958f1681c7127c152809300261e5a03ac075030e355a03ac2a501ce01d2055cc57003e04dc3bd87a71e16201c6cf87750ffe19c4031801b093e122c29280ab0766211411684b3087e1c44384863b01ce1d84203840501c605a40498011083a1084236846f0cbe1c942c684dd0d9a212c0898817156220aa089c1250dfe070a071c5250916006c0cf81a1044a164425e80e30776044c406415f8b52122c3ba8f0b0ffe201c0b7815e84430884115422f853209f457e422b9e5a08720b0c48b0b5214940b04225891616a46754221843e07a210ec01b0ce2356207fc27901fd01d603a8d5682ef19c460d40b9892e112421a85fd017220540bb421b961a125c85581f98bfa125c7d7817700220a8c0fc88150cb611ec826420d841a1a6a10ac4ff1a8d05ee1528dad007a127c2fe817b0cb5066624a844f086a0662109c6670425084600d81d50421084e00d821103aa06e2108c6711a69082656b82110ce20822108c2110d1633ba108c6730411082e38f823d0e350826735820483830c0c0e04205803a01820d3c5391e2d017e13b805f1c0d059e29285a901fd007633a801d000234f200ec6750039057e81e87d71b5904160aa8e3e81ff04ec8308076806f18940b3401d9fde00743768794803b00741028edb15b6357c6118bcd1a9e174c2f5827119b208c43d681d30a4a018c7618775155e35941578a111061007623381450cd2007401b8d64803b007461140db8cba069c6e8405f80161eb200ec0ff1daa082422c820515ae00c402f801d0c22357c651810b0842149409b8f9a803b1164018805f15ae03b476a82090cd20414121803108b21b5406c801d02be108430b84c30b9e13c430180db2239057e0e9822b0ba61eb4590815f19ad036600b80d8841309b41388bf8840b018433a8d6284071b4c36786168403009486341c9839227dc51341b1836221ba0e2c62d1b42071209ec44f027a079a0dec49f056606f20fbc4e703ed07fe56a845081df1a6407741078d26041a0fbc49d03ed07263aa81c8820f1a3408341fd9a920a2469941f99baa0f3432d41f782fe3d020f5c0351931036625780d909e1) (ReplayFast.packedGroup 6 0x96c2e5803104c203dc3328093040a401c0c381770336079a080c0c90ce600c4334827b01ee024c873809d031a081207bc03105560a9c06740c980620abc88e869901ee197a02dc0e31daa172c018804301920aa424f911d0c66116402d80f787ae02fa041c0ff0cd2028a02dc5cb0cbe020c80a805a81c73b5404e82090062386c22b80f70d0618440bc845701ee13b428e40c9864e08aa060c11504fa040a014c69905321f74262802903120da414f40238472098c7fa802300fe12140208c57042a1dec04d8d9f0a46048411d40078002012c01180070ef61fac7f280379fea0c4c79181d5014a06642218d9a80473fd40118289059604e4187402382760c3c08040079b3e3fd402580230802030401b8ae5153e032418980d100c6006c82c8775000e0a52064c04b08223fd42428d9f018200dc5728a9f0e26026c291810b0ab503062088ff5090a012c064809b0a46038c090817b0181038e141838903aa0b7a064c313071210fc221900b015b0c2c02fc04103b500de6cf8ff508020324189806301a2017c14a80370159017e1c48ff5008216b482c87e3042206a454f841302d614cc022805f014503461248041046503267fa80c904a20e2437680d081931a646cf82991fea0754060905900b22a7c0b480e281830a2462181ea80b318cc6cf87a7056a087c2d690590fc6067c54f84b301c209f442a830700b20b2482383970191012e0af804b048600047fa828b090a07e40138151062204dc167809b00de148c3bd8d9f0242056203bc0110181012e100815f048a0aec15e82c31fea0a2c02582e300ee01f40598581153e07140ac4077853214940a881b30b5a3c8c2c082cf004a01dc0378a9f0eea0bdc1838d7f060a1732171c2c31fea00f424c84491e5a10e40a885fd06210b0e171812a809704dc0258ab902a1080615e8201045a431416181cf0365080617d832d0516057c07e82a5059e054409b8201005203340ac8355002642543be87db104e1e5c54f420182be0cb414580fd02a204dc16785cd1e4605642c0820115cd0cb615e82bb15d50c9e334825d013a057a190c6690545001615a81910a921c7c1fc80e91e120012091c5410df6048a01fc319064a00fc09e40c981860324057858885f32b9c11241fb8cca07ea0e0c66502cd0556094813704263f8411f40b389a603ec082827d02aa070400b80b3015e03247698b0b05f20c82191c5270a521fea190c2c906550c7e2608b9a8033115423f85c51dc2132c2e985e10bce00645c98648820f1a1c083431d82760ef2189c28900820a8a188c09d008208b2187cae5153d02b604e8151003e02b2186c2a306d606620d9c09d045a0dac0d9430b852a0dac0f541b182d206c206bc2490466035c0e1430990460902183c27d09690a7e15a821f08aa174478b877115ed031e0638282836f09f40db415d8dfa39ca002ceff0009043e242815c820304dc08740f381e604047dd829f1e690c0e33980ea8603098c17fc67304750bee095867302b10bd685c821685e7031c11d42f18ce6086a177c70b04750bae1f88a9e85cf0f6c389838685c32a7c38f83f905c23982172cda109f90b8e339820485c31c34389825885b31a242e442d584f20602167c277059d01de4d08da100ed031e0968ae71042031a169cf2302490b3e7918580859704b409b828684473f1c54f401d8ce600720fcc2c10515036e07380da82c31b540b0411d961a07e202bc11d00ad01f6111807c803b0ad400e40ef8a6a03ba083c695020d0b260ef8f9883ef14fc0fb42c78a8a12c20dfc455037d02f624e80bc858b04c403742c38cd204aa160c02f0485006e13c806e801f006c00740ed803603b215fc01b16890af600d8a768577006c53c42b380362ada154c01b166d0a8e00d8c208537006c59e429780362ce214ac01b19410a4e00d8b48851b006c5a1428b80362d9a144c01b17d90a1e00d8bde8507006c611427f80362d2a13dc01b168d09d600d8b3e84cb006c5644263803633ba130c01b1a09097600d8d0084b7006c57642598036357a129c01b1ab5094600d8c1e8497006c6b142498036327a122c01b1791090e00d8bb48483006c698423f803634da11ec01b1a7108ee00d8d3c8473006c64a423780362c4a11ac01b162908ce00d8d60845b006c5e5422b80363572112c01b1ac9088600d8d02843b006c641421b8036328a10cc01b1939084e00d8c5c8423006c636420d80363112103c01b18d507f600d8c6883f7006c63741f1803631920f3c01b1899076e00d8d4c8387006c6a541b380362ef20d1c01b1999066600d8c18832f006c6a44177803633e20bac01b1645059e00d8d4e82bf006c5e3415980362f320a8c01b171104ae00d8ba0824b006c66241138036335207fc01b196503ae00d8cd881cb006c63c40bb8036334a052c01b17f1028e00d8cd6812b006c56e407f8036304203dc01b180501d600d8aa080bb006c1048c82803719d400d81f0806b118c01a405984fa0d7c25a401b813a006a01ac5a10b3e14fc2a08160803719d403a801b00b200d43c840598cea025202bc17300ae3d0c09f836708e61f5201ac03503e2025402c805d03aa02ea02ec05d071210fc7b980410ca901761c4843f0cce1dfc2fe8b8e806b00d40f88159014900d60f8805d02ea006c04a879100f600d40f8821f0435)) (q (ReplayFast.packedGroup 6 0x13e38885dd0c91012e1578f9100da024400980391f8e4362012c08100960094000824308fe005c0a882bd0576013c15884231b6e1bdc0d340818106012a039c31b065209541a8404f804a012c0008072804b012c027809f004a0a2c160847f0102037411640818cca0202041c0170b8a0542039c4cb048501360a18d98804b00947fa812a804b013415a80970049013e00b8150809b36ac025403b824e013c1654035806a210411380350b860134368803b02fe127486280730d221504091872f215e03d46f083170c06106a039c035009a0f44368803b0e6a34841ea8013200639ca026c03510820134030866504c1013601a817f0b86167c039854108c621040fb803b0cd201340b080010429013601a81ab0b8619a40bf859f09d6076c2318e6b0096028c0268f9f054501367bc8f4b042900ee01a821f051a19b414940358af60abc78d814f002614d434c803b002200d42a181071c5206d40dd8082806b053c0098ef9010e0a0429a817f10be1a6401d849d18e2170c01a403b809a03f4735803b08da148c2a1804b0002084c131823f1f3e01fc761813100921dec2598d9f05de157201dc03b01fa00042ab8097009201fa01dc5c3009a05fc24e859d09ee13d401d8097021d00ee563814f0076046c01c80fd000208dc195807302fe3c6c6d386570c3d013607e8001009a0c02055c6b30e35013629a817f0b861e940fb849d0a6e132c57d804d0d7640d2043c0fd02fe170c3d28c3b10be14d4009803b1df20ab4147838f073603e40e540838ba206fa040c159002e021410d406d855e3e4404880130072405c802818e80a30144089406b81ae16b4185405b805e0002028cf79047900c625980278be60eca00bc031002d008e0638286802f014400b8a9f0096037c0c8802300560c4415d82bd00b6091400b8a9f0096009c7bd85cc80b7133c0b185bf098a0fbc2ba8f110bf21c5a013c051002e2a7c02580df06220a2c1678027025201bc3ba8d7f036e404a028c191004b000401580239db6012a00bc0310096005c2c080250256008c24182e8804700c4012812b0322008c01580170b02186c18840258322008c043802a804700c400b8581009611fc3c980310996012a00dcad502e9005e02884cf00b601ac02884cf00b601b41458135004a006c3bd87a704e6005c2e681d71986052c1aa81691d2e067417686f0802f0144267805b00da0a2c09a802306220644084802500361df43d784cf00b6127c152827305760af41b68edb0056177c85e8119020617fc06083d7002e074c055402380a20644011406d80a206446d580990047000476d802280d70f7c0ac40518322012c02d868b09a6008a018c19100b6134c345802b805601fc018806c805708e4033802b042a00c4020826280632994015c023024a3c8c1804023810600ac15a84cf004500ae5358263017e020c11c82af0c6609b40188243004208c4061807f014e01ac7c88779002600ac3b78ef9010201440f7839b01c201da061c263050a05348428ef9042608fc0098c3b02d20bca018d09300fe00c4094813704263dec11f403184c6424c03f802504da01ac3bd87a70eea35fc88e8169099e00c411f835506c23cdc10940bf818602fc011c263013a008c12140c3899e020a05fc083017e133c11f40bf84722a7c09c8549017e09a41ed82b505c102fe54f808300fe133c11c823f04d204d4012806f0ef6367c04184b3032a08ea041c04900fe0bfc036cff504c5012611d80490ce6098a024c067009201b4020823880db01b41098049013e189405f8a9f04f204bc6978775010635fc0e887c9001a220c12081b1160102fe024809f00da084c02d8243003e08dc1f881cf047a02fc6de823e817f14c4249862500c604c44218775155e0c2472a406d8092019c020806d0471020e41c823c80db08d404f80568093085402d8243010639743bd87a70ef21dbc24f82a5056a007c11a82371e4607a411c802300da02fc109812903aa42f42ff8241106200b4024843f0182005c0098d7500e205a47dd9047033e030c2d381630c5103063198338817f016c12182b5042a020c11b81e9004608e472e877b0f4e2a4c6618f4d153e05a411e8135029208ea036c05b04860ad410a8083046e07a40118e5d0eea1df43d7801f106201b47a680a99baa075a011c023047d01b6060849f217a17c441881d5048217fc02d824301c23c8c09287f103ba02fc022905308c2123c036823d0dca32aa041c27705a501b611a82371ec626fc11e87c90425016e877805b0d1601fc04e82090472055402d809d01061a2c13190ef00fe09c403687750ef635fc3d3911d02d2032454f803106aa0d840548212806344740b48633055e02743458263041208e411a80ed0baa00c411e90fd047500c601890ff0316033a054cf37021a08fc05489728193020c88e8169055e43bc02d868b00fe02741318271041208e4036877b0f4e1dd46bf877d0fb60db41ed81571c9206742d3835501c20b9c1c38385047e1c1c1768575022e084c06280a9021902fe0e981ed208d020e02d868b013a29aa02ec2890b5a094202dcac31e7e016c07185cb013a116420e846908de0174064808280bb027402e807b0642172c03a8031017d017622c85cb013a00c403180250202096c02e8bab0eea03dc05fc2af0cbe01c405f40f7813a) (ReplayFast.packedGroup 6 0x6c03380f70615006e00d82b5043e0a9401b8633037a3c442ff80bc806f006c15a821f004200ec0158037087e0e2201bc24f054a00dc16b8267004200ac80e877b1b3e1de43f486e5062a0c6475782b5043e006c04e8025003e009c30f8af70bf2174c20b82df088607c40f58ae7032e16fc52c80390e56014a01dc49d00762a8c7a4403b862a0c6439584c5053d00de1f6849d01de0b4401380f080433fd401d802104a200dc04f8199004e0a1c298806500ea0ad410f804d01de01f405982a301122a7c0078625042e0bd4389881f1b3a0a0a026c09d004a01fc221809f004e0a1c032807501de01f41518357014900de01d830d054a127c0cc802104a2123c01382b5043e027401290bd023203042f8801303be024c0388029031e3af4069803720a60ae421f802b09a6051a01bc03b061a127c08c8027054a030400981990042094424782870a62027401287f30fee1f9c41780371f5600ac02e8edb042d008604e8025007606640168075056a087c0138035093a0c34152804d0b7e3c8c08c86330182029439587311456004c0f081df004201fc049817d017a110c6cd80d50dca1fbc28d87731d2501361418217006a0a24013828715ce20a43d4881f1afe16e401d830d0a5604b40268a9f07be06840b48102809b009c143830704fa0d5472081148077211c04f86ed062500a618c8fb0804f00ec0138141005205cc04f803500ae03ec09f807504fe0aa413a8095038e0714175403b90a2009a014c08b004f00a401d8027009e076c02680559db600aa026c0ed009a0c4a027c02900760c2c013836b00be013606f9102807700a414c8f130132013c14c8f13013200ec15a821f03e6180401e8499015a04f43728eaf00521ce401f844f207a17ec01382fd0122030c02a831307da0d34168806b0866013405c8a190e9a286a035c279153d01560d28a59009b1594026404f84360104112403b899e009a014c6ed054a009c29e80290076013c41840539db21aec2f786070fd9013e6ea81931dcd00ee01482b5043e0a94073849f01d2009c29e804f0076014c237865f1e2237542ff86050c123b9c0c280c280a705b4013404f804e06bc027816f005500ee013853d013600a401d82a501ce127c013853d08de197c6ea8db11dce035c06a834d00aa014c2b5851a80ab11bc152853d0ace0ada01dc02701520692014c2a501ce009c0d7849f0a7a0ad410f8187010e16fc73d831f00520334426872b01ea00ac008864d0dc6013c391815b022a15bc168803983ca0732013c027030e150c01c886d005202fa01cc0271d5e03247fa8eaf06160274012803b0626010407b8c57044a00ac3bd870b0b7211546cf855f09660a440518277201a298a013c03901223fd4013810b056a087c04e802501a2031c189852500da2a7c1f383ed00aa01ac055860103e502ae18980d106160104071406b81960cac4df8473016a047c06e4055813a009408580c706260344292806d153e0fb415a821f053a0b34035801b137d00e601380391061013e0b380ed050500e66ea80ef05a212d2013c0390216171c15a821f013a009400d802704a6092414b829b049601541288c57026e1df43ba877b1c3e1fc46cf80d1054a04740e1870b02423f6401680ed08be1194259802b0522115408982d50e321484324804f09ba02ac2eb8323086212b450f405584960154332823280ab026415a821f093e0a9443680e90211009e00d80390b8e0ad410f809d004a015437681f3089e40f42778601015a1ce419586e50a4212cc7fa8a590506096410d801f004d02b615a821f062a0a840ff40558036042c15a821f00aa096410d81670a4a0dac112849f054a033a02ac01b0072042c2e382b5043e015452c81cd1bea0b6475186f301ea0c9435e870080ab006c15a821f0dc201546ea80ad0e661cdc07a81850d2e02da056c2291baa1b9400d810b0b8e1a4c2a386fb01ba373c27880d7019202b43858099134902b618582b5015a010408040d78df60ad410f849f1e221cb42ff80ca815b1154304802b1e220c2c07b831280ab1b842e3810b0416072201cc2990036041c02a850301fa145481e80390616035c06480ad06d6038c18940558216171c0e68a590de61c6c38f86bd0d7e0152083c10b056a087c12c821b049614940838225093e033e07480cf050602644368109830a21a2067c09d004a007c09b80ce820f0ad410f836b02ce36b40f981850c023eea080d03d0216171c115829516820afc11982250e16287c5138a511476076c1f083b9084e137c3dd8a55041e182c50240fd8a1a140c163801b056a087c24f86e11d8e03d432f872d01e502ae24f80ab0de618c432f40f9958a067a07bc04101da076a07ac69b1d8e17e478840ed813a310c01240e986320c940c1864c81c704dc04e8025003e14942d683bd153e315c3ba806303b642e43118ad880d70c4c04e8025003e21bc06b830b019201ac2928137077a08bc54f40dd830643ca067c3bd0301032e4df864c819308ac1b58196818f0864020822a8037006c1b581ad04f5024600d836b04f500e601c8099056a087c16e8d71030a031c0484039813200e4063c469210d030e10182da807300e40c1808c80f3007c03c40bf890a026a043c187093a3cea041c5490e3e2a3414783f901d2281a040c0630c4a032a036c01f0639))) (q (q (ReplayFast.packedGroup 5 0xbb42968045003600a401d8027026217b2022c03500390086178802080833fbc015400b8016020a01fc00b00e500f600582048077002c0304039801610a2000c00b000100de00580a68063002c131402f80160982014c00b04b9009e00582208043002c10e401b8016079a00cc00b02ed003e00580fe801b002c03d40098efa00243bc400b801621d40058f2d001a100c0e081da801b00340058021005e003c092823500f9003e269829101d61994051400d80160084017801b013a009400f802704ee00340f881db0482189422a81d11dbe1dd41628196801b008413b800b005e006c013809d004a003c10882150a623b6c1158225026216ac006400f804209dc0f1800b005e027c04e8025003e009c312800f042602243e4823f0eea0b12007c625004e07ec22a80210016027c01a82b5043e0274012801f00ce009c3e4883f0eea0064037800f026204142698f4b01f60aa400880af01b2147423486e51d35006e00580350fb20ad410f802100c6009c10382750466070c201805b047a189403e811304ee006c32780b3153d006e01a877d0eea387c3b080190a56094a006c70b00f1002e005800d0492006c757830a801b15f4013800b01420ad410f802100ce0a64018830b052a126401e81f3089e09bc30085fb207a05a4014803f09d204f41e7803713e2100400680e5005609dc7038e09018d00de31284930a62099404081d1153e1dd40dc8ecf01c900c614c80210afa009c0058265056a087c24f86ed217a18cc08c81eb0bfe03040768013005635d4038803708aa00a4079847f09a63af438c400b804e00e400582111e46002c01380390422008437681f101da00ac22a801b040e123c04e8025005a083476787750fe20a9424f82b3056a087c00f8633217a04642f880c10862004c26e8d750052036c069803708fe07f40188718806f057404d400b806e0a940108129013a009400f80690ef6011401d816b0016025437681a301da00ac76d80590175002e0108129013a009400f80690eea35fc01d90130c72002c0b5877b0f4e1df43d78277008200ac269801b013a0094010801f15b63b6c2e981f505da042c088403b803600ec015809d004a0084094801f00d21dec6cf8edb04a62b9c12540459e4600da01dc02101da1bb40e14037804204a401c809d004a007c033802700d21dd46bf803b006e00ac06880f702d618e4809800b0082028c1238164808300841c4809d004a007c034877b0f4e1df43d782b504ee177c21681f50f5a1ac402280f9033a16cc1b2403b9db60274012802100ce04a400f803900d21dec6cf82f9018d00e60108067008100de75780210056) (ReplayFast.packedGroup 4 0x12003c003001e085c0048021002e010c01b8f91055e18cc009825f007218ac0b4802280070024010801700860094005800f000600ac7bc80070175000e01280450012008400b802d003e002c1188f9d0ef21dbc02380e10efa1ebc7be843f04d600940218067006e3d2c2698adb08d244a42e9800305da031400880af016202340478171007e3c1412b8032801f0024018400b804a003c767800900420094007877b1b3e019c000802b04ee3b6c7a5802908da00d400d800b004e4164111400ba0ce002a01acae7007500c60008054804b051400ac009000200aa004c001002a00240428025006a20940a28031047a013c03f40158012397c00a8001009100560ec801480130024000804c80133b6c004404d8012397c024c07f099e0122004c009009a01460008030809b00240268053010a009401a805080a700240428025009f0004024823f04763b0c25982e4809b03ec0048085004a00040928231000201fc0a08213047e054c04b8235046e08ec385866920d6085454f871f1566114c6aa8f9102660c6403b8a0f1379002601a866b00120074006400995b6174c00480458606003a004c085004a00d4767877b1b3e002411880290076009c55c870b0b56430c00d40099d9e1dec6cf877d0f5e09dc0428025003e00d4004800301c2)) (q (ReplayFast.packedGroup 1 0x199401e400180020bfc225903d09d60072001c003000a003400480010081001600a8fef00060c84001800f042e00240108017008600dc24f80070096) (ReplayFast.packedGroup 0 0x2000c60680188003000402880010896093481e802f09d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27494 : (runProg 6 (evenMask 217) (s27494,get4 s27494 0) p27494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h54 h56 h66 h71 h74 h85 h104 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s27494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,Z5383,Z924,Z924⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6973,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u116 Z2630 116)⟩,⟨⟨(R u71 Z332 71),(R Z3988 u8 8),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 Z1126 85),(R Z6026 u128 128),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1938 101),Z7425,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4432,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u74 Z1350 74),(R Z6503 u104 104),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2258 108),(R Z7661 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z760,(R Z4807 u8 8),Z760,Z760⟩,⟨Z1519,Z6781,Z1519,Z1519⟩,Z2385,Z3432⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3743,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z977 91),Z5616,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1762 u66 66),(R Z7014 u104 104),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R (R u116 Z2699 116) u120 120)⟩,⟨⟨Z391,Z4052,Z391,Z391⟩,⟨(R u71 Z1182 71),(R Z6072 u104 104),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u56 Z2028 56),(R Z7466 u104 104),(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z668 u69 69),Z4528,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1385 91),(R Z6570 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2275 108),(R Z7704 u128 128),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3209 u118 118)⟩,⟨⟨(R Z801 u8 8),(R Z4883 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1538,(R Z6821 u104 104),Z1538,Z1538⟩,Z2432,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1022 116),Z5778,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1819,Z7308,Z1819,Z1819⟩,(R u56 (R u54 Z2764 54) 56)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4212,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u56 Z1219 56),Z6308,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2144 108),Z7516,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z699,Z4644,Z699,Z699⟩,⟨(R u27 Z1404 27),(R Z6621 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),(R Z7758 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u56 Z3269 56)⟩,⟨⟨Z821,Z5092,Z821,Z821⟩,⟨(R u27 Z1566 27),Z6851,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2465,Z3568⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3862,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5954,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z7360,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2857 u120 120)⟩,⟨⟨Z565,Z4312,Z565,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6400 u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2193 u44 44),(R Z7560 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u74 Z715 74),(R Z4758 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u85 Z1481 85),Z6720,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2367,(R Z7810 u104 104),Z2367,Z2367⟩,Z3317⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5165,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1625,Z6926,Z1625,Z1625⟩,(R u116 Z2570 116),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z933 u66 66),Z5472,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6982,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u116 Z2681 116)⟩,⟨⟨(R u71 Z343 71),(R Z4000 u8 8),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1133,Z6042,Z1133,Z1133⟩,⟨(R u37 Z1959 37),(R Z7433 u128 128),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z618,Z4460,Z618,Z618⟩,⟨(R u27 Z1363 27),(R Z6529 u128 128),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2262 108),Z7673,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u54 Z3166 54)⟩,⟨⟨Z766,(R Z4843 u8 8),Z766,Z766⟩,⟨Z1525,(R Z6785 u104 104),Z1525,Z1525⟩,Z2398,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3749,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,Z5737,Z985,Z985⟩,⟨Z1786,(R Z7026 u128 128),Z1786,Z1786⟩,(R u54 (R u37 Z2708 37) 54)⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,⟨(R u85 Z1187 85),Z6094,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u57 Z2076 57),Z7481,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2952 57)⟩,⟨⟨Z673,Z4548,Z673,Z673⟩,⟨(R u91 Z1391 91),Z6582,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2284 37),(R (R Z7711 u104 104) u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3234⟩,⟨⟨Z808,(R Z4891 u8 8),Z808,Z808⟩,⟨Z1542,Z6830,Z1542,Z1542⟩,Z2437,Z3475⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3824,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1030 116),Z5799,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z1846 108),Z7332,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u54 (R Z2778 u38 38) 54)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4244,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1232,(R Z6320 u104 104),Z1232,Z1232⟩,⟨(R u74 Z2150 74),Z7529,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z703 74),Z4668,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1424 91),(R (R Z6626 u104 104) u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2329,(R Z7770 u104 104),Z2329,Z2329⟩,(R u56 Z3273 56)⟩,⟨⟨Z825,Z5099,Z825,Z825⟩,⟨(R u91 Z1585 91),(R Z6858 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2490 57),Z3575⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3868,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1106,Z5976,Z1106,Z1106⟩,⟨(R u101 Z1889 101),(R Z7371 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4332,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6462 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2198 108),Z7641,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z724,(R Z4766 u8 8),Z724,Z724⟩,⟨(R u85 Z1493 85),Z6725,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2371,(R Z7842 u128 128),Z2371,Z2371⟩,Z3341⟩,⟨⟨Z898,Z5176,Z898,Z898⟩,⟨Z1635,Z6935,Z1635,Z1635⟩,(R u116 Z2582 116),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),Z5487,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,(R Z6993 u104 104),Z1712,Z1712⟩,(R u116 Z2688 116)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R Z4016 u8 8),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1148,Z6056,Z1148,Z1148⟩,⟨(R u37 Z1970 37),Z7442,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z642,Z4476,Z642,Z642⟩,⟨(R u27 Z1377 27),Z6534,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2267 108),(R Z7681 u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u54 Z3175 54)⟩,⟨⟨Z777,(R Z4862 u8 8),Z777,Z777⟩,⟨Z1529,(R Z6792 u128 128),Z1529,Z1529⟩,Z2406,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1001,Z5751,Z1001,Z1001⟩,⟨Z1791,Z7295,Z1791,Z1791⟩,(R u101 Z2740 101)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4152,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u71 Z1193 71),Z6257,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2112,Z7503,Z2112,Z2112⟩,(R u57 Z2956 57)⟩,⟨⟨Z680,Z4580,Z680,Z680⟩,⟨(R u27 Z1396 27),(R Z6605 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),(R Z7733 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3257⟩,⟨⟨Z812,Z5066,Z812,Z812⟩,⟨Z1546,(R Z6838 u128 128),Z1546,Z1546⟩,Z2444,Z3508⟩⟩,⟨⟨⟨Z172,Z3837,Z172,Z172⟩,⟨(R u116 Z1034 116),Z5821,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z1853 108),Z7338,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u56 Z2811 56)⟩,⟨⟨(R u27 Z531 27),Z4264,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1241,Z6362,Z1241,Z1241⟩,⟨(R u108 Z2157 108),(R Z7538 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z707,Z4692,Z707,Z707⟩,⟨(R u91 Z1428 91),(R Z6672 u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2342,Z7785,Z2342,Z2342⟩,Z3277⟩,⟨⟨Z829,Z5131,Z829,Z829⟩,⟨(R u91 Z1592 91),(R Z6873 u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2537,Z3593⟩⟩,⟨⟨⟨Z287,Z3876,Z287,Z287⟩,⟨(R u54 Z1111 54),Z5992,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u101 Z1894 101),Z7383,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u56 (R u54 Z2873 54) 56)⟩,⟨⟨(R u74 Z593 74),Z4364,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1329,Z6488,Z1329,Z1329⟩,⟨Z2222,Z7646,Z2222,Z2222⟩,(R u57 Z3123 57)⟩,⟨⟨Z751,(R Z4783 u8 8),Z751,Z751⟩,⟨Z1503,Z6764,Z1503,Z1503⟩,Z2376,Z3355⟩,⟨⟨Z906,Z5192,Z906,Z906⟩,⟨Z1646,Z6941,Z1646,Z1646⟩,Z2594,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z967 91),Z5507,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),(R Z7001 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R u116 Z2695 116) u120 120)⟩,⟨⟨(R u71 Z382 71),(R Z4032 u8 8),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z6064,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z7453 u104 104),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z656,Z4512,Z656,Z656⟩,⟨(R u91 Z1381 91),Z6548,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2271 108),Z7695,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3203⟩,⟨⟨Z790,(R Z4870 u8 8),Z790,Z790⟩,⟨Z1533,Z6804,Z1533,Z1533⟩,Z2427,Z3452⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1014 u52 52),Z5767,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1814,(R Z7299 u104 104),Z1814,Z1814⟩,(R u56 (R u54 Z2754 54) 56)⟩,⟨⟨(R u74 Z488 74),Z4164,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1206,Z6270,Z1206,Z1206⟩,⟨(R Z2138 u44 44),(R Z7511 u128 128),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2976 121)⟩,⟨⟨Z687,Z4612,Z687,Z687⟩,⟨(R u27 Z1400 27),(R Z6609 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2307 101),(R Z7743 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3262 u128 128)⟩,⟨⟨Z817,Z5079,Z817,Z817⟩,⟨(R u27 Z1558 27),Z6846,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2451,Z3538⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3858,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u85 Z1070 85),Z5851,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u116 Z1860 116),Z7347,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R Z2853 u120 120)⟩,⟨⟨(R u91 Z554 91),Z4288,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1250 u120 120),(R Z6370 u104 104),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u74 Z2161 74),(R (R Z7545 u104 104) u128 128),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z711,Z4724,Z711,Z711⟩,⟨(R Z1469 u21 21),Z6715,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2351 u38 38),(R Z7796 u128 128),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u65 Z859 65),Z5151,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1606,Z6917,Z1606,Z1606⟩,Z2551,Z3602⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3886,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u54 Z1115 54),(R Z6000 u104 104),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u101 Z1899 101),(R Z7403 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u74 Z603 74),Z4400,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u74 Z1345 74),Z6496,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2254 108),(R Z7652 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z755 71),(R Z4803 u8 8),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1507,Z6773,Z1507,Z1507⟩,Z2380,Z3375⟩,⟨⟨Z913,Z5276,Z913,Z913⟩,⟨(R Z1656 u128 128),(R Z6951 u104 104),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u116 Z2621 116),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z927,Z5388,Z927,Z927⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6974 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2646⟩,⟨⟨(R u71 Z334 71),(R Z3991 u8 8),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u85 Z1127 85),(R Z6028 u128 128),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1940 101),(R Z7426 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u108 Z609 108),Z4436,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u74 Z1352 74),(R Z6504 u104 104),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2259 108),(R Z7662 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z761 71),(R Z4810 u8 8),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1520,Z6782,Z1520,Z1520⟩,Z2388,Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z979 91),Z5671,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1763 u66 66),(R (R Z7015 u104 104) u128 128),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2700⟩,⟨⟨Z393,Z4080,Z393,Z393⟩,⟨Z1183,Z6078,Z1183,Z1183⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7467 u104 104) u128 128),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z669 u69 69),Z4532,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1387 91),(R Z6572 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,(R Z7706 u104 104),Z2276,Z2276⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨(R Z803 u8 8),(R Z4886 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1539,Z6827,Z1539,Z1539⟩,Z2433,Z3469⟩⟩,⟨⟨⟨Z141,Z3814,Z141,Z141⟩,⟨(R u116 Z1025 116),Z5782,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1822,Z7311,Z1822,Z1822⟩,(R u56 (R u54 Z2766 54) 56)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4216,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1228,Z6310,Z1228,Z1228⟩,⟨(R u108 Z2145 108),(R Z7521 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z700,Z4648,Z700,Z700⟩,⟨(R u91 Z1421 91),(R Z6622 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),Z7761,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3270⟩,⟨⟨Z822,Z5093,Z822,Z822⟩,⟨(R u27 Z1570 27),Z6854,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u108 Z2468 108),Z3569⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3863,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5966,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1881 37),(R Z7361 u128 128),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2858⟩,⟨⟨Z570,Z4320,Z570,Z570⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6458,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2194 u44 44),(R Z7566 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u74 Z716 74),(R Z4759 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u85 Z1482 85),Z6721,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2368,(R (R Z7811 u104 104) u128 128),Z2368,Z2368⟩,Z3322⟩,⟨⟨Z883,Z5171,Z883,Z883⟩,⟨Z1626,Z6927,Z1626,Z1626⟩,(R u116 Z2571 116),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z934 u66 66),Z5474,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6984 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u116 Z2682 116)⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4004 u8 8),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1135,Z6044,Z1135,Z1135⟩,⟨(R u37 Z1960 37),Z7434,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2934 121)⟩,⟨⟨Z621,Z4464,Z621,Z621⟩,⟨(R u27 Z1365 27),(R Z6530 u128 128),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2263 108),Z7676,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u54 Z3172 54)⟩,⟨⟨(R u71 Z768 71),(R Z4847 u8 8),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1526,Z6787,Z1526,Z1526⟩,Z2401,Z3439⟩⟩,⟨⟨⟨Z88,Z3750,Z88,Z88⟩,⟨Z989,Z5741,Z989,Z989⟩,⟨Z1787,(R Z7030 u128 128),Z1787,Z1787⟩,(R u37 Z2712 37)⟩,⟨⟨(R u1 Z417 1),Z4124,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 (R u71 Z1188 71) 85),(R Z6098 u128 128),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u121 Z2093 121),(R Z7482 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z674,Z4552,Z674,Z674⟩,⟨(R u91 Z1393 91),Z6594,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),(R Z7722 u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3251⟩,⟨⟨Z809,(R Z4892 u8 8),Z809,Z809⟩,⟨Z1543,(R Z6831 u104 104),Z1543,Z1543⟩,Z2438,Z3483⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3830,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u116 Z1031 116),Z5800,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1847 116),Z7333,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2806⟩,⟨⟨Z512,Z4248,Z512,Z512⟩,⟨Z1233,Z6328,Z1233,Z1233⟩,⟨(R u108 Z2154 108),(R Z7530 u128 128),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z704 74),Z4672,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1425 91),(R (R Z6628 u104 104) u128 128),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2336,(R Z7771 u104 104),Z2336,Z2336⟩,Z3274⟩,⟨⟨Z826,Z5100,Z826,Z826⟩,⟨(R u91 Z1586 91),(R Z6861 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2493 57),Z3579⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3873,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1107,Z5982,Z1107,Z1107⟩,⟨(R u101 Z1890 101),(R Z7372 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u56 Z2867 56)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4336,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6463 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2201 108),(R Z7642 u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z728,(R Z4769 u8 8),Z728,Z728⟩,⟨Z1496,Z6726,Z1496,Z1496⟩,⟨Z2373,(R Z7848 u128 128),Z2373,Z2373⟩,Z3351⟩,⟨⟨Z901,Z5177,Z901,Z901⟩,⟨Z1640,Z6936,Z1640,Z1640⟩,(R u116 Z2583 116),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z951 27),Z5492,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1726,Z6995,Z1726,Z1726⟩,(R u116 Z2689 116)⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z4020 u8 8),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R Z1170 u21 21),Z6058,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1972 37),(R Z7443 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z643,Z4488,Z643,Z643⟩,⟨(R u91 Z1378 91),(R Z6538 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2268 108),(R Z7687 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u54 Z3178 54)⟩,⟨⟨Z778,(R Z4866 u8 8),Z778,Z778⟩,⟨Z1530,(R Z6798 u104 104),Z1530,Z1530⟩,Z2414,Z3446⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,Z5752,Z1006,Z1006⟩,⟨Z1799,Z7296,Z1799,Z1799⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4156,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u71 Z1194 71),Z6258,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2117,(R Z7504 u104 104),Z2117,Z2117⟩,(R u121 Z2973 121)⟩,⟨⟨Z681,Z4584,Z681,Z681⟩,⟨(R u27 Z1397 27),(R Z6606 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2294 37),Z7735,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3258 u128 128)⟩,⟨⟨Z813,Z5072,Z813,Z813⟩,⟨Z1548,Z6839,Z1548,Z1548⟩,Z2445,Z3509⟩⟩,⟨⟨⟨Z184,Z3839,Z184,Z184⟩,⟨(R u116 Z1035 116),Z5841,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1854 116),(R Z7342 u128 128),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u56 Z2813 56)⟩,⟨⟨(R u91 Z544 91),Z4272,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1244,Z6364,Z1244,Z1244⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z7540 u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u74 Z708 74),Z4700,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1446,(R Z6686 u128 128),Z1446,Z1446⟩,⟨Z2345,(R Z7786 u128 128),Z2345,Z2345⟩,(R u56 Z3278 56)⟩,⟨⟨Z830,Z5132,Z830,Z830⟩,⟨(R u91 Z1596 91),Z6876,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2541,Z3595⟩⟩,⟨⟨⟨Z289,Z3880,Z289,Z289⟩,⟨Z1112,Z5994,Z1112,Z1112⟩,⟨(R u101 Z1895 101),Z7399,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u56 (R u54 Z2874 54) 56)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4380,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R Z1330 u10 10),(R Z6490 u128 128),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2250 108),Z7647,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z752 71),(R Z4799 u8 8),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1504,Z6768,Z1504,Z1504⟩,Z2377,Z3359⟩,⟨⟨Z907,Z5214,Z907,Z907⟩,⟨Z1649,(R Z6945 u128 128),Z1649,Z1649⟩,Z2613,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3721,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z970 91),Z5508,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1755,(R Z7008 u128 128),Z1755,Z1755⟩,(R (R u116 Z2696 116) u120 120)⟩,⟨⟨(R u71 Z384 71),(R Z4040 u8 8),(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u85 Z1178 85),Z6066,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1998 101),(R Z7460 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z660,Z4516,Z660,Z660⟩,⟨(R u91 Z1382 91),Z6550,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2272 108),(R Z7696 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨Z796,(R Z4874 u8 8),Z796,Z796⟩,⟨Z1534,(R Z6805 u128 128),Z1534,Z1534⟩,Z2429,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1016,Z5772,Z1016,Z1016⟩,⟨Z1815,Z7301,Z1815,Z1815⟩,(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨(R u74 Z497 74),Z4180,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u56 Z1208 56),Z6286,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2140 u10 10) u44 44),Z7512,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z691,Z4616,Z691,Z691⟩,⟨(R u27 Z1401 27),(R Z6610 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2310 101),(R Z7746 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3265⟩,⟨⟨Z818,Z5081,Z818,Z818⟩,⟨(R u27 Z1560 27),(R Z6847 u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2455,Z3539⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3859,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u85 Z1073 85),Z5852,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z7352 u128 128),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R Z2854 u120 120)⟩,⟨⟨(R u91 Z557 91),Z4292,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1251 u120 120),(R Z6371 u104 104),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u74 Z2162 74),Z7555,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R Z3074 u52 52)⟩,⟨⟨Z712,Z4728,Z712,Z712⟩,⟨Z1470,Z6716,Z1470,Z1470⟩,⟨(R Z2353 u38 38),(R Z7803 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5156,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1620,Z6921,Z1620,Z1620⟩,(R u54 Z2558 54),Z3603⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z3976 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1122 85),Z6006,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1901 101),Z7409,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4412,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u74 Z1347 74),Z6498,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2255 108),Z7655,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z757,(R Z4804 u8 8),Z757,Z757⟩,⟨Z1508,Z6777,Z1508,Z1508⟩,Z2381,Z3376⟩,⟨⟨Z914,Z5321,Z914,Z914⟩,⟨(R Z1657 u128 128),Z6953,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u116 Z2623 116),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z930 u66 66),Z5401,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6980,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u116 Z2675 116)⟩,⟨⟨(R u71 Z335 71),(R Z3992 u8 8),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u85 Z1129 85),Z6038,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1957 u104 104) u118 118),Z7429,(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u108 Z610 108),Z4444,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u74 Z1353 74),Z6510,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2260 108),(R Z7665 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3155⟩,⟨⟨(R u71 Z764 71),(R Z4811 u8 8),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1521,Z6783,Z1521,Z1521⟩,Z2389,Z3434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z980 91),Z5735,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,Z7022,Z1765,Z1765⟩,(R u54 (R u37 Z2703 37) 54)⟩,⟨⟨Z396,Z4112,Z396,Z396⟩,⟨(R u71 Z1184 71),Z6080,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u57 Z2067 57),Z7474,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z670 u69 69),Z4536,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1388 91),Z6578,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),(R Z7707 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3211⟩,⟨⟨Z805,(R Z4887 u8 8),Z805,Z805⟩,⟨Z1540,(R Z6828 u128 128),Z1540,Z1540⟩,Z2434,Z3470⟩⟩,⟨⟨⟨Z161,Z3816,Z161,Z161⟩,⟨Z1026,Z5788,Z1026,Z1026⟩,⟨Z1825,(R Z7312 u104 104),Z1825,Z1825⟩,(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4224,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1229,Z6314,Z1229,Z1229⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z7523 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z701,Z4652,Z701,Z701⟩,⟨(R u91 Z1422 91),(R Z6623 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),(R Z7762 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3271⟩,⟨⟨Z823,Z5095,Z823,Z823⟩,⟨(R u91 Z1580 91),(R Z6855 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u108 Z2474 108),Z3570⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3864,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5970,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1885 37),(R Z7362 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 (R u54 Z2861 54) 56)⟩,⟨⟨Z582,Z4327,Z582,Z582⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6460,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2195 u44 44),Z7633,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z717,(R Z4761 u8 8),Z717,Z717⟩,⟨Z1483,Z6722,Z1483,Z1483⟩,⟨Z2369,(R (R Z7817 u104 104) u128 128),Z2369,Z2369⟩,Z3337⟩,⟨⟨Z894,Z5172,Z894,Z894⟩,⟨Z1628,(R Z6931 u128 128),Z1628,Z1628⟩,Z2577,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z935 u66 66),Z5479,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6986,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u116 Z2683 116)⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4008 u8 8),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1138,Z6046,Z1138,Z1138⟩,⟨(R u37 Z1961 37),(R Z7436 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2935 121)⟩,⟨⟨Z639,Z4468,Z639,Z639⟩,⟨(R u27 Z1372 27),(R Z6531 u128 128),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2265 108),(R Z7677 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u54 Z3173 54)⟩,⟨⟨(R u71 Z770 71),(R Z4857 u8 8),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1527,Z6788,Z1527,Z1527⟩,Z2403,Z3441⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3752,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,Z5742,Z992,Z992⟩,⟨Z1788,(R Z7036 u128 128),Z1788,Z1788⟩,(R u37 Z2714 37)⟩,⟨⟨(R u1 Z424 1),Z4140,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1189 85),(R Z6100 u128 128),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2096 121),(R Z7488 u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2954 57)⟩,⟨⟨Z675,Z4564,Z675,Z675⟩,⟨Z1394,(R Z6598 u128 128),Z1394,Z1394⟩,⟨(R u37 Z2287 37),(R Z7726 u128 128),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3252⟩,⟨⟨Z810,Z5020,Z810,Z810⟩,⟨Z1544,Z6833,Z1544,Z1544⟩,Z2439,Z3491⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3833,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1032,Z5805,Z1032,Z1032⟩,⟨Z1848,(R Z7335 u104 104),Z1848,Z1848⟩,(R u56 Z2807 56)⟩,⟨⟨(R u27 Z518 27),Z4252,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1235,Z6354,Z1235,Z1235⟩,⟨(R u108 Z2155 108),(R Z7531 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z705,Z4684,Z705,Z705⟩,⟨(R u91 Z1426 91),Z6666,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2339,(R Z7774 u104 104),Z2339,Z2339⟩,(R u56 Z3275 56)⟩,⟨⟨Z827,Z5113,Z827,Z827⟩,⟨(R u91 Z1590 91),(R (R Z6862 u104 104) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2516 121),Z3589⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3874,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u54 Z1108 54),Z5986,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u101 Z1891 101),(R Z7375 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u56 Z2868 56)⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4348,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1307,(R Z6464 u104 104),Z1307,Z1307⟩,⟨(R u108 Z2203 108),Z7643,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3116 57)⟩,⟨⟨Z734,(R Z4776 u8 8),Z734,Z734⟩,⟨Z1500,Z6729,Z1500,Z1500⟩,Z2374,Z3352⟩,⟨⟨Z904,Z5181,Z904,Z904⟩,⟨Z1643,(R Z6938 u104 104),Z1643,Z1643⟩,Z2587,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z954 27),Z5493,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1734 u38 38),Z6999,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u116 Z2693 116)⟩,⟨⟨(R u71 Z380 71),(R Z4024 u8 8),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u85 Z1175 85),Z6060,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1995 101),(R Z7445 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z644,Z4504,Z644,Z644⟩,⟨(R u91 Z1379 91),(R Z6540 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2269 108),(R Z7689 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3181⟩,⟨⟨Z783,(R Z4867 u8 8),Z783,Z783⟩,⟨Z1531,Z6800,Z1531,Z1531⟩,Z2415,Z3447⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1011 u52 52),Z5755,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1812,Z7297,Z1812,Z1812⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z443 65),Z4160,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1201,(R Z6262 u104 104),Z1201,Z1201⟩,⟨Z2122,Z7506,Z2122,Z2122⟩,(R u121 Z2974 121)⟩,⟨⟨Z685,Z4588,Z685,Z685⟩,⟨(R u27 Z1398 27),(R Z6607 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2296 37),(R Z7740 u128 128),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3259 u128 128)⟩,⟨⟨Z814,Z5073,Z814,Z814⟩,⟨Z1553,(R Z6840 u104 104),Z1553,Z1553⟩,Z2449,Z3510⟩⟩,⟨⟨⟨Z185,Z3840,Z185,Z185⟩,⟨Z1036,Z5845,Z1036,Z1036⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7343,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2832⟩,⟨⟨(R u91 Z546 91),Z4276,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1248,Z6366,Z1248,Z1248⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z7541 u104 104),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z709 74),Z4704,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1447,(R Z6709 u128 128),Z1447,Z1447⟩,⟨Z2348,Z7789,Z2348,Z2348⟩,(R u56 Z3279 56)⟩,⟨⟨(R u1 Z840 1),Z5135,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1597 91),(R Z6877 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u54 Z2547 54),Z3598⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3881,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u54 Z1113 54),Z5996,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u101 Z1896 101),Z7401,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u56 (R u54 Z2875 54) 56)⟩,⟨⟨(R u108 Z598 108),Z4384,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1331 u10 10),(R Z6492 u128 128),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2251 108),Z7650,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z753,(R Z4801 u8 8),Z753,Z753⟩,⟨Z1505,Z6770,Z1505,Z1505⟩,Z2378,Z3372⟩,⟨⟨Z908,Z5215,Z908,Z908⟩,⟨(R Z1654 u128 128),Z6947,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R Z2616 u52 52),Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3724,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u91 Z971 91),Z5550,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1760 u66 66),(R Z7010 u104 104),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u116 Z2697 116)⟩,⟨⟨(R u71 Z385 71),(R Z4044 u8 8),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u71 Z1180 71),Z6068,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z7462 u104 104),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,Z2946⟩,⟨⟨(R Z665 u69 69),Z4520,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1383 91),(R Z6566 u128 128),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2273 108),(R Z7697 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R Z798 u8 8),(R Z4876 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1536,Z6819,Z1536,Z1536⟩,Z2430,Z3460⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3792,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 Z1019 116),Z5773,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1817,Z7305,Z1817,Z1817⟩,(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨(R u74 Z501 74),Z4184,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1212,Z6288,Z1212,Z1212⟩,⟨(R (R Z2141 u10 10) u44 44),Z7513,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z694 u10 10),Z4620,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1402 27),(R Z6611 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2311 101),(R (R Z7747 u104 104) u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u56 Z3266 56)⟩,⟨⟨Z819,Z5086,Z819,Z819⟩,⟨(R u27 Z1564 27),(R Z6848 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2460 u44 44),Z3563⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3860,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5872,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1878 37),(R Z7354 u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R Z2855 u120 120)⟩,⟨⟨(R u91 Z558 91),Z4304,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1252 u120 120),(R Z6372 u104 104),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2170,(R Z7556 u128 128),Z2170,Z2170⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z713,Z4732,Z713,Z713⟩,⟨(R Z1473 u21 21),Z6717,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2354 u38 38),(R Z7806 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3283⟩,⟨⟨(R u65 Z866 65),Z5159,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1621,Z6922,Z1621,Z1621⟩,(R u54 Z2559 54),Z3613⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z3980 u8 8),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1123 85),Z6008,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7410 u128 128),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2919 57)⟩,⟨⟨(R u74 Z605 74),Z4416,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1348,(R Z6501 u104 104),Z1348,Z1348⟩,⟨(R u108 Z2256 108),Z7658,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z758 71),(R Z4805 u8 8),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1509,(R Z6778 u128 128),Z1509,Z1509⟩,Z2382,Z3378⟩,⟨⟨Z918,Z5361,Z918,Z918⟩,⟨(R Z1658 u128 128),(R Z6958 u128 128),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u116 Z2626 116),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z932 u66 66),Z5462,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6981 u128 128),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u116 Z2677 116)⟩,⟨⟨(R u71 Z336 71),(R Z3996 u8 8),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1132,Z6040,Z1132,Z1132⟩,⟨Z1958,Z7432,Z1958,Z1958⟩,(R u121 Z2931 121)⟩,⟨⟨(R u108 Z611 108),Z4448,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1355,Z6512,Z1355,Z1355⟩,⟨(R u108 Z2261 108),(R (R Z7666 u104 104) u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3158⟩,⟨⟨(R u71 Z765 71),(R Z4812 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1524,Z6784,Z1524,Z1524⟩,Z2392,Z3436⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z982 91),Z5736,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1773,Z7025,Z1773,Z1773⟩,(R u54 (R u37 Z2706 37) 54)⟩,⟨⟨(R Z405 u104 104),Z4116,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z6082,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u57 Z2070 57),(R Z7478 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z2951 57)⟩,⟨⟨Z671,Z4544,Z671,Z671⟩,⟨(R u91 Z1389 91),Z6580,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2281 37),(R Z7710 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3233⟩,⟨⟨Z806,(R Z4888 u8 8),Z806,Z806⟩,⟨Z1541,Z6829,Z1541,Z1541⟩,Z2435,Z3472⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3823,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u116 Z1028 116),Z5796,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1831,Z7314,Z1831,Z1831⟩,(R u54 Z2771 54)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4228,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1230,(R Z6318 u104 104),Z1230,Z1230⟩,⟨Z2148,Z7525,Z2148,Z2148⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z702 74),Z4664,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1423 91),(R Z6624 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),(R Z7768 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u56 Z3272 56)⟩,⟨⟨Z824,Z5096,Z824,Z824⟩,⟨(R u91 Z1584 91),(R Z6857 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2485 u104 104) u128 128),Z3572⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1095,Z5972,Z1095,Z1095⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7369 u128 128),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4328,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6461 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2197 108),(R Z7635 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3105⟩,⟨⟨Z721,(R Z4762 u8 8),Z721,Z721⟩,⟨(R u85 Z1487 85),(R Z6723 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2370,(R Z7836 u128 128),Z2370,Z2370⟩,Z3339⟩,⟨⟨Z896,Z5175,Z896,Z896⟩,⟨Z1634,Z6932,Z1634,Z1634⟩,(R u116 Z2581 116),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z941 27),Z5481,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6991 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u116 Z2687 116)⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R Z4012 u8 8),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R Z1147 u118 118),Z6048,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u37 Z1969 37),Z7438,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2936 121)⟩,⟨⟨Z640,Z4472,Z640,Z640⟩,⟨(R u27 Z1374 27),(R Z6532 u128 128),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2266 108),Z7680,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3174⟩,⟨⟨Z773,(R Z4861 u8 8),Z773,Z773⟩,⟨Z1528,Z6791,Z1528,Z1528⟩,Z2404,Z3443⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3754,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z995,Z5750,Z995,Z995⟩,⟨Z1789,Z7293,Z1789,Z1789⟩,(R u101 Z2738 101)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4148,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z6254,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u121 Z2106 121),Z7502,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z679,Z4568,Z679,Z679⟩,⟨(R u27 Z1395 27),(R Z6600 u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2290 37),(R Z7732 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3253⟩,⟨⟨Z811,Z5065,Z811,Z811⟩,⟨Z1545,Z6837,Z1545,Z1545⟩,Z2443,Z3495⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3835,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 Z1033 116),Z5814,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7337,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u56 Z2808 56)⟩,⟨⟨(R u27 Z522 27),Z4256,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1238,Z6356,Z1238,Z1238⟩,⟨(R u108 (R u74 Z2156 74) 108),Z7537,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z706,Z4688,Z706,Z706⟩,⟨(R u91 Z1427 91),Z6668,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2341,(R (R Z7775 u104 104) u128 128),Z2341,Z2341⟩,Z3276⟩,⟨⟨Z828,Z5129,Z828,Z828⟩,⟨(R u91 Z1591 91),Z6872,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2529 121),Z3591⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3875,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u54 Z1110 54),Z5990,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u101 Z1892 101),(R (R Z7376 u104 104) u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u56 Z2869 56)⟩,⟨⟨(R u74 Z592 74),Z4360,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1328 u10 10),Z6472,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u108 Z2205 108),(R Z7644 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z747,(R Z4777 u8 8),Z747,Z747⟩,⟨Z1501,(R Z6730 u128 128),Z1501,Z1501⟩,Z2375,Z3353⟩,⟨⟨Z905,Z5190,Z905,Z905⟩,⟨Z1644,Z6940,Z1644,Z1644⟩,(R Z2592 u118 118),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),Z5506,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1735 u38 38),(R Z7000 u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R u116 Z2694 116) u120 120)⟩,⟨⟨(R u71 Z381 71),(R Z4028 u8 8),(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u85 Z1176 85),Z6062,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1996 101),(R Z7452 u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z647,Z4508,Z647,Z647⟩,⟨(R u91 Z1380 91),Z6546,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2270 108),Z7691,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3194⟩,⟨⟨Z784,(R Z4869 u8 8),Z784,Z784⟩,⟨Z1532,Z6801,Z1532,Z1532⟩,Z2418,Z3449⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3784,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1013 u52 52),Z5760,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1813,Z7298,Z1813,Z1813⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4161,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1202,(R Z6264 u104 104),Z1202,Z1202⟩,⟨Z2134,Z7510,Z2134,Z2134⟩,(R u121 Z2975 121)⟩,⟨⟨Z686,Z4596,Z686,Z686⟩,⟨(R u27 Z1399 27),(R Z6608 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2304 101),(R Z7742 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3260 u128 128)⟩,⟨⟨Z815,Z5076,Z815,Z815⟩,⟨(R u27 Z1554 27),Z6842,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2450,Z3512⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,⟨(R u85 Z1069 85),Z5850,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u108 Z1859 108),(R Z7345 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2850⟩,⟨⟨(R u91 Z550 91),Z4280,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1249 u120 120),(R Z6369 u104 104),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2160,(R Z7544 u104 104),Z2160,Z2160⟩,Z3052⟩,⟨⟨(R u74 Z710 74),Z4708,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1457,(R Z6710 u128 128),Z1457,Z1457⟩,⟨(R Z2350 u38 38),(R Z7790 u128 128),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3280⟩,⟨⟨(R Z852 u21 21),Z5146,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1598 91),(R Z6883 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u54 Z2548 54),Z3599⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3883,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u54 Z1114 54),(R Z5998 u104 104),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u101 Z1898 101),Z7402,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u56 Z2879 56)⟩,⟨⟨(R u108 Z600 108),Z4388,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1344,Z6494,Z1344,Z1344⟩,⟨(R u108 Z2252 108),(R Z7651 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z754,(R Z4802 u8 8),Z754,Z754⟩,⟨Z1506,(R Z6771 u104 104),Z1506,Z1506⟩,Z2379,Z3373⟩,⟨⟨Z909,Z5221,Z909,Z909⟩,⟨(R Z1655 u128 128),Z6949,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R Z2619 u52 52),Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3742,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z973 91),Z5570,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1761 u66 66),(R Z7011 u104 104),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R (R u116 Z2698 116) u120 120)⟩,⟨⟨(R u71 Z387 71),(R Z4048 u8 8),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1181,(R Z6070 u104 104),Z1181,Z1181⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z7463 u104 104),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z666 u69 69),Z4524,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1384 91),(R Z6568 u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2274 108),Z7703,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R Z799 u8 8),(R Z4882 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1537,Z6820,Z1537,Z1537⟩,Z2431,Z3462⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1021,Z5777,Z1021,Z1021⟩,⟨Z1818,(R Z7306 u128 128),Z1818,Z1818⟩,(R u54 Z2758 54)⟩,⟨⟨(R u74 Z504 74),Z4188,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u56 Z1214 56),Z6296,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z7514 u104 104),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u74 Z698 74),Z4624,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1403 27),(R Z6612 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2313 101),Z7757,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3267⟩,⟨⟨Z820,Z5091,Z820,Z820⟩,⟨(R u27 Z1565 27),Z6850,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u108 Z2462 108),Z3564⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3861,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5951 u128 128),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z7357,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2856 u120 120)⟩,⟨⟨Z560,Z4308,Z560,Z560⟩,⟨Z1254,Z6380,Z1254,Z1254⟩,⟨Z2188,Z7559,Z2188,Z2188⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u74 Z714 74),(R Z4753 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u85 Z1475 85),Z6719,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2355 u38 38),(R (R Z7807 u104 104) u128 128),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u56 Z3284 56)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5163,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1622,(R Z6924 u104 104),Z1622,Z1622⟩,(R u54 Z2560 54),Z3615⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3984 u8 8),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 Z1124 85),Z6022,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1936 101),Z7424,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4428,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u74 Z1349 74),(R Z6502 u104 104),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2257 108),(R Z7659 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z759 71),(R Z4806 u8 8),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1510,Z6779,Z1510,Z1510⟩,Z2383,Z3380⟩,⟨⟨Z920,Z5381,Z920,Z920⟩,⟨Z1659,Z6972,Z1659,Z1659⟩,(R u116 Z2627 116),Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27494 ok27494)
