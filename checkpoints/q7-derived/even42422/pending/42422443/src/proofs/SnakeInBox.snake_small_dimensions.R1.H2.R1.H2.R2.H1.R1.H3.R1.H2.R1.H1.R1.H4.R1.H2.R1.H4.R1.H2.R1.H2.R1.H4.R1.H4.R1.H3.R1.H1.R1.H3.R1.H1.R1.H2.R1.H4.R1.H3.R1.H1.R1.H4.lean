import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s42847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 1071986461069115418) (lf 57349)) (node (lf 125905424130211) (lf 1026937272601968724) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 9298113881832055013440) (lf 17114325151) (lf 17114325151)) (node (lf 909419) (lf 8117206980551277395980) (lf 909419) (lf 909419))) (node (node (lf 1155211) (lf 3482023) (lf 8191345250811324891172) (lf 1155211)) (node (lf 1342130966965354530) (lf 8412426952121298173980) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15906480269) (lf 98415686483980) (lf 15906480269) (lf 15906480269)) (node (lf 1056817) (lf 8191246158425383026700) (lf 1056817) (lf 1056817))) (node (node (lf 2080579607) (lf 1116999920441557020) (lf 8560289170271767347292) (lf 2080579607)) (node (lf 401449) (lf 9298113862040845713436) (lf 401449) (lf 401449)) (node (lf 1810525) (lf 87964353036314) (lf 1810525) (lf 1810525)) (node (lf 8523833403) (lf 8117360104038119899150) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302559) (lf 963877534318641198) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 9150449846254446313516) (lf 12953526453) (lf 12953526453)) (node (lf 57731139018789) (lf 1112510066051481648) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358772929) (lf 891794094777991188) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1204359) (lf 3408193) (lf 8560081971703559094304) (lf 1204359)) (node (lf 8412526037914533249156) (lf 136354475827320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231053472) (lf 1117010368754810966) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 13429788191944845590572) (lf 8781316788803793485836) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 783713206178758790) (lf 3359103) (lf 999895880608284720) (lf 783713206178758790)) (node (lf 3020201997) (lf 6862963500321660567580) (lf 3020201997) (lf 3020201997)) (node (lf 14698569875) (lf 1153057303689166860) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 9445777877827245113356) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 1026907585788018718) (lf 1253401) (lf 1253401)) (node (lf 417811) (lf 1008908581716049950) (lf 417811) (lf 417811)) (node (lf 139103322218653) (lf 129754385448986) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768221) (lf 9445624756539425865742) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606218043535) (lf 123158390014004) (lf 122606218043535) (lf 122606218043535)) (node (lf 12752216242) (lf 9150620983040286703660) (lf 12752216242) (lf 12752216242)) (node (lf 1099008067021611172) (lf 135804450734148) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3547567) (lf 8707908119275567382548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 8560280130087163756576) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 1135043454868357240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468229558381068294) (lf 1135030265761988694) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 8523735143) (lf 7305631306099873546252) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 123158389784600) (lf 8560289146082511536176) (lf 1812111379)) (node (lf 7449600047) (lf 8486285986010308657180) (lf 7449600047) (lf 7449600047)) (node (lf 134155184283796) (lf 135799216046094) (lf 134155184283796) (lf 134155184283796)) (node (lf 16980582645) (lf 720654007852548110) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404368998033204142098) (lf 123156577738792) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1098977826827436180) (lf 8486340035802906968104) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025162911) (lf 990890335050367008) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711701987074490430) (lf 738671705165348884) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10625612834976808796184) (lf 1116994971498381370) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8389140533) (lf 7822284277342989189172) (lf 8389140533) (lf 8389140533)) (node (lf 9076870068535266164902) (lf 1062970470351863900) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227925) (lf 90164517175322) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355835527) (lf 3244383) (lf 8191147092427720228900) (lf 13355835527)) (node (lf 11879653541) (lf 7084387477402337886232) (lf 11879653541) (lf 11879653541)) (node (lf 1679555) (lf 639588120886624268) (lf 1679555) (lf 1679555)) (node (lf 909421) (lf 792710504794947596) (lf 909421) (lf 909421))) (node (node (lf 99516339626131) (lf 878300893853155356) (lf 1044956066809086020) (lf 99516339626131)) (node (lf 1450033) (lf 9150422815860589019164) (lf 1450033) (lf 1450033)) (node (lf 189124053745688) (lf 1112479277846396948) (lf 189124053745688) (lf 189124053745688)) (node (lf 2089207) (lf 8191075022739054264334) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521685) (lf 109964250415148) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564823) (lf 9150620980841263448104) (lf 1564823) (lf 1564823)) (node (lf 123709958095008) (lf 990890335318802468) (lf 123709958095008) (lf 123709958095008)) (node (lf 2105473) (lf 8781370836397368541204) (lf 2105473) (lf 2105473))) (node (node (lf 1335331) (lf 1135012668542779456) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 7822284280641524072506) (lf 8523358271) (lf 8523358271)) (node (lf 136904835915977) (lf 1112519965414375528) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227941) (lf 120952453627930) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286727) (lf 3359031) (lf 738678304382681120) (lf 286727)) (node (lf 99517413531813) (lf 1135023667417153620) (lf 99517413531813) (lf 99517413531813)) (node (lf 8657575969) (lf 1135030264285593664) (lf 8657575969) (lf 8657575969)) (node (lf 15906726115) (lf 8781289767206029213708) (lf 15906726115) (lf 15906726115))) (node (node (lf 1206988891270258692) (lf 3539315) (lf 9445723847825856102436) (lf 1206988891270258692)) (node (lf 3288702989) (lf 6862945485923151052828) (lf 3288702989) (lf 3288702989)) (node (lf 13893165199) (lf 990890333708189708) (lf 13893165199) (lf 13893165199)) (node (lf 111830139851395718072385586) (lf 9445624755439914237964) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080563207) (lf 1144021518205829148) (lf 8781713149551467921500) (lf 2080563207)) (node (lf 106114751783081) (lf 1135030261869674524) (lf 106114751783081) (lf 106114751783081)) (node (lf 1567320846287716380) (lf 135800692178970) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980598971) (lf 8781442890692871716878) (lf 16980598971) (lf 16980598971))) (node (node (lf 52229017165839) (lf 1035935128356700206) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526441) (lf 123158725492780) (lf 12953526441) (lf 12953526441)) (node (lf 107598678076773038304280612) (lf 1044933531652653104) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141303956119745) (lf 1062930883168206868) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1335435) (lf 3178821) (lf 891800691847757856) (lf 1335435)) (node (lf 3154452519) (lf 139653010710654) (lf 3154452519) (lf 3154452519)) (node (lf 565315) (lf 1117018065336205412) (lf 565315) (lf 565315)) (node (lf 139104127590573) (lf 792710503452590092) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7600842271574514024582) (lf 3539327) (lf 1153018270220582960) (lf 7600842271574514024582)) (node (lf 130304007577765) (lf 1008900885000323100) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241820741) (lf 1112470481350590478) (lf 6241820741) (lf 6241820741)) (node (lf 9224480056518695862450) (lf 666610811921399822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954929301) (lf 1135014319085289502) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466515) (lf 9298113863140357341214) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811344028) (lf 135805658841114) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224653533) (lf 8781641049076476379150) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581619609750) (lf 1116999922052169780) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362559541) (lf 123158725509166) (lf 4362559541) (lf 4362559541)) (node (lf 108203214755541699262988326) (lf 135805256138820) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244301) (lf 9445795896623801139220) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 8560289137286418513952) (lf 10000375941)) (node (lf 89464347826477860678582308) (lf 6862891440528599253016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127008023044231) (lf 1135043460572610680) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407411994799) (lf 8707583855704349605900) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 945853788350218387) (lf 1116999920173121560) (lf 8707908134668730171440) (lf 945853788350218387)) (node (lf 131403519221927) (lf 6862999529118679597084) (lf 131403519221927) (lf 131403519221927)) (node (lf 118211661586583) (lf 1044933529370951694) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 891790796242763790) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 1035935127954047016) (lf 1286173) (lf 1286173)) (node (lf 417831) (lf 1008911880922071080) (lf 417831) (lf 417831)) (node (lf 140202699612319) (lf 1112516662047604768) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887647) (lf 1044916484389945364) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677910169) (lf 1144021520219095098) (lf 106113677910169) (lf 106113677910169)) (node (lf 3557138461) (lf 9150449850652492824628) (lf 3557138461) (lf 3557138461)) (node (lf 66527500755045) (lf 1112519964609069148) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162395) (lf 1062939679260966938) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13490135175) (lf 3391845) (lf 9445525689442251440164) (lf 13490135175)) (node (lf 15637749925) (lf 9298023787849274884120) (lf 15637749925) (lf 15637749925)) (node (lf 1695939) (lf 76969236709388) (lf 1695939) (lf 1695939)) (node (lf 1056879) (lf 8560081960708442816524) (lf 1056879) (lf 1056879))) (node (node (lf 99516339658901) (lf 878307490923020316) (lf 1044957166320730180) (lf 99516339658901)) (node (lf 3288719401) (lf 1008911880116764700) (lf 3288719401) (lf 3288719401)) (node (lf 6241869907) (lf 135799618699284) (lf 6241869907) (lf 6241869907)) (node (lf 113643749955258445950943288) (lf 9445453619753585475598) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237020685) (lf 1026927928967725100) (lf 51129237020685) (lf 51129237020685)) (node (lf 2023575) (lf 7084360466799689891884) (lf 2023575) (lf 2023575)) (node (lf 6913040483) (lf 1044933530847346724) (lf 6913040483) (lf 6913040483)) (node (lf 8658083961) (lf 8560027921910960783380) (lf 8658083961) (lf 8658083961))) (node (node (lf 1017911383462019235) (lf 15034024075) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228243487) (lf 9150449853951027707962) (lf 4228243487) (lf 4228243487)) (node (lf 136904835899561) (lf 1153051258992459884) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408169) (lf 130849266237466) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548899) (lf 3522871) (lf 8560027928508030550048) (lf 548899)) (node (lf 125905424130181) (lf 1026938375871692886) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744801) (lf 9372081002112122585152) (lf 141300197744801) (lf 141300197744801)) (node (lf 1941613) (lf 6051198665889813790732) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 8707908128071660404772) (lf 7527046286980775231620)) (node (lf 7315234853) (lf 1008898685977034780) (lf 7315234853) (lf 7315234853)) (node (lf 1071978770998018190) (lf 1044933529236733964) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007251) (lf 8781641047976964751372) (lf 2007251) (lf 2007251))) (node (node (lf 10268893319) (lf 837756401438113822) (lf 9445804944504986124382) (lf 10268893319)) (node (lf 97318457409704) (lf 9298185919634883772444) (lf 97318457409704) (lf 97318457409704)) (node (lf 139103322218715) (lf 12013043738) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 999877188910612494) (lf 16846250171) (lf 16846250171))) (node (node (lf 86440483642843358226989070) (lf 878304193998700596) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16711622825) (lf 9298113870836938735660) (lf 16711622825) (lf 16711622825)) (node (lf 134706081112293) (lf 1071953475719815216) (lf 134706081112293) (lf 134706081112293)) (node (lf 1157564758855778496) (lf 9445624759837960749076) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1597603) (lf 3293509) (lf 1062937480237973536) (lf 1597603)) (node (lf 11745435815) (lf 1117018065000661092) (lf 11745435815) (lf 11745435815)) (node (lf 1859779) (lf 8412679184486756958292) (lf 1859779) (lf 1859779)) (node (lf 1135037413930598572) (lf 999876089398640652) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3288604687) (lf 878294296514854936) (lf 8707755012281399296048) (lf 3288604687)) (node (lf 129754184655012) (lf 9371720694350722990108) (lf 129754184655012) (lf 129754184655012)) (node (lf 51132995510293) (lf 806232303759261710) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131093) (lf 666610814739972110) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715631349909) (lf 878297596123529256) (lf 101715631349909) (lf 101715631349909)) (node (lf 7852171301) (lf 7084324435803647606824) (lf 7852171301) (lf 7852171301)) (node (lf 1826911) (lf 1112479278651703328) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 8781650056275731136526) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1318945) (lf 878307492936286266) (lf 1318945) (lf 1318945)) (node (lf 3959857197) (lf 9150611976940543574062) (lf 3959857197) (lf 3959857197)) (node (lf 131407277777063) (lf 130853897093188) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162383) (lf 87965493887002) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3178845) (lf 8781695102167609573408) (lf 4764852231)) (node (lf 10920940896786848227364) (lf 6641602569237720039448) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 8486466157489704943750) (lf 9372081032898448162936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1144045712696983758) (lf 738667309266403340) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46732801187861) (lf 878288799225069596) (lf 9445795912016963928112) (lf 46732801187861)) (node (lf 131403384938639) (lf 1008905283046899740) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108003719927611542) (lf 1071934784022142990) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443547829) (lf 1062927584632979470) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521691) (lf 878297596391964716) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564857) (lf 1117002670025932840) (lf 1564857) (lf 1564857)) (node (lf 9371954918371161129118) (lf 1071955128343183392) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578824383) (lf 6051252713483388846100) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 123705863938201) (lf 963877535526600768) (lf 123705863938201) (lf 123705863938201)) (node (lf 11658630516849915559964) (lf 1144024268595511348) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 66527500754985) (lf 1112516666208354398) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293467) (lf 891809487940616218) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13490266245) (lf 3424615) (lf 1062939679261229092) (lf 13490266245)) (node (lf 15637881001) (lf 6198817663272125448220) (lf 15637881001) (lf 15637881001)) (node (lf 1794243) (lf 720652909616037900) (lf 1794243) (lf 1794243)) (node (lf 893033) (lf 891789696731480076) (lf 893033) (lf 893033))) (node (node (lf 117110136348821) (lf 954870333855924252) (lf 1062977062656868420) (lf 117110136348821)) (node (lf 401455) (lf 1026930676673052700) (lf 401455) (lf 401455)) (node (lf 6107586587) (lf 1044933529773604884) (lf 6107586587) (lf 6107586587)) (node (lf 9445854497302812360888) (lf 8117306060842591354894) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682645) (lf 1135001673426501676) (lf 121506840682645) (lf 121506840682645)) (node (lf 3825639465) (lf 9150395803058917769260) (lf 3825639465) (lf 3825639465)) (node (lf 15504007331) (lf 1071946878650048548) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590849) (lf 792714902841458708) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528894308389) (lf 126457260105830) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 1008922877246472250) (lf 12953575599) (lf 12953575599)) (node (lf 1049465172316979368) (lf 1153057310265835630) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162411) (lf 1044956066809085978) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3309885) (lf 792721499911225376) (lf 1204357)) (node (lf 125906229436549) (lf 125359359090788) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197630113) (lf 1135023667752697940) (lf 141300197630113) (lf 141300197630113)) (node (lf 8389501029) (lf 8117234002149041668108) (lf 8389501029) (lf 8389501029))) (node (node (lf 25840603750407) (lf 3187075) (lf 9445795905419894161444) (lf 25840603750407)) (node (lf 3288703013) (lf 9297915703657241051164) (lf 3288703013) (lf 3288703013)) (node (lf 14698586323) (lf 1071933684510515212) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 8781650055176219508748) (lf 2023635) (lf 2023635))) (node (node (lf 10671546503) (lf 954870333990141982) (lf 9445804952201567518828) (lf 10671546503)) (node (lf 1466419) (lf 9372062967922403770396) (lf 1466419) (lf 1466419)) (node (lf 123709890928845) (lf 135804450734106) (lf 123709890928845) (lf 123709890928845)) (node (lf 8658067549) (lf 1152999578522910734) (lf 8658067549) (lf 8658067549))) (node (node (lf 122606352326807) (lf 954862082686738484) (lf 122606352326807) (lf 122606352326807)) (node (lf 516155) (lf 1135030262943416364) (lf 516155) (lf 516155)) (node (lf 1099008067021611234) (lf 1153057306105086000) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3260675) (lf 8781641052375011262484) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 8560181050895361425440) (lf 2483134469)) (node (lf 15503515811) (lf 1144039662764933220) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 1135030265627770964) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135037413527748780) (lf 1152998479010938892) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 401421) (lf 878307490654584856) (lf 8560280138883256778800) (lf 401421)) (node (lf 1062946280693858444) (lf 7822203199355556839452) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 120960574963860) (lf 792711603165724686) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389566517) (lf 8559955861018387841038) (lf 8389566517) (lf 8389566517))) (node (node (lf 32437673631771) (lf 109962438205480) (lf 32437673631771) (lf 32437673631771)) (node (lf 828761849185206420) (lf 1008901985317273640) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1576329145188302878) (lf 1112485875721568288) (lf 1576329145188302878) (lf 1576329145188302878)) (node (lf 2089087) (lf 8781713106670514438158) (lf 2089087) (lf 2089087))) (node (node (lf 4362346527) (lf 123158390063162) (lf 4362346527) (lf 4362346527)) (node (lf 8389091373) (lf 1008908583192444980) (lf 8389091373) (lf 8389091373)) (node (lf 131407143297191) (lf 1112516664597741638) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375377) (lf 1044923081459761178) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1368199) (lf 3293533) (lf 9445804910420125663264) (lf 1368199)) (node (lf 11879653543) (lf 7084360455804573614104) (lf 11879653543) (lf 11879653543)) (node (lf 876611) (lf 135804584968243) (lf 876611) (lf 876611)) (node (lf 1144045712428351662) (lf 8560027917512914272268) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 83418980840616371454885892) (lf 878296495806578716) (lf 1062958370958917700) (lf 83418980840616371454885892)) (node (lf 1071953480082833550) (lf 7084387479601361141788) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167513) (lf 98416223010836) (lf 5839167513) (lf 5839167513)) (node (lf 1040503) (lf 6493974567954688507918) (lf 1040503) (lf 1040503))) (node (node (lf 1946378253) (lf 878304193461829676) (lf 1946378253) (lf 1946378253)) (node (lf 1564851) (lf 1008923975550156840) (lf 1564851) (lf 1564851)) (node (lf 123710025212065) (lf 1112485875990003748) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881521099734106302) (lf 8117288049742616723476) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1008894837821505688) (lf 1026927930309902400) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1564735) (lf 9298122882434240004148) (lf 1564735) (lf 1564735)) (node (lf 8121032745) (lf 1062977067421630568) (lf 8121032745) (lf 8121032745)) (node (lf 3440927) (lf 1062946276330831898) (lf 3440927) (lf 3440927)))) (node (node (node (lf 109962438164612) (lf 3342701) (lf 8191246171619522560036) (lf 109962438164612)) (node (lf 7181033507) (lf 900806797361922076) (lf 7181033507) (lf 7181033507)) (node (lf 1925259) (lf 806234502648332300) (lf 1925259) (lf 1925259)) (node (lf 892977) (lf 1062926485121695756) (lf 892977) (lf 892977))) (node (node (lf 7822230218758660702340) (lf 123158389817372) (lf 1153051255569743940) (lf 7822230218758660702340)) (node (lf 4362477613) (lf 7896161312436369653788) (lf 4362477613) (lf 4362477613)) (node (lf 16846135515) (lf 1062930883906732052) (lf 16846135515) (lf 16846135515)) (node (lf 2056315) (lf 8781388847497343172622) (lf 2056315) (lf 2056315))) (node (node (lf 120957017759892) (lf 878304193596047406) (lf 120957017759892) (lf 120957017759892)) (node (lf 4362543129) (lf 8412553061706957799468) (lf 4362543129) (lf 4362543129)) (node (lf 59930162520133) (lf 135801497747504) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304359002337) (lf 8560081965106489327636) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88255274414894044026257412) (lf 138551888470140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 9150611983537613340730) (lf 12819325087) (lf 12819325087)) (node (lf 1925227) (lf 6051171644292049518604) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 1062971565098647578) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 1153051255569743898) (lf 155653)) (node (lf 99517413499043) (lf 1026937276360065108) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 8412679173491640680512) (lf 1581121) (lf 1581121)) (node (lf 876643) (lf 8190993956846249820172) (lf 876643) (lf 876643))) (node (node (lf 1171595) (lf 3359091) (lf 8560280132286187012132) (lf 1171595)) (node (lf 1417261) (lf 9150296715071022415900) (lf 1417261) (lf 1417261)) (node (lf 129757137707148) (lf 135799081828364) (lf 129757137707148) (lf 129757137707148)) (node (lf 13577380159482921549872) (lf 8560181039900245147660) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 5838675991) (lf 1134992877333479452) (lf 8707863122861712195676) (lf 5838675991)) (node (lf 532529) (lf 1008923974744850460) (lf 532529) (lf 532529)) (node (lf 68725718556701) (lf 98417028366362) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114833147) (lf 8191147080333092323342) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022454287) (lf 123158389964846) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622761) (lf 9298023798844391161900) (lf 12416622761) (lf 12416622761)) (node (lf 64328745918533) (lf 999895880608145456) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304224751841) (lf 990873288056537108) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1335431) (lf 3440961) (lf 8707655924293503942688) (lf 1335431)) (node (lf 8412526040113556504708) (lf 138553498624124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933327044768) (lf 1144031966519083094) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307900350637) (lf 9445399575458545303564) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 927828394254614662) (lf 3383707) (lf 1044931877553078320) (lf 927828394254614662)) (node (lf 7315234853) (lf 7084324429206577840156) (lf 7315234853) (lf 7315234853)) (node (lf 8043744303020015894674) (lf 666610813599121422) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 8781713105571002810380) (lf 1859795) (lf 1859795))) (node (node (lf 2214797333) (lf 1026927928028200990) (lf 2214797333) (lf 2214797333)) (node (lf 1482931) (lf 9297996769550045495326) (lf 1482931) (lf 1482931)) (node (lf 139103053717661) (lf 135805524607002) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180253) (lf 8191345238716696985614) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122608365592719) (lf 1026919680415924276) (lf 122608365592719) (lf 122608365592719)) (node (lf 137451705688242) (lf 1008905284254859310) (lf 137451705688242) (lf 137451705688242)) (node (lf 1892455) (lf 122057803939908) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 8781695095570539806740) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3260747) (lf 8707854082677108604960) (lf 1155205)) (node (lf 1384489) (lf 1135043458626453624) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 9150621006130030886998) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927727) (lf 8117288045344570212364) (lf 7449927727) (lf 7449927727))) (node (node (lf 82814444134824463330082835) (lf 1026904287253135384) (lf 8707863098672456384560) (lf 82814444134824463330082835)) (node (lf 7449468943) (lf 9150368772665060474908) (lf 7449468943) (lf 7449468943)) (node (lf 1761367) (lf 1112497969141694478) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 738668406630465550) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404369013426501156891) (lf 123158389915688) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 466995) (lf 9150422822457658785832) (lf 466995) (lf 466995)) (node (lf 123710025097375) (lf 1112510064977739808) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304358985967) (lf 792714901499101204) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88521357631641) (lf 1116999922454822970) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362444829) (lf 7896071253637961613364) (lf 4362444829) (lf 4362444829)) (node (lf 9076870067985174806694) (lf 1112518865097424988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277077) (lf 990882084149297178) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3277151) (lf 8560081973902582349860) (lf 13355901063)) (node (lf 128104984289445) (lf 9150422813661565763608) (lf 128104984289445) (lf 128104984289445)) (node (lf 1794253) (lf 1112467182681440268) (lf 1794253) (lf 1794253)) (node (lf 7449976881) (lf 7305703363693911605260) (lf 7449976881) (lf 7449976881))) (node (node (lf 117108525670547) (lf 837755301926486044) (lf 1062970465587003460) (lf 117108525670547)) (node (lf 26941189365801) (lf 9297996768450533867548) (lf 26941189365801) (lf 26941189365801)) (node (lf 189124053729304) (lf 806241100255068180) (lf 189124053729304) (lf 189124053729304)) (node (lf 2023655) (lf 8560009904213916385294) (lf 2023655) (lf 2023655))) (node (node (lf 2214830093) (lf 954870334929666092) (lf 2214830093) (lf 2214830093)) (node (lf 2023615) (lf 7084333445201925619756) (lf 2023615) (lf 2023615)) (node (lf 1153045214564941984) (lf 1112510065246175268) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023841401) (lf 6493992585651732906004) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 303139) (lf 1135014321366990912) (lf 303139) (lf 303139)) (node (lf 4228341807) (lf 7896071256936496496698) (lf 4228341807) (lf 4228341807)) (node (lf 136904835915945) (lf 1071986461069115443) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309861) (lf 122052099473434) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548871) (lf 3408183) (lf 7305649331493499338784) (lf 548871)) (node (lf 95119098552453) (lf 1144030866671910996) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268019740704) (lf 1144037463540351040) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846266603) (lf 9445372553860781031436) (lf 16846266603) (lf 16846266603))) (node (node (lf 774704907278172292) (lf 3252619) (lf 8560289139485441769508) (lf 774704907278172292)) (node (lf 7315267629) (lf 7084306414808068325404) (lf 7315267629) (lf 7315267629)) (node (lf 16040845519) (lf 1112510063635562508) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 8191345237617185357836) (lf 2023669) (lf 2023669))) (node (node (lf 5838725143) (lf 878296495940796446) (lf 9445804943405474496604) (lf 5838725143)) (node (lf 106114751766697) (lf 1144037461124431900) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492372788973043740) (lf 96760446189594) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816747) (lf 9445525677347623534606) (lf 17114816747) (lf 17114816747))) (node (node (lf 52228882915351) (lf 1116999921649516590) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526425) (lf 1026930677746794540) (lf 12953526425) (lf 12953526425)) (node (lf 130307766132963) (lf 1112516663121346608) (lf 130307766132963) (lf 130307766132963)) (node (lf 1157564759124410592) (lf 1071938082557165588) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1597579) (lf 3195205) (lf 990879885126303776) (lf 1597579)) (node (lf 6912548903) (lf 1035953267949748324) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 1117019164847833190) (lf 581699) (lf 581699)) (node (lf 130307497500845) (lf 76970377560076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2214715405) (lf 702645114081869848) (lf 8117459201921619902512) (lf 2214715405)) (node (lf 130304007577741) (lf 8412490002516081475612) (lf 130304007577741) (lf 130304007577741)) (node (lf 7852499029) (lf 78068748337166) (lf 7852499029) (lf 7852499029)) (node (lf 2007157) (lf 5903624714399380570126) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 1144001176099864606) (lf 10268893333) (lf 10268893333)) (node (lf 1482805) (lf 1117015863494377502) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811278492) (lf 140749501890586) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104664527069) (lf 9445723835731228196878) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999903581619609742) (lf 1135014320561684532) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4362559533) (lf 1035937877135769646) (lf 4362559533) (lf 4362559533)) (node (lf 131407277777123) (lf 129754385449028) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260685) (lf 9445804903823055896596) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074117765) (lf 3211609) (lf 8707863089876363362336) (lf 11074117765)) (node (lf 10920940892388331929636) (lf 7084252369413516525592) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7896134315035445444742) (lf 1144050659827368056) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203773485231) (lf 8781370831999322030092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 1135014318682636312) (lf 8781695110963702595632) (lf 1220629)) (node (lf 105015240155279) (lf 7084360458003596869660) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976533143) (lf 1112516660839645198) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549845) (lf 990869989521309710) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143888236565) (lf 1116999921246863400) (lf 18143888236565) (lf 18143888236565)) (node (lf 516135) (lf 123158725460008) (lf 516135) (lf 516135)) (node (lf 9371954918371161194702) (lf 1062947929088426016) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358887615) (lf 1062930883167862804) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123705863954585) (lf 109964048818240) (lf 123705863954585) (lf 123705863954585)) (node (lf 8389042221) (lf 9298023803242437673012) (lf 8389042221) (lf 8389042221)) (node (lf 57731273498665) (lf 1153042462899437660) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195163) (lf 1071946878649925658) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13490266247) (lf 3457381) (lf 891802890871013412) (lf 13490266247)) (node (lf 12416589993) (lf 1008922874964770840) (lf 12416589993) (lf 12416589993)) (node (lf 1794255) (lf 98415686139916) (lf 1794255) (lf 1794255)) (node (lf 8657952817) (lf 8707655913298387664908) (lf 8657952817) (lf 8657952817))) (node (node (lf 117108525703317) (lf 109961632899100) (lf 1062971565098647620) (lf 117108525703317)) (node (lf 3288719401) (lf 9298023790048298139676) (lf 3288719401) (lf 3288719401)) (node (lf 8255152219) (lf 891811142442729492) (lf 8255152219) (lf 8255152219)) (node (lf 141303956283625) (lf 6493992582353198022670) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6241361941) (lf 1035935128222482476) (lf 6241361941) (lf 6241361941)) (node (lf 9076653869361316282518) (lf 7896017206044386557996) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504023779) (lf 1112516662316040228) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808577) (lf 8707601874500905631764) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1351717) (lf 15034024131) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 9298023806540972556346) (lf 8523341871) (lf 8523341871)) (node (lf 128108474212521) (lf 1153057310131617900) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424553) (lf 140746078847002) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 9518817198302440767492) (lf 3178813) (lf 8707601881097975398432) (lf 9518817198302440767492)) (node (lf 99517413499013) (lf 1117010368419266646) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115288670369) (lf 963886881912307796) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315742821) (lf 6493920523659648335884) (lf 7315742821) (lf 7315742821))) (node (node (lf 1171471) (lf 3449251) (lf 8781695104366632828964) (lf 1171471)) (node (lf 368653) (lf 8412471988117571960860) (lf 368653) (lf 368653)) (node (lf 1728595) (lf 1112516660705427468) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 9445723834631716569100) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 878304192522305566) (lf 8781713156148537688168) (lf 14429659287)) (node (lf 105564995961004) (lf 9371972895929856196636) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709890977949) (lf 16576446490) (lf 123709890977949) (lf 123709890977949)) (node (lf 9372081034554964132026) (lf 1044913185855406094) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86441664369572614550798358) (lf 864790093830291508) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622809) (lf 1008923975818592300) (lf 16711622809) (lf 16711622809)) (node (lf 130307766132901) (lf 1071955129416925232) (lf 130307766132901) (lf 130307766132901)) (node (lf 1157563659344150720) (lf 8191345242015231868948) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1071944679626932256) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 1135032459752079460) (lf 11342766215) (lf 11342766215)) (node (lf 1459221260487139394) (lf 9298122900026426048596) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1067481769849749676) (lf 1044912086343434252) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 270351) (lf 878296495538143256) (lf 8781541988576371720240) (lf 270351)) (node (lf 1062946280693858444) (lf 6641611578635998052380) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330785941) (lf 1112477078420455438) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131061) (lf 7305577264003856629774) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393365) (lf 878300894658461736) (lf 12416393365) (lf 12416393365)) (node (lf 93091568007182266614972436) (lf 8486276985408123666472) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825364418591) (lf 792721498770374688) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153060609606910172) (lf 8707908115977032499214) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 2214846493) (lf 109964250529850) (lf 2214846493) (lf 2214846493)) (node (lf 3959857181) (lf 7084387492795500675124) (lf 3959857181) (lf 3959857181)) (node (lf 128108608413863) (lf 135805658841156) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211535) (lf 891800691847462938) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4765048839) (lf 3195229) (lf 9445777888822361391136) (lf 4765048839)) (node (lf 97318121824421) (lf 6862963498122637312024) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638012103) (lf 135799215906830) (lf 15638012103) (lf 15638012103)) (node (lf 1144045712696983726) (lf 7305649320498383061004) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83417800140907063963435012) (lf 756690508633669660) (lf 9445804919216218685488) (lf 83417800140907063963435012)) (node (lf 131404458745999) (lf 9150395794262824747036) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553853078) (lf 1152999578522771470) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443416757) (lf 1071934784021938190) (lf 16443416757) (lf 16443416757))) (node (node (lf 15944730714125) (lf 810742500255236140) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515687) (lf 1008922876038512680) (lf 1515687) (lf 1515687)) (node (lf 9371954918370892693662) (lf 1112519960582537248) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140204578693311) (lf 6493974571253223391252) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 123708011454621) (lf 123158188351552) (lf 123708011454621) (lf 123708011454621)) (node (lf 11658900736126495391788) (lf 1008922876843819060) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 8121032805) (lf 1062971569863491678) (lf 8121032805) (lf 8121032805)) (node (lf 3326235) (lf 990888681219162138) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13490266265) (lf 3539303) (lf 1071946878650187812) (lf 13490266265)) (node (lf 8560118009301034123428) (lf 6346391615862070296604) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925315) (lf 806232303625043980) (lf 1925315) (lf 1925315)) (node (lf 7315726385) (lf 990868890010025996) (lf 7315726385) (lf 7315726385))) (node (node (lf 6641530511650192507012) (lf 963856091493089308) (lf 1071984262045827140) (lf 6641530511650192507012)) (node (lf 35737416605737) (lf 1035937875927810076) (lf 35737416605737) (lf 35737416605737)) (node (lf 8255135771) (lf 1112516661242298388) (lf 8255135771) (lf 8255135771)) (node (lf 1153058410315284664) (lf 8191093037137563779086) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682637) (lf 1135014320024813612) (lf 121506840682637) (lf 121506840682637)) (node (lf 3825639449) (lf 9297969755648862617644) (lf 3825639449) (lf 3825639449)) (node (lf 15772442787) (lf 1071955128611618852) (lf 15772442787) (lf 15772442787)) (node (lf 8658067521) (lf 7305703368091958116372) (lf 8658067521) (lf 8658067521))) (node (node (lf 55528894341157) (lf 126457260564582) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 1117015865373425722) (lf 12953575583) (lf 12953575583)) (node (lf 9150634525732254580904) (lf 5460875833932270125068) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195179) (lf 1062970465587003418) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3326269) (lf 7305703374689027883040) (lf 1335429)) (node (lf 6641602578041397330052) (lf 125359359549540) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 869299194036617376) (lf 1144030867007455316) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7315693613) (lf 8191020978444014092300) (lf 7315693613) (lf 7315693613))) (node (node (lf 1215997190170861574) (lf 3219847) (lf 9445804912619148918820) (lf 1215997190170861574)) (node (lf 59926672416805) (lf 9371702679952213475356) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 1071955127001006092) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 9445732841830971326476) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 963877533244899358) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 9372080982320913285148) (lf 434227) (lf 434227)) (node (lf 139103322218709) (lf 135804584968218) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389501021) (lf 8117459183229922230286) (lf 8389501021) (lf 8389501021))) (node (node (lf 105014166282383) (lf 954870335466537012) (lf 105014166282383) (lf 105014166282383)) (node (lf 483355) (lf 1144037462198173740) (lf 483355) (lf 483355)) (node (lf 1062977070778040484) (lf 108863664209988) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3293443) (lf 9445723839029763080212) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 8707755003485306273824) (lf 4630618117)) (node (lf 11745419399) (lf 1117019164512288870) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 9298276022413756923988) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 6051252709085342334988) (lf 1957999) (lf 1957999))) (node (node (lf 401441) (lf 954870333587488792) (lf 8707854091473201627184) (lf 401441)) (node (lf 1433647) (lf 7895990175650529263644) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 806241099852414990) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852564565) (lf 8707529813608332689422) (lf 7852564565) (lf 7852564565))) (node (node (lf 50029859659795) (lf 954855485616971816) (lf 50029859659795) (lf 50029859659795)) (node (lf 1098979476296319140) (lf 8412499016312405999656) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025195735) (lf 98417028661280) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457138711704186634747998) (lf 9445795893325266255886) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 2214830105) (lf 1026922978950807610) (lf 2214830105) (lf 2214830105)) (node (lf 8389091357) (lf 8412553066105004310580) (lf 8389091357) (lf 8389091357)) (node (lf 9076870068535266394310) (lf 1062958375723958342) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440913) (lf 1062937480237678618) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1630343) (lf 3342685) (lf 792723698934480932) (lf 1630343)) (node (lf 128104984289447) (lf 7896017195049270280216) (lf 128104984289447) (lf 128104984289447)) (node (lf 876635) (lf 135805658841139) (lf 876635) (lf 876635)) (node (lf 9372022478413690945710) (lf 8707601870102859120652) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 83418980840616371656237060) (lf 783712106397941788) (lf 1071965570347876420) (lf 83418980840616371656237060)) (node (lf 1071961176731410574) (lf 900822190524940316) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120885273) (lf 135799618355220) (lf 8120885273) (lf 8120885273)) (node (lf 974951) (lf 720654010268516366) (lf 974951) (lf 974951))) (node (node (lf 51129237069837) (lf 864785695783780396) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466535) (lf 1135030262674980904) (lf 1466535) (lf 1466535)) (node (lf 141302345490593) (lf 98417297096740) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881521099733975230) (lf 8191075026037589147668) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1008911880453079196) (lf 1035935129564659776) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592315) (lf 1026943872423198772) (lf 4362592315) (lf 4362592315)) (node (lf 136904835916005) (lf 1112518865902731368) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178785) (lf 1071953475719790618) (lf 3178785) (lf 3178785)))) (node (node (node (lf 900812294652477572) (lf 3285391) (lf 8560181053094384680996) (lf 900812294652477572)) (node (lf 1342104577880981538) (lf 7822131141761518780444) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8634058124478226382986) (lf 1112479277309526028) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1056873) (lf 1071933684510654476) (lf 1056873) (lf 1056873))) (node (node (lf 7822230220957683957892) (lf 1026906486276390940) (lf 8707854103567829532742) (lf 7822230220957683957892)) (node (lf 401453) (lf 1008922875233206300) (lf 401453) (lf 401453)) (node (lf 14967070931) (lf 1112518860265586708) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 9445471634152094990350) (lf 8523849851) (lf 8523849851))) (node (node (lf 120957017759884) (lf 878307492130979886) (lf 120957017759884) (lf 120957017759884)) (node (lf 8120705081) (lf 9297996777246626889772) (lf 8120705081) (lf 8120705081)) (node (lf 55531981545509) (lf 891811144321777712) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304359002305) (lf 8707655917696434176020) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88255274414894044227608580) (lf 139651400097918) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325179) (lf 9150620990736868098106) (lf 17114325179) (lf 17114325179)) (node (lf 7449976939) (lf 6493893502061884063756) (lf 7449976939) (lf 7449976939)) (node (lf 3326251) (lf 1071978764487606298) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 1153052355081388058) (lf 286725)) (node (lf 125905692565667) (lf 1035944475614822484) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362477601) (lf 9298122889031309770816) (lf 4362477601) (lf 4362477601)) (node (lf 1007723) (lf 8559928838321111941132) (lf 1007723) (lf 1007723))) (node (node (lf 1155085) (lf 3391859) (lf 8707854084876131860516) (lf 1155085)) (node (lf 3288703013) (lf 6346436651858344083484) (lf 3288703013) (lf 3288703013)) (node (lf 14966972615) (lf 891811141905858572) (lf 14966972615) (lf 14966972615)) (node (lf 1007733) (lf 8707754992490189996044) (lf 1007733) (lf 1007733))) (node (node (lf 2080563219) (lf 1135014318951071772) (lf 8707908158857985982556) (lf 2080563219)) (node (lf 97318524526761) (lf 1026943870812586012) (lf 97318524526761) (lf 97318524526761)) (node (lf 1567320846287716436) (lf 135800423710746) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980599019) (lf 8560081961807954444302) (lf 16980599019) (lf 16980599019))) (node (node (lf 52229017165851) (lf 1026916381881040942) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622745) (lf 954873083708735532) (lf 12416622745) (lf 12416622745)) (node (lf 59930162274341) (lf 999897535378866224) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224751809) (lf 999880487445495828) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597575) (lf 3522881) (lf 8781442900588476366880) (lf 1597575)) (node (lf 8412526040113757855876) (lf 138553499082876) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027619828400288) (lf 125359359590500) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 139104127639725) (lf 720652908340920332) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927837190347636870) (lf 3441023) (lf 1062946276330995760) (lf 927837190347636870)) (node (lf 7315234829) (lf 900814493943431196) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 806225706689396750) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 9445795892225754628108) (lf 1859763) (lf 1859763))) (node (node (lf 3825410069) (lf 1035935127282958366) (lf 3825410069) (lf 3825410069)) (node (lf 1532083) (lf 1035937876062027806) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811344076) (lf 130849266098202) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719085) (lf 8560280120191559106574) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 855771900802154638) (lf 1026927929504596020) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 137451705688242) (lf 1008908582789791790) (lf 137451705688242) (lf 137451705688242)) (node (lf 61029942616135) (lf 135804584968260) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178765) (lf 9445777882225291624468) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1220741) (lf 3293515) (lf 8781641058972081029152) (lf 1220741)) (node (lf 57727649128485) (lf 1144050657881211000) (lf 57727649128485) (lf 57727649128485)) (node (lf 127008023060679) (lf 1135032465456332900) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735087) (lf 8191075021639542636556) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 1026927927625547800) (lf 8781650074967428808752) (lf 10134659219)) (node (lf 91277957943850287122137102) (lf 9297942725255005323292) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6376054855) (lf 990890333842407438) (lf 6376054855) (lf 6376054855)) (node (lf 16712114389) (lf 792711602964217870) (lf 16712114389) (lf 16712114389))) (node (node (lf 10404369013426366930962) (lf 1026913083346157608) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 466983) (lf 9297996775047603634216) (lf 466983) (lf 466983)) (node (lf 140202833862815) (lf 1044923081459916832) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358985951) (lf 81368424071188) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 106113677910173) (lf 1135009370007896122) (lf 106113677910173) (lf 106113677910173)) (node (lf 8389140525) (lf 1008911881727377460) (lf 8389140525) (lf 8389140525)) (node (lf 1908841) (lf 1071977664975962163) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 999889283538255898) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 8707655926492527198244) (lf 13356032135)) (node (lf 12416524453) (lf 9371783742546483036184) (lf 12416524453) (lf 12416524453)) (node (lf 1925325) (lf 806225706555179020) (lf 1925325) (lf 1925325)) (node (lf 8657952873) (lf 8117360102938608271372) (lf 8657952873) (lf 8657952873))) (node (node (lf 117110136283283) (lf 878304192388087836) (lf 1071977664975962180) (lf 117110136283283)) (node (lf 35737416622125) (lf 900825489059872796) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794139) (lf 1112485874916261908) (lf 1794139) (lf 1794139)) (node (lf 2023639) (lf 8707583856803861233678) (lf 2023639) (lf 2023639))) (node (node (lf 6241394717) (lf 123158389948460) (lf 6241394717) (lf 6241394717)) (node (lf 1368215) (lf 1008901985585709100) (lf 1368215) (lf 1368215)) (node (lf 140752589668512) (lf 999897534573559844) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658083965) (lf 738671707312914452) (lf 8658083965) (lf 8658083965))) (node (node (lf 11208532131) (lf 1144021520621748288) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 1008911882130030650) (lf 4228341791) (lf 4228341791)) (node (lf 128108608430249) (lf 1071986465699643500) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326245) (lf 127550328700954) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286739) (lf 3424567) (lf 8117306070738196004896) (lf 286739)) (node (lf 125905692598437) (lf 123159665205334) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691323553) (lf 9298276011418640646208) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040943843) (lf 666609712409772044) (lf 16040943843) (lf 16040943843))) (node (node (lf 918820095354028164) (lf 3375481) (lf 8707863092075386617892) (lf 918820095354028164)) (node (lf 368677) (lf 900812294920142876) (lf 368677) (lf 368677)) (node (lf 14966972559) (lf 999897532962947084) (lf 14966972559) (lf 14966972559)) (node (lf 2056437) (lf 8560280119092047478796) (lf 2056437) (lf 2056437))) (node (node (lf 10268893331) (lf 878297595452440606) (lf 8707908159957497610334) (lf 10268893331)) (node (lf 864788446912544936) (lf 8486529180390187106332) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1567320846287667228) (lf 98418102239258) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 17114816731) (lf 891790796243107854) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882915343) (lf 1135014320159031342) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711688377) (lf 1035937877001551916) (lf 16711688377) (lf 16711688377)) (node (lf 128108474425509) (lf 1062947930162167856) (lf 128108474425509) (lf 128108474425509)) (node (lf 1157564759124410560) (lf 1153002877057794068) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1335443) (lf 3227973) (lf 999887084515262496) (lf 1335443)) (node (lf 6912598055) (lf 1035953271707844708) (lf 6912598055) (lf 6912598055)) (node (lf 1630403) (lf 1144040762612105318) (lf 1630403) (lf 1630403)) (node (lf 139104127393965) (lf 891789696731136012) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3288457229) (lf 878287699444989976) (lf 8191246178216592326704) (lf 3288457229)) (node (lf 130303739076749) (lf 9150359765465805717532) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820693) (lf 98415820357646) (lf 6241820693) (lf 6241820693)) (node (lf 8389599349) (lf 6051198666989325418510) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780631) (lf 1144021518340046878) (lf 10805780631) (lf 10805780631)) (node (lf 3825639461) (lf 1135030262003892254) (lf 3825639461) (lf 3825639461)) (node (lf 9298154428528259072156) (lf 738678303241830432) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345131228) (lf 8560289127390813863950) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140627843072142) (lf 1144021519816441908) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362559517) (lf 9298113871936450363438) (lf 4362559517) (lf 4362559517)) (node (lf 128108608643271) (lf 135805524607044) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293453) (lf 738678302235164698) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3227993) (lf 8781650066171335786528) (lf 11074183301)) (node (lf 10920940896786378440740) (lf 7822122132363240767512) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8486430125394151096454) (lf 9150621013826612281444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773452463) (lf 9445453618654073847820) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 1144021517937393688) (lf 9445777897618454413360) (lf 29139004497941)) (node (lf 131404458762415) (lf 900818891990007836) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108007568553951430) (lf 1062947927880466446) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549813) (lf 999877188910268430) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888236557) (lf 1135014319756378152) (lf 18143888236557) (lf 18143888236557)) (node (lf 93696104730989123072213014) (lf 1026930677478359080) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8265145767599913156766) (lf 1112518861070893088) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358756543) (lf 1071938082556821524) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123708011454623) (lf 109964250579008) (lf 123708011454623) (lf 123708011454623)) (node (lf 8389042205) (lf 954873084245606452) (lf 8389042205) (lf 8389042205)) (node (lf 8121032807) (lf 1153057309057876060) (lf 8121032807) (lf 8121032807)) (node (lf 3244315) (lf 1153011673150554138) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11342651525) (lf 3359079) (lf 990882084149559332) (lf 11342651525)) (node (lf 128105521225897) (lf 1008923974476415000) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925327) (lf 76973800112140) (lf 1925327) (lf 1925327)) (node (lf 909361) (lf 8781442889593360089100) (lf 909361) (lf 909361))) (node (node (lf 99516071190661) (lf 109964250284060) (lf 1071978764487606340) (lf 99516071190661)) (node (lf 4362477615) (lf 954873082634993692) (lf 4362477615) (lf 4362477615)) (node (lf 6241869851) (lf 990890334245060628) (lf 6241869851) (lf 6241869851)) (node (lf 141303956185273) (lf 738668408778031118) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6241361933) (lf 1116987274916986924) (lf 6241361933) (lf 6241361933)) (node (lf 1515577) (lf 1008905284120641580) (lf 1515577) (lf 1515577)) (node (lf 15369789603) (lf 1062947929356861476) (lf 15369789603) (lf 15369789603)) (node (lf 8658083905) (lf 8781388850795878055956) (lf 8658083905) (lf 8658083905))) (node (node (lf 29140078370853) (lf 125357748478052) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 123158725607482) (lf 8523341855) (lf 8523341855)) (node (lf 136904835670185) (lf 1153052355081388083) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457321) (lf 1153030364848504858) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3244349) (lf 8781388857392947822624) (lf 1106053)) (node (lf 125906229502117) (lf 1135024766928781398) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 1026937276695609428) (lf 141300197695665) (lf 141300197695665)) (node (lf 8389501035) (lf 666609715228344332) (lf 8389501035) (lf 8389501035))) (node (node (lf 3154239495) (lf 3473785) (lf 9445777891021384646692) (lf 3154239495)) (node (lf 892973) (lf 8486258964412544385052) (lf 892973) (lf 892973)) (node (lf 5839151123) (lf 1062947927746248716) (lf 5839151123) (lf 5839151123)) (node (lf 2056439) (lf 8560289126291302236172) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 878307491057238046) (lf 9445795942803289505896) (lf 10671546515)) (node (lf 105564995961000) (lf 9150620974244193681436) (lf 105564995961000) (lf 105564995961000)) (node (lf 139103053766869) (lf 108863664209946) (lf 139103053766869) (lf 139103053766869)) (node (lf 2072701) (lf 1062927584633323534) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550765582) (lf 878307492533633076) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9150449853405299277976) (lf 8412679162496524402732) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134705812644005) (lf 1112519961656279088) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162371) (lf 8560280123490093989908) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3162439) (lf 1153009474127560736) (lf 1089541)) (node (lf 15503532199) (lf 1135032463510175844) (lf 15503532199) (lf 15503532199)) (node (lf 1459212463387459588) (lf 1026943874570682452) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1135037413930401964) (lf 1062926485121351692) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 401423) (lf 878297595049787416) (lf 9445624775231123537968) (lf 401423)) (node (lf 129754184654988) (lf 6862972507520915324956) (lf 129754184654988) (lf 129754184654988)) (node (lf 134705007206549) (lf 738668407637180430) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566565) (lf 8117234003248553295886) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416458905) (lf 878304193193394216) (lf 12416458905) (lf 12416458905)) (node (lf 101716973625493) (lf 9150359772062875484200) (lf 101716973625493) (lf 101716973625493)) (node (lf 1576329145188302934) (lf 806241101060374560) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 1139548161054703836) (lf 8781695092272004923406) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214846489) (lf 954870335869190202) (lf 2214846489) (lf 2214846489)) (node (lf 8389091381) (lf 7822257255745224917044) (lf 8389091381) (lf 8389091381)) (node (lf 131407143526599) (lf 140754065293380) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293455) (lf 990879885126008858) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1171591) (lf 3244381) (lf 8781713116566119088160) (lf 1171591)) (node (lf 11342766245) (lf 8412490000317058220056) (lf 11342766245) (lf 11342766245)) (node (lf 15570903238) (lf 16576307226) (lf 15570903238) (lf 15570903238)) (node (lf 1076488969238724782) (lf 8117306059743079727116) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83418980732527781374738436) (lf 878294296783290396) (lf 990900775847247940) (lf 83418980732527781374738436)) (node (lf 855780697969049742) (lf 9297969746852769595420) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 9076798001593970114710) (lf 1153057303823384590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040562678857908) (lf 1152999578522566670) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1946378261) (lf 878300894926897196) (lf 1946378261) (lf 1946378261)) (node (lf 1515671) (lf 9298113868637915480104) (lf 1515671) (lf 1515671)) (node (lf 9371950412022486253726) (lf 1153009474127421472) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140203773386943) (lf 720657308803399700) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454617) (lf 123158390112320) (lf 123708011454617) (lf 123708011454617)) (node (lf 11658900736126495326236) (lf 8412670159695316156468) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 7047258153) (lf 1112518865231642718) (lf 7047258153) (lf 7047258153)) (node (lf 3359007) (lf 999895880608120858) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92369178378372) (lf 3178861) (lf 1153011673150816292) (lf 92369178378372)) (node (lf 3959808045) (lf 6420178592157042720796) (lf 3959808045) (lf 3959808045)) (node (lf 1925339) (lf 720652914179440652) (lf 1925339) (lf 1925339)) (node (lf 1056877) (lf 999876089398984716) (lf 1056877) (lf 1056877))) (node (node (lf 7822122132367603810436) (lf 963877533110681628) (lf 1153049056546455620) (lf 7822122132367603810436)) (node (lf 3288703017) (lf 1117002669220626460) (lf 3288703017) (lf 3288703017)) (node (lf 14967087323) (lf 1062930883168067604) (lf 14967087323) (lf 14967087323)) (node (lf 1121531563521933496) (lf 8560027918612425900046) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506572181645) (lf 1144021519279570988) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120639541) (lf 7084387488397454164012) (lf 8120639541) (lf 8120639541)) (node (lf 8634112179769926238370) (lf 1112519960850972708) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8658034753) (lf 8117360107336654782484) (lf 8658034753) (lf 8658034753))) (node (node (lf 88253503491431971867082756) (lf 136352864755832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 1135030263882940474) (lf 17114341567) (lf 17114341567)) (node (lf 1117020816129196200) (lf 639588114645499916) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3244331) (lf 1071977664975962138) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 8117360113933724549152) (lf 1597573)) (node (lf 8412526040113757855906) (lf 126458871177318) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231119024) (lf 1026938376207237206) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8389500973) (lf 8559955859918876213260) (lf 8389500973) (lf 8389500973))) (node (node (lf 113811198697607) (lf 3391869) (lf 891809487940780080) (lf 113811198697607)) (node (lf 3288702989) (lf 6420241642551826022428) (lf 3288702989) (lf 3288702989)) (node (lf 14698602707) (lf 1112519959240359948) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 8707908114877520871436) (lf 2056419) (lf 2056419))) (node (node (lf 14429642887) (lf 123155906650142) (lf 14429642887) (lf 14429642887)) (node (lf 483379) (lf 6862963501421172195358) (lf 483379) (lf 483379)) (node (lf 123709890928797) (lf 127555362160666) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419804) (lf 8560181040999756775438) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122606352326799) (lf 963877534721294388) (lf 122606352326799) (lf 122606352326799)) (node (lf 1007675) (lf 9150611975841031946284) (lf 1007675) (lf 1007675)) (node (lf 1099005867797004452) (lf 135802974158916) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3318163) (lf 8560289130689348747284) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 8781541979780278698016) (lf 2483200005)) (node (lf 15503581351) (lf 1135033563021803622) (lf 15503581351) (lf 15503581351)) (node (lf 1468229559387742274) (lf 9372081013107238862932) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7449960551) (lf 6493974566855176880140) (lf 7449960551) (lf 7449960551))) (node (node (lf 1225005489071439884) (lf 963877532842246168) (lf 8781641067768174051376) (lf 1225005489071439884)) (node (lf 3288719375) (lf 1008901984511967260) (lf 3288719375) (lf 3288719375)) (node (lf 134154714497172) (lf 1112485874513608718) (lf 134154714497172) (lf 134154714497172)) (node (lf 7852564533) (lf 8781316789903305113614) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738707987) (lf 954870334661230632) (lf 50031738707987) (lf 50031738707987)) (node (lf 1098979476296319124) (lf 1008908582387138600) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123710025195679) (lf 135800424005664) (lf 123710025195679) (lf 123710025195679)) (node (lf 115457138711704186634747966) (lf 9445804900524521013262) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4362346525) (lf 1026927929907249210) (lf 4362346525) (lf 4362346525)) (node (lf 4362510381) (lf 9150422829054728552500) (lf 4362510381) (lf 4362510381)) (node (lf 9076870068535266394278) (lf 1071965574978715718) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391763) (lf 1071944679626637338) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10134610055) (lf 3162463) (lf 7305703376888051138596) (lf 10134610055)) (node (lf 15637749927) (lf 9150395792063801491480) (lf 15637749927) (lf 15637749927)) (node (lf 181426532859970) (lf 639588116323221516) (lf 181426532859970) (lf 181426532859970)) (node (lf 7449976937) (lf 8781388846397831544844) (lf 7449976937) (lf 7449976937))) (node (node (lf 86321931657363) (lf 878297595318222876) (lf 1153030364848504900) (lf 86321931657363)) (node (lf 8781505959783715618958) (lf 1008908581581832220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120868889) (lf 720657307662549012) (lf 8120868889) (lf 8120868889)) (node (lf 974935) (lf 7305631307199385174030) (lf 974935) (lf 974935))) (node (node (lf 6241361947) (lf 878307491996762156) (lf 6241361947) (lf 6241361947)) (node (lf 1466519) (lf 8486529186987256873000) (lf 1466519) (lf 1466519)) (node (lf 141302345474209) (lf 135800692441124) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881518900173848766) (lf 8560009907512451268628) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1008911880453079192) (lf 1116998270033264704) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592303) (lf 1135030263480287284) (lf 4362592303) (lf 4362592303)) (node (lf 128108608659657) (lf 1071984262045827123) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277089) (lf 1153018270220419098) (lf 3277089) (lf 3277089)))) (node (node (node (lf 109962438312070) (lf 3441009) (lf 8707755005684329529380) (lf 109962438312070)) (node (lf 1342130966160048162) (lf 7895918118056491204636) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 15906611405) (lf 806241099718197260) (lf 15906611405) (lf 15906611405)) (node (lf 8657903665) (lf 1152998479011282956) (lf 8657903665) (lf 8657903665))) (node (node (lf 7822230220957885309060) (lf 1035935127148740636) (lf 9445723866517553774662) (lf 7822230220957885309060)) (node (lf 4362477609) (lf 8412670146501176623132) (lf 4362477609) (lf 4362477609)) (node (lf 16846151899) (lf 1071938082557026324) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 792711604306575374) (lf 8389615675) (lf 8389615675))) (node (node (lf 120956816359564) (lf 109964250431534) (lf 120956816359564) (lf 120956816359564)) (node (lf 3825541145) (lf 1008911881190506540) (lf 3825541145) (lf 3825541145)) (node (lf 59930430971973) (lf 1112497971423395888) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358969569) (lf 8781442893991406600212) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 95119098552483) (lf 123159530528852) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819226783) (lf 9298194943326812946490) (lf 12819226783) (lf 12819226783)) (node (lf 8255283307) (lf 639588117464072204) (lf 8255283307) (lf 8255283307)) (node (lf 3359023) (lf 1062977062656868378) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155655) (lf 3473717) (lf 6493992592248802672672) (lf 155655)) (node (lf 125906229436579) (lf 1117009268907638868) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575985) (lf 1117015865776078912) (lf 8657575985) (lf 8657575985)) (node (lf 16040960235) (lf 8707502790911056789516) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020136461) (lf 3424627) (lf 8781641061171104284708) (lf 3020136461)) (node (lf 401453) (lf 6420223628153316507676) (lf 401453) (lf 401453)) (node (lf 16040714439) (lf 1112497969007476748) (lf 16040714439) (lf 16040714439)) (node (lf 1007715) (lf 8781541968785162420236) (lf 1007715) (lf 1007715))) (node (node (lf 5838659603) (lf 1144000076588236828) (lf 9445777921807710224476) (lf 5838659603)) (node (lf 106114751783085) (lf 1117015863360159772) (lf 106114751783085) (lf 106114751783085)) (node (lf 1567303803656110108) (lf 98417296834586) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16980599003) (lf 8707655914397899292686) (lf 16980599003) (lf 16980599003))) (node (node (lf 52229017165847) (lf 1026927929101942830) (lf 52229017165847) (lf 52229017165847)) (node (lf 16711622837) (lf 963880282963492908) (lf 16711622837) (lf 16711622837)) (node (lf 64328208785445) (lf 1112511165563125808) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304224555201) (lf 1044916484390289428) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1204363) (lf 3547567) (lf 9445525687243228184608) (lf 1204363)) (node (lf 1368103) (lf 139653010251902) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 1035953272043389028) (lf 1597507) (lf 1597507)) (node (lf 139104127590605) (lf 738667307118837772) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 927837191354310794) (lf 3473791) (lf 1071953475719954480) (lf 927837191354310794)) (node (lf 97318390243469) (lf 7822194192156302082076) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241820755) (lf 666610818162524174) (lf 6241820755) (lf 6241820755)) (node (lf 1728691) (lf 9445804899425009385484) (lf 1728691) (lf 1728691))) (node (node (lf 10330428900450345598996) (lf 1116999920575774750) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466531) (lf 1008922875367424030) (lf 1466531) (lf 1466531)) (node (lf 8265136760400524181660) (lf 130853897093146) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224719069) (lf 8707854072781503954958) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999887088878010510) (lf 1035935128759353396) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 16778748082) (lf 1008911881324724270) (lf 16778748082) (lf 16778748082)) (node (lf 108203214782563847118798886) (lf 127555362160708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195149) (lf 8781713109969049321492) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3342667) (lf 9445723845626832846880) (lf 1351813)) (node (lf 10920724719606218145828) (lf 1144052856904466556) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 127007083520135) (lf 1135033564967960678) (lf 127007083520135) (lf 127007083520135)) (node (lf 69826438291503) (lf 8560009903114404757516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161191059) (lf 1035935126880305176) (lf 9445732861622180626480) (lf 14161191059)) (node (lf 97318524477583) (lf 9371729701549977747484) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631495) (lf 1044913185855266830) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 78069889187854) (lf 16712114357) (lf 16712114357))) (node (node (lf 10404369013426501148690) (lf 1026927928699289640) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 516147) (lf 7822284270745919422504) (lf 516147) (lf 516147)) (node (lf 122610245099679) (lf 1044933530578911264) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358985919) (lf 990873288056193044) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 123705863954589) (lf 1135014320964337722) (lf 123705863954589) (lf 123705863954589)) (node (lf 8389140509) (lf 8412580087702768582708) (lf 8389140509) (lf 8389140509)) (node (lf 7047274597) (lf 1071977669606621276) (lf 7047274597) (lf 7047274597)) (node (lf 3424537) (lf 1044925280483049498) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11342651527) (lf 3342687) (lf 8781442902787499622436) (lf 11342651527)) (node (lf 128105521160357) (lf 8412580072309605793816) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679499) (lf 1112470481216372748) (lf 1679499) (lf 1679499)) (node (lf 909417) (lf 8191147079233580695564) (lf 909417) (lf 909417))) (node (node (lf 86321931657349) (lf 864776899690758172) (lf 1153042459476590660) (lf 86321931657349)) (node (lf 3288719405) (lf 7822284264148849655836) (lf 3288719405) (lf 3288719405)) (node (lf 6376104027) (lf 98416223354900) (lf 6376104027) (lf 6376104027)) (node (lf 2039929) (lf 8781370833098833657870) (lf 2039929) (lf 2039929))) (node (node (lf 1946329101) (lf 1026915282369413164) (lf 1946329101) (lf 1946329101)) (node (lf 2023591) (lf 6862999537914772619308) (lf 2023591) (lf 2023591)) (node (lf 140752589652128) (lf 1112511164757819428) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023841345) (lf 8117306064141126238228) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15235063971) (lf 116561655005251) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 8412580091001303466042) (lf 8523341883) (lf 8523341883)) (node (lf 136904835899593) (lf 1112519965682810988) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375401) (lf 129749620391962) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 548883) (lf 3473719) (lf 8191093047033168429088) (lf 548883)) (node (lf 125906229469349) (lf 1026938372113596502) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744817) (lf 9372062987713613070400) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846282987) (lf 5903624713299868942348) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891447050372) (lf 3408249) (lf 8781650068370359042084) (lf 918828891447050372)) (node (lf 3020201997) (lf 7822176177757792567324) (lf 3020201997) (lf 3020201997)) (node (lf 16040714383) (lf 1112511163147206668) (lf 16040714383) (lf 16040714383)) (node (lf 2007267) (lf 8707854071681992327180) (lf 2007267) (lf 2007267))) (node (node (lf 10671562903) (lf 878300893987373086) (lf 8781713150650979549278) (lf 10671562903)) (node (lf 864788446912544936) (lf 9150611967044938924060) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709890978005) (lf 135801497583642) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816699) (lf 990869989521653774) (lf 17114816699) (lf 17114816699))) (node (node (lf 52231030431759) (lf 1144021519413788718) (lf 52231030431759) (lf 52231030431759)) (node (lf 12416524441) (lf 1117002670294368300) (lf 12416524441) (lf 12416524441)) (node (lf 130307497681061) (lf 1112518862144634928) (lf 130307497681061) (lf 130307497681061)) (node (lf 1157564759124213952) (lf 8707754996888236507156) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1597587) (lf 3260741) (lf 1044923081460056096) (lf 1597587)) (node (lf 11342766243) (lf 1117018061242564708) (lf 11342766243) (lf 11342766243)) (node (lf 1728707) (lf 1008923978502946900) (lf 1728707) (lf 1728707)) (node (lf 1135037413930598604) (lf 990868890009681932) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 122893) (lf 878288798956634136) (lf 8560181059691454447664) (lf 122893)) (node (lf 96768634421388) (lf 9297933718055750565916) (lf 96768634421388) (lf 96768634421388)) (node (lf 5704818709) (lf 720654009127665678) (lf 5704818709) (lf 5704818709)) (node (lf 8121131109) (lf 6493920524759159963662) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780629) (lf 878296496611885096) (lf 10805780629) (lf 10805780629)) (node (lf 3557072917) (lf 1144037461258649630) (lf 3557072917) (lf 3557072917)) (node (lf 9298167940976408625308) (lf 806234503990509600) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153060609606975724) (lf 8707863079980758712334) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 999903581552427150) (lf 864793392365174842) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389140539) (lf 1135030263077634094) (lf 8389140539) (lf 8389140539)) (node (lf 131407277777095) (lf 130849266237491) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326221) (lf 792721498568917018) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3277145) (lf 8707908125872637149216) (lf 1105927)) (node (lf 10920940896786848227366) (lf 1008892088638734360) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8486466154191170060422) (lf 9298276031209849946212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773255855) (lf 6493992581253686394892) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46732801155093) (lf 711654512359882780) (lf 8781713125362212110384) (lf 46732801155093)) (node (lf 131403519221903) (lf 7822230220953321111580) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108007568553951382) (lf 1112518859862933518) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547861) (lf 1044913185855062030) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214830107) (lf 1144021519011135528) (lf 2214830107) (lf 2214830107)) (node (lf 1515699) (lf 1035937876733116456) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161194654) (lf 1071944679626792992) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 140204578824415) (lf 1153002877057450004) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 106113677893785) (lf 954870336271843392) (lf 106113677893785) (lf 106113677893785)) (node (lf 8388976669) (lf 123158725558324) (lf 8388976669) (lf 8388976669)) (node (lf 7047274537) (lf 1044957171353976926) (lf 7047274537) (lf 7047274537)) (node (lf 3277083) (lf 96761587040282) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13490135173) (lf 3408231) (lf 1044925280483311652) (lf 13490135173)) (node (lf 15637815465) (lf 1117015863091724312) (lf 15637815465) (lf 15637815465)) (node (lf 1695883) (lf 135799081484300) (lf 1695883) (lf 1695883)) (node (lf 8657936489) (lf 9445525676248111906828) (lf 8657936489) (lf 8657936489))) (node (node (lf 117110136316053) (lf 954848892238331932) (lf 1153043558988234820) (lf 117110136316053)) (node (lf 4362477615) (lf 123158725361692) (lf 4362477615) (lf 4362477615)) (node (lf 6376087579) (lf 999897533499818004) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284712) (lf 7305649321597894688782) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521223348365) (lf 1116999921515298860) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543157) (lf 8412526040109193527340) (lf 4362543157) (lf 4362543157)) (node (lf 15772475619) (lf 1112518861339328548) (lf 15772475619) (lf 15772475619)) (node (lf 8658067577) (lf 9445471637450629873684) (lf 8658067577) (lf 8658067577))) (node (node (lf 55528357437477) (lf 125357748936804) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 1117002671233892410) (lf 12953575611) (lf 12953575611)) (node (lf 1117020816129425576) (lf 1153052358504087662) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522857) (lf 999920069864292378) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 9445471644047699640352) (lf 1138821)) (node (lf 125905692565637) (lf 1144031966183538774) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197695649) (lf 1035944475950366804) (lf 141300197695649) (lf 141300197695649)) (node (lf 68726792478821) (lf 7305577262904345001996) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 3154370575) (lf 3539321) (lf 8781713118765142343716) (lf 3154370575)) (node (lf 7315234829) (lf 9150341751067296202780) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 1112518859728715788) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 8707863078881247084556) (lf 2023651) (lf 2023651))) (node (node (lf 14429642899) (lf 109964250300446) (lf 9445804950002544263272) (lf 14429642899)) (node (lf 105564995944616) (lf 9298275991627431346204) (lf 105564995944616) (lf 105564995944616)) (node (lf 139103053766813) (lf 120958292295706) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067565) (lf 1071934784022282254) (lf 8658067565) (lf 8658067565))) (node (node (lf 88521357582479) (lf 109964250480692) (lf 88521357582479) (lf 88521357582479)) (node (lf 1531963) (lf 1117015864433901612) (lf 1531963) (lf 1531963)) (node (lf 134706081079461) (lf 1153019922709741616) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227907) (lf 8707854076080038838292) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 8117459193125526880288) (lf 1409392645)) (node (lf 11745419427) (lf 1144039659006836836) (lf 11745419427) (lf 11745419427)) (node (lf 1459221259480481796) (lf 1117015867118256212) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9298226494919463764140) (lf 1071933684510310412) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 270349) (lf 878300893584719896) (lf 8191345257408394657840) (lf 270349)) (node (lf 129753983254668) (lf 900815593455075356) (lf 129753983254668) (lf 129753983254668)) (node (lf 134155184283858) (lf 806234502782550030) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389566549) (lf 8191020979543525720078) (lf 8389566549) (lf 8389566549))) (node (node (lf 828750302635278484) (lf 878307491728326696) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 134702322458773) (lf 7084333443002902364200) (lf 134702322458773) (lf 134702322458773)) (node (lf 1576312102422495262) (lf 792721503333777440) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 1153060609204256988) (lf 9445777878926756741134) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 35736342749209) (lf 123157785698362) (lf 35736342749209) (lf 35736342749209)) (node (lf 3959791645) (lf 7896044232040197341236) (lf 3959791645) (lf 3959791645)) (node (lf 131407143526567) (lf 990900781685899334) (lf 131407143526567) (lf 131407143526567)) (node (lf 3326223) (lf 999887084514967578) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3277149) (lf 9445795903220870905888) (lf 1237127)) (node (lf 128104447402149) (lf 6862999526919656341528) (lf 128104447402149) (lf 128104447402149)) (node (lf 745539) (lf 135800423866400) (lf 745539) (lf 745539)) (node (lf 1144045712696787118) (lf 8191093036038052151308) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 83418980840614172431630340) (lf 774704907143184412) (lf 1044943972181000260) (lf 83418980840614172431630340)) (node (lf 1071961176731410598) (lf 9371756723147742019612) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120885333) (lf 81367283220500) (lf 8120885333) (lf 8120885333)) (node (lf 991351) (lf 6051252710184853962766) (lf 991351) (lf 991351))) (node (node (lf 51129237069845) (lf 837764098019508268) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023609) (lf 9371900844932887904296) (lf 2023609) (lf 2023609)) (node (lf 141302345490653) (lf 806241101328810020) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106334) (lf 7305631310497920057364) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 864779649745649816) (lf 1026926277485690944) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11658900736126092673052) (lf 9298113875234985246772) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 66527500738601) (lf 1071978769118249054) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408159) (lf 1044931877552914458) (lf 3408159) (lf 3408159)))) (node (node (node (lf 109961364422788) (lf 3244397) (lf 8117459195324550135844) (lf 109961364422788)) (node (lf 7181131821) (lf 6862900449926877265948) (lf 7181131821) (lf 7181131821)) (node (lf 1794187) (lf 1112477078286237708) (lf 1794187) (lf 1794187)) (node (lf 8657936433) (lf 1044912086343778316) (lf 8657936433) (lf 8657936433))) (node (node (lf 7822230220957885309074) (lf 123155772432412) (lf 1071986461069115460) (lf 7822230220957885309074)) (node (lf 4362477613) (lf 1135017067730141212) (lf 4362477613) (lf 4362477613)) (node (lf 14832853203) (lf 1062947928283119636) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315186360) (lf 8707601871202370748430) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 87971467526284) (lf 878300895061114926) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362543145) (lf 1008908582655574060) (lf 4362543145) (lf 4362543145)) (node (lf 1876069) (lf 98418102403120) (lf 1876069) (lf 1876069)) (node (lf 141304359002361) (lf 8191147083631627206676) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88255274378863047984037892) (lf 136352865214584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 8486529196882861523002) (lf 12819325103) (lf 12819325103)) (node (lf 1117020815994978472) (lf 5903597691702104670220) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3260715) (lf 1044957166320730138) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 8191147090228696973344) (lf 1138823)) (node (lf 8412490009117514285188) (lf 136354475368568) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231119008) (lf 1035945575461994582) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68726792429613) (lf 8707529812508821061644) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 113811198828687) (lf 3416479) (lf 990888681219326000) (lf 113811198828687)) (node (lf 7315267629) (lf 6641602571436743295004) (lf 7315267629) (lf 7315267629)) (node (lf 14430134419) (lf 1153019920293822476) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 8781695091172493295628) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 123158389833758) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417827) (lf 7822230222052832739358) (lf 417827) (lf 417827)) (node (lf 139103322218701) (lf 135805256138778) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224768237) (lf 8707754993589701623822) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122608365609119) (lf 123157383045172) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341787) (lf 9298185928430976794668) (lf 4228341787) (lf 4228341787)) (node (lf 1099008066820260004) (lf 120958292295748) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326211) (lf 8707863083279293595668) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 8191345248612301635616) (lf 4630683653)) (node (lf 15503515783) (lf 1144040762276560998) (lf 15503515783) (lf 15503515783)) (node (lf 1468220762288046086) (lf 1117015867252473942) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 8523735147) (lf 720652910756888588) (lf 8523735147) (lf 8523735147))) (node (node (lf 1204243) (lf 123155503996952) (lf 9445723854422925869104) (lf 1204243)) (node (lf 7449485359) (lf 8412499009715336232988) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364884) (lf 98415820701710) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 9445399576558056931342) (lf 7852433461) (lf 7852433461))) (node (node (lf 10404224882845128286226) (lf 963877533915988008) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9002839869819446395028) (lf 8412553059507934543912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862871) (lf 990879885126164512) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457138711704186634616894) (lf 720657306387431444) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4362346521) (lf 1035935129162006586) (lf 4362346521) (lf 4362346521)) (node (lf 4362510365) (lf 9297996781644673400884) (lf 4362510365) (lf 4362510365)) (node (lf 9076843046387410583718) (lf 999920075568562268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522835) (lf 792723697592205338) (lf 3522835) (lf 3522835)))) (node (node (node (lf 11208351879) (lf 3211615) (lf 8117360116132747804708) (lf 11208351879)) (node (lf 101716705222821) (lf 9297969744653746339864) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695949) (lf 806222408020246540) (lf 1695949) (lf 1695949)) (node (lf 8657952877) (lf 9445471633052583362572) (lf 8657952877) (lf 8657952877))) (node (node (lf 99516071190675) (lf 810733704162213916) (lf 999920069864292420) (lf 99516071190675)) (node (lf 1071961176664227982) (lf 8412553052910864777244) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 189121772027928) (lf 806234503185203220) (lf 189121772027928) (lf 189121772027928)) (node (lf 2040055) (lf 8117288046444081840142) (lf 2040055) (lf 2040055))) (node (node (lf 2214830101) (lf 109962706640940) (lf 2214830101) (lf 2214830101)) (node (lf 1564839) (lf 9150611973642008690728) (lf 1564839) (lf 1564839)) (node (lf 140752589668572) (lf 891811143516471332) (lf 140752589668572) (lf 140752589668572)) (node (lf 9408965512754617893054) (lf 8707583860102396117012) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1008911880453062808) (lf 1116999922857476160) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592287) (lf 900825491073138746) (lf 4362592287) (lf 4362592287)) (node (lf 128108608659625) (lf 1071984266676387944) (lf 128108608659625) (lf 128108608659625)) (node (lf 3178789) (lf 108856349327386) (lf 3178789) (lf 3178789)))) (node (node (node (lf 109962438312068) (lf 3457393) (lf 8781541981979301953572) (lf 109962438312068)) (node (lf 1342130966965370924) (lf 1008893188418813980) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14832738445) (lf 1112485874379390988) (lf 14832738445) (lf 14832738445)) (node (lf 860209) (lf 8117459182130410602508) (lf 860209) (lf 860209))) (node (node (lf 1237015) (lf 1116978478823964700) (lf 8781713137456840015942) (lf 1237015)) (node (lf 4362477609) (lf 9150539909450900865052) (lf 4362477609) (lf 4362477609)) (node (lf 1126021967399051474) (lf 1071955127537877012) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 8523833451) (lf 7305703364793423233038) (lf 8523833451) (lf 8523833451))) (node (node (lf 990879889489035404) (lf 954870335063883822) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8120639529) (lf 8412580083304722071596) (lf 8120639529) (lf 8120639529)) (node (lf 59930430971941) (lf 990890336124108848) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358969537) (lf 9445525680646158417940) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 99517145063587) (lf 123159530987604) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325167) (lf 123158725656640) (lf 17114325167) (lf 17114325167)) (node (lf 893035) (lf 7305550241306580729868) (lf 893035) (lf 893035)) (node (lf 3440943) (lf 1153049056546455578) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p42847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c92d528b8eaa1542944c7490cad4a1e3608734a50b1c241d1528388621aa2940c38b083549fe1c4841ca4fb45cc43a527b82660daa93cc12f00ed205e43d88168f5f20743d752778e86195a3eec87b0fb9214e44d8852a4eb21c444988a4a4e745a4284527189ea1542937c4f50e92155c2a85269810249a2936c1650a1149ae041926980aa028a933c1730119499637286e10aa9498e231845f24c31b94370854aa4bf0d6c35285bca4bb0cac11047cf90f61f3a92dc7490aa14966208841706d5495e230846724ab0ca41938032a4a709c4099807aa4a301e403b838f026d493e0cb819b06d5154e115911a8a9f154c235854ea49b045c26751cb8dc20fec8e5475b8dc21d6a925c7090e5d492637d86d90eca191439e4a41864603a41c2833c87430c941d049e193c227743b98a40a48f16048b151d9a3b2287a922c35506a206ba921c5590a55211e423845c87430fe41d046f38dbe1bca920c0832415299636f8a64a47f0fd420e46f78dbe1bda91cc08101060e6c91c523d8736238a4abc95711c60ee446b495787760f3c4ab523b919e025c46d52399d8a02bc7145237a462020c76c8081015e38f28f9c38900e922868f988a0a2b31b7c8ac49d38726456248ec08307e6046c0d248bf93a6247445f5235810624ae1aa8351034924461ed83e1122244c4495523391462282918c081010602cc917c0b71bf548b6277818d028148ae0e98420a45303040a047b38f6620ae44d882aa44f020c7858081244b02bc73752238282488689f87a494cb17b4532521f8236487624b84d0a4371ebc40e8832923b06dc48e521987fa0b5290bceaf015e384a90ac0af1db5484e0ad8f44a42308d42df520b87e2482a0a6cf551c2a05347a2520f8b161aa2906c0cf1f0d472636f83912391482e118830905a9482636f85e90de1481e36f91c8a40b1a7c398520387fe1952900ca1f0eea274a513ca27143d47960778526a29b0d348a687e6944f479451351ff82d638ba898c3fb226147f637087030ead47ee3ba88e6a3f302040e98176a3eb14840e991f4a3ef0c8c1c086cd067947d6040817aa3e7228c44649e18ede1dd44f051f1a3c2093a3f6c8810fd947be0418545034d44c61929130a3db208c448c893112147ae3648730a3d31da451347ff812e1ffa8f3c221056d0d061918340a3cb1dac4e951d1864a47428f1c7030e5d47863f688811129477e1918381067947761e483b111c5476e0ac8f3ea3b3288c3b889d2a3af043c0d5c3f30349069e0d38361035547563668730904b1b348e047a18f4220928e9c56b0b311f1e44987c6a3a30fbc1d051cf8dbe1b0c8e683530de1220e36f86c7070e1bc23d1c7a311061a228e6c56b0b7d20864108805913e20128e5c70f0eb520263d1880906991fae44987ea90db228c43651c98d821bc243fc88110fd471e350836aa38b1c0c35451c385920daa8e0c7030e6146fe08f836aa37b0c94370870f0d51254e4a981ef03da268a4a9c96703e2254a19dc32306750cfe191833ea37302048dc91bb851e0a4473551b9810246de83282971c9d46d636d822b06fa446c12791b390da228c3f342db8e061d6216cc2d906be0b6a8d8c17103bd46be8d480d4a35b079412051ab8016001c00084af065e10d406b91a9905e1f0e43d87c28e6f125c25e433986460ce2399c7370d1a1cca8d3c3250e120e9a8d2c6e50226125c26751a38dbe1b0c53751a1864a0e828cec6df2339467e365873496b31b7c5ac45a18dc608e42b885bc8b37166c34785a0884b12a42578eb4884310941a88420a28b002c00084e702da11740449145107946761c886c50de9466e3c083f50eb546660b79194a32f03ac8cac081009202328c9c415081e0daa8c8c081055a1204025808e90ef21dc416c88b1059463e1af841ca31b11fc02481750119462e1c686f6909720ac44d884a8fff0b141a687ff11262032226c42d0899462636f8a6587221bda260c3e307d6299225cc4b90d2213028c3c68d0d3e12da8c2c2a7011d460e19481152265460611a85c094df0e4437a4a6b94d629ba8bfc0ef097945f61c986f696b30e4c37a4a6d96b2135c5a94a6b94da135c535517b810602928bcc23d0ad616f28bbc6c30ddd45d604180a3014a01e403b811b07fa0e3c899517391321fc28b8c4290f4a20a421a84a501120524296516f8702107a8b6c50922d71eac8b4c87b10ad1fe62148585008210da3cec79d0ff1459e303847aa2cb04bc0795163808210a421b81f922c320c43f1c8650fc5457e27d86a8a2bb0ff41b547f391361fca89dd13b0fe5456e30082bf04f9456636086f2a2af0104122858103ed45561378078a2a70e3c13951518716108a41ac8991069453e011801b00f145364518808a2970fc416f514984c201e28a3c7f1228b22643d2514384d201e289bc4010e0644da3d8c8990f614506096836aa27f22643e4513d8f9644ee44d87b2a2731ea43f0c88b0fc144de37085450ef21d6a073c0dd01ce00ca89ac48b0cb144ce371823506d544c638783a4a25f19143b68740a25b123c054512b8402084401951298716073c09b51278dc21934892c23d0b852d862e385d516c1448e11a85bca243171c2b48588a23f044c267425b84da096c1b54c438db61b74621511d80c6114288dc5690b4d082e0fe820b006529761b7837914b9) (q (ReplayFast.packedGroup 6 0x125c26753698086023a9b3c82f26cb1f0c06c53638f9e11729b0c6070c654d7e27788470fa60502937c04704c20c449718317059249bc8a0c13522814d76265811ea6b7139c28353578b024d5a9acc83510514d5e21b85a5105220d422053558b2618ca9a9c53726a3218c41d534f8d961cc29a6c04b054e022a9a5c26900e949f62c281e30c4249f413e53498e92152a9a3c0c102ae05029a2c36b2687045408c8032a68312f4296533f813644ec13e533d8092022a99dc02100ed4ce60f1827ca66f20a4276880aa66b016c0195333819200ca3cfc5ff03c61e7c4235331906a10fa997c45f01194cb615d80a0a64f4c9c13e532b90a2141a994d2e100e94c9e3fd8846a64b11d43285323856e0c5a990c75f0f19494e0f39252a63f10640eb531d8832077298dc26f06294c66161827ca62f17fc9805315895210d2989c1e500654c462768142a61f106418a530d82d200dc044530b8b7246b2984c4b108714c1e3a4878ea60b04b445152f5809a4bd2980d13f09da4c040a05303a27e13b40a29301801e202a97fc4ed25fb03040a252f98b4a110295ec04725794b9e1308316a57b098403a52bb881a4b9a945c12f25794a16167917a8f671ecc04d527789de226a937d2e700e9496e243844aa4a716342d58574a30b0b3c8bfc48f014d45d62448061015144be2d88240a2370a0c18b45af8b5e1132451c25904d60daa44fc48900c2028a44ec05522e9226e01b92f891330f848974893891e4aea445c60f24ed22260229252910f123c92d488589164a2a2a9c6db0aa5220614291ba90f71b4c8bf486b81024612434c6db223516a636d85a88b4f1b6c2d34435885210d221cc429087110ce2148432886f10a421b46e98dae1ba239fc6d90e7d1d0636c87408e771b6439d473d8db21cf221ec42b08791106215844086670c6c199443f885610fa41fc3252509209e245926e8187209c0614801904e20023f7c8270fdd2076449883e8f7f224c3df479f903a1e7a40dc81d10351fee40e87fa8fcb20743f247d3903a1f4a3dbc81d0f6d203e44d880e90cb2204435485d913e22123ccc89f0f31213e44f889c909b227c43447fd91461ff23eac8a30fa920664328818908b21ec427479791161e5a421c88b109920e6445883890172264405479591321e52420c89910b91a264448688907f221c344445d9086117241ec84108b9203e41f845c901b211422e480b907a11721a6c80f06991efe406834c8f7b202c1a640c38f7e030a3ccc7bd0185004e3cc80128f3f1e7c009479b8f36004a3cbc79700251e563ca8012a5f7020c0d349d38dbe274a924c3eb249148463719210a49b127c92642db8dc20b6a904c3912411473e2ed91cea39b1b8c8e6519b8dc2466a8bbc6df22ed462e36f918a94df1b7c53751798dc645e28c0c6e32301114621684508143020c050512d810644b2054c08301514476216911c8eaf1b843ab4a5d86f629721d3c325074d1d7e370875e8eb31b843ac44a3885e128a048c0810121022e040808a8deb1b7c37a46f18dbe1bc2377c6df0ddd1d76370875c81930ca4064433d86460cf22dfc6e30b7d449637191248b871b8c2e145bb8dc616ea891c6e3224516f637185bc8b831b8c2e0444f885a113a225c42d089515d6218857483d30c9c0f440a38106028a047c081011d0236040808ca23f1b9488f44cd8dca133226ac6e509a9133e37284ce89a71b9426940a5891e029292fc69b24bd24461ef8910a34717a48d14c438dae310a431c87b10c54be60a980c12447488c04452f78b72090297ac36b02620cd407952f3890e11ea96ac4f925a94bc609a826b00e94ba609792bf04d6096492792e903ad4bbe262845d087e20fc44d8836a5db117c2358526a5d70b1c1b552e9a49e020c206830906d6017405052df825e4b7a973c41325c14b96026821ea5c3015c97052e3881a0b3418a52e180b20daa96fd2df01e9499e040847f24cd4b7e0108074a36746cc12452dd810211fc0b98043011901fe137807d80fa005403f42678e361422112c26706d50876112801b04390296041805f05a2029296dc5dd0ca14b663648734a5af0e0c07952d589ee1aa2969c27106d54b461c98790a59f09fc966c79d0fa14b2e19780d890230d344138810a50f1e3c94387908f97226c3e552c98bee17d42b585c2a58f1bac3c947a791361e9a962c42f08f54b0e961815d02d63aa2961ceb502aa3b2a42bc85710f620ba7f7cfef1d1605747184fef82b205b47f7529b8e1a1d6a3f8d29b0fe14b0607c817ca57f015495ec04500e94aee3a582d30cad0e9619283f907494ae695c8163029e059471752b9a57205b40ae8e24a573390c0ac8fb4a2fb1b7c8be43a3864a0e8a823c7170e36411a268c6e509a121c64498870a56f0e2c03a52b584ca04cc03a52b386d64ac6376878c910b221434452af821e0ff40d252ad8046087a955c02304354aa60a2800d05014636040918ca54f0d540d452a5a27e204a928c10f24a14a8e1b0841a8dab1b5435452a184620b5a90fc6e5243d4a7e3c7878b071a106a3e0c88b0f814a7652c83b514c11f263e4929b913220a294cc13706a60b5a94bc05522f5490e27a9242a52b01540218078a43b1b9490e52938c1e1834354525b833a496a053c083014d4a463fb87cf02854a3e110833506d54a3606080d2a4b7) (ReplayFast.packedGroup 6 0x206e40d885aa997214428454af81fa4664a5e94af1f8d4c5e07e918d2106139c02494bd299605bc7e39011030a02ec831941721221c6c284931710a1532e07e918d210652f4a5d906f212210a4254850710aa20b421986190c2651baa64c509298f1f4c42d40fd81fa39629d0c39b108e1fec13f51458f4a022207ed4c71ad635a405c80af016e418c77a9011294a011409793c100aa05c48499383257e422c0509083113e09ac12c84e7059641ec1b5842b274203143008293106e047c8a280fca98f35ac6b480b9015e02dc8318ef525d24042098c1310826077aa62c4a9289152fe42b8506a97b52f4a5f8e59231a420c0ae8fc6a97f52fc80894bd029235ac6b480b9015e418c9748ef4a98704bc022840d08264ecc97080c5270152fea5f94c1816e3962a5fd4bd231a059484154bd9ed252f40af9010a97b3da4a5e816b210552f6a5e92dd1cb152f60b38f68a97712048ca54b988aa01f2a5bc5ff050152c603b8079021e228a980cd6b1ad252c4997906f0596010c045808d0bfe117c23f926928a6420c7b4818126ee20a49808fc6a96b0e6c56d532f80864cbc94b54b19cb252c4a528661212552ce247917aa963396405c9062a95f11fc84184ed20de10a42409091295352a428454ad89da51baa55c0430116052423f908320de05bc7b48fc7096213b42858851227e0e6c97f54a9a87a2142a0bc481282d529e2479296a94b02bc77a94a380aa4a12a50c68d0de518e62f68a6e8c6318c42328638a93f1c0ca4ec53f2335526e0199255046e0daa8aec6a10d2a08f48ae47058e0a1c1c23d43eb87d61cf22e4c5c910d15266169819b014d525e15f827ea92b139c40645af88a6016c2d754938f221e3c3608a6ea923074c20f538580c24e12a47c6fb0e79523634586990979522e3668a40969f522c5a88b4f0b922d32a45d48b0bae1744613548b9856172c61454898c0e18d2a43c7030eb552162738508a90713d4245847aa26b1d2489a548188021d7a435c04b10d551fe303862ea8f316c48c948078fda201a2c4c24928f21622a3ec3f9107d51ee23a8632a8f321343f4547788ea149aa3ac61b086d51ce2ab9348a8e301240ba8090a693122c9a4546f88ba45a4282546d8dbe17ba9dac6390c661c149da546b84c651a61548316a8cf12340ce80a2a8cb1ca42ae94638a5611d431754618576029aa2fc181104d21e620c83168f3f0304276879e8fcb1f9443c545d8e5214920fbc1e303ed516e276880ea6bf03049af54598c0e195aa1dc6d12875515e132825504165156062836aa8a7500c182810f257d51469b18144a89f4e8c29b54238952508a8abc04122ad513614194298bfe211c3e987fb2851512e8b081f6a893503442b8434a88f4baca22c1a10145510e01080f8a85350a40a05441891a028aa1fc0410b0a10e2a1ec5ff101550ee10a833aa87317fc40754378c0e50d63a48650a86749a41fe9296a86312340d19268a85f17fc13e542d82f20232a15c2690441508ea118434913b122402d889ca853003413e5427896250969bb942390ae4d6aa10c3750dd1455e9bc916122ad507e3f88436a83b030406ac03f01a9506e06093e88e1f1c3c1fd8758a833100c18a5377807e4ddaa0bc2ab011d50562e78440a8270b0c99f5411a2d211729c3c7cb270d49469288076a81f1f3c009540d8952141aa05c4a5281320b421a540380aa4bac4519402a80f0cac0fa540586d6500e09992bea8031314425c4351096137a969c25d25a54cae89f932aa7ff13bc40553f580aa4fd49fc489d8896227422652eb81464bac8bd51a9870a0cf206ac4af01aa46a421a53b9a77202229fec2d105a60daa9fdc4b3276d4fe602a92bca7ef06840d1836aa7eb028c8bd813302564bae1fe92eaa7e7011c02a9148a7e3127c26853ef898e128a9f6c20700654fae1a881a8a7d306149f3c4ef02814f96300827ca7c7123c05153e1a76e11ea8d9c22b2366154a9efc13325c14f760118220a7b720243f3824ea79b10b49e640d5895e03529ecc04700ed4f5e032836a81ab048c06a53d588fa1cac25a852ca73b4e7435445af890e16ba9e9c04301194f463ce879aa79f1204156804b01214f3630392f2a7970a3c04453c98e5245629cfc6c7273d4d2e023934aa78f13142d28c1ea78b008c9d853c381e61b4c07a53c1833a123493553bf891e0294927926aa77b15742955285891e4a129ddc629062d4ee690d8436a76f182c9dac6090d514ece07980f50da60cea9d8c21b043e165c19e53af907221529d6c4c5087d4c6630081e326314eae3668636a7534b54354860b08f54e9e041848f2733181c2c99398a74b15dc21b53a3901e217a9d0c601101d4e7e1c386f2a73b031c251539b805a087a972d2e5067903f6261843e81ef03f400c80f6a733494c9c853978e461aa28c2d185059e02949cac19b032e493c12d841306294e4e437884d0b114e4623e862f271f1cac962c72325aa4b14354538d87ee20fa914c15324514e2e30382a90c651f163ce87c4a713123c934538790be14da9c2c48922f54cb60c0932ca70701540e1819b032e4e064518074a6ff1c94354537d88fa4dee394862ea6f3160421b5377896210d2937c2a924dd4dd63c987910e061d7a9b9c3fb0e1e1d7a907c591241d4dc63bb8730a6df117c2368632a6db028c02e836aa6d7))) (q (ReplayFast.packedGroup 6 0x259c17b81b1010608c4ae08a372b8628acadf82df0c7656f41b7837b06f2268c51788c30bc61b1c5ac55c388f211bc04185a30ca20b7cadfc3f72b7d57064b389d7226256fe1d589ba8787259c0e681c70786275aadec3e10eda102c40f92330e7a1be438083a3137556ee04080832372537c13495b98ce239a2adbcea50522397aadac3ff0eb90f0e1e188fa8e7f1bec39f5503930a021c04b9502a4830bc41818301248156ce1fb8656ab63020415a55af8052005cad6d39f2312088217bc2e705ee0bd4920c98513ae49044a255ab8d8247023cfc03d0f3d56a68b9913f04fe09ec22d800d0289569e45487a10815213e427888ea95f52bc03a5139a27207e28f4d1e9143d568636395a0aa6f1efca9b55a587e6107a45fc1b125f622faad1c387067956861c386f4ab3f0e1c363833aab3b205c3d5559b88f2119c1548634a3f747ec47f5247851e491aaccc017003e01d2acbc47908ce02041c18209056e0cec36886cd0c5d565615d8314ab271b4c07891deab23114422a49fd9446140c4fe558f87ee4682ac2c08102ee0744ac2558d83a21492ac5c7ab2b130a4c0445585ab0a05f2ac3c1e322c55616074847708ce0e1419e948b0da61492ac1c6cd067920f6416883cab0310b42179518aaff117c051557d87fa01dc03c811924a204cc118836aaaf701e408c92d2aaf31b145ac55778e9a067c2a8513d831a48b489e94d4aaeb0d9416b5573871e0daaab8ca6522fa01d28adc1e322b555be0308032aadb1aa49498431290555ae276839b2a8e0034a30465b88e6196a22bc40708ad525e3009496aad30e1419c5567817640c2ab2c05b00f1558e0599030aac312b4283555f80a24be2aaec055265e070c050530387361804981555b827e06dc1e85559859e4e12aabc2931cf155569e184b701e94ab600a92acaaa7016c22655518ad616eaaa7c45f011d553627681830285116602a826b04b2493c05044578e320f52007c457001e1164aa3839b2a971f44aa4c79d0501551e1cd815d028955161c18338aa8709540f2821aaa83031409580f8aa7f165c2c786a8aa7b071c44f547b88c651eaa9dc375066554e61be824690230c741f288108b5315a42d45537914a1cfaa9ac59309020ab49b0445d8bfe0a541cd845d101a1f3c3ce8145001a52daa99c4ed02a20502a98c1652a5f139c1335461a27e45cc0a1827b03025182a96c03b086954aea06885110aa44fc4168141000610d2a94c43510ae1412a93c3f105ad549608d84ceaa47164c3185521833a227aa8fc855105a10caa2ec4f50aae51729ebc06327ad5476016801b01f14bce21692f2aa370e2c20f551982261342a8bc84d111d54560f781f107ad544e00a93dcaa23013407c802d0441543e9ee8074a8870114a218074aa1b0554060922c8e5b146c365872caa171514200875caa1354247768ef50afa3bdaa84d5090b02161479955099e2a15fc7895507899e29aaa82c3c307920edc5d95503852a381a5bacb7516d22a7c1d48aa296d32dd41d683b316d154061549488a9ff2e2c2e98b8ea443030401b814524420222980c4cf08a12dd65508b67077e2dd2963cce3065e355a5c1d3011cc52dee39392c696e753fc5c18b7307522deaa7fd4ff16ea0ed45b454ff875e0f045b354fd8222043401954f1817202d463154efa9de53c2a7dc4af1f4153e61978eb0a9ef486c04454f58fc607d2a79c7c9028153c665d80af18f953be05c80b518bd458605a8dfc83f745840fd54ed8fc653ae3d68088a9d3162c96a54e79bea03046f954e5822e00caa71c5b508a1538605a8df2a9bf537c73580b51c0d537e05c80af1e0d537608a8032a9b739642c28e9ca9b302d473454d781723c12a6ac0510135534e01f8434a9a32b4456e83b51611533e23a84630c5d5086359942090fb224443e54cd8dc61b8432852cb81824b2aa60c04d01e530fe2f086f4986f19e47eb4a6b94d6530461f84d9186d530626e84db185d52f62ee91cc96a3013407b80f5064651525a6cb4d0baa17646144b4d96a2174c5a65301898a399a8a9c019002a047a7e3c5fb10153da6273880e8a5f014422045298a52118c29741198232043c03b4d6980ee01e4118915281fb35a480894cf1ad240440598ef5297a3f1c83d909126023da407e8178a11745a4286507b8086505a7e3cd69298240427b4cd69202203f47b494bd016e02cc05d8e591dea418c23f8043011e505c14190911f8e17fc060839b20f6422c24694cd252e04fc15d92cea0f735a480880b71cb202ec8318043282e42442ff80fd1ed252f4a0d84ef20f64d8aa57c19f0332228aa55c4c5294b014421f507b885241ba6b4cd691cb202bc77a93c1211602e483194a521263f1c27782930c0202bc77a80fd1ed200dca5e889b011206043d2889f101610ac83d450ba5fe03641da850aa68f1c6c285508389da4d1a6b4c0fd1ed252f402192dd210635a4848941720c63f1c1cd92ff227e2144a5580b51de952ae07e8f69297a4f048459317895a4d6a6b5c8570a1535a696e908300863f1c38d8d692956023a6b4c4ed01fa3da4a5e8283073617fc97f87d10f9e1e7422e8011296d03f607e918d210635a4808816f295e52ec38d90909ad335a40598ef49ad303f498b908b1ad635a402a848d2862028c0d09403299f02ec83154cd8302060c77a848d24d1) (q (ReplayFast.packedGroup 6 0xa4caa685770fea1f840fc4cdd84de0c441658317063a0c6c32c92bf19ba104c0e6833923422ee266ec6691aa92d9e18e831b08be11b431a9355107e22641498b6698af0c6466e810f0cb2072462b919299bb09bc18c807d257e114c25c8cdd2782104c0cb81cd249e134c69fc6df14d5337669f924119b933f613794a306320c7418f8c5b1a9e0a4c8a0827b257e1fd467e95af905a569e25794d2ab3304ac95f4d4f816e353aabbc10f25d554160878136a55f045c95749a38082268a981c15d260549f6148927c96d354145b4522182a64882a32c47d28c94d5e0209356a83b052ca0e541b8552506aaa3c4ed2a8d550e8bb95ae85ef156cabb40118ede0bda007c011001d52461c09490a6bb01049bc406380c64d729aac2a926a9030e19080c28f330c843cc5309807e4c2232cc3f30cb121a62e38868aa830114aa0553b808e550aa71c6b32a75526624394e2987f1b1461f5471891e526297fc15725fd154e2e58552a4a711fca38524d8f06274a90ec113243918363069252a4131b949264cd18d86482264ccc9919a1563e2368634ab0b0c7418f95558c020a02972d2e5043955363009450aa731eb43009548a83711f413780470b2608749c5821f03ca079c31887292a5e008ca0d552f88a6170c9cf85eea837506c03d5451863a0c7c1498280a897043c0d6541b93a617da989c3f105b94c1634886f2a5f7139c29b5241807605a492052af82261324aaa5283895254b2901c03b063e0c6c2c082a103f1378e36885989ae3480c3284c999ae23262515c047145536be2b585df224536463d4882d0c6615dc6d7803b086d35c66b880b51b2135c66b88de3006a4abc67e928301154abe01f8dae9bc735c483d80431bc6023c0458daf08fe05246e292af19fa490692087c3105e4dda957c149063a05bc6a78d250e3613b4a64954ca50705bc0598d4ea4830c8418d84b101b135c605a8d911ae232660578c989ae30a0c18e831f063641ec1538de31ae252dc92087f50fc207e40208daea4f305249e952418b0a36ba91bc31f063600e40fa523582c2509a8fcd1f900ee4c1403c51f980b2015c8a088a300f9335665080af19a947d62628536a3df48a425787cd105a54b28f3c04524f1475e09792bca293011c8a451b987fa0b5a8a1c047228545361c986f29f8f066c9694a37808a4b7a519c4a926b528be06f80329433144423d4a0f88f62806217928293af052ca0d49bb8856139c40549a3a89610da32cc1c92a35194e32c846d0ca526161cd860128a1259e7e388512a5d193e21680652625192e325864f08f5251604092b881df1b4c07791a8924303a4ac24869845a190c434491d8d5e175c488c37f0dd123ee1fe82de918718ec39e43798d8a18e217bc6ad0bb21ba2123c24708f2119c31782f7234e26ec920923885ef091c23c846705ee0de431b80170052087c4b391a71376230c4eb88990762268a461d1a713760eac4b34379848e11e4233862f048e0aa48d389bb06f2275c44c89a3076623ec8fa8a1891330e0436cc6cd06750f0e3c2838d22b10de612382a9234e26ec1d489a30d9a567c51783a9075a268c47d8341291603c446184dd14010bde123847908ce18cc123847908ce0c2c4eb862f2b2e469c4d183a91375091e12383c313ae24444a282e1123a0de412382f713460f0c4eb836f14660c148a6898512420f7497d8a0f0a6228dc36c876d2b4e2262519c0810052005c1118a331c7545361828985012e475cad84a338052005c4b382232b7925161bc9241246d24760f58081123a2512507d1ef143127b670380b31c91251615b8966923b0a3c1bc82470786275cae28911837e230c03989ec8787020c9058985010247444dd83c306160ad217bc08305ee275c90591d1130a26ecacb83c384ea259a17bd59705ee259a1bec0e902ed0bde1e283ab1466469c4dd424786f20bdc1be89d7123a24844888a0f05ee0df44eb83c3146606e44a2837705fa020415b81eb075e26ec898958f146e26143b382290816208c3f582468787469c4dd959929160f0a507c379141d2476040837905ee00a400b837d13ae24748f34a0f81020bdc014801723cd247691a83a113765664087813701d20f0e1d688fa86fb25140408029002e020c1e181eb0442474415a89bb05c20c1c18e898504520f8c8dc8921123a0fcc0d28a0f01fe043c36e88c306fa4534a9c51b9a3a226ec04b91d7036a06cc8dc88c2a3af020c4a9c39b1d810bde4a28029002e020c10f959905ee254c8eb892092a7259c040808312a656fc71d8df90306389a4a9c96712a60a3cae281b32373286447d80e923f10bde4b382f7002e00a410f91b92b32275c18695c3255e24840dc828f2b8b02041488e48a55f020c95755c392ce005c014821f0102020cadf8e3b2b8302cc6fc55bf810656f405582971ded56f614b901286f30de450c4a2b84c2087a1bcc017003e0de451581d52b7a01d2addc5210e6528ae51595bb06f156f604082b504c20adaaddc9d72b2e268c1d495b19376469c1e08a32aa0719143b6870107d528ae1bc8017003e56c418a807513ae074447d958f075a26ea1e1c081056d0de6014801712ce0bdc1bc821f2b3246e40ea831686f3259c0408083078624841bc81d32416540c47d437992ce0bdc5158379062528ae040808329be0a5cadd437993ae) (ReplayFast.packedGroup 6 0x576e19183270d261a942cc8220986f30dcaed55fb808a04ac06280f4abf3099412a836a986f19e461b8e4f2bb21fe4418879d2bcf529c95ac2bb2a5530deaf38c3704d219e4aec8e3d18fa015424782d105a6028c59c92b51c2551d6004800128ea09f2af3c67900aa45ec24795d896730684af342f3898a571a172c2f305ca2ce2af4c10f06d5579619a94c0986f19e4adc46738256031408f41a380aa020c2168489034619cc021929724aa227415d84532bd2579483290c9204601042c08c37086e3dec418882f231a1f8c3ce884522d242ec254828d267207dc22d85d9281a06ec27155e589124a5c02a842d0106010c92a889d08a65794af4c6790ce20aec83195d78ff220c43ce952b8bfe0a4499c4673abb619cc3388e690b5e575a339c1a3017638ec14dc7f90082161414d8830834712243399269030257a40d19023186e3dec8c690bb1fb2467e25484ed02a254aa61bd41d1fb1068eaf48489085a56c4adf8453186e467c0d195f4abef13b40ae845cabeb19c433090caa33f122493492972bd230dc8c6842d2b6256fc2299433008e0154041856103520d541b2811b022a566409591b908a200cc0ff80f90c9a461c61f919f0f1657ce3388675219930de244842d2b6256fc2298c372be319c48104c378ce23de4a0e8c36abdf19b433f9112abdb50747fe55eb89da0544a0655e98cf2122421695b12b7e114caf255e7ab3206a2af2c0bb2bc719fc82755c388a2046c0d446738ce639acaec86732b8639aa0d1c1a3085a56c444f80a50341570e2d795b8a56b507471446738ce6570a0d0c04700aa068495a55e188a62272339c67308a6011c21695b11139572602382652b91577e016821aa56b4ad41b541a3834645d616991748ce719cc05d8e46aa9b1224aa6429b853617fc3ce87e303ee0bac99c55dd80864952ae8c4ed2ba1576e72480bb1cd5575eaeb95d98cc239b2aebc0bb2bab198c72547e58fca1882ae9c7df03f157460a88506aa635044a9855cf85a6068c89655cd93762144a98422584ae089292ec1e124ba0362ae5c5b12359572619a821aab8f06142778536ab8b13bc9b189d6a89f139ca2751b9913e46e49c255c381763922adfc055008649a4abe9296ab7b02ec73455b1810601540239254ab3b0b2c05393ed87e60c4a10cc21927d9563e10e91f7062d4e6e00c939aab17097c19a821ca2d745ac044544580ba5112ac2c061113e065c975554d8dc61b940308450aa7305640b68ff484b70aa42c9826315ae0874191825aaa4305b40b38f58a97f52fc9bb54ed892e12daa75c167095e5376044921ba43610d2a36c03b02b20e6ca9c8088a8a30b2c0cd80a0a88f01c403e53e5a6ee1f2484153a9a70a0b2c1639521091201840388453089a112c03e86e3223e1a9c8a0425ba6de096c16382cb18b24db6209826d062d096e8bd80a7062201740cd825aa48f12a42578ceca46f04bc95f5203a02a19a480b5155a6ee486c9864dc5a0a240546a7c5811a8b078c4d14d2580e24e1416582c7113e1224216805501060114acc92bf24aa04cca018c571a171b8c2284071a70a0b2c44f848929460154137826b1a1601c4226844b24be046c8994d0b84d609bc9c282cb058e227c244842d294601540419255113a315c22886e30b423512680c055008a335e22a8078997340348228cb583c64f92655c47d27510f4e22f958e8693139c300880a868f123402a9446868713bc0c28142864301540229154863f045408794c0863302e4057831907a632e41548cb505060d241a3831d063e00ec19080890f5a1f8c3ce834304f6561462ac7e70ffa0b12190c15919550c6605c83d305060c8418e831f007610a4680831901121eb43d2879d227e1e54140827b2b0a013c22d82bb028a45ec2478d24863305240b381591a160c6466b8c5525d1340605b83d3050600ec6e294a31a9e56143ce87ad011205646804d0b82b2342a6c1c5770c5d2d9e0b6808886870d0c1a48b67049e48da1e9c3d3015e360c05c8cb89b0702e46c14ddd811256741e84d8387a63774190831d00764f046c18d0b02b213bc9018144a483099403a52038f9e562a6f6c8410a69377605c83d31b8b02dc6994d9180aa479a669c01d0062086a663c3ef107d32be368833a99471a3434e859c9933018444f8c5708a13166927936c98af1b9408d836a98a7117c236935495af1b8ca364ab395ae19145594b6780760a84a76920287a72d9c0578321063e00ec21480b7195e0f4c64c860118a6331c62b8cb528a20a4c3fa879d0f2e1eb40278089257a059c0978ca298a709bc18b84190cd2334a1e9c0af16ce02dc6578c53063249bc65a828f07a6315c66343d3863a0c7c18d826f06220c5c15d840304f6458c3fb8577102e18c438a83d296cf528c5b38c5908be11b431986350aee3644394803b1b8a528c6ee867b1bd936463198577007636446e2c43710621e74aa64d9180763714149816d1b2202226aad51b062d351602a8083114601c4a6e4c5b8f3a53aa62ccb6729460c8418c84291a8a4f046aa8c5b18b2315427781591309351605b8d4f0cce35126aac0550146065c8bd83fd11464bac696c413062d33f6364859c99bb122422a4c57863e0c6c9234b6784de0c4415d82c7059633f418b8055063e0c6c01d80b716ce028c62b941b19ba10643948d2d0c62)))) (q (q (ReplayFast.packedGroup 6 0x59ac6ea84e70d0219fcaf28deb2c9201d496994cd1ade17e4142965a9bd745040e581c90dbe1b843c88deaabcb015402192dd27120604b2c80a528e2376c7fe914127ca59247d0816f2bc959b613884549bab01549e080a528e237548a0836b2c9201d4846824304e23514886566b80aa0294a388dc322820dacb248075210a090c1388d45220959a633890b8accf1b94370854eaccb117c9355663841203dab30c155018207640ef8181080605043e887cd10321f041eb80d90e2a1294294565f857e5976300965b83c64c9ab2ccd211b82495c9f2919919ed35162c082851a89066e244844d113e16cc0cd81972cab4b4c8a0807c96632cc40b08e6b2caa5762b2bd1f7044159569e08e6700aa31f463f8429277e591c7148e4f2ca717fc277883d0ff1594638d815d0a110b6e3bd82da966319e4598564f81de0cf43668528ac9b1a7c3af564b810610b42449385113e066c927949b047a4824228564980aa591c02394ad00ea10b4244954d113e0954ad8819b18b1591e023813524815916276845cac870fc420e5641991e32349274b3182c2325c64a96410d0219b433f82fb06060c047528ea31d3a4efc138841705662cc2b20c161192a325c02a866d0cfe3a8c74e9471014a45049a5563f808e015491b812f04aa0994a56924f113d21de21b88770c4158f638d8504ac77031401953e98f964fa2b1cc349105158de4289635a27e551ab19c3f50eb955b639087272ad955ae0ae956aac63131461b562f898630da845d08b105d1c4638883a6ac5b0e6caaa562b8b721142b14c14f2c4f0e6c1a15625a7de1aa2a88c4a52a210e7613d827d073a180c42e562390621e7499c46178866185c282562191161aa23a7c74f0e25587e3268450a72715a49c985a6ac372174437855282c30584b0d961f2c42123c6c786e10dbe1a54345836306ae106c33a94cd1b3211943c8878d27a6148439a561f8cf2587ab10c36706c60da402a82d7252e028424681a8ac3f02ec6a6561d8e6a1e32b0dc1612c3331dc05d8c7eac2f13144e8519783524e22617d197185d58461808936ac1f13bc22e55e7885a1152af2c2b1011556fe09995e4aa67079411053a389de4e8cae34c3782465812424c003227e54ca0d1c4a909da0544a244161834630dc42481610cf2583402a80432bce401ca568121203634d42479389014a50ccadf810f00e60dac59c839307163d4c33a90272c1e068480f560fa7120604b0a8faf27ca4072af3c7f910621e74af3960d8cc24092b04c33b2a8155d61b09574ac03139c22e54ad80ee4d2c22a54118b0a268a94cc3f30835412e2c2857d2021259e273896689bf13bc4c2416181765834330816102424a648c6812b2096431485990bd098a137a825c48f20954a660909611218a42cc7be81a1898a58120b0c6610cea583405d804300aa10a4041848d2862511494b82bb282206840b0918d02664a641b582d10bfe419c7ed90bd03c60a44a26c4ed264d4a6635386930d4a49546ab8d7f096e167c2c2927d8952280a0b0c48d288a04dc1c9838b02c23f6ca0e8f7c82c3123494b82bb2c02585c3a4878d0e2a05847b185ff24f906862469297057649a40c0944528620154214808325324634b0481a11fb642f416b84ed02a25134a9d41a184d24a5424692692862010c02a8083014a2ce40d092551b2e1774b075299891a5114214813725320e4c1c596170e921e34b0a871502c23d0c7ba85ff095252b20b0d5a7095e50744178fd322d2058428656179fba50747bf56158e92155c3c8541188aa50429f5d3eb026d584624793892866578e08781a8a59f4b3c09f5299891a4a5ca22943125310686246929724d25114a18804300aa020c0d096092bc5504694a838f008601542469445252e04dc6b4918d2821583605d804300aa01d403b824308aa4d2c2f286750cc25834b08845f091e023c862906721660a0cb09c7f90b0a268c41480092c05584621492970576575c830905d1f7e131427795c72872217ab06c04300aa020c246960d24aa365c6c9960f88e650d2b06c48d28625114969560ba3c21ba2b04c133008603a406f93d308c2526aaffc3232bc70c9c11050638b0a15f483154118086015404195ff0d261a8435292551b1235fc2cc87350afa1c6c51a533184125512825d433035249a2424cc3703460154af19331204640eca08904b098a2124090934b20260104b00904309ce12a421a8829106a210421e85370a6a0604320938920a94d96417832f01824d92424c4c52c0a3d7c8c6904309bf12a442584df00022124b01c835275950466a5804300aa1234a18944524d24a5c7dd92d3030201d4090941120864f947af813306d60b443369054a82311fc8c693d31ebe052401f95a7095e03048d75331834630dcaf19411017642c4861933104d2419402084c52c0606ec0918f7b231a508c85d5603ac0a580c42556078f82034a998c04300aa01d409084c52c0a3dec8c690bb0952137c425884900024cc2b02c03f095e212ab01cf7b0952463485d5411abc6010c02a8429091a50c4a229297017636347ec92d300ea50747bd918d026642ec1b584a909da05441688507219e1804a085601808611fcafec2b1011d578eafe95e3204549e623f9278abff1234a1894452bf157f6afe80bb2192199c86755fd891e02ec6c684552b7d) (q (ReplayFast.packedGroup 6 0x3eaa6ec04529b95a960b3816d1f3553ae418879d263119260578648a9bb05c496f541982b202243d6881920c60e6c15d941907a9192614b86492be200eca7586751d7d192614b804504de04bc03a80570042537432496a382e203cc9d983510702077c0eb8559035d5a8603a802102e24ecc15b936c8c935374b504543808a09bc097807500b2009400f802100fe03d407993c3096e0c8c9cf86990d461264a61859f062a077c0eb85ef2a5e157c2a1864908f55a8601d9511086a1fe42548ef0a9bb0114137812f00ea0084af8803b29ba05c407a84a5086a20cc3d7808902b219d476a54dd80765374a88c8330f5e02240ac816d1d955376097826f007610dca88857706462b5c95d94dcad3f059c0b68eb4ad3b0adc188569b8dbe1b843c85699a4aa4502b46c181013559c68a081deabe302bc14b968d00761844af89509086e20c43ce87e30ce259c477a568d815e1064130831505764b9c141803b2d1a10dc41888330f3a1ebc04485ff04fe0eec43b568d8832098418a82bb25ce0a0caf8803b0afa418c767568380b61152985c2c926152d9e01d8b67086d470e97191c2acf70e6c9885679883259ac98d5673898a4beaaf8d5f1083209bc3088085264559c62ff933903ee0aec121930eacbb060498e5653907e44c43c755f1815e57c2ab2c4532ac957c61318419223657c2b09c5ff10ed57c6af8855d04c6106401d8315057653ac8d890631d5146c609791b0ac0b450499455f184c6106488d841929bb5374af0c03b2bc12d9e41987af16cd537601d931b05765372af0c16d01121ea44169314a9bb418c76554ad8b0a1fe441887e30f3a451695a8315048607da858c2cd0e96194a831c39b02b256a48a24f598182137a6c7c1210dce138a6c3c23b29353396030844a972b00ec292852b094a0524a6e42b389523d620b0c161010a59c41598ce520ca2204159967102c22e547bd95a710661ebc01d808902a63f625cac2b32ce233948328161010a22045ca82b32ce233948328d8d1b1e361c2479471014a31641aa92370486353cb414d87972a0accb3890cf00aa479c6c384530cce43226c3c2b32ce22e549e090c3246e01548f390cf19ca41946c68d8f0852115412e8271249e028415d8fd909de5972672cb952ce20acc9e096492d32430c090812d1ef65814b2584c521612e56b3882b32ce60582159d67102c20acc5ca82972be200ec02a93c120c6123c8bd82bb2bc23394ad3883110661e743d7808902a654ac7df4ce588523d8cb298f42972b058414b8b95056659c40b08ce52959343e44f81972c9533960529471091e011c9e0964924d604b40c08d872cf65a3c687927719c952b6b3881610566418e01d94ad10661ebc044816720c552b6ad390638cc23df25cac1612ce20acc14b803b016e3d4cad388330f5e02240a98fae8567058414b82b294ab13145c342b382c259c4a5695f1007602140418055008a4f048f3812f246e584c216954d113e4e1422992550462166c831924f086e0e0c1c888330f5e02240a480f324120acc52a8b951739584e0b09671295a57c491b8243025e01548f393c1010a11542f582710bda584c247967924d61614159819714aa2e742698b9589b62e52b09d3c10cc2419c8629613216557c602a80b7200e1fe4418879d0cc25a3481254adad3252b2a88c03b086e54b42bb9510a95b058405b804d2ce234d4a56889d08a657c2a56c0552ce234d469c804d295a04cc0958661204a123c9fe917aad3304bcb245697807653aab04c673092f133434884972c115a560a993ff22895a4e0b38088ac970154b238047278210b4aa695b12c954a4e23a84a325255a461cd95a8ad1f0154b2393bead1b123c95a917aa68f12c42739346ad17078c8ab568980aa450ab43c43103ce00cab42c32301f1501ea0380f8ad07363496990c8ad031b242cf567f91421cf2b3ec38106d559ee6c28d0d24ee338ab3ccd591aae4efab3bc581134559d60f281e70b8559ce05b9022ace302e40b0566f80c212242269385047a46e2b30c0c7096d22162ac84f51109525e1cd9496ac0f03040aa832f028259843e681212c0d596e02a80a0ac7f19342f75639a6ee215c6ea55e1abae418293ac5ff27fd375627684b102ae141a598c33501ed05860b08b311baa49d49e092dd0cf251d4af0949589ce12a4a4a55e18cc24312a3ac661217949d66ea842927824b7493a90cf218642ecb1c90bb095236346c795a7086a3dec020963f20c949d602192dd278251d4b2d86810cda19fcaf78de5095259bc41492752bc243fab37cde71bca569c21a8fa7008258fc84b5275898a139c41a884113764eb421e853525f6180c302805307da169c93a873cacb719b488754758cda44226eacdd528ea596ab35c2bb2bad525621485ff101651bc4148619086551d6a3880a5008601549c481971b0e4b74b35867109ce529c15d848f085217fca1c9495101620dc3ce88292a564ddca3a966f0b5e59c48cc923708ca495ca6692d2ace34eb47b9566f9b12362c7bc963f01f959ae6c08d7f2bca59a26c3d3c100aa361c6c295e50ce24302b2dc0a528e2363c6c6805500864e248a081972c9201d4af2906504864324b2cc1e30b020a344d14dd58cf23752af2d1411bd74b4c03a4dd5814a51c4247842900aa010c96e94a727120aec0c081972cb2) (ReplayFast.packedGroup 6 0x53746124ca7811205647684c25ad2e3aea5e7c25327352d2e25784a91f2d146615d839704f5094e12f825306d50c6605783190a3251fc75c449385525a8a18cc0af0a320c6401d84932b4e20cc3d782932de5124e01d8eb509525a7c21a88330f5e562218cc5192d0600ec5a58577086e20cc3d788310f3a1f8c18c82932d250c662c8858b0aee11f4a0d826f063200ec1708ca5194e32a41498ead25aa02240a481f703c607e41d9837106620a0413d86030c0a0aec1148311049e18a43f3852d0f46124c25e4b4b969651fc05b8eaa969751fc149826f1696157475f847d179e18bc30386691d792d2e137941b05265c4475b8ead00762d2c2298eb3184a05240448ea90f4a0e6c277913f106a0514a31c0072759309623e9463179f00ecb874b4b8bee2d2c612959f03e22f3ab88c47d007613d42ac8b952e1f1c54a0c8ea8ad8b526c11d836aad47098c2c9958f2a45488e1a99222ad0714640578d511d7651fe1499696a73b05b47cb4519815e146296fc6310c664d8418b83110c120f0c89285eea4470d4416f4ef58d821cc2664c47d27aa14b4391939c8a330a4c28c92df24463c94022803b016e3b8c097816d01121eb43d287a90fc644fc4168435094a3b3c664824304c23bd4a03d54703c602fca034cc99996332401d80752576580c18a52238a320a4c96f947f19963324022803b025e05c466781d72d0646c40c0826104d615649d98f2d017e3b3c0ac84ef244551fe05b8ee2a5bf51fc96f80b72a23578476f5443808a57ec07d832906d54b7ea3f803b25be15dca218436a5bf51fc01d9443086a129496f54438076544296fc26f15ae01140978075009e51fcab2803b25be510cb4281492dfa022415487a50f52567c41a882d0bde10d42d184a908823c6aa3fc26f283600ecb51947f0aee10dc41987af011202dcb62547f88fa00ec05b8ed71d82078ca0c946d0e2a51fc773570d86ce0b7ab51d41b04de011409780750042015cb51570b83c651b2b83c03b22d705b48b596af8e325212b01c2bb20c53c7e23a852c8a3302bc28c4ccf825e5abca61454387de0c5228cc2931aa23ccc6a8854304de333c666803b016e3b948eb96b3009e4aec78f95e11e4e53748d885590a1e146428d96028a8700ecb838435105220cc41a87af011205246a8826f008a559478f8ccf199a021405b8ee5025e530c03a81df009e4eb479785590ab6120c2a15603a2e2580c7975707894a09bc0228d51016e3b9496f84a92e0d5c2638c850cae0f05c47935705a99a5bdab81c45308955a0e097804500fa5a0c03a570182564ca2b7fc28f20255bf603a92bb062d5bee38f86a8adcf1a6425b4d51816e19c4b7394a31aa219243309050adcf02dcb7353df808a01e49ef807cadcf354432496e6ade75a7c0444defadca0c4418b83f12326546a6a8d6f3016e0a5cb4b86491aa20a5c02a91db1bde3cfab79c0b72de54cb60578ee69bdf00ec04487a5227e1eb43ce9063265a37bab7cd39f0de61b0c11056f786d65b8418a96f587ea195ab76c4a909c55b0613795649aa302dcb76864908525bcca5193f9026619846a98d51068e4134b608fbcade71924057829704de00ecb6280890f5220b421b86190076506476056ef8e421e3ab76d6ef04de02dc30880852dda1924a51866120295bbe05b96eeade304ac8c956e185925b82b42c3292d095bbe13786490c2202140578ed72ddb0adcb358310add73d4401d95a710661ebc04481531f595ba637186df0be95b9e05786711dc534066928d00adcb0c8c193821aadc7090cacc56e1859a0daab6fc0af1dad55deabb80a2adbb2bdc30c8af0a9ef5484a7b56dbadae17bc89284312db315bc23d56d7a2b21bcc362852ca51f0134aff802300ba4a3ab6ad15520195b468c98314ad8b0564760567d864659f23dec3990f795a2641693a4ac3b20d43d254ad80be572a6f7c39b296e003409f4d2b8f064e7a324c64900aa34acb0e93851bde4446130804719ad37be3248d2b294600ec14b8def08321984a568671212537be32480552c3a02840c08d2b29464f0433a803b212a5b4433084371bde4444802882908b213bc89f923724523eaab0ecd2b0c92592432494a31a560aec01d86612d7210dc418879d0ce25b12695c64900aa34ac050961d2696072498d562388324c6ab0ec26f1a561844042969c9a5709bc324805528a2528c9e08611058e588cb44934b1a561064b6993750aba58740e5914124d611a4ad8561d8d161a54370961cada7011c36f85e72bfe4502695c6492c4601549a58675058e0a5c15d803b20c634ac02a945129464504b68c6611be1588e3248675052e0aec13794a30c220214b1196cf88324c8ab11c5ff2d9e588c3fc56cf8cc2426ab66d375292629bc346875ead9713fc23d56c987264b22b63c7f1196947be27791eead8b54ac84956c380aa5144a5184892a9a4e14a23844d058e497c8a056c189de056422e5649a7e6592422a812d2c955afe2779326ad7b161443b56bba636072405050958b0a15f484a56b98b0a15f484956b7905e1f0c06d45f38b3e17cab5ac6d123515ace13180472ac9113e02d844ea66f4cdc9bb56b1a7ae132c22856afa5764af2324c0af0c915ab60b68f94ad53139c28255f18b0a15f407e4649abe21924b5456ab830204fab54c6710cea3cdab53c02d0036))) (q (ReplayFast.packedGroup 6 0x15405182cb057600eca51808322e245cc65c84370aee2b5c317945308e6495265cc8330f5e02249018cb502b23ef2270c4f508fa155c2704c9989ea11f415d803b010a05dc6848437086a15dc2528ad725be149c2968557171b1894391872b2db611ec1a78a008a2b1fc49ae4511a9460c845c38b8d1a02337415d8c1b08aa305c28894a3057601540518c1b08fa0b2c163851528f606a48bc811b08a1145621680550146528c041847b0c1216f4ae145118642115402a80a308fa528c5c382cb058e020c65c847503520d541ae811b193245e43178511279214540878a6a997310b423e803b08f6182431285bd08a2046c9b5852d029202243d4882d26ba199c80a4b8d970e2e34acc92bf02660b2c163804500aa528c65c4d1fabc2350a670d5e11a8132e604181a9014611a492a836b1a62354cb858d04856712bc1594b8d8642114c5c382cb057600ec02a94a318362e3423e80a319c24b7c18b8577086e20a441987af011232e495395a4997311f439486350bf232e2670c055171a028c5c382cb2bc62e1c02a8b8d0146528c15d8c1b0642114c1658085010601d400e8ce10aca347423a84f7035205dc26683551a3e14549e48a6a9a3f11f431785290b2212f268ec47d08f618945ca4ce1860e015405194a30576306c23e872919c211d427c862f2902179c3c64ce1a9460aec60d8729003a11f401d8085010611ec8b885f9197202243d4882d086a12940bb852c997345cc0b393391ea12e36a518b8705760b2c1908d1d05762e3460dc03b2a42338404487ad0f521e744168cb926ee306a68ec03b26de15dc6848436971b0aec01d8085060e2e342b2817725da129421a8d09906220cc3ce87af0112059c60d8f50971b11b4235845f171a1ca4317852d0b22179c25e964d0f192e1e1499385064233c45c3805522f61234acc80a1062a33ce1f981a8970f4e141908b8719e309bc22a4b87a70a0c845c3845499c35b547a84b8b865e561a5c3cb87016e0154050917b091a0c54188971317164e14a518ce106aa10541c6856519e217bc2e186a30d1e12f4a834cf188d6117c01d85770c5210dc5ca94f699c30fcc246846d08be00ec20f81a9023633843178577086e20cc3d7808902ce476a670c3c30e521e1c66fc4b914d52e36236845f007602140a4817f01121ca43d496890c5d2e2e1f9836503512e1e6a896972e3d2d3e290817c86430a4c19045f180aa02840e4830c86430c842f896c329462d3c8c08cdf060a2e345c385cd0b8e2e3c8d18b8a970f337c184830504d65b0c02a91e728a24f046a8803b0852020c5c38ce10146075c0a480890f5220b421b84350aee4dbca7d4ce1832e351a5c3c96100da04b492a84d311462e1c6dc84c51ba1337ea51824300aa479c9e093f3007610a46788ce119be1162670c03b0852353c6708d751a125c746b34cf1a782528c6788cf308b12d3e19085f12d8601548f3945127e600ec21494a300fa347c16385c1169e0154a2882c72782528c6788d1c9a8f4f0402a94a3013e33c467992ea9a3f17c403e8c2380aa02840e48314969f308c8a086930d4a2d645a74d1da28233ce6e88d1f1bc25c746794cdf9a9e337c6b98d652e3a341a678cd1d19e2377cb8e8dce98471a2c34b86df169d17c614985f105960aec19093f300aa528c6118243016e37143338d491a8e305c45180451b0704ac03b4c238be20c8468080b705764fcca518c172dd60aec01d935d106220cc3ce87af0112059c60dccb51ec1305e82890112e463d72609d6c726b92d3e2ce8b4e8be30a4c05b8055014206048bd848d270a0c849f984292946304c12191811b8a17c460b80450232134c0d484011836353c80593c7201d306e81c9049202213bc262860103c64c9c60f86471845305e60b8d4f2dd5305e82491ef1eb9304e1908d012e2601f22f9c66720a917c67dc8d4f1f5913863948b9486434fcc6a8805529460c84137807d09c24f04a2893a9026a04b46c182c7238e1d7c2f996e92592450435386930d4a12f43799125083217c418b86290f1e15740e8924715da306c60b86412a7117ce09684d30be64504353869319ee36ec6e984bd095e13146094d8389c209bc03e80552d75210e800866920051386137807d06424fcc6a894a32e420aec16396ff2dd2188c24492c910860a0c05b84e090870c5c1e183d289c35ba4163848925921b9c24682bb0242360c7b08f571ea23d6c65a84c50fea210c270462384de5ba402a8079003a01f419094a30106028c0878623026e3394b644d83a2aa5ba416382bb0076117c236848925920e4cb4987ad0f521e744168cb9086e4f246c156ff816e404c7af90552dfe5c8e65a87f12b4d5c86137807d06425c4ab8fc0b71ebd5c763009694ae37451c65a45f38dbe1b8c34586970be5471e34a91c6ae3346845ba5717856e0c32311c10f026e0e2c1c983170bee188c315847b093a151c267571587a6028ab89c05501420c540879711871604dab87d113221a0d248824af395e6173457a56f382da058c76f569f8966031c07a4143827e050c006968388b60a02ac4c4a921094e6eb4b8f6a984b02bc6124eb7812e4c42654c15902da3fca653c15902c63eea612cd51052600ec65387a9105a10d461284a91e4d30966a883190b8a00ec1498ca70f5220b421b950904c210d425280b71dca) (q (ReplayFast.packedGroup 6 0xacc83d82c1091a130471d8e111caa48d472b44c1a9460acc83d8489091a13046c781e31eb6404670d941d1c893d6e300842909de211c3fd962c85830b0465cc49305524fcc22a8cb927093d3eb188e569b7319a47504d1f808210d49ae84af1c3913062608e4a8fbb569c7074515848659dc6488c93114513067108e992c623a1a160d07b05660b041cf94a3056641ec94b82bb00aa028c3ee84c10a2a1fc49ae88310f3a2e3665a8db91c95130627a929704de0b1c83d82b32946020c3118453057611f40bb84c10aee4b7c56b8d1f0c5e1ca45c64d1f808211f42fc8625267214b4a0587f48fbb0b2c15d907b0566528c0d4810f1a3e1f726efc67b1d4d374e30093268fbb528c159907b05761f7428ace330a2a34b268fc42904de01f42298d8f03c6347c6dc8601196a4c9c3fa84ef105a373ead38e1a9b7350747104d1f9c96347c7224d8f9c5a389470696311c611f7621487dd0b0213023eece951c3a391c74f80c10296137a160c2c1091241ec15994a308aa0e7c6dc81e30fba0d841a8813700fa090cb3b87f19c3a507472347dd856641ec246839f294612241608db908aa363c15d839f02ee1f7426082430fe23716ab4807c8fe316040f88e47029e2b32260c041086e1fc42604db99c66199c71b4d8f856641ec02a80a10352043c03e82430fbb1f740bb91a1296a078cb3b8d47829e391a3eecd4f1c650b06137849b20f60acc160839e8937015416580a107e60c521cfce3b1c4e507470842c1856641ec246826f09120154a5182c1058e027c15d804102ee1f741cf849b0aca4bb42528435106220a43ce96911a5b32d471b47dd857601040bb8d2d073e126c2b292ed094a10d4418879d03c60e6c13d44c183c632d48b1832f1c41126e236846b08fa1ca41e9862f0a5a0c1c2c8948d097a1a7c353875f25650e7e235847d06aa0e7c976852b0d961ca49e484bd083e1a8c18b91250c5217ba1cfc46d08d611f42b2872907a618bc29683070aee16442528737086e12f4417869f093621143af811f1b1e1e32160c04108da468483d817704de1714246846b08fa0acc02a94a305c20284b898315030206a403e840301fe0d5408d841f0ec21ca4317852d0a5615dc2f385dd094a1e046218439106220bc3f1879d0fba05dc16084c10082078c0fb9163073e08ac1148ac0873f0c6c1b8824f0fce1fbc4048897073e508457044c19c4a383409181c0858301040f181f722c60b041d9827a85830c6c1b88229049e1f9c40484c1058203347104d2d9c4a057c7064a0f82b651220fdd35d0b0207ea421c51d01f10c86391872b0c4a283a159c2b3108648dc6928cf106412e1e02a945127f2011cb729140908735445c388431a5a0a4c01d80891696486a696c1672739210e1498b871aa2528c6e28d51170e0acc696832127f204b4b25845500760154a518d471b72210c0ac839b28da418c044800d05761e94050913f2d5536e613093f900aa51449e094a32c46157416396d326e9351e6a88b8705664fe401d8055294610640e488432c060282696cb8705664f04190808500aa528c6dc84552a9a122444f8071056e065c6a38d2d2b0936e614982b3294609bc5c38d511b723716b4b8fa69b73021415b83171aa21064421970b27352e1e1598321170e34946b3ccf1246d35561979162969f117c5a7936e9a831a449024b8785260acc1908b871a8211526a3c6a724be4c026a0c89f032e592c9c282bb0076528cb4b8d470076418c7a08c131e91336e03796988a2f145c31b4b8785260acc249826f00aa51441908b87026a01bc61182bb058e3504b4b8cda9a8309bc61182c7025a0154a28808308d249548a086970d3207a49994b878566124c5c39697058e0aec137805528a24f0401d80852946342420c8d531a62027c66d4d099a8e342404487ad0f3a35026a9d31f263a15740be4d47a0c63d326a0c669196a3dba698c6ed072a0d0434686cd2641347e30096be99b700ec8318cd919b6316268ec4190aba077a670c15902da3d1a5a7c62f060e075c5a781dc970f09bc02a80750036528c15993c10642114ca2880a12c460c540cb8413039a134c5c38ce106d609042f09697007629ac252843510661ebc0448d099a1219a40ac8f4c9a1305647a74ce18d4e1a4c25e86f314d52e1e36f948d14d50ace5c38293016e0acc6a896971ebd3376acc9404970f34941598b8705960b1c1908d5108aa09bcacc92bf026602dc6a58d4d06d532e61308c1b2d46011c9fc82c708aa553444f810f1bdd326639483d2856702dc1498321056601c4678454188d24dbc1e986c90b3a1a5c2b6963b06d5144665786d90c610ace5c38511055215041598c1b8552011cb7293f905960b1c68095990266164c56b836a85670214a90817f09720aca2a0c51105524fe45c382cb0a8213846aa45418a22506c9fc8b8705960c8422a95e3113d0ace1598aa68a23144402a848d01462e1c16382bb064200ec04294a3010632646808c1b02ee342423e84f5086a1294293854108aa114421696d90b793266288848d288a2e1c16582bb2946326460d8ce11a3e500a64cc32108a614442468b870596528c0418c99257e13846aa94a305960b1c24694450106326495f8133238e13843ac84f519723474ac0854a99734afc09994a3010632e423e86290a425b6a65cc04508fa) (ReplayFast.packedGroup 6 0x514404f8cd704d60c14047845f24ae31643eec6671bb517c608c839f25ba0154a288043013e020c8bd9385014211a466b819724aa09ac12c84590982370cb1c8d22858304641cf804300aa514404f826f00ea04d4096955d05760b1c16084c199f633dc1b5439f89821f742f884c1073e046402194a308be023c1418b870ce23e8a5c3c585171517c6260966b0be113061cf809f294641547d3809f29465074800439f873e13023f8c48d28891e8e333910c89830464021805509821e8c3f8925108aa01c403a950507160aec04f94a3170e2e363338fa0970f446c0f58c132bda305a3f8c04300aa028c44f845f08aa023c18280788f4701549c280a108aa4942260c26f098259ac08c804300aa5c4c03a44c18be20aec16581190086015413780750b8a027c3f8848d288a04dc1b683930716130488d81e30c023d2c67c8cf50852486c99385870af613b427984f10f463e5c334888d1f521ba48d0855707362fca260d5a710621e7426047f18232010c1379565013e10a41608f9f1f1e3d7c262860127463d2a160c2c12b4d17c608c804300aa09bc03a917b0142123408793ea81b712bc21a882f0f860cbc06d4119823217c4a5182b327823a6404f8ea308521fe441492751c6d17c608c85f08fbb59ac94b45f1a9460acc2a0ce4b1c42507471b41198cc204640a2c09f0566051208cc661023209bc04f82b31c3e569c33488311d4a1e74b1184190576130618b828319690e7e3fc88310f3a17ec2c2804103c60a4413bd4b722c60ed443b41198566046433387f0828b199c74e4119813e0acc08c848d252e0aec13b95d7028909deaeb8e34823304647068e251b1e1224229962f19c9046608c85fb028b387ca0e8e48823310a42a088290ff21f746e795c51c3d027e1598055010641ec08c9451013e09dc8eb923718f631e41358259028909de1598119013e09dc83d94a31cba32749fc826105522e1c16385f084ef09dc04f811920f60accb24839e84ef027c08c93c120f60acc21484931c22395c30095a710524ffc713409f80aa046404f8d251ace479a0a2c4592406316204fc055023251449e0907b056610a4a51809f048609ac12c826f0982388464e8c9b1d323a7c71b80c108b24504927935d09de0c2441481e303ae44fc9ff9677029209dc0a244c1813e09bc159907b00aa0464a2893c12946347c41791691b721064b66855d0cce3a3470e8dd51c65027e08c809f24d6060494b82c700aa51449e0907b0566528c2608b8d1c42327464d8e991d3e38dc06093e5228213bc9ae8e91105244fc0a0867b029234747534b8d8982027c94b82bb20f60acc5c644c18232027c9e0907b0566528c2608e211d3238dc14681e32b4e13bc0aa839b28c220a2260d4a302324f0404f926b252e0b1c15d81eb00aa514483d82b30852130472c81351a624db4141860103c632d499387f5105a373c27791da9a6310646984e59832e316460d96411cb2319292fc82926b9306e6378c6b06d5027e2448119278241ec15994a31836115403e8121013e388474c81a11d0d48161638c22813f0acc83d8c1b00aa027c05082bb171b0a345c6409f8912306c08c845500fa027c6114c1b8082015408c93c120f60acca518c1b058e0284b11931b062206040e681c5050648147108e991c6e4f9427796071d21481630091db240a19a471152058852569c334882927fe3a6a8edc6691c71306e020907b0566528c2608c1b1c4238dc8e3c0c118cf0554ad384af065e4d9a260cc6715ae0a340f184c0983704649e0907b056610a460d8c65191a31ac72cc0c102aa137a60dc055023251448a08c1b013e4e5260dc11908da010483d805501422d3c15d8577086e0b06418879d051a32d208cc2c120f60acca51811904c209bc72e839f8cce396208cc2c1073e046494b907b0566566460d925ea02310c423084730c6a33f4319439f858241ec1598cb9073d3d3e02396e48fe31fc4719454188524ffc808451588a6188a08cc119050614547a78d0104c2340412c826b00aa020c234804524aa150416593ed01413d3e28a8119050609bc8e383109b73199c6dc451585820acc83d8489091a32e47088e531e9e38ea160c28d02330b048ed929705960154051907b008a349415992051a021154130811924be078c28a5205a52e0b2c15d907b056609bcacc8c1b24be01049538cb524361fd42bb882d15ae481421a940309523222953d2970596528c64e8c9b2805497e94b82cb18f631e4a01521b8082507c65a520588fa09bc95f81332b324a5c16580451a4a0154a51808315ae500c3529255224a11cc2f793c90c5d476e16091db238f0154041804508d249542468d2520f60acca5182c70596480c8e38cdca4070114234925504c209ac13783050a81471e2148c8718ee327464791c718dd476e02a82c1091a02848b891daa3df1804262944ea3b7015405082c1008a349483d82b32946340422a824304c204648ed8e5d1a9e3a7a8edc48d09a6528c8c0826108aa0acc8ed8e591ca64f1c72b51db84861234159842903c659dc74a8e471d0638cc8e3c601098a4e8a8b8c26f2b32126c0d45039905a10e2696c32f03f12e36b638d1e858332e416044c1865e15dc8b142c1856641ec16094a309824a5c15d839f008240e4418879d171a34b281cc4352b4e3d6e2548e188983))))) (q (q (q (ReplayFast.packedGroup 6 0x19847c4907120625c4c30081e3057609f43fa87c10a82145601e815f0a2915060608fe68a2b0cbc069443f8226134a0e0c1e32aa90466330809f034204649e093a903823e248388e7921d6436421584c50542059c04487a5106a10f431e93ff1fcd07069e0809f038238ac70a8e511cea0e7e277815505670e6c0f18601051a552c97e41c180aa027c14994a327824ea4a2881a104de070415d82c7228201d41598d311a120a4c0b380890f5a1e748318cb51f810ace02a9451058e450415d809f05260684a518c59249e0dac2368b4f1aa6454c2bb84c3056634220e0c26f062a104c0e042b382ce02243d687a50f3a20d4159843f001203748318fc083830ce402a9451278209bc04f94a322f602846118311062a588c22f846d249e01fc03a8283038a1d7400d82410bba18bc38a81c128323d120e0c16715660cbc33490748233027c08c9031016e39e208cc09f00aa0684137811900ea0484b8982bb038238547288e3f0c02057c197828d26721fd43e0928d1c5507061378055023201d4b8982bb013e068405b8f5520120a4c300816718b64ce208cc1c1013e180471f8e511c2a068408c835506a6057c197828d0a820e7c24485148a83027c70a8e3f04de057c1a98123093612343118177234238ac037839b14910e7e04f8e711c2a38fc091826f1cea134c262839f05764ce43fa87c11072518c069439f89365c4c18a967d14b50ace65a906a8383027c0d0826f02320d541a980b71eaa4024149816701121eb43ce8cb50cd20aecb6890348343051470a803d1ca1051601c80371ec9046601a8347013e04640a28e751c2a38fc7388e2b0c0210acae24145816e40b47aa900920523ec4300828f08565a5208cc89f08a65414a2340dd82ce0cbc89c8088813f0154a5182b3013e046402280dd028a07040d0868b0d2a1a6464e8de7231a0a9c39a84b71b9212a438d82951721070664d925710d5068606e814502324fe4099812b00aa475c69282b329464bac1a3845f10d63a1c7258e99028238da0a2c11901ba4fe4099812b024201548eb8261008a027c0a2918d269a21ac0a4845f24ae305c93492eb080606043308d4d1a46370c0e093030fb5037608c8d25013e528c0d0918d0f460e7c06e8541202a425c6ba8d7320fe421c2ff85f304d60d1cae6908e8a83010406e811903421e8c1cf809f294617cc12185412d721fe441887e3052207da2a0d6592225037608c81a10f460e7c8c68d2500aa528c13792bf2b3204cc06e8d751ae641fc843834725d612a4430908e81bb1f7408c826f03421e8c1cf918d008a027c02a94a3010616142a08b8d01b9150635386930d4a371c92a84b70b3e49f206ec1a10fba1fe4418879d0fc61614020811904de4afc09995990f46011402a834725d6117c234808d011e03741418541014206a41f991448fbb046413792bf026604840d087a3073e4634692809f294637946f39109212e43fc1a380410952500488747a3808a48dc0b7932f060a022a2f9cd0102310e7e330809f073e17cc33390908be7020c02a809f02323494022839f0b36528c6809181185e06842f987dd0f4530be6ec8dbb24aa16042d28a2c8f4709ac1a3809f0f46180413583470082090c08c918d013e10a4a518667220a5c3c27387df1052211c21a87d3094a30bc45182cb265e0524b138ffc985f078caa0832b051a07d22f9c5f3209d0e7e08c81a1231a349404f805504de4afcacc8133073e35bc6b6907d2b120d1c975908d10c3134c2b0845f098a30ba1cfc041023209bc0d0809f10c20e7c5c6c6e30d161a5c36f859f0bdd21868c68dc1095210d4690930310510e7e08c826f257e04ccacc804500aa0d1c975845f08d2023406e8541073e02822a0c0830596526a1cfd17102310686a5182b3028a397404f8ea32cd619c474f826f2d3905160a28119246e349402a8cf123cd051633081450cc2046413792bf0266027c69282b3192a325c7248e85068e3a5c71a8141898a0614ae384ef029e217c43087cb1072518c0a0411982324fe40d0934d10d6117c67281c324d10686a5181a10566326c64e811927f201542a082c1a8a22e348a04119a94604640d082b31cba027c84b80431ae635d402a8671212609bc1608075202a04b4aae9451058e5792160d4a3023206847b6941d1f95068602a82c103420e7c9a6886b27f2070cabf439f813e046416081a125ba19841cf4bf382ae580222cc25904d6010c02a945106ba0da422c8c59060a553a1cfcf6b1f9258e484241a185820e7c9fc812d2c9604849e0809f056619840d04b8d84c248149fc41a19c3e3a140d08e96873f0464159809f0cc2396a160c66105820e7c04f8b8d058204645f98ce5a69a21ac23f817897e7027c5f9439f8cc22e1c08c809f073e3daa5c3c26f008601545c38074873f09bc021805500ea046404f839f091a511409b838b17e6305e153831697e7404ca0e8fc8873f09bc021805500ea559408c809f073e2e1e9a6886b054e117c93485f1821e44a418b439fa02641f4b18908c8583198404f82b31c3e3924a0e8e348233027c02a94a3008204641cf92dd058217c42c287f910621f8c3ce95d705220aec8a2932f038a02822f8cfa7221258e480042c18cc20b0402a839f28a2046402180830be20b1c5c3842d2a9a01c4b618cdb00e92e1e163804300aa) (q (ReplayFast.packedGroup 6 0xa9c62d4ce983c600f46964ce580861a6a65dc2a918b709847a74c5388fa4f32525c2cf091e181c32a469b864e0ca42169334897712ec69a835906ba314c05b8c7d232e316a25dc69b1496338c6bf8d3524621a4c1a786a706ba12ec09b84ad024622ec62980b700aa577463e4a4b8d3635fc1ac834f1496106c0228d35246233c41928ce524aa35dc25489b50752273a525c69b10871a4c35384b68d3732ec69a8359069e0c8c19485570846365c34d81210246338c022884301e51a6e6788cbb1a6a0d3c1ae8325149604dc6868409029e1a6c575817519d12bae57583b515b11a6e1ad8359069e1a6c19185210a36510a525c3250646102494e8a6114d20ecc2908a4a99e334d49188327064a0c8c1948c53016e31f402a8043006626441cd8d0c997734d465d8ce9816e31f265dcd3506b20d3c192841b19d246346bf816519761c5468684ed07362f94a6481b9262133a669a92310646314c021805524aa35dc0b09191258e2682672c05518a532ee1928323197633945fa83a917b933961928323075e0f045dc4cbb864a0c8c5e28be5076a302265cc04524a9316e041835b06b20c9c1948055008600cc23482d7252d314e65d80b31a6930be01d8293011251b43d2800d2c6930b623e93b50e5618c2611c591195501c60b28070982f1e4c3c786ed0e9a0daa3a2d1930aae2dec35487452ddd2fce36886a897171644a744b87a30255442d0821e92cf0a3499c481788d614b21a1c4ef26c60d0a3d1c8292749188e2c08b8a8383078c0e045f1ad6e10d22a0c3852c9d145681c87a889371ca431841c181820e6c3cb87f503810b0614682c085970cbc060839b03821fd43fb87c10f9e205caad851485830e6c0e0425b86fe092204fc16b00e31c6c2864035a946027c0388db304b60b040388035013e528c86d90331a4a02dc6728e7a84b7096c160c071013e528c6d882c084b710ec038803527e6027ca518db1206602dc73d886b08be4fd44b340718cc201c4165954d006a0984023809f00aa335c12d8dac80e301c4165c03504c2011c04f82cb05825b94154849a858300d49fc805505810b2e165803504c24fe404f86610a821e8c3119191269a0a9c86c85f1113d188e01a809f0c45150604f8035008e09842a08d0127ea117c236886b26aa39e23d1c43b006a4fcc3d18967970e11523d1c661013e00d41658623997239e22a0d6e5054e320222cc39b1ff90b2e04f84590cc200d4130809f016e40c416593f518a63402165ccb9006904662e28454806b027ca5180351b6600d4aa6809f1b3a10ac08c93c11b4a0b2c641907b0f464b746d68ce91b42344c0ab8966859700d404f81191aba0b2c3338da8859700e404f93c11b4a55346ce842b04de48dc6748601051e5a546894119806a01c604f8d3d016e320c83d86611b5900d604f94a3006a36c401a81190596027ca5190db1cf601c483d804321ee559433890f28597046401a85410c464f0404f94a320e6436c8768f8b113e060414782ca8a8300d42a04a499492275a1a3c4ef270e48a208cc42b006a027ca5181191f160d1c31190ed2066150473d918d20f6439487b8ab389ce296e2ff95308a83528c04f80b720650466a51809f006a41cc21581191cf641ec87b854120664f0496e90ed21ca2fcc7f44541a946027c83d90f7008601542a090ed091a5114a18929711463fa415d8075018254ac09087f50f8214522a0c5ff085657147f44119a946027c01a9073051e0462165d2771fd10466a51809f016e40cca51809f278243b47f484ef0736488201ac09f00aa020c08c8d5b0596366c21693851a4a495415d8035008632041478cb50f3a1eb4673808902a63442165c09f010601546ad842b0596011492a925708d24a5c15d860103c61504640918d011e367c141944d1a21150615d8d5b00720a3c65a879d0f5a01141918329011202dc0a491651a750b2e04f8d5b19ce0b2c640907b093719846d542cb813e01541658da328ce116605b8d3a859710ac04f8d11007a18041479694823304642a0918d0c460d1c692809f00aa0b2c22c80a10302199c24d8a5a8a83046431185411a4a027c73881190c4615045594bab82b217ca559c1190c46349404f80b72051188e1a380451a4a0154a28923725d2228c13593832c110d1e2469445068e0d44a0145f380724f2a2a0c5410232027c22c8667093639da2a0c119008a349402a94a3059602842a085c50b4a340422a918129622eac20086451859150608c8459013e17cc24dc26f0935116602a82cb22f6123405080451a4a52c40d4845504de5662165c0451a4a015416382cb19ba09bc45184551b05046602a862328a2046402184590a8201d222cc05528a2116445141198cce046404f8ab31cee027c08c906f0c464f047c390e921ae3f9444f828f030249da559c119156603f25a7c63d08792ace21586232782046404f81a11cee3e1c8748601051e5a547f24a5ba1ae43a4870842b23dd188e08c86230cce41ec04f866121e12926ae388678fa6219a430c6671ced188e04f81190cce188a3eec5d503e91f6e14882971ca1188e73b85f3816e40ba13ec95503e225a208cc05504de0464021807504fa51442a0d141058e557213ec26f02320154021807504fa0a0c047845f24d254141c5831684fb09bc02a8119008601d4090907b013e) (ReplayFast.packedGroup 6 0x59b49df5257a4ae42a294cd3af262d219e841886725f54a3605b9026a35f030401f8153235e54b2944c47f27a5495e92b9027283a3f7292bcfdd0182495c85f92dd1cde054c01f84af2b4e20a44178833015e44fc3e187af1e16036404493c1218e13bc1d892fca4fb46448345275816e39ba92bd6391fb949469e09229815e3c2a896c2d32259373e6e78f0b016602bc73790a9204e13b40ae921f1efe466424090d10ff21c6c939882ea43f0574020937709624d926e7cdcf204e0544854920589da480e02094c49b9f13b485481610082373c73791ef82b653126e7c0411a62373c7bf51dba31a3dfa8ddc22905d2093a88ac3830db1425688a909521e93e3e1188f8ea36f0c8c1c1836a977f0824acf43c9977e0ec41e583c915c52efe8db8ac9079e2efa8dbc3b9076e2b525d9c3cb07722eca8cbd1bb236d46061d583c5077a2efa74bc47d1d2d095e12b94aca2e319e4af7516d8cf257d28b2c6792be5456e12b95caa2a7071494c489d9a5e22728a2c28522b516d62c785b486e71afc1b94d09808e342268fc0451a3d051601d8144910b067c442467380ae19ca89cc2a92a4500461bf8010822f045c9f8511b8306212625484ed281a51244248850a21f06342778dd2a21b168c26190ff8e924d242459324a1db01f483f93b3041203ca86dc2692ac9425e8c88cfa9abb01540cb95e49847162c61145b583ce16d46ae509382de4d32848c16f2679423e1568632a11b11b4317507f80324cea83ec3230706493a837c16922da4c32835c2c9059a59c281cc4ed031a374a7d4c4af09523ea47ba4fcb9f9e42840c68efc9f533d6c05684249f4f333416b48439896210cafc4fa39eb639cc2568e149eb712bc7ad4fa187e20ff40ee4c518eea3142606c7690eda1d946064c518ee631427c7c3fd18ad3db618483892c85145601d85149e9f3d3ca6d45158a2a02227a7c57d0b02396a75bd3ad26a247d274bc7292779396602d844d1b5e01e26f4c55b260d379e23e945c9bcb0e6cad4881307a1376e11c85710b7d3766142965e9bab00d418c4dd3898a4d4ca524497892e134a6e0c5d9284136ee089844527e216fc034806f047200ca6c9c38d0d8636163c486f29af70754a8d842107e20c421b9c373019e0cca6b7c6db0ad2586a6b6c29d0542416a625c68b2dcd2dd60ac8b6982ce3aa256ccb7516d22b6456483ab15952b661de83b115b12b466b68ad09817302c603876d1895302e3ba8769181504460878111014535b61d883c915b9357630485749a1b1ddc3284cf989ea4d2490f8826999b45ec1fe80a2997f011c9ee807a997311f43949488996f12b47c4449f893e045c0644cad8d8a1bca59bc30305e22cda652c7d30ff64aa2635c4c1097619246c144c1997e130463580af194a3334a778cbb196e0c649ae88330f5e2eac6564ca5997e31ac01d80b9085212ec01a93c11b0a34346528d5b19f2364c02a808306b60d6416b860122f65a542348cb919c5356e02a835b06b256c416b8cc588d245ea652c03518d602e402a8cbf0076123c8bd82bb0526418c6864c958576078c1468dd298d7130425d86930d4e0c8c1948c6b18ca04bc022968501e605c425b4c6b898212ec64a8c5f18d6055465f93c1191a35741cd92fd2b5e1f3264ac4c106b20d3c1ae835b192a0e6c60d4c958982325404994ef197612ec65f8cc50d261a9c6528d25825e011425b96849a2f35d44144cc599760c8c1948c6b0736329409780451a49329663c86930d4e0c941918c65065e12f42578bb4898332fc25d8ca5016a4b7402486a10d260d6c1ac834f0d4e0d741928323097e33142608d8d1b82316c2588d6d0e6a0cbc5eb8bb50e320ebc6f4841917813316662907b19c5331601f91910902010c672907b011e35ec6ab828300a2078c6ad4ca5897601240408cbf0d261a9c6b791911b7612fc0218ca5198a0c8c6568d071a2e015419784b113364952662c325073633146b08cb7096201544da9254998b0c9c192832306520cbc1cd8bb5132212c40198055198932960218081064a329466c80550736495492389b49b9f0304197815509624d9c9bb4dbba5ba12ea6b7ccbf19f63332024c049231a05bc6b74d5b9afe34341cd8d5a9b4b03040f187970f9a551a6cec5071b1f21446bad13f1d6e56a26adc0c1001e503c97f4cbf89760c941918dab1b1e35dc05c80b5190232fc0409191008601546ad8d1124aa35d41cd89909b1f41ec01a8c811b0702bc65f4d759a620cbc6734d6f8d261a9c1918329096e03ea6b3c04522c935761ad8359069e0d746a9c4ef1835353641a852e9a97122c9444d3b8552098c2c9821c9a6b12f42924245848a3512698c481233134be0418327065210b4ab74d2d8c0e11f4a414d2582e203ca690c12f0979347e09796849a130c9c191859328553406139807499f700d40b04cf985120a3c6ab4c7389ea14b225dccf9097602ec05c8c7299f312ec1708359069e0c940408043017602d4658805524aa106c18189b10736340a67ac6290b3d12ee67c8cf5016634ec67c8cf5016612ec0578c7318b634bc83d82771a9533e601a84ba8fc31f840fa4cf7a7a252da678d16310621e746784cf5897632c405b8c5f20f6316c6668cb7197e09de3fc88310f3a0a442c280410bfe078c13b4cf1876a52da672c08119c91fce3f992b498b7))) (q (ReplayFast.packedGroup 6 0x47445fc91f70776313a59fcbf9176209d45ce4b3b84c214422bfc51104c215fa2e5c5c70ba630aa2bfcb3b0afe144459f820316c2172c8f4c06904652d862bb85d316c1172e2e58ce1870a04da626c0af185302dc76d4c279c7e02cc6fe4bfd8166381a59fc511167e006c02692b2967f14442bb821f03ca172c59f951b06c637ba5fbc0e922512d1671a814f1c912cfe2bb832323261b8c5ae4b3b8aee2d32592d2ad22912c365868b251c1a057470c4b2582aa47fa586c16719c127f61c28323067a1a2c4fe9140943f2a342eb8af493fb07945154941867a1a4406445cb8a2215dc5ae840d0dc659f411e8311042608fc0f2857f0b8a0e1409792c7067a1a4434785bb0192193a2bfc5770a2203bc1c2801f002e00a4040846708ee2484544821f05520c1c5ae86e30afe0cf48fb868d0a5a25140ea840d083227f4b3e92c70eb247a4b528e928aff1b8c490847908ee119c23785110b8a03bc1c28323066e04bc4a285270a5a1e1ca8d872f06be1a74b7b85bc8a230e14657959f12822d744a085cb2ad203a41c28caf048e0cec345959f06460c2c28888a307e61034039857e928303bc44c85cb08ce55a407484770a5a0e14657824708f211bc19d868f2b3e17141918941061244ccb7a9122928303a4544894503aa25042eb8a1e951323fc2eb88d28b970e1419d868f0d1655a407488992b3e32bc2e291d1151259f41f983f1081a31341418b2517fa172c59d8bf7076e2c3259dcb450ba22cfc13a8b3a968b2fe413a8bb0964b0e1419d868f2ad203a4acf8caf0b8a2d1428880730afe2bce61485cd184d15fe2bf85c715e606cc5924c4d870a567c6578c4d061601cca7f4b4580ce16fc2168b44989b55a41c2833b0d1e567c65785c516ba2ff62df842d169a111c5a2c57104652a26ab480ed070a32bcacf80df06460cec345868f189a08bc9928b5c8b97172c1dc83cf1512175c57045cb8b960edc54c85d7162d172e5fe85cb16892aae5888adf07722aaa992c239264931361af88a316ba00c4012842d0b8a08f496385ba96c3252c2ea8a3096bf4654b4e4b5d96ba2d845af8c4ca64b08fc119532182ca42a6151871b21514c3670280b31c8d4c1e50a84d714854c0e47a88f109ae2402980c2a50e362aba6a1cd4318ee05946454d4382da058c6a142c794fe2c0c2998b0a8143017c16380a0a5d3399405a8e00a2c34ba405c9160a5d3398496bc0af1df94b3633c8661214d4b1e120912f0b72335a95ac44509a14ace1c2833d0da228aa953c219195d28be19188a2846703b4517422f846608ba93eca33275e4eb20b4c4e702d143b6276932b245926ee03e907f25ae43b230ac4e709624ddc414882f137645a430a8504a4eb183c23d416982d200dc2589448a4e735c4a4352578dde45dc360862ea4a3123c02a80a500ee01e466681112ae548a61049114845f08bc019456d8ada00ca6f2c6af0ba61ba240ac1e3073637941e882e90fc22052385c70b0ead0d26214834885bb08c416e52278cc219c478485af1e09459e041848f22cd48962329476a3b70e34b6b5165a2ca4edc39285910c61459631986350b22162cb7d513b873658a40f192cd296d446ea5593590ff14416a6a913b04f53ade300941285e713bc0c282f31d6e217c00393e8a1a70e6c7f250d18afe40ba866cbdd07523022863c6a30d3a13fa85fc39b1f61413e1cd8fbaa097412c2bf904ea16b12a4a8f850c9ffb3ff488d9104a1531fe483e882f08b649ca83ec0412d793f763468fdc8ae700c40f486a30d3a15ccb6550698d461a3c25b5027a9260c525afc5cf16bd2d762ec85cd0ba62d722bfc57f20261604818457f8afa15fc8044fdd8d3a167a7bfc5e324213c2e31d9124889348240198449023a134a737c87f114d373e1cd8ffe8a8746841fb85428ae308e42b881e89b3354d480b4a0f994a216a287d0a90a1e283c78581611fba366485f8dcf24f93666866850e941f143c92b8f7f258e02cc8138a0f02ba3f72507c4290a1e495c7bf8fdd09da4664240845d21a1143e737850f218e02dc9289026909306640cf95f88a1f495c7bf8849204e143c0b79069216a52ec868805b23ce114c8b2450f8a1e489478548498a1e02cc785450f8a1e42fc83490b5141e39bc9599027091249a49538181029242a44248fdc941f143c85f84e721523f74254803b141d365e022812f00b6114c03b450fa19a39bc854850f02c248a2287d2571efe41a485a90d3204e43347378d97244e3664914847d008a05c4097969f00b610b491b8489270a3334051823118b241f41c480f7236212d428793e0a1a749d4866d25723b541a685492b521a6433473792571efe4ba485f90691e1602cc813816f297619848685069a19a39bc0b091911fba373c83452e9a4ae3dfc866918d1cdd4ad68668e6f24ae3dfc95a84e7258f463485f52b5a56a217c8668e6f258e409c0598f0b271206048fa52c7906e433473792b329563c2a95ad2b51e16495c7bf90cd1cde10ac059902702de52eca1c90d0a56b433473792b3204e1f2cb148fdca54f495c7bf94bb254d4ace92b8f7f1a624a9e0b090a8a19b4334914528d87e61072866c08524ae3dfc6cb8d99251a0154953812f1b2248dc8698667219a17ac9a5827104ba42a4927816124d64aa6157936ea54f10ec92b8f7f1b2e366494ecd91246e) (q (ReplayFast.packedGroup 6 0x46b495a9303006623bc47f84d711e534660e780e902f205dcab48ca988fe21aa653c0b30ae930ae01a8e0517f3375478945759dc602bc7234447888e052458a8574945f0e14b3e8a2f1b0e0c425d0ce3302ba3a322bac5110aea30ac0ea8b8f025e30aa5c7c1490a822c325a2c16302b23ec25a1ce09164b02cc7254b15a69a29de04580ed2ad1213e0f2821e8b1b2c540b681591a3115d61378149089e0e142ba86d1195e081c2f38593067a16341b186950dc229dc42787350f16546c9a68b15164a19246544b2582da368258ac36706c6322c0ae8c1a909f0e141378575195e081c368833d0b1a29dc06f884f0292113c0778b1500d2086258ac46108e2149a53bc363109e052422780ef03aa01a4a8d934d04661e1c6a1846108e214b22c6c38504de15d4368833d195e16341038447109e0524077832314ee4b5418883f12cfa08ec11984611402149c29687211af52ade6538b4494ef0e1413785750da20cf46578149025e2c522bac447070a0c8c56b85750bde1b1cacf92e5273e07948c94575a082111e0a4844703aa1c742ba812f0a811c769a6812f2ad115d638e84478aea1194230845f0616213c0a4844f0a220e141918a7725722cec9a69569195e0cecacf8ad70d1e17bc99285712dee08cc22385c294ef15d4230884f08fe11f4490c44f070a01a409b823304060ada2bac14901de15d44b892b9124214b24b8d34d128b4654ab4492188e215d4185884f0292113c28880ef070a0c8c29484f500d204dc9e9823301be30ac10192a715ae567c2b289450bdd15d60a483850db24d341018921055208548fb86cd0616213c28880ef064630ac95c8ad70a4e4894238870725aa1cbc2ba8945a64a464a490d1f7109e113c034878704661964a8d846908e256041fa85550ac9213e0a4844f0a2203bc1c2808308de02042338477109e565c49081d503562514615852d0d9a1b649268787042a0aa4a8d85650bde1cbc1fa85550d3e4ad2490c08108ee119c07781490a4e4ae409780811619213e0a491d112ae03bc227847708ce02048fb884f0f0e01cc6bd484f8292149c4b8444f889e248400b801f23a2452403c88990616255a38ec12f16191bf67028a771c651a5e0ac816d1fe111662328f1e889f14448e880ef089e1aac36686c70da22adcab480e908b2463434b86fd06162a9237ec501151a2bd456d8af72dba00443b786fd109e1c7234bc52903aa30ac13785f688b3113c55b956901d21a2c19194c316862adcab480e901da113c36886c70d9a1a2c28891d1064611642078b2488b3546c1fa8b8f061617dc34b82ab16762fec22c909515bd1a5ea8d83f517f22fec34b90f4971f022c5fc8aa496872adcab4844f0d160c8c0ea8b25081e159a34bc035035630ac59283f10d2d2c9645193de956f45241c2844f0d160cdc09b840d00b259f2227c44f070a17d6097833c889f0e1419e8b8f23a2290419d851101de00d49a681ab0bea30ac227830703061a5e01a8ab714f237545a141839fca40bc78990d30305113e1c2833d171e290419d80ef0bea2e8413086971649112e227844b090e168234bc3850676098419e80df01da166434b9687062208ec6f745f5870a373c1308d470bea410659f83109b9f1bcc1e187890a51351e13096e9064608549ef85f7081e1bca5d0cba1171d30ae6158d471c6530ae0ac81631f712fbe36f86e10f152e861c2833b055200d4130831122920fc411d951b19720b7a5c7c38506762e3ca8d83f117422fbc6154d498b2617da615ca412a360e1419d934d17f24e7c5d083f50a22373c6a48c2b21ea08542fb4d498e6635226e7c7331482546c1c2833b269a2fe45d083f107ea14446e7856717f5373e9cf934d06220a0c10a85f7220e57847504c2b8e6630ac6a4cc4f19971c6438b90e2989f2c5c3b48b1a98571ccc87390f9260239f25fdcb090eca2c2a5f7c2a906212ec6949865696772cec7dc815d208111666e7867508b12d067dc8e4707362d025d0c38504c20cea5c7c385067609841c28a41067614445c796e91a9200d49a68ccb173b02ac6494b8f870a0c8c20793df06792d0e04b8e0494ef0e6c0c1c18314ed2d061498aa0967705940a78ff0962b4d3495c45118b8a56842884aa595ee2b6c1dc8aa4952b16e430384870afe195a4e2c9c50bb2173454a49c5952e173c58a4971825e4ae24abc95712e227141db8902966708fc02d85be94db14b42b3496d89461c4c354457f8dc20fd4b3e45118afe2cec4b6851116660c4410a838516ba080c1098247169a2d0411f8b43046629b419e4b438bb2251a536c511066e1a4459d896d16660c4410a8b4d16ba03bc67081d5256a17645364b418dc614442e283852cfa10340348137166b037cb438233085a16fa599c96d167647441838b3f16ba1b4452085d90b9a2a5459983b7168125b659d896d167e2d743688a4116692cfe1f886e3047a59f259ac96d060e2cec2e291d1070a0c8c59f8b431742173c59a4b439686173c58a83b717f52d0e54b83b716852cfe37196e122f125b62bf851123a20e145fb8b9d167e1b4419e80df12da27044e1821900d22fba4b6c38523a214442bf8bf7173a2cfc368833d01be2ec44b6896f171e08625fcc40d25712e3e0348b8e97632fdc13a83b715852e7659d857f0a22080c10a824714622c3c5a691e90afe) (ReplayFast.packedGroup 6 0x54244b885d7150e025c53849719506025c561496d8b8a2514ad08323058e0d8c92c85cb070a03bc04080150afe47444b6943b0412080c46d8069014d25b62e5896c928b0c8c163836324b233824a0c04b010201a4019820301152486ab4804b0119172e07481788a83150405a80bb1dc5150681080b31e09116680f80b51dc1029e50f8af081232c1c58285d71521006e2e58af2802b029c03781d508421e1c0a4809d0afe03bc1c287fd0a8202044a0847308ca1164048801500360b7a22cc0ef014e01bc0ea84210f0e05244a0845908ca0e142bf809d0a8224844a24941870a03bc037857f013a029c0ea84210f0e15040a4894112e250ec4fe9289120d27f6240862e92830e14077806f0afe027405381d508421e1c2a0894112e3052453b804b011525b6076808a92830e14077806f0afe027405381d508421e1c2a09279102e24861c2943b01de4744037857f013a029c0ea84210f0e15040408789058e0d8c1018209128201a446d8136902f1844158454182924ae422c85410cae24849be943b08fa18d22a0c45f102d029e0a4809d0afe01bc07785410842029c95c8529244a4bb4394865712432adc490896d0cc638a40b18fae92db38dc0b18fbc9243053c0ac95d51c79241e483816502ba3eea483d043029e3fca46dc33701be03b419182332d0e11c4239958112d9029e04091d1058e0fcc0a488db01da01bc2a08363013a15fc0778385231a4654045845f08c21194a1d80a7120e1b6491482030cae24841194941969a17dc59d4921878601a402d8b4d25922cea483c9071242057476080b51f5d24860d98b270a062cb2483c90303662c841dd8b2c9207407405a8ede91b733842a0c2c707e60274037812f02921504ab48b8f0096023422f80a70dfb1bf438e80b525851c767ba81551fa51bf696180b502d605747a1458d82da0574714451188be118c2a842c7870a01bc20d967d0d1617d204ec57f00de4744077838507e22cfc20d967d03aa07240e786e50d16599c19e851105aa0b5c04e86fd0b1a0b1c4838d1a8b1b1634a5d81611b42057468946fda44a1942288c38500de0fc420d81c9089f0b549f182d6888f0e14ab4833b04661a3c0f442df846600cc023956883570a4c8314183839233ca050c3f1047659f2037c44f00d227f422780a108ca1184233845f070a08cc037833b00e6080c0f2857f06220fc459f8651006a0b7a037c0a108ce11844fe823303c20e143fe92a700de117c68c84470a224744077832b06461a2c36686c725d614a40d583370dfa120458a8283061615c438e85ef0306236c07e46fd93fa0cdc8e88d190ffa0e14050845f089e0c8c34592eb03561b1c233846104664a9c223851100e604bc2b885ef0df91ff61c280df128106ae0e481aa80df1ff420780a108c2119c1c2844f00d2075409b80df254e01bc039845f12060c445178b3f0dca2b5cac849038ffa1e24050846108ce0e14227806903aa04dc06f92a7046607848e88d19006a06ac03984470a220cac191828304060cec3459193264a17bc07e86fd030611fc24088dba2c6542482595f11ff91ff6050846108ce0e1422781d5026e01cc2b3918d08fa24846bd447995ba2c241dc8aa881430e143fe833b0d221a2c4fe80ef195e2264acf80ed1a3225c4223844f0a22474419180a10832464c01a807300d206ac37e95650bde546459f823926062d7c11984790c5d1bf601a81831baa1bf2032c065090e58aa050c659070a1ff419d869113fa03bc44c959f01da34644b88447089e144446d80a101262ab44818a7f081a01cc5ce95652a322b842b28c730acd2e7687a8dd51d4129fe53f89fc95c30b1c2a78e9b063243ba556c9fd07ea29fe097951a92071dbc62740a191b6113c32c83850ffa0cec34786910d1627f4657889901da34644b884470a220c8c050857f2cfa103401a80731856240cab2952f17f61594a8c848b2dee11d42aa40a18cb20d7c050951b03aa240c3b78b0892073c6418c8e0a91b70e143fe833b0d16567c4fe8d19088e240447f8b9d1586111c68c87fd2b3e1964541809723a22b844b885110736236a3fec0ef0a22111c68c8971120619649cf87fd155a0e144fe83371b0a23dc5838afb14fe135c58186e5173a2af404b88da973b037c076830707e228ba556d1d1088e34643fe890787362b723fec903273e19641c280ef088e34644fe83371b0a07ac4b8844f0a220b848e881d500d2546c03983d907ea0fc43fe8b9d0465236e01a8df51baa3b1a3fec8ff11a6241c46d923b06fe08a412887e70ffa19141624903870a03bc2238d1913fa0cdc6c281eb01be03b44b8844f0a220b848e8841900e601a45568d470f0e2e7401988d312060dfc00891e104a12e760768203040e07946f78ad718562e745a04d4793fa0e1407784471a320cdc6c2844f083201a406f8035035601cc288832311ee08cc95381e50afe464c3729667058e361a556c44f01da0e1403980691a8e03bc2238d19066e36145568b069a8f0c8c36f95a10bce464c2f081e51a8e213a556c44f00d2346422391d10f121e1c47f8ae1162e08cc10183b915593616478958111ea135c4808d8511f11bf637e8e469b0f2b5c6e84d47860e09024fec385067a1a4406486d10d8e1a2c2278d192ad2111c077832300e601bc0348137081a27f48a083070406)))) (q (q (ReplayFast.packedGroup 6 0x316c64d49718ec62792490c6ad12421d8c3f7c7ef112e24424b6c4ef1bb1255e02395fe928b159c4ea432986460ca46b348a7a9de130430888a6928307ac15848eb808e576a46dc6711921229e0b08d76827b04f4a5b484f8caa1d622bfc57f2c3120260598dfa8e3b1c7470780af1d551c7605b80b31be51ade3898a008d47118431a859e8cb7382c05b8ee88c3f187c72a82851cc9187e144828f20bd17d67d682911f7516f61fa875a8b5338ac73981571c2915fe05b80b91a71029e02380a68ad7055c71445298086022a23cc3f307e2596a036c26100d9111e0f780fc88870584a6f43e5a04202dc734437d82c24292163ce4f1dd602ac803424d863231320c5c28b232d03be1449196814f0954427406f831a4f92036c047255a01e2025ce430166380200dc0b7017202bc76c4015870a01bc00a835f0836006c09782552ad1006e1c2806f002a0d7c20d804b0035019e7ea815d02b242dc8c68e6680370e14037801506be106c033838500de00541af841b039e0754077852923a201b40538bf500360e14037801506be106c0ea91d1167a140c1c2806f002a0d7c20d8301025e1c72076c1611e01029e00d83bb063a01b41c2806f002a0d7c20e8761083607240ea822718922d6c5128b2d14461b5c358837f07ca029c9928c470ba22444446889510da20243f6810b188203b419d81eb049903b634886d109a2311421d85a8814f0dfc1c29569067a07ac3688c450bae247444a87ed049901b61c2806f002a0d7c20d81d501de30e41c2806f002a0d7c20d81d501de006c8e883bb17e1006e1c2806f002a0d7c20d81cf03aa03bc57d838500de00541af841b039e0754053871500da006c20e87610d6e089c5838a9105d20c041bf91f0814f01bc00a838506be106c0e781d500962c22036c38500de00541af841b00cf1b1c2fa401b8b8a568400d838500de00541af841b039e03b2025c12f23ed006e1c2806f002a0d7c20d86d10be9005605385c52b42029c025837d0ffa0054037801b0b8a0e14139806d00ce01cc0ff818791d623b4019409d88d2196a00dc0a700960df400a809d070a006c3688187195d006e00a804b06fa029c4e285c5070a2d340c5801b06761a3c03485bf085a111a00dc01500960df4053818b169a27141c2801b026e03b60ea80908037006c05385c50ffa0b1c1b1809d0afe4744077806901d9062e544824681db0cdc076832311b65a1c0188ddb0b4236ec2218bb08037029c025837d002a027403783850d9a1b648fb82df030e024407685c503fe019c039801b11ee2cd20c3c5c5041e27148e6856b0b7a2a548e940a7870a061c36680a70f0a1bca053c06f030e0b7c025837d002a0b1c1f98363013a15fc8e88323031649643b083850db203bcb2d83d90a8209a4053443f8c8a0faa053cadd014e2c2a0c5c06f030e062c8fb42df83aa1e1c210418b825e10820c3c18b0afe061c037843f00960df40c38015058e02742bf806f070a04dc20882de887f04bc3c584208317061c1c2847900960df400a82c706c615fc8e880ef0d8e567c19e820311ee236c0348aee830f0e1423c943b00960df400a82c707e60f6404e857f00de474407781d508421d843c4861f030e2ae453a8ac715862afc35d8941150e244444692330e7e523c29885330c76190455d8ac1223e10fc35184450bee16f20c3c38501de0f64a1d861f114e2b7c5408b1315fa2c3c35b8187152601cc5784187863a1b5c114837f1222223491988090e7e523c0c3818b057e3eba453c38501de0f64a1d861f0d6a229c58c8941153608a41bf891105d647c24a0c209055d229e30c86452492229c43f82f10d05187e5718b1b158a2c045888b170e021aec322873d114a22444888a9900e62bda23cc04b06fa005404e857f00de47444a285771282255c23c81d5084218c43b0896d12e2187c1498e6a92e32ac432292490c3239bc341496d95c609d45574957a3a20054025837d013a0bc44a0494580960df400a91d115560e1465786d1067a081c07791d1002a012c1be8957058e0d8c2bf88db00d22a924a0cab5158a0ee454e46b78d621adc58b437d839e0df2025cbf7009524861bf82290499012e025847f231a2482053c7011281012e00a82c707b202742bf80ef070a029c366948b0db24f3c39987350ec21e1c3c286f9009625065858abd15f62c1c54886b10c8a59fc174404b870a1b64025948b2452022a174c5d91221029e00a809d0afe01bc053842103aa073c16fcb09273e2c2c55e8b070ec60bc428740a78ffa005416383f306c60274037832324b2172c4a280ed014e4cbc16f88d101de29ec1c28a7900e6250419d959f0a821a44541956509ae546453e42df86460b1c1b192590b960274997894501de005403794bb05be2ae456282e9016a02cc48184a920310ba64b884a9145e240a16fc01506460b1c1b192590b962514a5d91d100de02743fe896d265e03b40778081232a022c230828305d2090c033807304120b7c0f0809715ee25c45768a1f095228be05d8f00943f3b5ca088ee485d3172c99782b112822a3404b82e907363b124b8cf150e363c3a4b6d4bb01da022c47282b112822b6a053c5c5128a0e1419182c706c649642e5801507e60274037932f2b4225b46578273014e1154a5d8971157e2a0454982e9012e489c78349718b8a) (q (ReplayFast.packedGroup 6 0x4ed2561c47308c232cc65889710c5d0e5e00d82a5984a3b6a06ec0dd1dca0a941908ed901ba19e4772432195863b6a152c0dd1dca118400e82a512b9037606e895d06420a1c76c432181ba11cc230863501ba25742398461196632c44b88ee90cf63b8c9aa828d1dad037676d80dd1db20aac1548df71dae0c64562858113c618a44ec40dd81ba11c4230842f005611a46598cb106423b7c1cb89cf15db1b2c25b439789523b6a06ec0dd072d2b7e8a6807a872f37dc17082831db611c4230802b08d232cc65882af072e0c84a8849718e3e1c94500439788e61184317820d2c21037606e8edb08e610c42178469196632c41cb8ed7158e0a0c1558ed903c6455c77189fd0b221aa44b887430f1a176c32849719db23b9c16c82bf12f50e5e2168edd08c200742178cb319620ab48b294891dc62e1c77385a513b5037606e8adf072e3ba476c8407084225c2570ca65139925c61da89b122621d944f243979dd22b7c76c840708420e5c4a989b0872f3ba456f8ed9080e10844ca8aed0506037438c8edf0e2e3b9476d847108c210c4217839715c237dc01d8ddd0292059c2968eab096a4e7c8de897095c30ab4acf8ae095db3ba456f8ed9080e108406e87191dbe257414483cb077237dc4ca89b124a629fc570d13112e325c44ef4adf9dd2037438b8ee51db611cc2308635158b0a0c15582a91bee3b5c18c935d03c6160441991630f5e0f342f940dd9db611c42188ac515be0a0c5618ee505560aa46fb8ed700760c649ae81e30b8a160441980dd146a2d9c3d78eab0b3a3b7c2f9814927a92b7e230801d12e62b1c77282a5854a2b6e0478df6958f11cc2308634958b3ba476c8421080e278a561cd511bee0a0c15388a71dad142e06084ed09624ddc414882f227e1f0c8b4850a94e729cc1d08aa0958316040fb45478a8e549255fc0e92ad12ade1f981ac80db0984036914f00fa086c3688a408a7314e415d87390cad2ac602d845300f52aae3bf8758954b48bc76c4a95816a3b922fad2ff0f924c2206dc0db0bea3ebc144828b050a38945588fba88930204021844881b73ec42fa8faf01b63ee454a82451f592a562fa8faf15562a9206dca9501b63eb4555d19115563ec254aca951c490a6e02390da81b717d47d78aa5156e3ef414d8fbb0bea3ebc6828d03090202d476085af00864f4c02a9389294e0b441698fb11f6605240c082bb00822afc41888290f3a210499c845b23ea3edc3f892d300ea337409080db1e7d2afe21a95a709523cfc8c68fb4957715dc9be4ab78bea19b47d7429b85363ec2555c5f51f5e0584555429b8bea0a6c7d74aab816a3b0254aca950beb00d47608aab156e41ec2fa8fb1156e3eb483d88a71f752ade01a8ec1156e2aaa55cd4fd026d2ade435847f1f6a3ec483d8fbb269a052415382610e3642d42bb8ab5a55a08742e592bc956346447d64aad8aee486a555c0af1c492a9605c8e24953b55f40514a9b82c2006a54cc4a9151a2a5605c8fae951b00ec0ad84ed28912a2e30385611a96159a02ed17b00ba0c44ace825294330c041818a8a8a3f147c50c4a89871a1bc2543c3fd26892a0e1fe95e895031b148a64a7f8d8e568a19fc6c7070e0cfa08ec11d29c929f638591fd0c6929ee090807c94f305ec07a450588b612a4282463f898a116c53c88630c7e14d253cc4c510762d3a12ec25d00b2015cb2a425d80ee01e412e914094e310646f449c58c5e0aa42ce48eb8a3612da46dc601108d229e0f185850bfe1fe4678907c8d4f0a3c6a7435b86b61984260435b86b61a9c53d8c808d4f0d6c25d8d11008633949338d9b138a367a1adc35b09811a9601a86158b8a0c621adc61511d612ec19386930d4e0d7432486a50bfe236c2d784d106b6319419481711a490d6e1a7835906ba0d6c60d8429266e322427a8559269219d464f46a5864e316c0218ce50092499c34986a7097e1a94308859f114e33ac6af8d15243e36da453c8a719da33644e2c15d14e1229e4538d6103c60a442c28d54914f2714453815d1a0d271625883230b0a0cbc5ea48eb864e00d425d89c50c9235cc6938c9b008601249338cff243e371a30ac327097623ac6d88dd70982192464d804319ca01249338dbd19fe18546e348eb864e23ac53c8a7b0c92130253dc327006a360a475c04319ca012493384c111d6368c6cd8d9f19ce10ac273816b0e3652a2475c32720f6130435086930086499c39a80490d4a23ac2cf8ce50d261a9c25f835d09aa491c53d8a7d1b7e33bc6b2816b215129f692384c51b6e33ac273816b297d29ee6188619186529e619388eb006a31e46408c5f191a130446d85af2236321250fd359295523ae193803506b60d641a7835d18b623ac26096b318d6287c62f8c8d190a10a4a5585ff106e354c40748eb864e32ec13088ea94ef1d249434a7189da10ac22e84c0914f10ac26096451a0d0c9e26083270ce2362240bc28304350c9e40b8d57008e130425d8327064609a44ab821b0aee35dc1418a7119c600fc45392dd1afe1c6cb094a71864e205c6ab8047064609a410d82831aee255c2bb84bb1a3e0ca4252814902de145463e481794e207ac40b84c094eb30346288c1094e3288c6c681eb0d4a1a4c2cf8d770b0a0a441918b6f064a2de42ff8291076a41f2517c1cd0145288e30884c0943f31ac64049c598d6) (ReplayFast.packedGroup 6 0x143a62fc65515870c14808481588e21a3456147df8172118400e87df1cfa499c8cc808d21ce3e3425c84ad13fe0c0c0e989ce8fbf118400e87df102a499c8cc8f9b18be02d49e08ebe98bf12a42af84b913fd20563ef80b918e631942398431003a10bc015802508d210b46508c9f1c4604bc8f380750bd6205474d84cd098a283433c855f27223a9240ac0b9278202d470547df81721f7c64f8ca118ca00740128469016a382c0518ccd1aba02943368ea68fbf3194230801d004a11a4933808d18be372c6e680b51e5650cc0518197038637aa176c39b03c6205417e82ed03ea56a43ef4c5f88c200740468149011e0a0c01f80b9004a12c49bb963910621f8c33c90032322317c0f1832f03ea17c4121812100e931ce230842d1d12437496e919921fa3fb4b1c8f9098d753346f84c658172319433f90f498cb0074216802519ae3114121802508d202d46358ca1193e382c0518ccd032e57e46324c6b88c24b748cc8c5b212e31966a28c5e988b118475092dd27a646648838fff029231147d24c5f88c2397c96e93d3233242247e68149188a3dba62dcebf1e56313eb1c8ed4989b0ea44e34c47a00a58e48854c45807e142a620c01d004a55c2619c6c90b3130c625784a91f3522f626b84dd1179308e47489b10776278a60fc48d010613f493a42138256018a093c203042600ca080c101036e049a60ec05b2e05012e721804b017600d47324c1b8cea19a48674ad395a61dbc56a4aeb95d60ea41e08ae297db059c2f94adb89da055cab047378ab246c22fac59315b6387473b85770e6e3a34719839b0be92b0e23e869f0e464d0239bc7370e461a7c2c98e3307362b6c70e81551926163c2cb8c9125aa11f45618e772b4e20a489f92fd09de3a542ac8d348e6f164c719839b15b638740aa858f0b2e2b0c1d38c911926387406092d5183620a489f92fd027e13bc0c08e950ab239dc70e84af17e21cdc2a6848508aa2fb260dd5a71ced2b0e2c98e471586164c9864c1181ee59840794adb8b2601346498c9115b6381465380b5025e39a415482612df92b6e2c98093185639a456d8c9319225a3c3368e9e97ef0d4c19e953a97ab139ca944bb18cf6143a59ac16724263e0a0b1cb3502c605940af8e1897372bbc8e6865095131e145444b9797361da45cb4b8fa14e0af615e8f1697172fe478245c186be16fc6b8456d886215b22b7c5bf0b8215bc3aa848b0cad2e1eacf80f896f356848ce80f896df30748e68c1e96bf1674154859896b7091c2e989f4969f044c95a48478852211a5a6c92b2b4911ae1c7846a967b1c0c36087770e5d15ae0b3856b1cc92cee1ba8de4966b5484707816b1c851cd63848734964f26343b8898a9637572401695be9633582c1284b178bba554258ac3f10612108a09bc13706c2107a589cfdd0c524b62588c2ed07ba102a4ddc04513752c161c4830b08392c060e7928095ef0e24185841a95e70e0420d4af186f6102c8f68de4923708ac1274191a7ae1142084c027002e03ca04cc09902120642457c91b124e136c457414d829a059c71f814b1c5504a6094801495df194411e865695b7391c561c0bb006a39a24a9cddb0b7e10c401949418c0e19420c1c10f030522ce02081f691030af4851466389da3f520c5c18b01df03bc4408e5a8a3304648b3446b84622a0a190ce9717165192152c1971f8d0a2608784012265046627b847708d6308a06ec0dd1dca118400e8119054a0c8456d411988c2007476c80b91bee023c76c80cd084204642398431085e11a42168cb319620a2476b866308360d7c1f783f10a32254c77382bf12f1198e76c811901ba3b942168473086210bc2348cb319620d4c1a882d50a32198c77345198a3216fc32a45198b2a5882144c0dd1281046606e8ee5019a007401281190a323b5c14482a312d20c84445c41b250247ca28cc519003a00c406682eb0512106a28cc0dd08c20a944358df685d70e041c482208513046406683ef12a626f208cc0dd1dca033476d8031003a161476b8119043e088414483811db2106c1f783f112a624d4175897882333b6c06e8ee50afa3b8c2c28ed7019a11cc234838904c63b6420d83ef07ea0fc44a98979057e195c77340dd82323b6c06e8df7019a32cc65889711dd210841cbc67b0631046606e8df7019a11cc230801d004a10b431a80b91db20934185811900f103760668edb08e611c42308431085e11a46598cb1158a0a0c15582ad1db2108476b89710082078c1228ee30c5e15dc2c884370d5220c43ce91451dce1d0c44585190e25033676d80cd1dae037413b8ee481bb22cc76c801d01ba505c6fb40dd819a3b5c0f183971db6010421b88330f5e03741478089077e458a459cedb01ba0e5c0668ed7008210dc17e88310fc60a640fb4397819a3b5c76d85851dca16042bb80dd08e611846598cb10c6618bc4b88ee9080e3b6418c82ab1bed033606e80cd15de0a2615482a7054a37da066c39701ba2b146fb80cd15860c5c76c40cd8aee3b6c01d843710661ebc017820f04c23b64144896112aa02240398149116653040668eaa95870a2417e892e872f03741cb8df715862bbe1818ed8958b118400e808e958700c41538a2a872f0e5c562847308c200c400e8ac305524eac1114ac5872e32c46598ac505522b0e76c8ac3080e3ba2562c461085e))) (q (ReplayFast.packedGroup 6 0x3f438a8e7718e617cc3d6881919c20cbc7c386590b7e0d7c41f8ce321a60f5232cc47308d21954328830710290e5609b8cf119da369c2348473299a035c2308431005610b41a985bf0caa19444e28cf319b24e3c366863327160c1c18280fd072a196419781331f0d33ce23984610c6a0c1c64049c588e611842188a010e06271431a4cf188e6118492b4cef88c210c42178cd30b3a4ed2378c47308c2481c37886c30c5d33b633d80d6986330c420f4cd988e61184218802b08d24e3c38191ea996302bc7864889815e3c5a2edc0af185504de06b847308d204dca6686691b6504de09b847308c2035c2ed82ab111218bc00e8025196232042f385e900f132c63348e7b08e600740128469060e0c2c32a8adf8bba01e2444c13701ae176c155847308c24d54170835b086200c400e802b004a11a49c786290cd239ec4448307061633aca2c912f1bfa0fd40598e3f228201d2444ce5108e611a43a98659065e385440a8657271a0c14671893703e2276240ac01d005e1c0c898934f19c603e407d89d503a205ea3a9c0d71962475232cc0d719b226522edc2e106b611cc2308635085e18cc907870326aa007423486690cb225042ed8591011e0a347284659a0f639ea09bc13708e611849aa80af006a3bb209bc2e106b611cc2308431005611a440a8137271e00d432c87ad0be602bcb794659902a11a423082e106b610c4239802b026e4e3c150935510321964acf86c114021c245a28ce119c6159c1e189d48cb309bc06b881508d21184170835b086211cc0158137271e1c5415085910c5231cc2b38a211436250c3ba95148b2311cc230842f0c66327c381920e826f2054170835b08e61184217862f0b22483c32c80d7003a009413781371902179c56f413784de00740128075071604da32cc0d708e20074217802508d210b413788891966159464080752a32546c32c87530aa933ae0128469060e45ea444c5e711121bca659ca210ede289240ac08505c20d6c239846101ae00742178025196618bc2c8920f25e209bc03a86f3025e12f440a817d166a339e482876f1201205623884612b1a2052659c46908c20b841ad843108e600ac9c79355234e0a8401c8c7301121eac8b487ad1032021406b8025196623941cd86691fd24a140578ec699671c5406b801d005e05f46598ce119c60f541cd8fe12e12129409780f899c7035c1d4876d0eea2724ad589c299c31c5406b83d719b31db43ba89ad2b5626a2659c0d723aa2264658d59f0e06321264fc9750ed225ba642cc8519371db43ba8a4499231da44c74c8d8eda1dcc5234c8593ca1da44ef4c819902278c3b789de99031dd43b98a4298fb1dd45104c7998f21dbc3b9890103a6277a63cc9051486074c3ba89e298e705b40ac8fe0962b0e2458a4c138586304a632c5c5086231cc4a485d50bb228b46328a3a98e710c42e685cf0b8e252c632894698d717342e7894a98cb1b0c5af465d846a170a06bc65d01ae316a62fc6cd0441316e62d865b006a143c05d80b91c99316e05780b31c99311e00e941708410d063698340988b26541da89b0973b147407584b8914f251c2ec8a308cbb007432e850f282e197428780d708c20074047886b05062e746229057114e405a622c0b3006a3cec4538efa973b40d405980351e312b0e4a2895d076226524a2c3ab075225523efc7df12b20f2c4e347df87620ed44b9465d81ae197405d90348f3f0f348b1465d8cba1f7c336867f01ae02ec8298d9920b1197617080d70cba108418189448cbb19b432e86790cfe035c25d847308c210c4217802b08d22b0c88c911727221e7c90787230c692b0e0f5866d0cba035c25d847308c210c401584690fbe4e443cf90112912164496247df8cf2035c05d90568f3f0a0c020866d0cba035c25d8473086200ac23493910aee10dc41887e3060222ca32ec47308d231aa06bc0d70fbe143c230879f1cfa21ac32e90748f3f1f7c28780d7006a02bc78c465d885a035c86e87df0a1e00d478c805108c2109c00e92672332505c8738f8d21f21e7c7f540d78fbe143c2398461086200740128469085a035c561808524ce4664047886b282e335c622803518e648441828c5b0caa014432e9357188e3eaa32ed0990cba426a561c42d173a035c75087df0a1e00740128cd704c2397c9ae8ac30ce23a925cec0d70fbe143c62f8035173a02bc3338f3c98bf035c3ef835b0a1e00949428c25186311a423994cd08620074012842d19ae49bc9088c5e95871f7c2878ac3006a382a561c829106a10b47448ca101ae3a843ef835b0a1e11cc00e802508d2557c2978ea70b46195466b926f1585035e3ef850f08e6118400e80250b8a319418c8c31282e4d5472f804118f210d441787c304de01d4090812f1c460cbc06b80c11c7131e63ef850f06b630c42e28c6506320074a0b847308c24d5472f80411c1612942548e93085a3a24650847308e21184218802b08d24e442bb8591086e4b144148525106a1564a5284c51d3530c6230801d18f2499c8cc8c3118f2007493387df0a1e1ccc230886b003a02348cc9267004a4bc413784b9067201d4504899b039e0f044e74c798b8a1f7c2878c6506320d6c239801d004a11a42168e0b19423a2475292f104de01d4097812d1c46569c41488350a5e168c3308ea723861952632c7df006a) (q (ReplayFast.packedGroup 6 0x2cd42d446f1839e01d2332c02508d228ba32cca390ed228c22c8c9a90ed226b21a2ca070ed2282a15ec01d04a300942168cd6826f179c03d409d826e0c0404e413788e611842c881370c5d092e1288345049504de2c881371af235dc15e809d0486035c2398461086200c400e802b08d24e3c32c89d90cca416c11091d50e064e7c642466583d607c43a9899484fb09f40f681ef1349196609b8d771af210842348461086211cc015938f0b22196420e83f507de199232cc031003a0e341c082eb0cb2416a332c473004a11a420e964307e6195c0548ce28b2304dc6bc8d7719da428c06b859320b61994314828d0b22179c4b0466581ae0af4676813721460bf4378866513d51bc609b8ced2146035c2f38cb30ccb027412181370842007401281d500e90bf64e685e719010af6676813701ae100c15e82fd2146199464087730bce27e2332c2bd08e611843174395ab3e26aa17ec2fd01390af6676813701ae0af420390a2857b04dc06b8665057a0c8c366839514021c0c64d4395880e35e215ec13701ae0af404e8243072a199409b80d708e61184218802b08d21bc42038d7920b64e3c32cc42f0cb22bb400e842f005e10b407c80fb2a32074451089ff1103135c5064659a13e12e432c8f708ccb0274121813701ae11cc2308431003a10bc0158469005e1b7c3609159273e274c1a78395271e12dc07c8407213e3dc482d8659895a0cbc4cd4395806200742c98220857b101c6bb409d8cca02744409159273e0d3c1c88933072a0ea449a409d9102199415e809d01ae11cc2308431085a22c432c91270c6617bc9c692290eea270c1d489a88cb3035c32c8c849163196406b8c850cca0274308842f0dc21c0c260920e9103196449b866501ae220467f8c84910319643328937057a0ffca43888119fe277a440c42f13aa14fc4e884d7139e1d9e36588ea8ccb196404e80d70cca2b1c640475b948a1d9c52146658cb2220406b42bd8cb2035c15e89370eb6035c09b8659057a24dc45886df12621b043b682ef129e35dc33248b1926e1dd44a543958dbe11cc2308431005611a4384938f1de90af632c809d026e035c4588cdf158e0e5415e8ac2958f11cc23085e90c5d2b0e5c782c3057e3bf2458d1a719e2035c09b809d0cb22b0c5639115026e035c68186f1080e416c230801d011a46640e388b11ee1340e4bd89b105e20e6c7e74cff87224562662c30312f52b1e0128469015211cc6628407158e3f3c2f1839b0caa26fc4bc8643171d33160128469015225ec48a82f1012e3bf2563c4071f9e0e6c3ba89c295870abc1ea8cc5158e25744b791150ed625d48988ac312b133c6134809c99c73bf48538fcf05860e6c4bc46f1880e102480c4659813a04dc239847108c210bc37883890cb210741b1835907ea0fbc389920f0c5d337e239846108d219542ef862e8cb31bc41c4809d026e196420e4cc588e611842f486328cb309a41ac836301ae04dc1fa842108d21964218842d08e61184015938f06c2007421782af011a46641e184d12456073c66f48b1865e268232cc47308c218cc2c985e9193e118400e86588de322c44a786f101ae27163b483c3129522c64588137247d22c600e8025256d1bc606b894d08e61184317876f1296364c4a1409d81ae027437888b1071a0e24671894c9163035c64089c5110324dc3adc77312991bc604e888119da04dc8518da71b52035c2398461086200740158469005e4e3c203866b21e6194438191d5269e1d6c49b8995139e0e3c37888b88eb700740178389071624cc49e88b10de303e4906409d9102027406b8ced026e428c6d38da9080e11a4230843108e600ac9c792070de2277c3358c8521e61c0c4ea85c10eb64d3c29f89cf164f135c4e846f199da04dc85180d708e611a4b2186550cd643ca04ec88119da04dc85180d708e6118437886350c5e3204662835f164e0272662c13708390af60128cc4813b2524012846907e20fd41f98931129e027405486470579338e3b7894a910310c421692110b7e08f44988ced026e0094234888122f63c4a670c353231d3366218842d13b6484449b4c73886210b45169211128d319629f84cc986328ec2e98a2c8b8311cc2188469085a1702593c20d04e527161c886f090331b84332c7031401033e0678f648cb3023c1eacd6d1cc20a647284395964e25ea155c6c30b3904de1708137072a0d6c21684310b76035c2398461005611a433283d50c664e4431782a90556196440c85c718ca17348e48a3090330a0c87980fd21c239dc0b686432e3617ca32cc47308c20b8409b839506b60f54319862f01ae10c421685bb145a196433490f28cb331942e991c914750f56239846101ae04dc1ca83d50c6a4044332842f2a7e336432c46659b5219946d94659826e035c1ca83d520221964018801d11062056668821a8cb311cc23080d7026e0e541ea86350e1210b421885bb193e321436c8659148a27242e690d28cb31da432c89c3061209d44c546d994761da451f46598ed219044a585cf21e50f5621684310b762d7c31486c3190233cc1858ceb07aa319487982c31e250f564c5876f13190e5609b80d708e611a421694cd19e233b46d3839507aa2e6c66c8c8107ea30c21eac395026e33b46d3842d08d211cca668461086200ac3199391271618bc14182ab0db2) (ReplayFast.packedGroup 6 0x1a840678149003a00bc28d80fb0151053606b81290e5a0bf44ef89e50ec6278c0a7814c85fb0bf4067472d81ae033c09b8d07019e14ac09bc0cf029204a404e80d7003a00bc89886a119361d6c38481370e5a03ec29387da9937035c09491310d42033c0a4809d003a00bc4ef89e50ec6278c38481370e5a265407d8c9a8d431a844ea4b45875a271a3adc75b0ee21dac52342fd82922d820a6c12913aa033c217842d0b52053417e851b0ab222e44e784cd09b227420a7c09d026e033c09480d70e6600bc0a4801d1a22275428d80f5029211848ca812f168a38fc0a78e2a9a230c8c36688191a0f1dac1d689c89997033c0a4812901ae00740178ccb01f6341428d877513a934160678149003a00bc07d8cff8d9610bc25b4ccb825202742938995193702a439943a589ae22e4ac089d0815304a406789d50a36273c06883b313624e34384802508d23d141d2814f122a02a47aa8eb10ab206347c24b3d9b5619dc1ad452781ae10bc3b585270d9612f2293c09d0e66033c0a480d708e211842938b3d08120efc1d68f55135a26442ac91ca967b2cf489883ad132203444da4b3d941603444d647db877e26a2295c3ad13850bf636691a8826f1b3492540cf826e035c3ba82fd019e14ac3ed852114411f6e17e87da95c3320406b4a018862378a17ec137019e14ac04e80d705fa148459e88158eda28a217ec2fd026e035c9cf872f0ee6326a397c031003a205411142fd85fa567c17e8137019e14ac04e80d70fb6148436691e30d410bf609480d705fa320417e852b019e148429189ff1442137426b88c12b022832350ca290ed6288217ec2fd0d8214ac0678521026e027450086a10e5d280636086df14021c244d0866f875226e217ec2fd15c226ac4fc866f14ca2532337c13706de027406b81f120e219bc07e85e1147a0bfc32f91b28cdf19bc06b4ae1826e25463b980d691630f0449942fd826e033c2958129013a035c4588c8112a20bf2458c4310a425a0450d42fd8ee628d209bc129013a035c21881371162167c2cd86c905f922c609489d9026e033c2958129013a035c45889e3190218648388ae1126e07c4acf899495c304a4570413799fe04a409b80d7190234149cf8cca9a0b00c400e95ac99ff033c2958129116104de067852b025204dc458c52113a904de094809d01ae10c400e802519023344361914d026e1662067c129013a033c458873313c5332e06b8031003a0bf44e685ed0441033e04e80d71996033a632c42f085a3192067c09d0e66033c3ed4ac7886207b40f789ab146a23d6368859e8fb7035c0948c80835b043c2a281ac819f23d43ed8c9b2b3e326c4d5836f158e033a401c5ed13f1033e4d5809d12a228d435e80d7129a07c4838906d019e0e4c5408a090dee12b44fc83330bc2200c51e8cf190da197c2a940cf885e033c673c6c5096d033e465801d005e28245c380ce92a310c44a84c9b81ae10c42178c9b042a1b0c4d58c8d189b46f46264c9b806200749cf8221158f29944fc47db91ea0274018801d12e61f6c5638a350446087c441826305f2186c8524ac780620074668939f04352546361859e8fb723d44b9809d0fb523d604e87328fb7118400e808f0fb5229e21885990b3e17a4669452b8a56229a458c09d1996035a066c1b9012e0332295c12911d2035c2958775120114ae47c812911d214ac92688ad0a3623c42388461085e10b4b6b835509a2136447a452b81ae11c4230801d085e00bc482852d0ee22404540939f0d8a09b607984bc8253035c238846104da04a40e988b107ea14ac4a8855923b6521c67349518a5609b409481d3114f027406b873319962412295c26d0252074c01788b107ea118400e808d03aa14ac20e838101e62b1c2d48559290d14ae136812903a60734458913108c20074046866503aa027429588a7003a00944a8830b00e925464ac890b12a204e404b8ec68a5709b4094801d03aa009429548b184da04a40ea809d01ae326c239801d004a11a432b852b9eda01d2094c129013a035c399852a825333c4136812902e229fc0b988b1013a035c67f8c9a99e309b409481cf013a035c65987330a462e5e51088c109ba27fa458c09d167a0e3423080d708e232b4292852b99962892094c26d013a035c239801d08d200bc2958c9b299a33c41918381025203d49e18a0111621c0c6568cb2916322c406b809d08c211a464d8ce319e20e0420e802f0a5609b4094801d2766098c8cc8473006210b43288657172e473c183821e99e3035c04e8461193614ac1369199003a00bc07980fb19e20e2c54086cb0e5e1c0c5cbc09d01ae338c5cb841c8a5711c4295809d08c21ccc2938d038d9610bc25e4b9788d211cc32b8307114e2e5a67fc46908e6195c7b6865119c60274018801d085a0e348e7841d04420c1c3ed89648a57118400e808d0a552b1e563852b88e2118429585a911f133c606b801d005e03cc07d81d5150232ca62fc031003a0e34b7c4ac3806200743648c5e8fb71f6c561426d81ae027464d8ce3084222c420f951b04da33b600e802500e9338e239846919bf0fc4b7a4c9b8cea19a487b4b8f8c3225a25b0c461003a023259ac24d184d2b1e3329160958739e414790709163027445880d6945f546c03a48eb817239e2458c6750cf643c2453c2952aad1d4e5b088a68b53)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65412d876105fa263411483150622176420a943b135647c46e042fd84b625341bf86e705c210c421685d905fa0c1c3c69127147a08ac8f8894d0bb21d841bf801d004a1ba4a1086b11356282417f807485fb25342ec825b0ec206541bf82e108e6118421889730c6a0bf418e86a30d562c6218ec25b129a1184239863512e60bf42ec876106fe0b84669831d14121ac458c431d804a0bfc95e425b832a1b9c218842f01ae040c0a689e3148e0fd412d8307196633cc4b9831d19a61b44a4891bd120a0edc4e3431d88e610c47ee86a3293a1b3c50a84d714110bf60f58ac684b726340a68a47079e1c3c4e383e3063a040c4f183f50eba253411480d706fe1b5c3738cb32a1614fc2ec8929142a042c17e834c832b25341bf86d70dce0b8451a85d7088e2634114897501ae040c1e7814d13c6291c1fa875d0e1e14c44e3831d07c632cca85853f1252285404b810b09b61efc1a684d711961f643f68a09032a096c5ce82ff036607c45694975929a111c4c68229146a175c4ba4447929a28d42eb86e705c210c421684470ec2247444a887f13da089c1158a3d0b86449c31d878d0d060c1c30d897293db28d44a686e70bae111c4bac761123a22543f6837f05c2093a223ca35129a10c4018801d085a040c0a689e3148e0c1c89385ef12e6087c22343298652333a396c35d0e5925460b593468a4f0fd429348a78d86229a109c0c5042524be3408c1a85130e3c14443e9850e525a04cc3e90131236e21588da8897016c22548e9878a2eca3fec76d18a1043608687fc8fb71e1cadd425785a2095a3b8c6c11511151e24e854685b70fd416d40ad8e2a02b23b2d23716710b2eb4d8c1683830a340e0414b82960b2a034c06919b51d6e01b96948e5f44fcab545f1807e17c20fdc04103f5017e02f928e8e5b0d54b5846dbadd24b22369ccbb1ab51b162ab8cf88cd705646174589852651b2281ccbb24dd0f3e05680250206278c239846100620074234842d079e18d431783070caa27e496394bc879f02b4281898d004a4a141e7810313c60534523809d07ea035c00e8675184a16245b081d3145d16267038bfd012e39242b4c1cd1251140e0129285015a0f3c08189e3029a291c04e82e106b61b8406b8461003a0c1c0478675184a2ff472481d52df90f3e0568a2484fb10c42168f7e829f07c451c40ad879e035c13e814f029a140c1fa80ad083e44c41c089c3076a26a2296c02508d20e2cabb451d863227b2281c76f148909f60a7838d015a053420f83f507de4e7c4d683b5139107ce13e8947126607cc49743b9845208ac4c4414f95c2040c0a789950d72035c4e68c4114ca179c2e285e1126e27644ed837103e208ac30c85690b1219ac9c941cb831a036a0a7c14d02062794218842f273e27540a781cb237a308a0e5c103015a4e7c4ea814f08e211843698a6c829f040c0a689e5019e273c4ef80d198ca2c9a067c42f01e2147406740ad82060ee44ea814d02060ee44f2814f18ca27440568137139e074436240ad8772040c0a78137139e05344f28c6513a202742388461003a0094234802f11d214b428186db273e45f40e5899501f61714051808d01a23ad470c80ad06323dd236dc9cf0d8b136445c43b9829e05342388461077204dc0e9852d03a600bc00e81d501ea11840468b0d14fe24244709131076a23921dcc14f029a0ee41ac83f507de149c4e486c7076a26b21dcc3b9029e0e3420e46bf885e1b1425f43b9803a00941dc8ac516c20c2c37843b9829a28a4206814f071a0ee4a508aaa8773053c239846108d210b41dc83070caa473c317814f07720c2c62f82b687730ee40a7939f0e5d0ee60a7838d2b3e0ee40e78cad08e2118400e802f0db50ee60a6814f2b3e1afc89883b88db703e4292817c8d7f25d41e589ac8d772c3446c414f829e0f3e3b780d687730ee446c83bb12b10ee61e783b911c91ade11880748d4304e404b8b691be9053e08189df01ae053c0a68a45120244c41dd89c2829f074c659414d81ae05340a745a984ea270a295c0f51619149e239847106c60fbc35b42ff885e21ea17ec7ed2375053e3b487651485053606b814d029e04dc17f939f0a4e26ac35f918b1b260bf44fc45278eca035a17eca650bc20bf217fc76514110bf604e80d70eca28d44d5894d147a0dc40f886410aa621bc25788050665053e3b28a24829b040c06b876513c5040e06b81030e723232081c40301ae040c6404129803a009403c410392a2291c06b8431085e10b40a68cd10d86473c4a691bd147a04a41bb82ff0456271c36d85cf18ca453418e83db142a232c08193da829b254406b8a35025204dc50486bb13f2310453285c50bc225349cf8a3d06ee0bfc11589ab0ad207c4124858919e21f9a09bc01d085e00bc54086c5195a04dc1c3826c826f10bc28e8ce6819f1b4c25f409d813a033c0a48461003a0234054c0a902ce055471540a99e8a056470a409d815202740678149003a00bc07d8a8101e504a63b98a2481534e7c04ec0cf026e0274295809d015204a40a6852706461b3440c4129813a035c3b8809d019e04dc5a2409d819e052409b8129184604a44ef80a9013a035c59e88190d9a332a0a6c14f199502a6067812901ae1cb44ef89e50ec6278c17e814d015234142d440a982521cb40a6899513be035c4f2876313c6) (q (ReplayFast.packedGroup 6 0x19c486746f3a2da4322211c327003a17b412e431d9302025c6e941ad88d200948bd898d05e2108c08189e307ba06b40d88761085a27e4512877d08aa290c2e285eb063906b64f182f1002210b40668929035a406c5128c650a8a2854262901e835b06fc46581ad1449108e21186d78f022892211c38908d200948bd801108e6118406b84230dae290c13e8cd10caa18bc49746d781ae263417886e71966073463c892923a2025c4e381391d891b3e4ea8983019a247a32fca0d0cbe27fa357c8c10d5e28322a8c471085e11a421684cd09a2046c2a846bd8462549a35cc7df12a91356217842d02361352356c6b90d5a26a2357c4db1441197e26c88c08a5b2c34476451d953a45ea0e4c1c90afe11aa1f6c461003a2c0404643eb8c8e0faa1cac8c1037e27521c3cfa705b10d368bd8ccd25410c761bd840b1046224437486ad0d5e28d2081c103015a278a0a6c0ad029a291a182c3c113bd0bf651a89d9078226920cac47308c210c40ca86c3041a0bf20bac9a70782276a008c01102ea10b421885c524220984af385c513e617342e389f7032a27ba0bac01104de05d2155c0ad12f60f041d7897712f22efc1c3417588e611840ba862f0022090c218802508d210b4908834d05060c2c182917b0caa0c7487882ab1e66444c43580fd00820b0c0f18cb5131a25ec3fa83c10fc10c762348473085a10c40089211069a0c1432a802522f60c2c0ba84610c5e0c7451a8a2d13b2261c3218f35012e248c1d083af13790c762168431002248442308619147a263432190f3063a21acaf8434d82ea11cc230862f003a023c15582bd857a2e3c4b942bd8c3a186c51a42ab9d3a00d461290f082eb00442398461086211a421681750ec2040c056814d13c6291c185830907ea18d415592110b3219543468758855711cc23482630bbe3f74427424d994e15d405b8e0482eb09340088431085a468c15e817516be1aac22a842d086248444fb82ab13e505d623984610c6a05d215ec26f00210aae170830b060a27344be837b0c861ba443e8682849b0044137861102eb09842cd41298c76523a07fc913076a243a008cced025202b41ca841905560af42e2876105c211c4234958100221b7c3c4877f0a960d6c29680ff1452283448f83ed0a661cfc45287eb015a1e24170824b03d6567c4d083710796093c4b28229060e260a07fc10f156d004607f8a2105c204a415e85c5015a0aac07f878b072a1b841ad852d002208a41158983025202b41ca8419057a17142398461086200742168307224e023c31a896b166a187428e40ff82520e5401a80ad0832103c07f810f034903fe09482bd05560e5405687812b0217143b082e101fe0d9411380150022284c522892713521b7437d810b07da14cc18d83712a6d03fe09482bd05560e5401a80ad08321714012801d00f209343c082e108e6118423480ff166a05d418386350a3a187430c8661069a25a20bac473086211a421686570b860ee40088b431316190c51d40ff857a007409482ab072a02b420c958108e211a43c085550ac20b842e2847308c210c4216886b011a023c0ba8abf173a0c1c89485430cae03fc2e18c430772197c008898b124e26a44e1924906e22044454401186fe004232fca45142e135c50546378c8628fa2ebc1eb0c22167a223c6df140d0f3e1e083af13210e561ca82bd025202b42168431062a1e3489382ab0b8a0b841e7913106ee0ebc22389c30023093c8f08010888f08ac1f1c3af137d0f3e4ef89db06fe004411591f0878f22443f58011049e08ac51d439585c204a405682bd072a1df436f835b086210bc37586a908e611c41e74395886204a405682bd0dd610bc3c791bd078e10c409480ad057a1bac21791bd1362009461183b5072a26521e3c0ad0dd600941d783c1078e26444728395ab3e290495e4387a2621e32155c2bd025211cc230801d004a01d41558937088e0e1c9aa8394870f111c155893702520af44a1801d004a01d41f18386888f04a41558937078e23521c3c0ad003a009403a9581127e07445ce8387127a1df426b894a87c7118400e886b011a0e5655f88b08557250c00e8025057a01d409480ad0b8a10643c487811296253c1558387015a1d84230801d10d602340478abf060e24cc4989421114249221c3c035004a00742e28079049a11cc2348b350a3a18643308947069b4b6c5a142ab8252250c0568781129e00d415e8025003a171403c8419049a11cc2308469282e18bc2ee89490ca219045a1425b92660f0449b41ef815e3c3a0cac431055504a64a6825b146a0d3409481950baa03f20cac12904b628d40ca8a43129a07c4ad089aa825317141a6825b146a25342398461003a04a44b9808f0c6e07bc30d90711baa396a094c34d04b628d40ca8a43129a04a40f8839482530d3412d8a35032a290c4a68129072a0b841c387e70fd221b442686bd086210bc2f08a3d10d244842a9898d0cbe190418380d7148e278c3758c4c870f1714125434d832a290c018825b003a088436383872bfe1bcc36f8431085e1aa42398471069a0f3e2a18712869b1df4512431d804a11a415d864322f643cc6128e9e84b70654521847308c210c4361825b16be0bf631a859884b7096c0ca8a43004a179c8a1425b832a290c3618431003a00942ce85e700f106564a682e106fe) (ReplayFast.packedGroup 6 0x740e4820d011e18d413e838905fb1514a6f427d88c211cc0e4820d0c6a007404780cd015a02c411880110b0a537c13283ea8393033405684230b0a072423984610c5e07ac0588231002211a41f1856904120bf413e83911ae20fac16a42fd815a10c4216878d224e03fc17e45858dbe1b843c643e385b205841f190f68ad31184018801d011e088ca6f838307d5108e23984610c5e02c411880110712108c989854582c236b41f54423871211cc230862f016208c40088469299a482c1f5c4c1004a11a40518161249e559c85241c988e6118431780b10022009423483eb07e20fb40e480a329bd07261f883ed098207221f5c26908d2009426080b107d61b7c23580a30462004416a85c105b10fae26080cd015a02c41188011004a1e3437083ff08d6113a17ec2fd0d6a02b43b083eb13b6277c4ca91212a2e2cea1f5ca5d07d60f044d443eb8d6a02b43b086e9078222544d3886522410b7615e82090c320bf20e6ca31118a136c50840ff9862171c2e68a30819b02c406680ff0606278c1c480110dae590a066c0b108d211cc0668231039903fe06680b1046211cc23480ff039b19440e689f881ff27e421684310162449c51e8011064e11a423980cd299a18ecaf385eb0bda28d452180ff0ec20b7436b89e285bb0dec6f2888d10da17241a58af1037e06e4465846b125103fe1ff80d71966319407f41cd886210b438740ff846200940178103162a0e240ea81cd237d0336058801108e61184218842d224a28f40668641148e0ffc16e80ff0c5e0f8e33681ad82c24b3485240ff885a27e42f58454819b02c4218842d224a28f400880cd032a290c2e681ad01fe432a0d6c0cd016208c400882fb060625cc4f1820d071209cc07fc5eb13f10336058823100220334181952713c503360588431085a449451e8a350b8e11cc230862f0022429c86790cb0b0a09a483340b1802211cc23480cd0cae0374058819501fe263451e8a35148e0bc432285c71006432a07fc47308c202c40ca862f08d2033432b80dd002203fc15581ad147e263c1f58a38835b00442348473019a195c06e80b1032a118431780ff055606b432290cf0c3245b42f689ee835b26244c386410a8903fe239814d08d2195c3c480ff130502c6066814d08d211cc32b80dd004a45ec00884610f1a1e2c0d6862f07c602c451f898f14720bc41f5c6430a8902c63b08469004a45ec1f58989130e108c32086191e72433c058905487d71bec1f58a2d05e219142a2c619219d0fae1f588a510e2191c17888691e12025c49181cd0a4f02cc81243e388d211cc32b898d147a291c17886411e1202cc04b8569204906b62348473019a195c06e802522f600443c583e3131a28f40d68a4287c703343c5876108d211cc32b80dd004a45ec00883e306b20f6429383ef07e61b442a285a5147e06b452245a581ba169449282f10c8a17a604b8f088b4b191c17881ad1fb60e6c4e14545931e262c4c489770c82523c299c5cd114250821f1c38907c6263c20d842388c20074217842d0ab615740e981cd099a023446e890d130214cc7f743e388d211cc32b802522f60f8a055cf09015640921f1c38901ba0bc42118643035a3c2404b83e3124d108e1788a3f0c8a3c2404b892507c7073420d40ab815639b20d6c2f10c8617348658f090bd6025c0598917039a40920cac5e90329033606683f502061d2c1fd840108d200948bd8011055606b44bd898d075e25e20d6c0dd035a025c7848643147a0f8c4ed41ad925224541d78912819b11cc2188469085a06b405680cd0f02108c32a82350b7e13562f289ea884706b405680cd0f02260c06e80fe863b3b4cb1c8ebc81ff11a4012917b0022118400e82f1143a190c78480af0166025c7369025123e071404640dd886210b432e40cd835a11a4012917b002210b415580ff063a033421180dd2036025c48a8545203e1354b0b45458a8a2752211c011064e02b421189cd0a7f1b84012802f085a11542d292d300e6151429f811e884710b4211842f085a13344e884c50e7302cc78140cd863a0aac07f8469004a45ec00880cd0e7e06fc370832708d200948bd847301661ce432a8f090eb201cc32189f28eb3190c463473988620074012842d0e711cfe19386e108d200948bd84730862007421680dd0586409432a8739846a16fc2f2957b122d1c4e11a870f8bca16fa211c0b31dfd0c7615580ff08d200948bd8011085a25ec211901b03721c4c18e442392f60aac07f81ad015a004438784228e2724342a289828e1f25f42d2877d0a7e262c4c084db00e622d22d2c42d0f2617b422a442388d200948bd842f085a0c7480f84c5099a260218ec1bf037222d4a25890c85570bc466240ff835a02b439c8469004a45ec008842f085a108c3be855b0aba13342d280ff22c20aac0578e6717064ba4273831c855737ec7818f012506139c2628ded105103fe0088469004a45ec056855b0aba118400e808d011e46640e3913126620aac07f80971f961afe7628f012c723aba2d2c42d085e1334230801d1dfe42b40578e63011a07440e38fd1031a22ba211c01108d200948bd81ad015a1b842398461003a10b43c9827d0caa108c77f909d015e398c9339199215644c435f8f73096226d41d789ce884702b43c9827d143a004423984610846065431786f30b4a))) (q (ReplayFast.packedGroup 6 0x9bc3c28787094a0abc1f68b968253004406b877b08d211cc328826f025209a40c58af706c60d6412dc9710561062e008878708c20074047857f29de25c40bac18b12c904a601284690699040e00880d70f0e1e143bd8461086200740128469085a06542dd81030832103c4a18af70612023c8bd824d04c203fc8088c328207004406b87850ef60074012842d0206105c2088cd7085a10c40ca85bb01ae04a407f817522e21bca0bac0110c2205d4260897082eb0d9c6c58273017246446494129802210c43648599057a1674094897102ea0736a788cbd015e31fa0bac02508d24a848bd41298da653ba081c42d086200443bd81950b761e142178103070e03fc1c486c90b320af42ce871f0afe54fc1ac841a820700942348541199a106c940838919d902c61bf822b0ba21fbc12740ad89ae273a008c129015a02c40088461003a10bc012807510f6040c0ba90a5029a0234090832b029203a47bd81c9895e17c20bac0b1003a009403a80ad070a0722081c0b1003a0094081958100e9040e30881750206161409480ad064602c40088461003a009414f878d039a2804211825b0e8e1d0c047807900ea17743088031004a06b416c824122821984055429f815a56842e28175020604a4058801d004a01e414f85e105ba25344f18a35147a0ddc1158a25049e1df43f38a4710da19042a942dd81620a7c05695a1003a009403c85e1064605d40818585086210bc36386a90df2171409487610c32251c4ec8a2d06ee08ac50d824f0efa1f9c51c923307c209f6320873c839b073413e8619260d09f630c8a08839b10bc5188a11039a135c43d8a0284b7085429f4251939e06f44784227917606fc4e74175815a02c40ba80ad0702004420d8361002a0b720e4c47308c218bca1d863482eb00740128075025a00520a6c443214904a60588011003a009406683eb06020f8c1f891a1126a0eec2e083ce815b02b418080b1015a0fac0a683b5019a0044239802508d224d41f183ef025105361808932825344c41d080a3089e2bbc16c40ad8162004400e8025015a25344998129079a0ed42e341298162096c056c1c90252290c4d48305039204a4128827d13ee177451d8a43015a1d844d483710b8a02c40088473003a0094234842d029a291432886fb0c8242cc1e388a500ea1cecac084c5142505360e48129148602b43c08a20825309442e28011039209f40a685e70d5a244444a87ed06fe02c400e8025049e08ac09480790bba05d2094c2510b8a0dfc00881c904fa05342f386ad122222543f6824f044e191c446923301ae02c423984690f0204a42ee8651058e0ee2094c34b044e10b44fd81290db519760b08f088c8f094400881c904fa05342f386ad0b8a244444a87ed06fe02c400e8025049e2b7c1158a1c8bcf00440e4825104fa05341bf85c5135627e46e085dd112a28f43f6891a829b1d846408cb3015a05341fa8c65142a172426d88ca8b9307548a845c791aa24d41f785c1960201d22d2c1611cc115a601d93b884fb02c4008847308c200c400e862f044209f2268d05b1f7e417cb1c8f6287d702c4180894c87c70c041788930879f0c0446a425b84b625321c3cc6b1292176451d42dd816233b2128c01d0162094215ec4310b3a46442cc41c98162072414fc6c3003a009403c80750bce2d620e4c0b1002211cc2308031003a18bc11081c904fb09f415c82bd03e6419213ec011016200c400e822108e6118431795fc839302c4018801d044211cc230862f00220ac40588031003a088423984610c5e023c15e81f30172396a0cac473003a00ac0128469005e10b457789530ca103361808303126d02c600880b1046203340e4827d053e0b741f88195041a186401289a5076a26f41d0844e832b02c416e83f107120a7c13e81c9019a02b40088461003a023c15e8195070e1e2c056802f083618740e981d50aba530435d43878c3a44c435c42dd84fa072406682dd0c3a0f8a16ec29f0392033410682dc858f00942348386853f0f3c13e81c90c2203340588231002211cc218801d004a11a41f582b9057a1a8c0ca859b0bd61a2c138807708d6028c14f83f12282106a14fc43108e6184415c82bd0d461a2c056878d053e0ffc8a0429f8c220ae41f1829f05460b1a1f5c1c90c220044230801d2bf90f3e13e81c90c2203340588231002210c4192834f0d2609cc2cf82bd05720f3c230801d011a0d641a7835d085e0094216841b07da074c03b84d10bda1aba13ec1c904fa0faa29fc43111e90fae2398431057a083c36886a284fb0c8c0e4861101620044230801d004a08249988bbf057246648c6808d0b9601dc13e83f115e509f606680ad01621e343c983ff0a7e15820e4c47308c20724317863504fa0e0ca1d427d88c211cc0e480cd015a09f4317819507d5151622a8d68884710c4217832317e507260e4827d019a02b41c8838307d71e3489883ce87c725741e0895483930724058823100220ac41f143cf879e31121f1c461003a023c17e427d8392033405680b104620044239846108620074217802508d20e241f8827304fa130417e808d011e0fb48a9841b00ee028c933919903a617b42f5931309724cc43c594cd0e861b5213ec0b1046200441c4827307e211cc230801d004a18bc31a85eb00ee0fb415741c9816208c4008847308c2) (q (ReplayFast.packedGroup 6 0x1b045cb40f581ea00ac04381df09760044218842f11f2350c0d986a881eb00ac04381df0976004406b89d501ea206440a40f591f200ac0ef801d005e4f0c0b140ab8056027663e89d4810f021c0978b0d11f1021e95c88f8805700442398461086200c400e802b08d202ac04680f503160d841b1835907e604e404382af056a18a49c7809d03b20054110812f00e614b204ec02b086211cc0c5836306b211a42308011003a02ac04680f5010e0ad49c7809d05be06ea043c18b0272104406b80ab07ea009407a8461003a023404e8011010e0b7c03b807514ca06ec28d8344837733fc00e802f0a5623c2043c18b02720fbc1f9802508d233341b080f508c20074055808d013a004421781d9002a021c3658d20827302ac0c5835106be0d641b180f508c20074046801108421e1c13a897105fa0a544b24087805e0074478891901f626d44b186a10272021c4bf8e2924160bd449e418b81ea0074008802503161e1c2e491f30839062e07a801d004a222c04e89ff0376062c008801d01560094017842d025e03cc03a889904d211520ddcd03002106ce39092b881eb004407a8787081e10643c2877b08c20074055808d03662bdc675830708d211cc32b8a291442250c4c185d90c8a2cd46ea8b4283670b8400880f50f0e0d6c20c877b08c20074055808d013a11c4234842d11f227fc4b286cb010e0a7c0dd81b3118208a448f429f886210bc63b83b70d521c244dc4229a43a152c0c140f581ea035c11482bd0ed22882114c0f505c20d6c00882290d962064514422981ea02744ff414f8d82206207ac0ab013a00440a781ed141623c41fa80f51336331c1d989b483db00440bac42f0ecd053e06b87690022053c0ba8732829f0274008851b029d05d6170835b013a00442398461086200ac23481750a36111c9c7417588c20074055808d013a00440178175140e23c4926852a82eb33fc00840ab80220074217802f03da0b74170817506b608a429087db0156311c14f94912a362bb407c422985ba0b840ba835b03da004404e801d004a27fc29182290e66311c14f91f3083d05d6008809d085e05d216ec1ed00220274217842102eb1e1c0ba89fe853f11cc2308431005611a41b1938f02f508a6075822884eb0d8c1ac8971056907b60f6801084531b2c09441ed839e074c21783c3172e05d63658523096d053e1e18a06825310bc29184be816304ac00a409d80220f0c04e40ab80221e1c0e985210fb6311c0bf409d813a17140558301002202c43c3835b029e04a40f689a906e208a41248175119109261b98807049508a6218842d06be0f641f88ce307e60fd44c585c3124e08a41a6809718aa09220f6c0ab002202c412184a5003a009407a8361002a01d207ad1f70f0e0074017949122de075407a4129802202c43c380d70ed21e1c09483f5293e05d445e414f8f0e035c21881eb113209d40a786c90b3e2064314859103da327a13ac1eb086226a40f881ed146225bc3648cf4813b02ac180801101621e1c1ad80d70ee202740f5889904ea1b240a789a903e228c20a7c1eb11321e1c06b8769029e527c14f81f109ae284214fc4d71339053e0a7859084eb07ac21888190b3a16440f88658813b00440558243060202c43c3835b0ee2065406b827501390656218842f070e1d4c37181030d92471204ec0110f0e1dc41ad80d708c203f45618819148a065408186d90c82432c4358e9f002220640ca8de10f0e027401284691aa20c648898ccd0cca33ac8b78cee84eb090c2ec876901fa2b0c40c812989ba233426b9581142d02c6055830100220d6c15e81290bb20dfc3588275053e2c6400880ab06020d6c15e812904ea0b74081829f0d6210c40f5889919fa0c040588a2d03e2269a16ec0ab02521ac4008830106b60af413a829f05d2225443f87ed111a48cc1bf85d9048610c451482dd05ce0c2c1a58a1d0456190412485d70d050d2e2168b1713d50c2e23984690ca217744f542e7886210bc2168ad70bde1aa437c8709087e26e44c183e71186449216ec0ab02521ac4008830106b60af413a829f06fe176436486cd1436268416dc1f116310a7e3b48a2884eb176412184a5085e206436486cd1586286c4d081f113d603f42f78b9709ae2d3c5064129857a2882081c431085a06542dd40ab88e610c4234842d02061d8409480ab04ea0c2432a826f242109d6671927e81571d8400882db01ba0a7c16e86bd19220d342528761053e0b743738461003a02ac046922b0842073c5cb40ab88d2009415d917b0dce037400882db0156327c15a862901fe0abc13490cb016a3cd2055c2e71e1239b40558cc7012e021c13a8913038a239216ec6e700220b6c1858309193e331c64882750ed2272214fc01108c2007414f830b011e0d2c663830901ba0b6c16e898b131e26248e4864104c60c1216ec0dd05b60b741a6c6450c6d0d2e4b791c90bda258216ec30504c60b72182c293051a397216ec7710b510af61e18010853f037400882db071200942349643083a45ec1f983c3147629144c589270c820bc42f4418b804a479a094c9430252253c1fa81030ec20074012807502eb0754a8d41298206271400841038022035c3c381031286004406b878709aa09a406b8129002209bc3c38461003a062c047817508e6118431985eb13d5062e00882690822) (ReplayFast.packedGroup 6 0xbc3b08701075208a41bd88a5115222443d083a908160eb40df85cd11c222dc3748b9d03750276043802f00221e0c04e89a901e2021c01780110f0602744d4836f0ef229141f080310c820c0c3b08431085e0c94384938d131608b405586a90d9228c443488730f42200420580b30589027601780110ef21e0c52280310c82021c1818761086210bc19186cd013a270c38486a901570d8c1d1409d87c21c0439e88a90f4202b41bb894b24520eac4b74031810e00bc00887790f061d84218842d0062291451d830307c2040c05586f90e12270c1d489f7135217944a58377013a02b620583ad037e2404a4588c8815700bc0088783006228ec3718431085e02ac4d483230d9a1aa2055c02f00221e0c0188a3b0dc6021c218842f0752270c19286a9271a00c401780110f061b245188087060628ec3bc8a45005611cc2348657131603743228ac3062a252c0f89066813b207c91995030e7a3c2c4c54031810e00bc00887790ec2027405680ab01ea06cc1138031135a24cc1f081f3134a2474578888d037248cc487827528fa1c044c841f3803a009456f40318dc6089c0d9808706f600443b08431085e1acc1d480310d920d6c4b886a90b3e1c240f58b19126900c63b09421111e201411380f50366021c017801100561184018801d04420944047831703e6538c82d8e4f077a0efc8aa88d90a42417a128c1b3010e1d841d486b306f60044128938d126a0b6c4de42518062007411086e3002200ac18a832704b5089e07a802f00221de4239846901ba179432b808700224e344cb83a9136506ce181808681eb021c181802f00221de404386e30d9a10c421783230d521c24094837b0ec203d4446889724661e8420586e30d9a10c421783230d521c2409486f9085a06f40df81b90366522c466843f0e7a3c2c45a41b38df2242445688d1087e0e14087915d11b9033e06782ff1159062e015801104a2522c11340f580221b8c3668431085e0c8c3548721010e0dec3b0801d004a379437486b1230e280c2ee85df00f102ae04e808706f600bc00887790ec228fc18183e10156269c07a840b1046224437486b102ea2812056c09d010e0dec01780110ef21d840818a3f06060f8405589a70d9a02b444b87a1081603d60de81bf11fa522c46340ad8ec210c46f286e9145a1ac42cc8a050e5233fa055c37b2842225c1d487a1137e102ca3e81b912490276043802f00221de421885c50ba617640818c7312921b242cc859d0c52083c4b583bd134d021e0158761002200bc3bc89e5010e1e0c4ef80ad086210bc05586a90e42027426e83a4815700ac01780110ef227943c189df0ec21b2436689d9132a2cec446886d246602ac4d880f513b621a49c6897a81eb1d84015802f00221e0c4ef86cd132a1b244ec83750ba61aac07a80cd05b624da07ac011005e1de4015876113ca1e0c4ef86cd132a1b244ec8b3b111a48cc05589b108e611a406e938d0cad02b61918325132a26c41ba86b30156229444882e90dd217142e68cd881571c041f38431085a10fc39e81b312f5021e015802f00221de44f2847308d21b8ca6689db0c8236cc0438dc900560044254809d99fe273a043c02b005e004437289d10f06277c28d80ac805f00ac4ea802f080e0d6c04e402f810e0044218842f01ae1c9c39080ab03161aa4017852313420efc47c402f81ae00bc36f80f4805f00bc13686e51a7d09b600880870e421c9c218842f0d52062e181835a805f02ac04380110e4e0074217802f0a4609b2055c011010e1c843938431085e0c8c35486e506ae1b7cac186af08e21184a4591e4810f0044230801d010e023405583230d9a522c40c818a81df1c0c3609370815700ac4ea89a10cde03bc06b80ab002200ac3848289250d03be008801d010e1d84399809d282e03ba144c02b07f6594a09cc231058d03c61d489c281570074043941701de04e2043c011010e0b841ad809d01ae00ac09c80ab250e1c240784275935a08a6218842d087e1cf44bb863b0c8244944d3418b8aa233fc32f40f180220b841ad809d01ae00ac3c886c113aa26e41d489a1075a23e4a4580f10aa2197a055c08705c20d6c04e80d70056004401284690eee206436486cd015628844d08a1b06f62cec446889710da1e841d489b9271a45ec18a8983162221a40d88395143a0a24367414f83ba04bc0be40ab8056275204ec02b002202ac0a7809c827300ac008969b12e1021e01589d5005604e406b969b0022021c4b880ef86060c9a043c2b5005604e406b969b00220c0c1938971010e1b3439a8965075626e2043c303005604e406b969b00220c9c4b88087036200c400e894503161b044538735044603bc4ac418b860600ac06b969b00220c9c4a28971006200743c888190d92088c0c580ef12d208a41ef8af081df0ef4077861b134908a64ac947d121506ee358899a82530f841ed89c881e303c40944139805604e404e418b93520ef44b741398ec200ac00886c1238202ae40a89d4810f021c09c80ab031506ce31d8641224a276a0c5c02b002210c400e842f004a275451086df06060c9c354870913720ea41d589a112ca522c9148074815704e405580d7097600ac373801110321e42055c6e7015504e600886cd0d821b2c043801d005e05fc07c80f593fe56044408a20810f004404380f50d96)))) (q (q (ReplayFast.packedGroup 6 0x2fc2162c39b05860af6ad4828b9052569a133c249120507060088051016a10ac0409023037e120402093d30292078c1338903231a3d4c06d81c1018240940098d2d0f9e48b422c426789024f4c0a4826684b7329442341f39db607cc77286791db107ce76c848123224f4c76b828b0292010412d918d03e63aaa12dd1911dae010424093d30292096c48142b584ee40520dec1bd1dad0aae33486350e52143a145c2991dad07b601a81ec851303040f1803d19ed09b6008805528ae33720f6c1ed09764e24a538181057609b423f918d26d24f4c06d8283029209d40b090311eaa17fc85f80c1259d09d6008848f286601540219389014a02048c88d2d03520d541b48111044e3402136c1ed091e12ec1369019203a33ec84b8481200e09d406d828d20421cbc92f426d83da036c13682890516036c0f6826d294e0a2402180550a890a268c8909705110a2e06d826d097609d42408161051340c4145824084eb0044a53848f2866010c9c480a501024da49e982b102f2181ca668cdd04e24fdc2b98a8684db0044a5382bb271206048158cfb212e0a1c1cd8481201a459c9e981e309ca0524948827a8483003cafb41ed83da18440b09029203240cc02a842b04da11fc8c693d31eaa036c0a480c1217e137c1f48241205909b68158249885608e6afb80da83db0924240919126d24f4c141814903da406c81e90292016180415f84290082078c9938239206e46347ab81f384ea036a0f6c48127a605249b482830126021421581ed1a6634dc81281bf203202f40f187bb03e646347a980db01820cbc4c2916309e613c42c3857b103907ce81281f3203907b624093d302924da414181ed04da463406d866d05110a7e01e8274851340cc7b0827d808209d619782ec84db07b4336848127a60524819904504cf010412dc0db047f13b4a6241ed885612049e9814926d20a0c8c8805503da07cc806918d1ea2036c06083e90736137c3fb823f201d09460aa82ec849333ec81842418fee08fea2087cf2d5508e627680da846b1284a9f422d8fca33a2114c67101f9089e00886070902459c24780811a5a05d408c85ab13fa4df4939894083e7036c0f8c60109da0e6c65288da83db40548c89054837f408c8c89006837b09dc76d41bb8c0e123c52594cd0b5605d20dcc28d19d104de09b9138836713d4a39419582c240c20c5c16d04cd05d60088607091e020c23e8519272104f634884fe82731c7c9bf4137891e181c69d82cf0552098c32b830f0e061dec8ea412986de102a085c2350bbe4732081c475157503fe2ff81e30ff220c4414879d101604f43ca40f5865e2f4a078d0a102c23c0a06ec0dd213e12bc7ba40dd895212b47b840d78736036a068c383041e32ba067c0b9016e2a6c80c40cd9c7e38f405a8cfb1bed02b60088239047e00ca055c01107fe5b1201bc0372d25027621584e725dd023602c8240810f02bc77f4031815e3c12017c035213900ae1aa92a2804b42f40ae8fda803b4b4c2fb4011803a021c2e2803101ae00ac0088431085a19f4642835b10320654364921101fd007604385c5006200bc008801d004a49346208076810f021c018802f0056004405580ad132a276404e8137249a273c45c89cd14ca03340468936813b00ac056803101ae00bc64289df013a03444e740ad8156021c01880d7005e00443ba830306b602b489b88190d8226a4493831b06de0f7c4fb8c6514261b7408580cf01ba28ec07a898b271a03c207ac22d0c861ffa06ec431085a1c4a067c03101ae1dd4008802f010e02ac056913706060d6c40c86c1124e28c44d48469004a028c0158431085a2b0c4a581f101fa17bc893898b062a025c77540ad860600c406b876d005e00ac0088c85147226b409b924d141627ec4668a65011a253a055c03101ae00bc0158011003a009436480ab06b62064642924d19a201d2055c0110d9200ac21880cd06060bec4ae820d19e902760f6802e811b07c4124408780221b3419188190062035c017802b1a563212018c011005e1e0c018808d0d9a03740d98323010e02741bd846908e61de42d186510ec210c4213842f01560f84056840b037a06fc067818b0d621ba444692330c821cf43a086f90e021bfc35483431a5103762d184310b8a31ac07f820f0b3902b640f92331046224404383e1013a0dec01887610dd21a1413e40ab811a021c04e837b005e00443bc8761060602ac05688970f42102c0de81bf1212522c46640ad813a00c401780110ef21734043837b0ec21ba43588175141502ae0088087005e1de41ee8129271a263a046c09d0062021c01780110ef21d8404689ad0b9a0c0c1d489c9015a0f7c05540ada842225c3d083a913920dec20581b9015751f4496408d802200bc046802b019a0b8423484730ef200c42d1865102720aaa046c08707c202740188761015602b4299809d010e0f841bd8011005e11a423987790062168c328876108c2007432085cd0e7a1d04a1086870a62223444b83bf06b621b43d085a7081608ac11681b1037e06e405b80dd011a22b446a88d111ba327423540dd805e00442908560815b021c04e837b006200bc00887790ec226442e680ad04ea1a1437488970f42102c0dc947d121d02b61bd88a5115222443d086e908161ac40de81bf133623845ce88b68157021c1f0809d0062) (q (ReplayFast.packedGroup 6 0x202ca5294ab09ca130ca398e4481af31dc06b81750576025c18a826d081e105489887490e86466c9948183164105d60ba827e847310ac11c8e4284db0c54329840f082a16c4b78932882eb1fd43ce88390f6a52aca6a945f1c89033671f82771c75030e3308e4a801b184406640098026002471f8267058d002600680130186002409d803b055209840ba83108013033c136800885cf0aec0d5426d80760b1402a848f22f605d615d81ab01b5002600480b928fe3d4a004c17500760b1405c8055204a0a4c1368837065a0f9497c800905ce036a196c29300aa09a42c995990cd2143c270937d08da0b7e66681a9014509b601d87a70112056406d41758172409480e866b01b5030e00680131c92030c0ba82a904da392c16f941b1972391c33d8e4c85bf004c06182de84db0b7ca0d86671c8d05d600980c3008e31dc25d82c502ea494413682df9c1e390cb1c80da81870b7c06143259c8e199c72542df802609841548c7709760b7c18b8311059a4f7c22a82fd84c20aa402385931a76562c058932885bf00d472580a70cce15d2053c261006a0aa42c9946b0622029c8a540c38026011c63b84bb1c7a030c162866d1c964944136d3a708a9030e0098e3d18ee12ec162808300aa0a1c0618e4b091e029466680a304da060406d92b902f608ae1cd8a7281870a1c72180db257207c2006c013001a0bf400680c3002608ac16f80351baa1c7418dc16705d108ae7248e3b1c1e00d46fb805104560c6c2ba858126ba4d5c4188e4b0fc60c9465c867b18b50c961418ce88637004401a8df71c1e09bc18d95a7105220d4a558e451a5a036c0bb854302aa48f218dce3b006a37dc7078e4b2b4e0c2e418879d05ff0a3498c422b9c7600d46fb8e0f065e058c72184b126ee17c44148835294a058c0bf8e3b1c1e0cbc25c8acf09b6567c57f400d80260b1c0618013001a08ac05c8f5304930a84b4b422b8172401a006c4bb1c7a31dc7248e3b053200341628175020e078c12441759c7a19b47254119aa8a3712083c01108fa459c08c82af28f5003671d8e0f065e010414c817f02c6390c2589377106220a441787e3106a1f0c06c800d000e455c8b181f50882391c2bb82430b4617bc19f84b9159d030e009817505fa05d4061810705bd04ee01a8c24820f37549ae88330f5e2eac06d40c3818605d40098e491c7600d46fb81070506078c09d8e4b04560a242ba422b806a37dc63b84bb0266391488780da826700441378607008a34b4245801f005201d409581332dc244bcb82413b83c60144020842b1d6e4c6430087f50ff6211c3cb813b01b5041e00980351bee0144020847d18e231d421582ff1c964d842bb8437106220a43f1879d106a14bca52828d03c622cc8b18795048608ac1968331020e125418882bb04f60e743de42ff8022004c01a8df700a2010423e8c7709764d5c723826f06224b7c15d8577023210dc41487b1106a5354a5294ab0cd206042618e4518b632642ab854c818705d400980c305fb38fc133c0352429030e009817504ce0a0c06182df015e00d46ea82dd1dbd030e14180cb085631d46388e491c76390c01a80411bee01440618e4b0c0e12a421a883110521e7441a94ab0a5e39142d1848b0caa194415d874912ce316c22d87192a51030e0f180410c020b0c98c8eb724364c9c3fa85870af613ac27484ed0f2e1a2408280c284cf05d413382df015e00d46ea82f5ade60ba62c082a10ad10b7e01a96de84cf004c1338e3a85134d74b3b88290b9e35320e0c0b9032b0a2480e417580260abc0e081e305be0a342bf82c5058e01540ca804101b605d471e82e78356162415d94b3204905d623e81e3097602e412482e702ea392a173c2bf243615dc334849b18b505d69b0858b02e90b7e00982af0382099e146826685bb16045b3424981720922163ce3f01724062162c01b1c7a02d46fb4289953238f2133c0db257205ec1cd8aa1074e469c8d083ef0d1a2abc1a88aa306760f0454f4249a2ae391a0e0d007017238ea009c013205210a40e0907b20760924805886b08fe08e481b42498026070483d8277207507ce3ee8ce881ff010407f4013802607040de804300a210ac0f9847f231a21ac04780db0506092480490bf05123d52124c011038206f402181f308fe023c14193d30292036c435918d002610ac0408277073611747a884ef201e0b1480a94830e2219d41639016845b17fc146822c83e7004c0e081bd0856036c12481f310d64d3415381ed08be11940a485772bee099a16dcd6b0865099e215845d09de40fc13386612089099e1cd85ff052a099c00294b70fea45cc41c88750a5e18842d19435208d099e1cd85ff052a10dc43b8829208e56a415d8d4a849357dc81541f3885657dc13b900c802707040de907b00860144215903103e611fc8c693d310d6023c7af80db209e05248098283007e03040f180130f2e1f3c3fa968325f907ce0e0907b2062070483d904301b6241c9029013269a0a9c0f68577047e000caa387cd105a12a421941ed84c22ad20dec1c103da3b7483d8ee503e611fc43581bc83e73b7c83d82491dc907060e081ed203602d476e41c183da10ac0f980b520320704133801108fe4f4c05a918d1ea6036c021808f05060524040839b08ba13bc80f82c5204a520c38886750a1e0b1e2ab86c5095e) (ReplayFast.packedGroup 6 0x443c7f794c48cdf4c6c15d910489af0104137928b004204bc0228c8b2576078c146839b26360aec13d87f5105a20e421a94a5094a135c26c8b8714c5161e303847d02e2060c9d981af0826075a145c10904de02bc028863b0cde05f458684b90cfa00fc1458e2718d238bc257832f051a078c9bb94c5151e458c41484eb09d2161c41a8d6f08810a2e057805108560304b1c8e55007e0a2a33ece111c324814706466f821210ec13785430166002405786110982181c23e866f0d061a1433e910f1cad1a167188a1f2b4d1a0e13792e30916060ca66801f002e00a49788075025a4504b70912e8cfb030401f805108560a2e0f18795051519be21d80b3001202bc706839b221e386c0c18559136d042608480b5087602cc004848123320144215866f25ba3dc482d909f1f9e00f46d2466f8902184431d843b016600248cc80b500a21714215804327a64b740478149050619bc01f84bf096258e49bb8fbf106220a419781e30fc620d48b185f103ea46d422044bf9fa612fc26a466f816a3d8c7a192051ee919ae50f8434821302bc05a8e4f012645840208e2902124ba4332c58d047d042621d80b3001202bc05a866b1c2604bc303847d02e2199492181830e6e2264084466b816a024c8b080af1c9e10ec05980090c0e38a4b1c92e908fa19940c188850ab248e48d082af051a2dda332c0af016a38a48878e6683770114b80401382d6101c38c94851036004a09bc1bb026d197e8a0807e8cb3214400196348bbf1d0c3c543ad84720eb213ac60701ce15cc383870d0c5e177c32841cb80864b740408055047209d20c4c1890395192e9d3810687c758749d6437587c60dd230bc4810c2e0cb2323c32903ad191694c94aa8b3b328c2ce457389fe15cc25080328b3b431c27f86910b39190e06384fe8c6f1c0c3bc87308c0b19546b882d48b6f181494d413d841604f4398442580821094a244431969632da02fc1e7009a020c02f9687044208cc07080e50861080e449848f299a0134041805f0c6e080c19a80110466038406380c501ca10c435493fd0b6e46b231bc2210c42376c68646218442376c5ae46199526174c54b4617891e020c02a94a724d2010c9e982d102f24f040cb857300661284064460f9c263854305c2451c2118161af91cd1ae117de1438dfa8bd3428c0b08f048bcf477c97345e5825e52e22eec2a904c2011c2818cd706ae4f122ebc1672d591746b4786952d1e0cb49e0869909fd0dee762837b088112d625a93fa8b930b340d245c78d02382a2d8c88508325a6c0d988272c2a066437696e118ae16c489a45c18552181c28182610d161a54a6688790e620f4a1ebc47d07ad16ee1638559278222146fa91a1073626da2d5ce03191e5a3a2d4d4cf0e4a0dfa2d3ce0b19425a3a2cfcc8b19125a3c700459189da5942204c60b081102b605689528b17380c70081b31c150e0e27583828b13199c33f8e6c8b0b00d4704457ba92621e219fc33f0f2515d6200912c8aa303040aa80d88a9315246fe454b8ab639f22a4c2e106b6320c8c28e7a8a8b00d4779453f806a3bc2299c17106521cda296cf370cd23cd224dc4190e52157424d887923461e4a295cf03058e3c2228fc4a91e0114661578cb88a2f3c549e090ea89fb1c7c3c644f38c22130408344f18c0e352a1efc3df1e4d108e22d842289c31d5432b44dfa94e4e2415d8181259d0df61be8f0689bb181c28b832c89ab42ec8c8905e897f03041cd81e308c212de3cd845b2a9111ee2ad83e3083229da239d09720f63aea238c043090250b2234c0351e4911860aa80c103c60e6c3cb87cd25f9117683d8f96889f41ec7fc44498e522fbc19044478ce219fc85d443f825e598c51b443196622d42217d3bf04e248da216c2771de5109e77882771e1d108e254861687c7122c1f1440989fa039a202d5f71fd10fee13b8ef887db439413b908683e305740f842e385c62e9a1f5c2bb0b4644d21f4c40128b10f9e1e78ae88143008c02b80a104350f8e27e860f01cd0f7e0b090e287bb058487b436386d20d8c0d29264820f123c30381bb299a041a1edc2c11be90f5e303937a844f181c113848f29990f3e20284090a1d0f1e0218081286212348c68055252e0b5c9508353046e0d0c03a43c3a4d24a5ca19957503510efe3f18ce8877711e457b43b98cf257621dbceed006a416a1d6d2d319b90e967618cfb1f810e8678a803521490e7602a851c872b3bdc67d9070870f1c6c93643838c0a203a1bfc48b04160dd21bdc0072a8d0dde02180551ad2529a1bac48b299a457c073401385320cbc38c83d68013004c0048e4106e600d40578edc86e7004c0048e410172406a093c53d0a921e42008c011024d0dc60088c1e86cf004428f434d80224d0a1a5c011150d0d1600896c4823b004408e434380222ae219dc011089108be008822e86630044a7e4233802208ca196c01122cd0b1e0088d2c80d3004403442198022086213fc0112b6109b60088caa84cf0044325423980224952105c0110e09060e008948282eb004489540e7802211ea06bc01101cd0336008820a80670044019400d8e921582004c009001a03346a88266819b1844067400d8026002400686711c8d003600980091c7e003406180cd052a17fc13080470c2233ec6fb842b097619d4726823901ae383cad38829106a))) (q (ReplayFast.packedGroup 6 0x96e06080af097e394401f96390736395412d8e57058e22142ac91a1136d096e028842b09de44f4916825b04f2503a25fc0510856064a25bc0fd032638ca24ac0af1c1a384470e8e150b020104146839b086e20c4414879d227e0eb6b4880970285054e0298611075a120402193d32332023c0a4828302a509f677881051d95054e96e815304fa124e35f8efc84fb09f42498495096e3b0cb458ec6896f58e40828eec892b3ab4b458eb0892703f476781051d7109f613e8f0e82a710ac02880b507c6124c24a81531f7e188c7e744959ee23d0c7b1839b1a2e4d72249cf7902a63f5a1f1cf75097e00fc84f43ad80a60eb41f184619c0a19fc6fd43e380a645841d6843b016a393c734804126f220a441a94a50a5e168c5c1848b0cf650dc28743ada2c202bc05c8f0507173bac9ae88330f5e2eac762422f845e09ca1b6c15d24590a7e2c0856884a31994714422b8c5a082c8ea415383261354b1c905a82670a64197803d04a10416142829e80a7014c2c982691a122b5c08282a9092651ac18882cd05f9041602982690b262b5c684919103d604142e2843b0266109424780a5274e01548bd934b01463334541876506da0e4c1c583850972058c0bf8a1901ba2bfc5678ae7151e1acc3ba8b188267014c13481051a12164c56b968f23224584023860d0c0e18ec099812f2516007c0279513255a0cdc14181531bf637d41cd822b25d213b4254815d0a0e0bc4ad48850845711f40b8862f2d3e4e5a0a9c03b01723b14af081591e0202241f1852a8267014c13481051a12164c56b968f232245840998dfb1bea37ccad3882f22d22b6c2cf83d7073104ce134803b01723b1475784af2b4e03040a991af105e04843e1934b01b20caca894053820a10ec115907b006a014c00480b7026637d20d1c4a900820594b84935b2892196c701845b1a960aec4b34133845641ec08280350876014c00480b71bfa37e402081330346012a099c43b00a60024115907b020a00d405b83ad18c60b841ad81330282380a1d6c105045610ec0298009006a41ec38e80b71bfa50746fa405384560b841ad803520f609bc082863b00a615246608eed0526078c01c83ad25164aec98d82bb03563b1a1d6c63b20f6152401a8eb102ce02243d6879d1d8e093e1cd96832441014e13792e3036200d483d82e10b8a18ec18c8df9017a078c3dd828d10e21fac0298df3008a04bc9458021003e015c6fc80411bea161c70081f589da04960ae94c480a7010419795a722c620c441487e3106a07d42a9844100a646ac092824e8493015402283ac8457181c11580810902010c124848f039649a430b80a500aa50cca66823919ba09c49fb8274849308ac24093d302920924082843b001202ec77e8ec51dd601042308f0109da147ca2444618102041431d918d0a560d76b188eae84570924082843b06ba05ec95c8425091e015405182af03020dcc05d80b71c52393c146822a86bb09242308083091e041c02a835d06b2028c16381a888c3041421d8425954a02ec00443d58c3e3dd4732856b01110e6605c85c68493041412484812332010c9e992dd0c2e023c0a4828307323ac47768efd053e3b1a1ccc4810086023c14193d302924b748cc86bf04fa0c041cc8ec31d52078c02095a7065e53d4418439989da58e42128eac84fb3ad4778827d1d9509260828607049211840e6916107320f549748df91bea057490243d58c0e11848b080b900763b143328f0087331844260817106420e642e38dfa873305c423e812f017200ec7628eeb02b22eac15087a90ad220b42bb84350c5e129451b911501ed092630884c10c0e09240be8b0d092a45841ea848f24d6533415782a5073112561248b0d02fa184426081050876181c24a848f278249aca6682af032e0a9426983990972187c149867d096258e457c84c51c61125624a80b925d237ccb1c8df4892b3b147809639242d092608284f322c209246f98df91bea539c01f8c66849302e47758249242d11860228083091e015493594cd04720a9491b439989722a14553830101b90416082859304d2342456b83990552124ca35831107e20bf21ccc0b5015e04148c8809322c238a4134843b016600248878e670b260e6c1cc8e132516007c95682c705064ba42c684ed095236721ccc105016a4644057839b01264584134843b016600248878e670916164c56b8d090c0e58e4974847d2732156431791a7136d042600f8029269646a41104105821241ec082428b85761eca0eec16b2e110416084810503b9064e01e819283bb10ec0598009015e18442608051085609bc7288c831c56443c0f1828d073639d4145812f251614cc95d8e73263613b40ae82bb1aea441442881810a12077438c854a8517394470a81a10327078c1cd828d08c2030425b4105887604240598009015e18442608051012610ac303826f25c60a2c0658045025e4a2c010801f00ae161c26b8e2718de38bc02092bb051a078c254931b086a0aec41888290f3a1ec441a879504f6026ca5294ab020a12541cc81930f321f5a26bc43b01660024097804504de4b8c05784d718f6395499484ed07360574254936d0a0e0a0c6c744d784de10ec0598009251604bc2a180af00a2010426b84ed0d06122ca6692bb26360aec25494c5086a052441481d70f625a32341c4ed0082) (q (ReplayFast.packedGroup 6 0x147614684d785ba395213cc27901f907ce0f9928b0486142427381fb05bb129c71341fb808212a4a62952917420f340fd41f383e6395471396391c2107ce0208f5b086a20c441787e322d20b7421d81f31d1910ee0b58a3285bb01047ad8435105e45a470c8e1d09ce54a4519858103c61e7a145c1451bfa39441468e730b5e39dc2438607051639d471584ed02ba19ec73e8d4b14e20aec38a969129950a2e728860709ce38ac0ae818d03c60e6c98887d10f961e7442f853904f50516029808700a6051416e85c50a3a09bc6438dff1ce2394c020843b025e05c4a6e928b0652075c252804f26360604145843488770a342148e171c5a569c0aa839b0326025641480952b510b7602984d705ba014c2a9828f015e10ecb4b82430bca3aca2a9c0531961135e7388e831ca616040f1828d1346458c121832f0bca385a0a2c05309ae0bcc0a244d780a6171426b851d9baa32c226bce711cfe129c716414585c20d6c0298455028910ee78e86a71e19051621d814505bb02bc7774145851e05140578f1d05ba3c3221dce711d06394c2c081e3051a458c4d1832f0486385c97193de884b47343294087810e37fc05a8e62810f02e404343778182135a179cc87015e330a0a2cf1b015e39fa02ed4cd00b9014e1bb919105e6123c0a280530876011c01a827f00aa15fc28e4377884a10ec17980530aa611541bb455385e6123c02a8ccd014610940a2843b001202dc05d861109820294041805307ca15fc7278e6126ba20a489f8553058e38a473381a913ae0d5470982730375154e0a2843b001202dc21280bb1cc2393c02983e526ba20a489f82f300aa123c05181810096154c022860f2106054a2a9c145084a10ec02982f300aa15fc24786110982147622a851c8a9701546668355022209cc9944425806a0bca1bdc261008e0dea179c2f3028a464402380530876002405980b7084a318c154826106220c5c1bdc0a122210bce1bd847d028a10ec31d8009017602cc2a59231084a14ac9e98ec502920bca2a5c1450876002405b80b300a641ec1268df9051a078c6fe80410b024de48b1967710520cbc12188350e3a011422a8079009e50522a4c67b0cb50dee0a280530876002405d80b3016e15242a08f011bf63bac77e84810086023c9ae82831052078cb3b913f106a173c1bd4549828a10ec00480b70166014c303907b049a012c6fc8dfd087600249ae882f22d220c43ce80b70166068a22dc2cd0e96103c813426b873609aa11ec55b047905160a286070c22130422d84dd891e12c6a66968e88b7116c0a2919109ba12c48b08053017202bc5c58ec502b22ec42a2c3d7197215dc141856889bb116c0a291910b8213368b080b9097f02bc78082932bc1116e0a2919108b612fc05a85bb08b612c40a29191097e02d426e85f729c204bc0b880472d3e014c21d8e03099a11544dd8a5489bb12fc0298145232202d4702845b0962458430884c11bea13742dd85aa89bb184426084ef09ba19ec2d344dd82aa00fc1eb8577086e20a41cd913f25f912fe22d84b1028a46447148145232237ec029843b08aa443c73382c70ab227a2258c14500a610ec2ee82610bc9116e0a291910b824ba48b0845b016a37d4253c15d0635116e0a291910b82458497484579c52163418d423d8916181c6a58749128208f47d082d4863713b425494c50cb2141a14cc4b1297d09ae143815d08ae5a44409425b818213bca7941539fae0c6c714414582a6051424092dd2332185a0a2c25b02a6123c935818128e24684029843b028a11546c84145855e123c02a917b0576051405c826b0532394471393e5007e05541cd82871caa2a84ad4847d0f46137214cc0b90532078c25380a902aa116a253c2990172078c0828e2b08b7455c719426b9c2a182c70e414584d6051425381670a8a2fb425f87ad08b61e744b3454583563efa25fc2a111363f3c14f8fd6894f3dc47b18f431ef2125e1498159053d09ae7278e691cc212fc709425b806a054a0c7c32f1799054e12d815300a641ec303818f015e30ac097804505c20d6c21d845523ce01f483f805900ae090c1358b79094e125c2a484c51e221a9c2a24549984217342e98b6e831f096c09781530876014c83d818f1bfa30ac6fc8581051a078c4d182432971063e029815320f6096c303818e894f122ca6682591146122c16684a68a3f04bc022832903ae0d2c1f493808a133a3472a96591ce5063e097804505c20d6c21d863b08aa479c03e907f00b2015c13593b3029205c40c783830916533445196e1094f15bc6b843839cea395c74592051c61063e097842b221e52ac26288371076214c4318e3318d231b471784e707063da497d867b0a6a180c0c0818f1c721cf498f88a50292129c9ad44f3858e15644cf44ab82d619120f9c1e3051a0cbc01e81f2894f12ac253881c89af58dc56d4495a5e20ce212dc25b02a641ec0298c2b049e37e46f984bf1bf9093e170814516ea093c1db947f1d59093e147829f01123ac476387ad03c61e74127428990621f8c0dc425b80a6054c83d825b015202bc1448e3309ae3832144c1551c22387414681e30511096e0a9842b00a641ec02880af092a12dc12d8e2b09af389c25fc581065e0a34ac3425b8856014c83d8051015e125425b825b050612fc72896391caa32e413cc67b1cbd) (ReplayFast.packedGroup 6 0x56c9e54153a6ba20c43f18581007200d414781f702a6090c91b8f42837f061403180b90072015401a848f22f60b9c7e74185820e16bc0318035010606140d881bf03f20b1c02595bd26ba20bc8b480bb2bd638a20fcc1bf030a018c08385af006a56f430884c126ba02ec414913f036255342d78055006a123c7148e6713ae384c05280a3199a01142a581a8837f061403181a38176068a0c2c1070b5e018c01a81bf2782391c0c28e3e837f041c2d78063006a06fc12881f9030a391a0fcd54d0b5e18442608055006a123c041926b032e09ec12281f91d1909ee7348e650cf6146428742518b5e09442808041048a3a5471984ef17425312128c041006a09420fccc5309ee133c0eec47d0c0e52649c782af291106fe0d185af0cfe39da0d1c0351cc1041e0298063006a041c0d18372820f18442608063006a014c14281070172123c9358181278200d48568fd11afa49dc94e8f72820f014c03181bf0c22130401a8c871cc638b40ee8107085e39fcb1c8e1683bb091474141bf806a39c405c909c834702ec01a80b71cc506161228e3c824b58a43e6882d26b9018e0ee85af00c6181c31d81a30102120483d92f303f2049413d82c7034e06fc27c907b0902020405d93d30a563b1428983a7030a0e6c590427b80c607742d781a303f2049413d86070902020497984e520f602ec9e98eeb1e020524901427ba0f606fe76b8ee3048a3b62092c0b300c6077409281a3008607e483d85af0a82120430880b5231a023c0df8f530506188a092c0b303f2077430381a30902020497984e520f6018c06d80b5203a401c020812483f3068c03181f920f63b6c05d8efc83f3068c03180b320f602d480c41a383ba16bc03181f904f6068c05b803b1dae3b8c06d937910661ebc5d541a384f607e40ee81a30b5e018c7028df91bea160414582c7048e328c1d3839b136e155c2a4428b9bf238149ae8829227e37dcb148e0284f709ec0fc8063185109ee6fe81f9815e0a2c0ee85af00c607e405980db1c76391c9ae81e310621e74146839b04f60aec33d84f11c9907e614581dd034616bc03181a70166036c71d8e471c8a01042c0818926f220c441487e30f3a44fc33d8e4d19720f5c394828319460e9c0f1839b164607e41e68142851702cc14541a385ea02dc14f8e0105d2077417a85af1c0a37e49ae882f22d220c43ce80630c0e068a17ac1dd05d20a7c2d780631dae37dc17a8ee285d30a7c0318c291bf90a7e059829e85bb15c4228429f80c60a7c0578e3a853f07742d780630516010402d824d015e012c2c0937903c60a34b3b9163105e090c19788450e3a01142ec807502425bb2145c063015e38fa142c28f050a398a0eec05300c600240ee80a901763bfa13cc4210aca0f9a127c053010d06e605981b883bb018c029907b001202a40dcc0b71bfd02a6059800880c7018c240804327a605248cc92dd20f6020430380a90b5e4bcc27281b903ba07ec07e41f3a0da3d941bb8fc083bb07740f99203016a091479241f3808203742878435105e1f0c8b497091fa64b2c7ba41dd835e077405a8ec706ee3ac20eec0b51e1d06e630392f30b5e121c02d81b909f6156c2788749047a35a44a081c3169e153a0dcc60725e6121c2ce862f0e3e15cc27f849d00c906be84f8fcf06ee3dc2054c0630902466496e907b00a6025405a80a8828b43547ef83771f0102a678d8ec906ee3aca04ad0ab1fa20ddc7b94063812a05142d780630152535c8b080b9071502a60318095028a077430884c10b5e0a2c1278bf880c702540ee81450b5e3814031851903f5018e0a285af012a38146fc8dfd26ba20c43f1858103ba1844260828b00c606bc0dc4095828a077404a85190b5e02bc0f94095828a184426081dd00c616bc145805b015e02a4214827901fa38cc70e95a702aa12dc146839b0129018e243805b0c0e0b1c4428027002e00a414f812d0332018a14fd2f1299a228cb8296e1258d09e60a285af0c2213040ee828b035e09e4020858126f220c43f181b98cf606e20d7c3d70aba1ca420c81af0f260d5436186f4837306e471141af87ae1574394841908b61e4c0d786c316b24c72054c0af1ca2385419780a91cea0b1c2798017092902a6715818d01510a2e2438607299a016c022812f02e24a2c97882592766009c01680c50a3d02a671584ef1ca238540d080a9065e03049f387cd0f961f0442f80d901a6136429b41dd83ba051405782dd05d20a2c14e85af02da535c01d829f07050ba66ea82e91de2125c76542e982da00ec6ea82e9070708fc76142dd828a07740578eed1d8e3c3c02d8bab0f5645a43d2913f0f5a1f8c150803909da056c56d85071d621294022812f2516090ca03429d851e0a74775428b81723c020fdc67f176107760ee81450b5e45840fd80fd0cfe393a0fdc46103f6010405a825083f702d473241f3a9b202d45d841dd851605140f9851d0b5e121c30394cd0c22130402d8383077e077494582430a120b740fd84ed0aa638ca0eecb0d0cfa00fc0ee8e550a16389a0eec1dd2c723a3433d8e92877f10641df855b0e92524c94543839fde0e0a1dfc41902fa14e42ad906b1a9507760208f5b03ba10d47468e19106216041df41dd808212a421a882f22d2154c70e81dd1d41154e33d8e388a733a5472b86231c3507ce2d7805b03e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc02d8149021e071c0e2928b2c8e0954302918316f2458413a8244858b0bec18182f116c50a7e2e989c084eb09d4066829f058a0ec41d58bc90ba62f1a162c29f058a2fa42e98be6858b0ef45dc429f96fa2ddc1d48b6c84eb26dc33f9238848b091485c831b1fad091605a80b91c0907e6697968e83ef05ec01640e581ca43345fa40e581ca0f041da8be481cb2ee41d78bc481bf2e945d783b51745006e162801b01762022008c62f0c62119c00840c5814a3162016c4870c0e533403185b503ee0c8c19b802d06c235c414c917503f2031c07280df0d521d4432b83f103ae0312111c6971741031602d8337018a4f641048639088a51ec2aa85612a0d07e603181f7090e181c02d802d053245d402681bb2516031695c80c4837707fc104803308ce18ca062d5a1053d02360ec81d70f0e18dc122402d83ee0c8c03184870c0e533419a808d005a4f5c945408d866a0c8c9eb8337009a07fcafc8209025657ec3198467018a0d3413a402d83ee018c191802d2b420cd42438607299a06ec1b5824d0b722d72016c06303ee0c8c19a84870c0e53340fc802d018a0dac9fe95f90b7202320fcc08300c607dc19a8323090e181ca6693d7009a00cc32781f903fe1d920fbc4870c0e043c0fb83510532088c09781d704931044b2183f528b10916b2186568447121c0fb8063009a016c16882490c62088c01696a701e60914039844a8493121c03181f700b6181c168804d03fa4ae416d807324b6061c90482490eaa29bc32b86c107e20fdc5758acc8493121c303802724121d5432b83f105ce524c1248c5a85cf159c29d878d0c5a4f3216dc4870c0e35c4031804d01ee30444dd919d0d961114317846305b615845818b0709b6293a16dc48705321d5410942d18c0e0a648968063009a088403a96a72af24ae414fc1bd04990a6620083fd0cad0a2e5758acb15aa0ebc56441f780c6184426084870c0e533402681f700b657e406292af02560c7c08f41f78c2213042438607299a018c0268221005a0794026828b2b7e07da145c31f2b7e0daa142c06304f70984a34410f80c617040874275a9da047a139c029043509463a4855b0f210926572877515e9091636594ec84870b34a2c874b104906f60de8618847f2c1c3b48b0a837b17642ea8b0e821f5564170835b00c60aa42da84870c0e4ae40bd81bf2342043c0de8597047e011c02d82610972090c9d8821b125629fcb5a91df27b20c3c0db83750432118c24f961f0425090e2438607299a00b4014837508c6189c3a79624847f018c0de8597021e121c0df91a102f64ae41548243257205ec8d0823e8487477c2b08ae915ba0eac55441b7915623fc46788d311ce17640db8b40847f15845688aa8837b043c0de4213890e19442228554837b018c154863104c2563a087c063090e55640df817b2572181ca6682e106b60aa4026823f048a090c087805b04c22c6c10981f903ee5b8401492f6821f018c15482e106b6121c30394cd037e0914026892b034a4f5c1b284cb0e5a043c18f81bd14f2086461f88ff11e6136c4554243834e090a122c04d004200b4062825304360cd41b596e125ed090e170835b163607e42b088f6847f018c0268487037e05ec30394cd05c20d6c154938b2b16119c9eb823f0c9e00cc0fc836b021e0c7c0ff8074847f03145e741f9809a193c0fb41bf80c60aa40df41f786d64abc33941c183822dcc4748bcb07622faa0f4cc0d14ea1ff43b78c0e83bb07740f48bdd077a30220f4c3cb078a2f120eecb6d17320f045be41cbaa3a550493d41c1880646045b941bf859a51641fa8312837b121c30394cd037a0b341f441bd98ae4f5c92d41a989520b6a0cad1312b660e8a0a9c60711264a7a0a3c16b0531049e870816b1f0d001e0a380070135041e05c90ae81c7467c714406380c6015401a848f0126020c02986110982041c09384810086072c9e99389294e50cc0ca832d0c2e05bc16880e3037a02ec82e4127820e054c0318053024e16bc33f80fc82a7014c0318107024e02e472941278c22130401a905d1c9e049c01a8d5900aa123c04181dd24d5049e01a905b00763efc82f815b047d041e30884c100c6015401a848f0106014c08384810086072c9e993692712529ca19832d0c2e0524141818105a246640ca812702a606a4071d54d19ba152c2a3846b04e60e4416f94990a7a07a401980e314d506a604980bb0379054e01a8153204242e48cf8fd682a7010401a935d106220a43f1913f02a6553466e82431581054e855967b1fa1049e01a84810396185c8cc81530176049a0cad4a705a200d40e58617091e50cc021848100aa020c30394cd19ba09243f88274824f00d4093909d030b16bc8514127890200d40e586172332529c1689389065a123ca1980430c22130402a85c5005e553466e854b04e60e441c482df024e2ec20a9c035001216bc817867f2031041e0c280b7030a018c01a8083037e041c9e082c70381041e0c280b9037e061403181070b5e015401a848f02a60654810858126ba20c43f1867b18b632e42a280a3199a0a0c0b381a911665b8c7a94153807255342d786110982015401a848f010649ac0ee8153218242e47eb84ef23dd054e01c858126ba054c41888330fc61ebc0fb81f883bb314c2a381dc83f300d430f83d51166090c91b41f78072) (q (ReplayFast.packedGroup 6 0x11f42da8607055241ec01a82611976140c9c5950101f206fc0fb8cb9061e069c2cb8723271e521c2b292570d52009c0148a27021e5b849d8812b0119043e0238029043657241c28177117e06dc06d81591c9904361758421110a107207cc47d090e181c154938b299a337c65c8597083e097c2da834f07024b54629801704e503a62908ad8819b220c8c4821c81632cbc5968763165501e609680152a764502034c0e90f2500b614c87550aa900460319191090e00440318597008e03a4058805b009a043c303802d23be337c0709647083a03340e7812d03aa01a451195f880d3011c2cb80e900b601e40348b0d11ed01a6243805b009a01a407c953a819b018c02d80e1008e121c02681f90b2e477c03a820d0402288cafc817d161a03348e888d723ba237a066c4b9023a45847d48a4d15fe136c57c402d8022018c2cb804701d202c401680cc81d32d6402d91a300e900b60be80630b2e016cb23833d090e181c01684870c0e18a417340cd8162018c0238011021e058c0bf80e9021a09941068201019a0d0a086c4b91432037457f8a8f0bb20f92074c17f00b6018c02384870c0e01d4132820d019a05d424f845105b603a207cc2050c5618a42ef848700b60134023869b006608d49e640cd89722c3446b88e711de0be406e40b180b6018c0238011019a03e4058820f00e903e606680630022043c243805b008e165c3038cdf01c204bcb238c1122a609d2070c04708364a0492040cd80b6018c0238011021e0334107820700ea4a2c1198083003503360318011019a011c243817b025e0384313810d23d6082c8c3802701f104360318047090e016c02680cd002205ec0fc810f251603843138715234604bc0a4857704a21c7c08680270c864f32086c04701f212948b08433105e45a4086850d25d10436149851481c3016c066860700c60044070848703ee0702070c20d251605ea066c0630022121c0238597182204bc066860700590336303862903ee4ae4145400d8f2600343c6408d8992047a00cc0e10032577a016c1f715b10046016817d00b600b403180110c6202340c39582811b0044031810f011a121c303819504ca07dc56c82d10841004602d8063008e00b430380cd030e0824ac18075021a0042066c06300b6011c046802d021e121c303819504ca044c1748b0d03ee033446f88e30752239a066c62d00c607f424380cd279a128409e80c90fe2045419881d700350656243805b009a018c023808d005a043c03a821322fa07e40de4187808e09941c28074822710841248b04811b043c24380630c0e5334046804700b6091412a807324b6227408982f5030e53bc92c4187811a043c0168063008e09141c7807300b6496c17a831f0e4a560c5ac8251241205f430384870e3e018c023819500b62c3456c81fd030d0c7e303862f0c6237a4233920901990bd644e801a848b018c023808d090e181ca66802d021e255c109812d048a496400a9532848b00b40be8063008e121c30394cd021e00b4046821303f20bd43928b59037b2c340de824485eb016c4ab84870c0e53346f482e914fe00443c692090e9601948a042e98c0e121c173cb0d03ee0a2a109c16302fe084c50c802b2e21084e25c80dd15fa2a3c2ea83e4811b121c30394cd005a043c03182130e4a011c02d807504ca095417381f902fa023417492190ef65162174c7250c0e02340ef92190ef25162173c607090e084c031804700b601d413294cd021e0b9c3bd82e908350b9e00d825504ca016c24380a3270a333413f93f72bf23e3c2b0911d0c9a524a109c4870c0e5334016810f00c6533c317863108ce011c02d807500ee099412a80cd042607e430282db05ce05f40ec42e78c0e018c13282550c0a0b6c173817d03ad0b9e3c0920b0cad0b6e14c91828427018c0fe805b019a011c34d825504ca121c303821305b60b9c57b877f05d30fc432b42e78c0e5334031878f0e96006cafc811501450b6e3c9878b0e962bda109c4870c0e5334545856106961d2410942d18492107214fd09f02da3982123c5d71c3a05ac74641f7a26256cc8d041c5838a31243ba8c08838b1dcc3b78c068377076494681de81232a445848b07161602444908abc82530a1c28741018a1e02d405c8e0a81d3227c00d404d8dca342a016c063009a181c016805b03ee4a2c07480e1037503a60fb848701d204bc08783510492016c945802d0362071416d81fb0c0e121c14c8d71088a0f641ac94cd0196018c2da81eb0ec21d2c32b83f7020229bc1bc86c10d5604a4123829f076a300453484d918090a7e52c8bc109b22f0a123cbe114c213645f14129860604a412383af17b22f5c26c8a5e82530dbc09488210665091e52b8bb709b22ed2080c76101960b440638247019a040414f82e70ba6299c26d8c0285cf2f241d88be8853f0ef41d58bbd0ba62eea080c67f02022dfc2e98b808203297420588230f8e04041d48b6b16e2136c5284101963a04045294247848e0a7c91c83030ba6277216dc607090e03a414c810f00b600b48968149048b09148b042d189fa4dfc3c641c580b6479c0bd40e980b6018c0168607009a071407080e9037601d20e2c063021e181c0fb81c504eb013424394cd03f2016c94591e704aa181422286732bf2210c68f41c580c601342438607299a07dc0fc802d2342) (ReplayFast.packedGroup 6 0xb43bd802900c6181c2478893299a2e6c3288ddb008e5a3c175841a80bb00a4034402d802e181c016848f299a018c02f861100a6004426088932d1e57e402a8083002a01740bb802901f2011c39480a302220d340bd81ff2e31017e02e805f005a018c00b86070c22014c00884c1002a05dc014871f0e4a041c02a804716ba18846ed821f040646a403a405f80ba184400884c1002a005c03186070dbe1ddc023802d091e224c57786511bb616fc110805f14fd00b602980110c0e018c02e81770059017603191910c0e005c30884c1002a189c31480630e3e1ca402e8083091e224c19680550ba2533441f953f02f6128410c8ad880bb0044029802d810e00a6031919100c60aa430880110982005400b87250c0e0a143bd841500524dbc32894591bb60c249724029802e0a1430880530022130400a877b0c0e2e6c24782f3002e184400884c1002a1dec3038b9b08de043c0318047082a103c154871f2a7e00b497080ad0ca5005e0319191002d009e210838900e606ea00bc6110982005c031805d01d1005e30884c1002a05d423e80e90ee2018c06382c7002e00a4013938b0219009e163861100a60044260801500c618a422a810b12be009c07c40c780a600440ba847d00c6031c9c58086818f184400884c1002a05d439180e90b7a031c0948ce1239a0b5432941298c220044260801502ea1c8c07485bd00c6043c09485e50bb905d60318611098203a40ba805d80ba069e2478607299a5a3c210405d891e181c15482cf00b905d60298011010e05d424580e90022018c30382a919be533402382610b8200b48b786551bb6086a085c6070b1e165c313837513ea17642e68939021627c20bac0530022021c07480630c0e0aa413085c102524dbc10e8cdf22dd04a60318261008e0aa4074861100a600442608015018e521c8b7821b1bb6194c179802c821f042c184865281d3018c8c8810f00a600440318129058e020c074954308aa272c3ba89f48253043c094861100a60044260801500c605d402381bd01064f0402a81a72b9e041c0df87f10afe57e20dfc48b16ba18846ed822b043d06f6029801102ea021a0d3c88323921b0410e87310c5a0dc20bac12900a6004403182a9006a0984515821d1bb6220c5ae8026821f018c8c8861100a600442608015021e472409480630c0e05d423e938b034e020c2478367037a02320bac1750c22014c00884c1002a043c8e480630c0e069c247808d037a12c42b141bd836e302a0d3c0530022021c0bac10f04c2018a095c2e505c62d22087c12b02521844029801109820054031860702ee05d40878083091e069c04681b715de19442df868f0d3a1cc41b38c0a836f521c20083ff22fd069e24780630c22130400a8883240e544c1aa82de821f181c031812902ee043a0cac0471106481ca89839300e905de240908e82eb184426080630c0e1374087c10f025751a403141298c220044260801500c6181c2c785970c4e04a42458375010604ac085865504620984302412b8c0e184402980110982005431380630b1e165c0948375010604ac0ba80868253018c008861100a6130400a81770c4e04a4303848f065a16dc5cd41778c22130400a80630c524b9a0bac61109824eec00a413daa26591a083c1071d0501a603480868257181c040848106e904a68c88086823f011c92840c786be0fd41f88424818b337ca668417018902b60568ddb018e4ec2088c05501463334041804706aa0da4088834d03fa4ca208ac88308aa46248be8cbe802b018c8c880148227123c30384b0802b018c02380150022014c0898115190e02e46be411588aa4942089c015021f004412740f9850e0a4c73140e99d1202bc790408d9d1202e42874069a322018a032c55f03b9005600880630c0e0aa41e98631299a163c0238261062e00b432a8ddb0b7e2ccc10d836508aa00549ec402d80c60aa4008837a804f3a0c18c90d6802316bc30884c1002201a41638063011a1ca424391a70e461cac0408027010613d402d804d0b6a1aa426393ef0a46146c259854d005a24ac5a6958315b20aa400d402d8c0e121c034805b009a004404687230e56018c2da86a9098e13d4163802727de146c016854d00ca011c8a0884900e902360088069058e020c23e80632a02020400d801108fa018ca808069058e020c02d92432c8e023411e81c3104d0236442855908fa018ca8082c70102020caa1841d23b20402034c611098201a4046805b090e018c30380e919be0382074c069090e016c0268063008e00442da80e907ae32e42cb820d25aa1bc474b40e980c6121c02d8069011a591c1684069811a03e404180810036121c02d804d002201a439580630b6a1c8c35480f9234e1ca423b80810052009c041808d008e11f430396472a8603a4319810f0a42146c21f84a32b06132411095f91ae211145ad8113022a0402087c0810106480408040e980221ca40319543234e00a402d8629021e083c08f80e92401047e28781290606256a08ad1fb080e264c1d989ae822702042878f791cd2059c8fd406981f20204041808d00360044089806307ae165c023855d00d1044e07c80810106023408080632a862782087d647008e4a2c9d840f9890e016c0268063002211f42da8607271e4bcc27c84f72a7e18ba046c48700b6013403180470022))) (q (ReplayFast.packedGroup 6 0x114c03f40b18cf619a474f40918cd239ea046c12f02e20ca4945931b03ae08ec47d407b802200e43b082e106b600543348e5c807300441cb86691111009e0088027007201e63348e988073009c3b082e106b600540088669007101ceb1995b5263500e673d8e5d1d22010438c84a917a9009e00880af004e19a479840278ec20b841ad8015072e009c0f78039054245aa032c4e700c7078c30082c3051a4c9a029c2a12e0d009e1db80af1ca100568c880630202011c031801500a604bc01387230e5605c4b4f81cd0d5254fc0f38c2d087e146c8d882eb0375009e029812f002a009c031806500f2350403983350abe10741b081bb2b26541a039c12f00f609a4a89934a80a700540138047002247f4029847d0e5601e404682690bde2b5cab2849100e6189404883672722302c0f39656812309a40238108811b018c03dc0110061014e00a8063002201e402982690061014e0138047002247f403d85ef2aca014c8fb9675044101ee0138047002247f42af805323ee544c11080750b42073c5ae8247047d01e603180110b2600c2032c01500ca009e013807904d245649cf813c80f347240ca4027808e164c3148cd1240e220c013407397ee18cc30485c280cb00448fe805280c70aa4023801104f6103413080632e1a0c42031c40d08260192029c55f181500ce7cc815b1e99005600880150b26014c23e862f0e16182423a9523055a00ac89c810104d200cc03185ef03d233842e14063808e4e7ca89964700ea32b4ac696d680a70054a91801122720ab41418101021645843348e6d217a5c1c862403388a6016c60e804704d201ec6a48135260a447a00ac015006605cc9e74033802201cc019841300a61154154804704c2453c2f293b080a70aa401983d3081a016c95e804d00f100ce13d8101002a11f4008805303d22784370875d0e161d5c53e83610c5e1a7c346869d042e0834102826d0922016c019928b0191014e031801100a500568c88011002a01ce0188100804f4aacb234015804e0054209840d00e6011c1308cd719aa4b82039c2a90c6219ec2ed85f480cb098400b4027a322009c15482830202458433d810b218242e4b838e6880c745dc08a40318d0207ec33490ca804f004431892e7004e56d4162850f0cf600c42fa4027a5ce03340f4850f00220b641624015a322004400a96332316016c01382a905b2018cb23855f083a0fbc1f980650412037c08080b105e2025c0fd8f0480cb011c0f580752516073c37e809080c7005401382a9008e016c10682150abe591c03a928b083a073c1f786fd29a1009e023805b002200541e98631009a165c72c855f00c609846d780d100e6009c228920929da4b02031c047002258cc03a81cf00f210340808bfb0cf6088a00ac0150dbe1b840f48cd4802b005403182090abe03948d083f9029e076a031c01100a60aa416c855f038a143c1808b3680a745dc01591891106011c02d82210b421bbc37b84510d220d54267402b88be423200ac0110c62165c00a802b01a20192015c6ef0abe071428782d902562df41778b64802b18c42c783d30022566c18b80d1002a07041fb8312802f01e499440158402097c8918253042204740c840118c22181c03180150b26183426080170106123c12b94cd001a014c008802b0e4a0dfc31687f106d608949568187043900ae00a80630b26183430884c1002e0034008808d026e123c3a489410c0e352c02994cd2a4603140158b3f15ee544c07040c58e92095c95887f106d502363a480830c0e156c0ce88870a2216a2008c015002e004430884c10c0e123ca66810700c604dca9a808d001210841e7856702f64ae4574408d802e4f040064053891e0b4c270400d802a005c30884c10c0e123ca668063026e18342c9800d19be014c04687250e3e1e1c3c286a9018a106c940838907020874316832d09321274535408d802a018c30884c1002e04dc2c980530c0e123c0068cdf299a041ca9180c508362bdc579838d2a2615840468152818b181c02986110982005c24780c50019014e00a8017001a018c30884c1026e069a006c015002e18442608607091e533408380630b26003402a826900a603bc046d63f22f5014e00a80170c221304303848f299a041c0318053018e158402389410f2217849284053801a005400b80110c22014c2608607091e53340838063026e095c04195350b26011c13480c70012158c0db945905a603e41e78b7d0c5a08ac1058221269e072c0bf816304f100360318015002e123c30386110982533408382572a4602344498113001a1bb4088836a811b018c00a95230c0e005c24794cd04ae18442608593011a0154023826900ea04442ba917b06d60e4cb1f408d80c6005400b80110c22014c26081372a6a04340f4808c821b005c00a848f1282018c3038611098253342f0811e802f004402980170c0e0054031847d26aa54d40434017802a018ca9a80530022005c043410b816a0e62083c2270c9503368bb80cc81d301549a540c784fe5a3a056c28705d901b6023806c80d30a340a5405f88524cda02ec35f0add00b682590d080530a4489d4017802e018c00a8593055244e469d936f048600540318d3b0b26098c56b913923ee184426082fc802f0054031953500a600441428086802b014c008805d002e184400884c1002a) (q (ReplayFast.packedGroup 6 0x19e033810d011203bc07d902301660df207dd2dd21760df485284a91fb20574001c4e72892000c87640ef811204340a640ed898a3f42044c0ed0112043403380ef01f604a4059813d023e3bf209ec0b302c23c048c681379d8a50747574129a03240740b0847f1db246347a993d32b4e036c0c4814904b503ee00480fb02c2427484f84c5231a3dc45248fce81f7002409a800901663c0477f918d06b903be0768089021a019c077811f00ce043404480ed01de03ec094813581663bf2094c0b30cc219c432e85af0bd103ee3308671204a16bc2a040ef81de058484e842b098a06b49c481810bfe513a077c00901663bf477f816501f6000493e40ed80ce043404492dd01da03bc14d966902221c6c25480fb0ce25aa400185e910a244fc1b68fd681df4b7407786610ce204a2077c13525ba139c38d80ef08a6044c25c80dd13ce30645c2946f1626184c60a40ef8222032411440eda5ba03b4855909f02c23c048878fd281db03b40f592dd0362021428784e70e3604dc25c80dd01de02f43dd87b90fd648cc33086710bd2092c1348b5512762d4c3c3877928de2d1c5ab85fd07c21cf209bc71b09ce4b741ad919902de04bc089845f08ca14a422a843f26961294625802100b2015cb5495bf24b20dac42881d71082060414c86610a6e131485940ef81de3dc4255909c81df1c6c07c80ef1ee5044e0b7812f137614a2076d2dd026e04f40a180ed25ba0d6c0a58d791dfa044c0d7414b82c203247754143a5ba038484f911b20bd04f684e90ab0192417209bc6710bd242bc851911b01f903b6076909e826b4b7414182a30a5205bc26840fb89ce03ea08fc1610ce206140d640c78ce2047a044c10d0a1e019c0448137026a15747309161052e031c68782b91712114c08840c7a2c2398414b8d79026a157484e84c5027a0ae406392cc827b0d6c5c981ad09a60d549df4135826a04de0678e60826b398414b811125ae0a7c84f84e70e36062c837885b1ee21ebc09785f301d2416a088c671214502260b0810d00ce02246fd8e292b720444887808682571f24916408982c210a401d8297015e3b140ac80890f4a4ffc3098568825342e42d790bc823f39a4088c5af0771043608681110cf223ac96e9566823b02ec05a8eda822319e40b0810d021e4b7422140b18aba46c4058928a821b019c33c810d022104560b78f888223438c6d684c1017602e405a90311cf23c547f381110122436426281131f12219c0c093890cda0f72089d23723320a94b3241118cfe43c2086c679021a02d41ef410f81762a52086c1610cf202d4085c4a71da10426254866a820f19c487040fb89521c6ca9440f992a2215c9bb40f388a63074aa9857106750326254943f10ae0322078c79307ea1e2a077c051295602749d7850481c301442ff809c806700cc98b40c5a412031407d40df88f22c02068c57f07390326273963c818b469407940b180b2015c92c40678162031406492dd216e430c850871b019a3ddc033831b1fa9033625495a702d6422a064ce67015e03c2062c67921d6058405a8f2e816302c480f8739012603c2058c0b101761162058c161017640b2048c04308a6227203fc2af0c61014e02980b7015e00d477340539c9602cc2c2403380a600cc710405382ce3a440ab8e36804f19a403f8053004e004405d90c480ff009c00980110cd2413203dc053004e01ec05b80bb1ccd01ee0098053004e391405c901e80a741ec013807b00fe014a046c0b31c0501fe05b807b8026009c72280af006a3b82029c0b3006a380a013c681004d00c605a8ee6804f00c423e805300261d84008866900f639b481283cf26d20a0c1569067231a3df40af832f1fb6275c1cd802680f700d483d80110cd22d0a03cc2830c6900c600987610ac6014c008866900f201ec01a90bd0062409421083cf0e3230248fe8c0b246a2ffc7be85ed13a64afa03dc6691cf641ec85340798cd201e42938f0880f319a483d8b4280df3c5c059903280a719a4009801100de00d4029406f8026004405b932c80a702dc81240399faa00960ac8293073606ac04482bb0f5a1e94b2d879d227e06040a140138d02004400980250cd200d486240258cd20092013d2a507a1009634080130ec200440128039002a19ec01390cb00a64b7473640539b2a0d6c029923702e204bc13882a52cb6590c0eb4053851e5a5c7be40398026004400a802720ce00e400882932d2e3df491b8d9104aa09a48dc8454804f00d400940258022009c00a8035217a014c7368d311fb600947be839b25fe531cb5740278022005401a90bd20ce009c01cd1911cd9009e273803b02da531200ac035214d004e01c92dd0026009c008806f002a01e479182bf04d63b3203cc0b5002b004401387610c22130400a801300de428483090b71e0610a4331806280df431405a8f30802719a401c92dd007212043b0861109820054013801100de01e47948ef92332004c75e4079816a01be24090a7217a3c248cc8fdb00de3df201cc011004e19a401c4073815e39b201cc0391e1202e47044039815e02d47364027a0f600e4008802700f60244058807900221d84170835b002a19a43b08e09193a01cc0468e21065e569c03f8829106a52ac743845302322f42046c26f011901fead384af0ed220a44178835108a52ac2718e870242) (ReplayFast.packedGroup 6 0x21c85c90bd18261352043c0e92c7203bc7eb8c131f7d017e012804300921204047828327a605248cc91910022184496e805f00ff02d40d7405f885202d404a805107c603a4b1c807f26ee53ac7df4049801a4f04298805f00923bf433c851680930034012805f25ba01249e08493001a4f04012804925ba021c33c8f26810f19e475d96391da1017e006855b004a010c02f8ce500b61214026808b016a021c08890a4810f009496e80b5010e111c85c4087804a0034024814b0ce23f64b1c8f7a80bf009496e800d0092156c05a809501ba017c8528fcf1ee2427c56d92cd10a200e641a803880bf10ac2ad8087106e14bc01c805f28ea42ea02fc07f0cc218f47ec805f1ef5021e429882b29a63dec7ba8f430846516a03fcf7d2c723f6a01cc52f221a5292012c00d2782040401c800d004a18442608011014601fc01b80c480ff00349e08039014637ec8b08429004a021c02880b10b8a031c27a8de70e523a5c252814902e238a470980c1007e569c03f8829105e393c3ca87c3008e17d4134925c818f115c73240b180220312051c00d278200e401280af22c2028c25f84f50e523a5c0b881428147004478480798cce3c1201cc00d004a00449e080b9007100de02d8485009a156c03c4025801a4f04a6f80a3006e00349e08025242e398406395a7105220d400693c11bf6143c2ad80870a5e52942d184c321fe0ee201bc00d2782028c012921722c2569c41987af052e00da012c00d2782537c07b800d0146143c2ad8327025e4f040e69161004a39940b891b101620764208819925a656e2012c55b064e04bc9e08297015e3c047628171236202c40ac81d9082200940cc92d30bd103de00693c129be028c006858d27821c6c8b08429095242d4286885110aa20b4a968e2909da184c40540a3801a4f0433c94de8117114cab2825d2aa61d3420885e30f2101262ad8043233204bc0b7804908be118c93181df03b2022c17b841726522124158407988a63074aa984cb098e16b42d9925902720b2a01dc42b09da202c428859080671c6c27681a88057569cb488828804b15f42b4400d80ce18440068025090246449e9919900864b7401580a3270a00ec0198079035e3c0426a90b7217a3f4c21484ef00c501e63368078806700cc7ba403b829200ec0d780e9007e0ddca6284e71fa9028e02d82d9113e46e40e186b680f301e4843403380663e6201dc149007619b41bb84ad1fd250947fd403b8cda00ea015c067004a1204021808f05064f4c0a492dd23320034308802b0146135485b90bd1eea3f4c27782b281df0ddc7ed40ad9efa199c7bc40a3835e028c08180ad01d30c6c7a140ad83e23f54a138fce8147429c7be9427218901e60998ff48057019c006802509024f4c0a492dd23324644336802a80673e0c7c98f671e8e10a44b6402b805600cc01dcf8b06363d32015d0e5210e3e647fa803f005500ce01994272c723fea019d073020a3fa2015c32f01590096033800d004a01e4015850f064e39847368e6718fe10a40198e65064205240b88e131eb238a2019ce671cc200cc709810d2b4d00ce7338327014637ec0198b830076398a051ce29221e365c731402b80f20094033800d0056028c3368e7a814703a433686110982388405195a702920bc417d88292d2238da074c611098205c433680a3993a0c84753402b804a019c0068611098201e40158e7b1cea39cc8b080331ce20226262803b8c7e00ea015c02500ce0034044802500ce003403c802b0cda03ba015c611098204bc01c8d91257e03a42f5866d00aa32747488e5d054a139c2548041014654a438a802a80ff00fc0f5832f00fe03642bb87c3105e10e203cc02500ce003403c80c58b1239a203cc02500ce003403c40898cda3a6203cc66d0cfe3a7a01cc66d016a3822012c067001a1844260813d00aa009401980b90a1e00e46bc90a1214e427431f842b098a00ec84f8729064205c47e78f71068e04a43ad403b8856139c7b4883710be10f432085348073184426080390aba11240a48293011100e601c90b709522a347ea40398c2213040198039215612a45468fd0807300ec262803901ba03ec21a884b0c7e20cc09080c50f5e03a482f8bed1ee900e630884c100aa04bc6c892bf01d217ac03c863f018a360401c40c58852139c41e928280f342f42548a8d1fb500e6152811e80670154229954d0335009609e8067001a00cc05c850f029e11f4394800d01ee024c01d80250072199c2148f792b4e20a441987af00f1009601d8024806704f4033800d0172143c0628033029f428c33390a6806700cc8628667218100ce01d80dd086a20bc8b480330cce42e40a5cfd72c723de2019cf7d006642f209ec067099a02e4287813d22c21844260855d089205c43948143815e485cb4b82832a460a7209ec00d015e2e2c3338f0882530a0c0c09714823f4aa405140f78aba1ca45f78055010601140978d91257e05c48d8823908aa3a5ca3281d90822105c24485471b5e0642062c055010601140978d91257e08e422a954d09124e1444f8ccd0462065c8db92592d9a54f407b80c520d2448c228410d869220a2081cf73215658e47e840fb81f642f203ccfd71ef24ffc01b85f900f1009678480251fb503ee7be8169218903be7108e991d22139c0a340898e5211f45ca81030ad1)))) (q (q (ReplayFast.packedGroup 6 0xb841ad813904de4b8c8d0813f008e061c33a805f1c7104fe13782e106b60adc43c831726da1ccc38d8b8d25764a2c7ad84b9067230e45c881d3079104e6019813701a6005c24184550e3604e4130914900fa007c0978f5b0972306423d8732827305fc069413781a606c417080170072011c170835b01fe061c33a8e9281ff19c474640d381a6198402f8e3681a7005c058c6611d2101260978fa1265100ce00b8e7300be38aa00bc0170162034c07f847f0086463404782b10066058402485af023719c42a04049801202ec09b403388fe4f4c0a48043011e0a0c8c68081030617e427a84bb0236406469e8009016a016c76d86772b9e4e24a5380a50fe2012481a803327ee099c2ab92d0823702ec0598f711f9e3bf41cd80c109bd03fe0c280d38162005c08d808108fe463443580d301fe02cc081c035020609dca0e83a481ff00d425d80090b5e04e4af8867101fa3d7482987170459034e021847f011e0a0c04081830bf24f4c0a4886b231a00d4016c02d01663bb407f8ec71d620e6c060803d03c60a043fa87f70f821f3c06981b5027d00b600490091db63d5406d90bf0b5e00f419781e302b600b4ae9411b8162005c0cb8017016206440048261006a12ec28085310166318c0ca867518b6162c413811b0b9244d4a3c8314832302c400b8191032f16bc01a81958ce209320c8c17b006a140400495c1001200d429880b303721fe441488350cea316c2c584c3087a0facaeb40b1802e02c4330818902c20644018c0bb0061064681280b30cb9062681980bb214d04de0598136830b005c0c48017030906260b0801a830b38fc088c01b01761692058c035002e044423f886b0cc201be03780b101660ad2034c18500d23b6a0c2c0b30ce240ba0bdc035184d044600b805280d301a477640538cc2014a034ceb100d23b1a07fd4f91dd9005e006801700b6121402680ff110a04440bbc05b05c20d6c02382612c8e4c2cb02411181fe005c2d7818481ff003400b805b090a0134170835b0ab24b74088845304de5accaa985b30cbe10340cf927107fe5c5a015c1e514565ad4a9d4017801a0b841ad855925ba13d40bb848b110a498429980ff008e05ec0c380170506062c00682e106b6098418a82c92282077c0a482bb031219d4711802b1c71062e00b8261008e0b841ad841325760c1c8ad9604802f098402382e106b64b9c9b68016831319d473e417b82ee22142ac84f50916498400682e106b603fc023845523f105de07f811125ba05dc33086751d4d05de006826125ba1064b1188790e6e0aec14186611cf6388471b81550055044633892dd02ed03fe00682e10362140401cc35b001200349e086610ce219d40bd80ff0072010c0888189030e09dc873418784de4b8c20c96230ab65a6c0c3418984de4b8c6b190890832588c0c3c25105921bb4b024111a1c2043613b80fc807339cc7008e7f1caa3a4c3fc855b007103fe33a86710cc24f0400692dd0ab204340c281110b6210ac73e8e0b00a256dc07f8e38830b4b74006817f82ea05ca0bdc3ed001a4b7473d8e9f1cba59e47534039807220a2086c00d25ba18ec07e8675021905de3308e9e82eb0adc20c87490ab615ea0b9c6710cea3a820b6ce1f0ce238720b4c0fd0ce2396a0b3cfdb028243120b1c7290aba14920add13f22e60eb20accf7702823d0a0abcfbf028241820a9c0bb01663bac75780691d89053e3368667204105366fa93191c4d052e197815f039104e627a848b06c6155c0d988270e92132c26381a52ada04e20a1c39b000f13bc30082c3108e1edc3e98006827b12a427684290e360574a378613216904e61f9878e82673c24762800f1dd5040e0818eba81630fec79c407b802201ec7058729227202c2094d30f057637d408fc4ef274104462ac8e870b623a22086c5591cba16c472f410587363fca039c5ff00e501860308489113e0b7c08d82dd0699040e13b8eac82030d2474a40fb9f9e0e7c7b840ef81de2eaa07bce7d0e5202c2077d147058103a62ae832108325a6a072d52b1cad037e05b807e818f14b433380c58cf63cf2058c4190aba1e3c3c993730147567c0724095812a199c6ef4095804e3a82045ce910cce3a32043c1f11fa901ce0a884ed052a01ca033c67500cd002e2fd82c30522078c993800b267d01ce039838680ff3b940088ee6801f13b430082c1051a1e74007880c80e70e6c507405f852a0902024c0550776037c03a4037891a0154041848128624a5c9e9847105ae4a8495f823701ad00ce02395f900e9001e277818d000d004e022812f1561003601980370022003400993c100be4644024405f806e003400993c10066004402f92dd0091017e01b800d00264f040198011009212048cc86fd035e03742688041086a20bc8b497090cd242f2024c66900e63c2201dd17d273e46248bb950e806f00ec96e8033006e429485d84a71fb100ee019814d006f19d400640338d020032012c15d0076184c019400d804a4b7400693c1006e143c0248f191e56017c6278ebe80bf4f048cc84810cf23cea024c037016a143a01bc037004a012424093d3029246648c88011001a4b749e0805f1dfa3b1c75881331dd9017e249805f04fa3ad202fc66d063900de012804300921204047828327a60524008800d23321844260919125ba017c01b807f016a) (q (ReplayFast.packedGroup 6 0x588c3f98836801700d402e92dd21be017c7f14005801633ec025800b19f6005c0028039016619842c285af00af37fc0a08df480730014000800b19f60232002c005002e00242d780c2800b000400b800b19f600e402b80050156525470040ab8536525473f8073a21e38ba002c00b19f600146fc80c91c01001600b800b292a395488d800480af000400b800b19f600e402b826f08520a542ff86750252382a02bc017001601cc170835b04de198433a80ab025e05c48eb8d1d0042016402b8ea719424b8c97a40ab853610a40558e172b4e17fc41493ff1c5902aea55910f106e20acad38e0c80e7005c0058cfb00e637e433a96791c15025e0098e1080e7005c1378073008a04bcb504073802e002c330867500e63844710911b0b5e385a039d5a7105244fc41a94ab00e616bca868e3680e709bcb678e888073391401c8e8b027a38c201cc03905363a040238c8f1c060b841ad826f0cc23a64971818b062a0aec16496052282591c010803d1c36569c41486750f623a6ca6a855d2cb900f60b895be8073395c3fc88310f3a19d474d962305760392005c017000239d40058e3f022205ec005c00d007239c4b59800a8073003401a8dfd221e38aa005ce51001a00d46fe85af1cf638ac277818d0015005e00080170072019c67d80730ce200f404b886b08fe4d340a48429015602cc23495f71d9d02aeb0780da812f41240598f2c80e74b740398671021a4d3484981490852025c7ca95f71e91025e21480f908d23fc42ff818d26bd01ce96e8671220204348498ff72c723e72029c277210100e600b8cfb00a6005c67d835b0096005c67d81950072098402386610ce23a7c64992e323f205dc22a405385c2012a01cc0170072014c338816901923a32029c01719f6012c00b8f4f0b3633ec338817302d238140598e47083215748d8816d095e0cbc61a834117b500e600086711d2900b6170800d0239005e0008039002e019c01a802d00a5017681680b31e2100b6016805b00ba01be9a682a7257a01a60e792e680bb19c407e90e1054609047f2402d80ce11fc9e981490086023c141918d25ba00d4435806900de17fc01640398002005c033803500e202a4033803908aa044c02e867121ad0176083867121d23e1c093864480734b7402e40178ce239da000c0b1017602c40008017015600e40b0809702c202cc0398ec4816300040558679001a00242d7960c8033003400c80088073003405880390176029671f8091001100e601c80b1091a003425d90191cc235e4048943324d24a5c7e7909d0fe2060415d815109da10ac9698661214e029466e85ff2852037430e946e8163003408e800d026a4062055c00101560584006811a8157000400b8679001a00e47e780732031025e0598f008097003400d4039801a40ac00cc0bb213d000600b8001007221ac231845f269a0a9c02180810096006403ac86b08be0a9c9a6826100860204849806d257a01d40e8926280db098401192ad043616542f3403b854e01b49a640398002010c04b96c10076005c01c800901564c84059813d074902ae01a80b3084d00e60008097007600e413b804304de02ac097816f251600849d981310ab604f433a8fcc81571c6c06680aa8073000402181b1012e5b0401c40ab80be3d02050c1130066115204bc03d007501d623192f105c20d6c03a812d03a2073c0e1830d0a22153424f80aa8067121402d804d00860b841ad8032807b09dc114403985c200e201dc001002e00ec04b803d016221ac231845f269a0a9c021808100330984170835b006a0d8c0bc81ed00320c5c18883f101424af406b821901d607940e540b185360a9c130909310f20514215809f8cc219d497384051b6a10340c5409780560172038c6711e25012e153934d00da115402d92bd10d6117c026802b04c2010c04082e106b605e40f685cb0032035c075856d2a76072c2cc8c330d1a0e9c0e0840f07e60fd42b38510805721ac22f82a7269a098402182e106b6424c036845500b6013495e92f103a2073c0e1802b2c0a0c341ff8510807b0a9c13080351e1e02cc81588790cea439a01dc001002e00ec038803d006a010cb6080090166017c763403d808609bc3308675171a025c01e804a812f04bc0b7832903be156c02f8fea80970b841ad8f8b030e3e3201ec6750cc205ac256804b10aa1f04065804305c20d6c0f9832f007a03640608fe9030e3faa038c001008600ecb60803505c2005c78780b30071012e256809e8077000400b803b0096017601a80538ce23c4c059902e8097010c170835b0096016c242804d0066010c97884b90672014c3388f8680a712b433a867121ea03f42ad80f48097010c22a82e106b61984338867521e636a487a91f9059a0174858403b802e041a019c12f02de52bc32340059cfe16bc0584001802e00ec02580350066014c00085af0329000638d8429006a002405981b902ca318462e84a9216a01c42c1861b0af221644288855287a1e7441a882d09d213ac98a885d000a0004437942f10d2110201dc03305c20d6c00b80d3091604dc02d85af009a03fc09c804704c205dc8eb82cd081a067c3aa8f5b09724c3c399871b00762eb46008b29187a30ec04b876b0b4d04e600b803301a604dc2d780ff056e05d47a7859b0e661c6c14a8b9e826f04dc0698033002e) (ReplayFast.packedGroup 6 0x4006907b000600447288e731cf6003c71540038002003483d80110056000c72e8c9d1c6e010429991c71c41000e01586670cd200bc0208001001a41ec049800304de00140198039861610d2019c4a51bce12bc71140038002003483d8ea11926379c1468533094a000c70e402f8002003483d8611098231ec72f8e2701fa14cc074849b07360b0c708814905060af2015c001001a41ec0088e51190639ec29986690342385473e832f1bce129471582ff0f8a154200fc041003d00a672b81431c4d00967388e73011239d2011c0010022002a00fd35d086a12a47464007895e000a002c045025e14cc0b8928b06ae00849d94003807e534c418882f0f3a1f0c0a6832f0aa10006000800519f6000c170800d021d000e0028cfb0002000c00f8003016e001c0028cfb0002008c7038ca902163c9a011c0b30005001e00180b7000d007e0598f06800f000c003800519f6000400f80b3072a01040fa8ed0803f001467d80010166381c793918d1d75001e001815f000a000425781230be20cbc0598394800700940028cfb184a009400380050002007c435847f0006410c25380da8007424c435847f269a052400280011696008c014802b08e63d2c0018f9e805758e40a384e7089d00a60028cfb00023c9c7f9845d2206030409595a6804701d4015401f800239240038025000a007c74784a71c69007e0008c9704c2011c260802f0052387c8eb812f02e2008400f802300b24aec0eb803d06960c52017c001192e098402396c11d3a199c75192e302ed00a600280012b4e20bc3e18829095e00fc67d8e0704c2011c2148e8500a238d406081550aa20e6c3ca832b02b6078440b4007804a00040028cfb000e3b9472480092026010cb608041209610dc4148029208607d406d4029808611fc9e9808f01b6413c0a4828302b5001e000800519f613040178007095200cc0979199022605bc22f8039008207d421a8ed11a4620c441483290f3a1ec40eb82ff03024004014804f00d6565404d4039800a00042538fc88067001425492dd097200cc0208435105e45a4002804103ea12a40008f4b065e033421d87150e323fe4801855b08320cfc5e94033800a00047b596391f91001e96e8001000a370c8428039025e05bc19481d70302000496e908502de078c8cc845f025e001467d8f271b86010c2608ff3020a00cc8819245000e4ecc8848021005100ce00092dd02de42441418dc30652001467d8f270066028433790fa8073010496e8b4b08ba10d4197882f0f8615447f9402f8002001472d8041005e3a3c0fa8e34805f000472d8c97005e387c09781711a3a0ca4752867b1d3a09bc991402f800a010400084af2b4e0cbc41787c30aa238d2012c001001a408a002c001000a39e405c8001000a39e405783a0800b000400282e1001a559a002c0010742558c00090a50742010c96e90e3000a5b0486c802520e24d3403a9093029243ac3228f88804b00041d08043214a0014b6090d900a24b74871802521ee00bc87590391fcd00be000826f00865b0486c842b25ba438c26081871fce150c87c873302ba0e6c0c98719022a2b8a012c00125ba438c0078fe6800b0004852800500b601bc00092dd21c60014852804300b64bc487883a11b5a1304838802521ee121c0148f89097210c419c816b065e19ec5678bd321f2071c2ad8fe7163e0634875402980864bc48cc812f02de4a2c232832903ae4ecc12c829928a90096000866721e1001600090a500024b7487184550076044c83881191f1212e4218818e800300040028025019e000409d8004804b19240064005800a02e4000401789120342002c001005e00940028efd002e5acc0384017804a0d6c0028001005202dc01c800d006a3304130842b008e005c14b86611e2e17fc971818b26360aec33a8f19030e3c4408f8ec6802f005c006402f806a00340674025800202dc0124029805e3c32012c005004a00e4014800d006a16bc3308f168073406401a8eda80530014006803500e100960008005010a00240068035004a09bc33a96cf1e3100960028001002f02143388c2a800b02bc000c001000a019a005c0b52049001600280170002002c0148025007221ac23f803500865b04029805d1e35014e02196c10012014c273842914b5017602196c1001200d401c886b08fe05047654025802e00140218029054e00949a6405380865b040298009006a21ac23f8f0f09ce3c342158a5a80a7010cb6080351e1a10ac435847f1e1e0a9c1378879013d00e6435847f006a3c44791813d1d9900a60008017000a002c01c80432d8200a402980090852017413b8ab30a7d01760008017000a002c01c80432d8200a40298009231a040a029c03525ba5254213402980865b0401a8eed00a600240148ec680a7010cb6080351e1a10ac17081b125ba02f478787b909ce0a8c3ea85ff03c6017ca1c809d264e217c04c9672807300d42168f108017001400b80432d8202a4002800b269a0a9c00b8043004b424c03680692695002e0008005002e010cb60800b004a02a402196c125ba00e413b949520ed00e613b949525ba443c7e1402580865b04054800b00865b04012827720f10096005827725ba014c0128fc48017002c05980432d82002401c80432d82002496e90d500be3f7a01cc67525ba038483690e72956))) (q (ReplayFast.packedGroup 6 0x2ec0038035001a0094010800b00021844260802308a6122460e84c3186e384c02280d08047008400380350046399c01284291cc62e0c31f93a31c51008e0108025000e02ec0008083091a11f427a80e70c12102401a800b0c22130463f802308a6307426184c7186e09b4709872b27aa12d42928e291bce48ac1d383cf07362f7a011c03518fe0004041848d08fa13d4073860900aa002c30884c100221fc48bd8ccd1c524b4c16b941d06a608dc7098045257e12d41a280d7022e3322010c025000e00d40138023017600340018021076d009e01281a3000d0096003801b806a0034005800f8012114c00080112cdd001e003800f004a006c0008003002202ec8c881331e01006e00781b1003500960018007001e00a4000907b004a000c000907b1c02002c00880a71bf2010421a882f22d257446fa400f803a00ac00380290852002c001800120f637dc7018e01004e003c2738e0b1bf23254b11402b803a001c014800b0006000483d8df70cd200bc70540078052001c0158033000241ec001800b283637e413781b1007a114cb60807d008a04840a5871c807b000c02b8e028057001c01580338362000400d9191231a054a015c0290006000483d800b283637e402086691c16379c252843510621e741ed4007800e0076336801c800f002c001800120f637dc003807a803b000c0068ed8800f0004014800b000641eca0d8c631bee37e42998df3051a001a005c0030002004400e800b1e6a00d400690cb01764142005c01d001600ac01a80b7001a000400880b9204900ae015800b003a000c00080111e523c5c2548a8d1da500ae001801d0002002c30880df000600740008011001600340158261055221e4063402b800600040088f171df21604062800d0002000c0088f17083215748d8829316ea15a2005c01d005600cc005803d017600fe01a800d000200440048e4b091200dc1e1403d806a00340008011000a39b484b803720ce43140928fda801700cc00e800b007702ec00fc035001a00040088009003e392a005c033006a00ac00e8001002239b484b918d20ce002c7be8581051100ce00e802d800600040088e0920f600340188f0880570074001800100223c5c01a800d031100a6016800300023bf483d8dfc804b12a4700401d8cda007200fc489078e0f0a00ec01f016e000400e91910055007600f801d006600940d88001002200a4015803709024f4c0a4866701fa42e486080398082508a019c01f0072008c00f8033007302dc015403380520154000847d004a007c00e92310362004402183c7231a4f4c030814908aa02b406a929500ee02fc1c7822e805700743338e68805300740018078804b007433390a280474644000402180063bf40008011078e463407d90a0803f0074006814e803b000c000907b0cce30aa009c0ef1d8d000e0578002800b0004008800d2049000e05a80030002464400980050006000400880a71cd9004e00180012322000400880051cda2c9400280010022000c15482611d3e21e46ef4005816602bc00180930002464402580030002464400880a7000a003e00091910022029c154826110f236e2001c0b30005002e833935d2195000e0578001003a41ec00180110016000400e907b0902004c01380030012003c2298093002219b480390190a1e0b64079846d05862ea42b082ab26fa0a0c556401d8026000c71d8e450002004472582c30c0238fc214828d023e036a009c003001e0004008801320f6002c0018009090a003c60e84c700b6114c22685ad00021844260804d0026020424084090d52483c83d84cb0cda19a480390190a1e010416191650dd61c94141801d196a03c43fa8557105a4c5480e40138012121402d8453089a16cc2d68c1d098e132c261804d0002184426080111c7638fc72580410cda19a471e8e4d04de1d1472184a914f6212a007c0030002001483d814f0045001600080110649000e000800d20f60044001800f000a09bc00f8e7b1cba3a4474c804109ce04240a38e870026388200fc00d000241ec013801f085200940108e9b00ca3a4a010c00d0002024c00896232446007c0128041001a09bc000907b00520114097928b002600849d98149005653140fa84e71c6100ae73f80731d1500a60208f5b00710096006826f000241ec72a8e5709ce02247298147012d007e006826f000241ec7288e731cea0094273845300263e8c03181191c2a12e41978998800b0004006907b0022022c002801f1cba3a6474f80410b02139c25481e3298a54a4182879e803f001400080110116199c07e81011052007a007c0010006009c006907b0022003c01580331d4e0034000802720f63a6c21480290c020b0c146811f1c7100ce000847d001a004420c96230aba1ca48d88b7b0f1e0ffc3af869f0e1a12f40b14029801a000483d802880570004013800d20f6004407b400f8002000c006907b0022025420c855d0e521e3c3c9913101450016000801110c239ea001c001001a41ec0088003000a003c72e8e91008207d471b400f800a0004006907b0006024c334800f008200ac0178e9305fe12a4a0487f4805f00341378001002210642ad96232d36488c01780010c2213040228048805f0004006907b161a3d6c25c817d15f500ae000800d20f60c2c00f400f8002003483d84d6800b) (q (ReplayFast.packedGroup 4 0x214005804a800b002405d800d006a00240d88005000e000400890bd001e39b4240909727a600dc833814900724312006c007005900260028007000600040088611007e382403f907b0019001600280b9000a001c01d800505c200340038001002200c2002c00f000e002400580b70009002e352800a8013001c0058001002200240d88013006a39b404883c702ce42ca009c007000600040088e0920f63c22007c0070006000400880151e2d002600380030002004400f800520f63822003c007016e002c0048035001a003a004c007016e0024003801d0c2a002a004c007000630a4001800700160004008800d05c2029c00983b6800f002c0038035001a008400c80170122002405d8001006a002c048800d002200dc24093d302924da41419097001a002401190ab06363f42011c1570082008ca118086804742dc0a08fd2802f009405d8021000e00d40068023004a006400580010c2213047328e67246a384c022802708a6005a013c007006a008473280231cce02247314023804a00840038019017600d4732803500aa51040c080e2803300840038035001a002c0008011014a009c0488037003202ec84e8089214100860038035001a002c0008011004a00840118091231a0f1c05d8029283a30dc0768fd4805305647b94023804a) (ReplayFast.packedGroup 0 0xa02dc00d80050006001c00080111e2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42847 : (runProg 6 (evenMask 217) (s42847,get4 s42847 0) p42847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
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
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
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
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h40 h44 h56 h68 h77 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u56 (R u40 (R u8 Z2021 8) 40) 56)
  have u48 := (R u56 (R u40 (R u8 Z2031 8) 40) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s42847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,(R Z7395 u77 77),(R u1 Z3 1)⟩,⟨Z913,Z4598,Z913,Z913⟩,⟨(R u91 Z1598 91),Z5723,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6895,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3830,Z7552,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5067,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1941 101),(R Z6062 u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 (R u40 Z2879 40) 56),Z7004,(R u56 (R u40 Z2879 40) 56),(R u56 (R u40 Z2879 40) 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4180,Z7833,(R u27 Z518 27)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5163,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2329,(R Z6233 u77 77),Z2329,Z2329⟩,⟨(R u57 Z3118 57),Z7112,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z724,Z4392,Z724,Z724⟩,⟨(R u91 Z1421 91),Z5461,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2557,Z6472,Z2557,Z2557⟩,⟨Z3300,(R Z7248 u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,Z7430,(R u65 Z25 65)⟩,⟨Z933,(R Z4664 u48 48),Z933,Z933⟩,⟨(R Z1656 u94 94),(R Z5765 u36 36),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2778 u38 38),Z6915,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z347 u72 72),Z3880,(R Z7647 u98 98),(R Z347 u72 72)⟩,⟨(R u30 Z1112 30),Z5090,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u121 Z2109 121),Z6100,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2941 121),Z7033,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z565,Z4230,Z565,Z565⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5251 u48 48),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2371,(R Z6282 u77 77),Z2371,Z2371⟩,⟨Z3187,Z7144,Z3187,Z3187⟩⟩,⟨⟨Z768,(R Z4444 u48 48),Z768,Z768⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),Z5500,(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨(R Z2593 u98 98),(R Z6548 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3339,Z7287,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,Z7475,(R u1 Z45 1)⟩,⟨Z985,Z4722,Z985,Z985⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5821 u48 48),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u56 Z2811 56),Z6937,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4096 u48 48),Z7678,(R u1 Z411 1)⟩,⟨(R u21 Z1163 21),Z5110,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6132 u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2973 121),(R Z7053 u77 77),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4286 u48 48),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1358 u94 94),Z5358,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2415,Z6326,Z2415,Z2415⟩,⟨Z3236,(R Z7174 u77 77),Z3236,Z3236⟩⟩,⟨⟨(R Z800 u48 48),Z4502,(R Z800 u48 48),(R Z800 u48 48)⟩,⟨(R u30 Z1513 30),Z5599,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2645,Z6662,Z2645,Z2645⟩,⟨Z3415,(R (R Z7310 u77 77) u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3753,Z7507,(R u65 Z127 65)⟩,⟨(R u68 Z1027 68),Z4991,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1890 101),Z6031,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 (R u40 Z2862 40) 56),(R Z6972 u98 98),(R u56 (R u40 Z2862 40) 56),(R u56 (R u40 Z2862 40) 56)⟩⟩,⟨⟨Z491,Z4140,(R Z7755 u98 98),Z491⟩,⟨Z1201,Z5135,Z1201,Z1201⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),Z6180,(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7077,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z684,(R Z4332 u36 36),Z684,Z684⟩,⟨(R u91 Z1388 91),Z5409,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6378,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3264,Z7200,Z3264,Z3264⟩⟩,⟨⟨Z830,Z4546,Z830,Z830⟩,⟨(R u27 Z1560 27),Z5654,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2681,Z6696,Z2681,Z2681⟩,⟨Z3491,(R (R Z7356 u77 77) u98 98),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R Z7401 u98 98),(R u1 Z10 1)⟩,⟨Z920,Z4616,Z920,Z920⟩,⟨(R u30 Z1622 30),(R Z5736 u48 48),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u101 Z2732 101),Z6899,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3841,Z7556,(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1098 21),Z5076,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1997 101),Z6078,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2929 57),Z7008,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z529 27),Z4188,Z7840,(R u27 Z529 27)⟩,⟨Z1232,(R Z5176 u48 48),Z1232,Z1232⟩,⟨(R (R Z2353 u38 38) u48 48),(R Z6240 u77 77),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u121 Z3138 121),Z7116,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z733,Z4404,Z733,Z733⟩,⟨(R u91 Z1425 91),(R (R Z5466 u36 36) u48 48),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2563,Z6478,Z2563,Z2563⟩,⟨Z3309,(R Z7254 u98 98),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7444 u98 98),(R u65 Z29 65)⟩,⟨(R u27 Z941 27),(R Z4672 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5776 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2797,(R Z6920 u77 77),Z2797,Z2797⟩⟩,⟨⟨Z352,Z3886,(R Z7651 u98 98),Z352⟩,⟨Z1134,(R Z5095 u48 48),Z1134,Z1134⟩,⟨(R u44 Z2128 44),Z6104,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2945 121),(R Z7037 u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z592,Z4248,Z592,Z592⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5283,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2378,(R Z6288 u77 77),Z2378,Z2378⟩,⟨Z3198,Z7161,Z3198,Z3198⟩⟩,⟨⟨(R Z773 u77 77),Z4460,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u30 Z1501 30),(R (R Z5544 u36 36) u48 48),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2618,(R Z6556 u98 98),Z2618,Z2618⟩,⟨Z3375,Z7291,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,Z7479,(R u65 Z66 65)⟩,⟨Z1011,Z4909,Z1011,Z1011⟩,⟨Z1811,(R Z5850 u48 48),Z1811,Z1811⟩,⟨Z2845,Z6943,Z2845,Z2845⟩⟩,⟨⟨(R Z455 u77 77),Z4112,Z7682,(R Z455 u77 77)⟩,⟨Z1181,Z5115,Z1181,Z1181⟩,⟨Z2211,Z6154,Z2211,Z2211⟩,⟨(R u121 Z2977 121),(R Z7059 u77 77),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z671,Z4296,Z671,Z671⟩,⟨(R u27 Z1368 27),(R Z5366 u48 48),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2424,Z6336,Z2424,Z2424⟩,⟨Z3245,(R Z7184 u77 77),Z3245,Z3245⟩⟩,⟨⟨Z809,Z4512,Z809,Z809⟩,⟨(R u30 Z1517 30),Z5605,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2649,Z6668,Z2649,Z2649⟩,⟨Z3441,(R Z7317 u77 77),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3776,Z7511,(R u68 Z176 68)⟩,⟨(R u68 Z1031 68),Z5010,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1894 101),(R Z6037 u77 77),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 (R u40 Z2867 40) 56),Z6978,(R u56 (R u40 Z2867 40) 56),(R u56 (R u40 Z2867 40) 56)⟩⟩,⟨⟨Z497,Z4148,(R Z7759 u98 98),Z497⟩,⟨(R u8 Z1207 8),(R Z5141 u48 48),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z2281 37),(R Z6196 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3074,Z7081,Z3074,Z3074⟩⟩,⟨⟨Z689,Z4348,Z689,Z689⟩,⟨(R u91 Z1392 91),Z5432,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2490 57),Z6386,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u56 Z3269 56),Z7211,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R Z878 u85 85),(R (R Z4562 u36 36) u48 48),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1570 27),Z5660,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2688,Z6706,Z2688,Z2688⟩,⟨Z3509,(R (R Z7360 u77 77) u98 98),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,Z7407,(R u1 Z17 1)⟩,⟨Z925,Z4628,Z925,Z925⟩,⟨Z1642,Z5752,Z1642,Z1642⟩,⟨Z2753,Z6903,Z2753,Z2753⟩⟩,⟨⟨Z298,Z3860,Z7561,Z298⟩,⟨(R u21 Z1102 21),(R Z5081 u48 48),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2009 u104 104),Z6086,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2933 121),Z7025,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4206,Z7848,(R u91 Z546 91)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5181,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2358,(R (R Z6254 u77 77) u98 98),Z2358,Z2358⟩,⟨(R u121 Z3149 121),(R Z7132 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z745,Z4424,Z745,Z745⟩,⟨(R u91 Z1429 91),Z5479,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2578,Z6485,Z2578,Z2578⟩,⟨(R Z3315 u120 120),Z7264,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,(R Z7450 u98 98),(R u65 Z33 65)⟩,⟨(R u91 Z967 91),Z4684,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5790,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2801 u120 120),(R Z6927 u77 77),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u8 Z361 8),Z4060,Z7657,(R u8 Z361 8)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5101,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2135,Z6110,Z2135,Z2135⟩,⟨(R u57 Z2949 57),(R Z7043 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z603,Z4260,Z603,Z603⟩,⟨(R u30 Z1325 30),Z5316,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2382,Z6296,Z2382,Z2382⟩,⟨(R Z3207 u94 94),Z7165,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z777,Z4472,Z777,Z777⟩,⟨(R u30 Z1505 30),Z5574,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2627,(R Z6562 u98 98),Z2627,Z2627⟩,⟨Z3382,(R (R Z7297 u77 77) u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3742,Z7484,(R u1 Z101 1)⟩,⟨(R Z1015 u4 4),Z4953,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1817,Z5872,Z1817,Z1817⟩,⟨(R Z2853 u120 120),(R Z6949 u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z478,Z4124,Z7686,Z478⟩,⟨Z1193,(R Z5120 u48 48),Z1193,Z1193⟩,⟨(R Z2220 u108 108),Z6161,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2981 121),(R Z7065 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z675,Z4316,Z675,Z675⟩,⟨(R u91 Z1379 91),(R Z5379 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2432,Z6342,Z2432,Z2432⟩,⟨Z3252,Z7188,Z3252,Z3252⟩⟩,⟨⟨Z816,Z4524,Z816,Z816⟩,⟨(R u30 Z1521 30),(R Z5616 u36 36),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2656,Z6676,Z2656,Z2656⟩,⟨Z3447,(R Z7334 u77 77),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3787,(R Z7528 u98 98),(R u68 Z183 68)⟩,⟨(R u68 Z1035 68),Z5057,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1898 101),Z6041,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 (R u40 Z2871 40) 56),(R Z6992 u98 98),(R u56 (R u40 Z2871 40) 56),(R u56 (R u40 Z2871 40) 56)⟩⟩,⟨⟨Z504,Z4156,(R Z7763 u98 98),Z504⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5151 u36 36),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u37 Z2294 37),Z6218,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3100,Z7089,Z3100,Z3100⟩⟩,⟨⟨Z710,Z4362,Z710,Z710⟩,⟨(R u27 Z1396 27),Z5440,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2529 121),Z6393,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3277,(R Z7228 u98 98),Z3277,Z3277⟩⟩,⟨⟨Z898,(R Z4570 u36 36),Z898,Z898⟩,⟨(R u91 Z1584 91),(R Z5673 u48 48),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2696 u120 120),Z6712,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3517,(R Z7384 u77 77),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3603,(R Z7424 u98 98),(R u65 Z21 65)⟩,⟨Z929,(R Z4650 u48 48),Z929,Z929⟩,⟨Z1652,(R Z5759 u36 36),Z1652,Z1652⟩,⟨(R u56 Z2764 56),Z6911,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z317,Z3866,Z7565,Z317⟩,⟨(R u30 Z1106 30),Z5086,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u121 Z2096 121),Z6093,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2937 121),Z7029,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4220,Z7852,(R u91 Z555 91)⟩,⟨Z1254,Z5191,Z1254,Z1254⟩,⟨Z2366,(R Z6272 u77 77),Z2366,Z2366⟩,⟨(R u30 Z3174 30),(R Z7136 u98 98),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z757,Z4435,Z757,Z757⟩,⟨(R u30 (R u21 Z1449 21) 30),(R Z5492 u48 48),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R Z2588 u98 98),Z6492,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3323,Z7281,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z7457,(R u1 Z41 1)⟩,⟨(R u91 Z977 91),Z4692,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),(R Z5800 u48 48),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2805 u120 120),(R Z6931 u77 77),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4080,Z7674,(R u40 (R u8 Z369 8) 40)⟩,⟨(R Z1147 u94 94),Z5106,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6121,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2953 57),Z7049,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z621,(R Z4274 u36 36),Z621,Z621⟩,⟨(R Z1354 u94 94),(R Z5333 u48 48),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R Z2406 u39 39) u48 48),Z6304,(R (R Z2406 u39 39) u48 48),(R (R Z2406 u39 39) u48 48)⟩,⟨Z3211,Z7170,Z3211,Z3211⟩⟩,⟨⟨(R u8 Z785 8),(R Z4488 u48 48),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1509 30),(R Z5591 u48 48),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2639,Z6588,Z2639,Z2639⟩,⟨Z3392,(R Z7303 u77 77),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3747,Z7488,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1021 68),Z4980,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1883 37),Z5934,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2857 u120 120),Z6955,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z484,Z4132,(R Z7738 u98 98),Z484⟩,⟨(R Z1197 u85 85),Z5127,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2227 44),(R Z6170 u77 77),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7070,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u30 Z679 30),Z4324,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1383 91),(R Z5390 u48 48),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2465,Z6356,Z2465,Z2465⟩,⟨Z3259,Z7196,Z3259,Z3259⟩⟩,⟨⟨(R Z825 u72 72),Z4532,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1553,Z5630,Z1553,Z1553⟩,⟨(R u56 Z2665 56),Z6690,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3463,(R Z7340 u77 77),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3817,Z7534,(R (R u68 Z190 68) u72 72)⟩,⟨(R u21 Z1055 21),(R Z5063 u36 36),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1903 101),Z6046,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 (R u40 Z2875 40) 56),(R Z6998 u98 98),(R u56 (R u40 Z2875 40) 56),(R u56 (R u40 Z2875 40) 56)⟩⟩,⟨⟨Z509,(R Z4164 u48 48),(R Z7767 u98 98),Z509⟩,⟨(R u56 Z1216 56),Z5157,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z2310 101),Z6223,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3105,Z7093,Z3105,Z3105⟩⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z4376,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u27 Z1400 27),Z5448,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2547,(R Z6456 u98 98),Z2547,Z2547⟩,⟨Z3293,Z7234,Z3293,Z3293⟩⟩,⟨⟨Z908,(R Z4584 u36 36),Z908,Z908⟩,⟨(R u91 Z1591 91),Z5695,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2700,Z6887,Z2700,Z2700⟩,⟨Z3524,(R Z7389 u77 77),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R Z7396 u77 77),(R u1 Z5 1)⟩,⟨Z914,Z4600,Z914,Z914⟩,⟨Z1606,Z5726,Z1606,Z1606⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6896,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3833,Z7553,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1095,Z5070,Z1095,Z1095⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6064 u98 98),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u56 Z2881 56),Z7005,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u27 Z522 27),Z4182,Z7834,(R u27 Z522 27)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R Z5165 u48 48),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2348,(R Z6234 u77 77),Z2348,Z2348⟩,⟨(R u121 Z3132 121),Z7113,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z726,(R Z4396 u48 48),Z726,Z726⟩,⟨(R u91 Z1422 91),Z5462,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2558,Z6473,Z2558,Z2558⟩,⟨Z3302,(R Z7251 u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3616,Z7431,(R u65 Z26 65)⟩,⟨Z934,(R Z4666 u48 48),Z934,Z934⟩,⟨Z1657,(R Z5767 u36 36),Z1657,Z1657⟩,⟨Z2786,Z6916,Z2786,Z2786⟩⟩,⟨⟨(R Z348 u72 72),Z3881,(R Z7648 u98 98),(R Z348 u72 72)⟩,⟨(R u30 Z1113 30),Z5091,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2112,Z6101,Z2112,Z2112⟩,⟨(R u121 Z2942 121),Z7034,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u44 Z578 44),Z4232,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5256,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2374,(R Z6284 u77 77),Z2374,Z2374⟩,⟨Z3192,Z7158,Z3192,Z3192⟩⟩,⟨⟨Z770,Z4446,Z770,Z770⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5514 u48 48),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2594,(R Z6550 u98 98),Z2594,Z2594⟩,⟨Z3341,Z7288,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3666,Z7476,(R u68 (R u65 Z62 65) 68)⟩,⟨Z989,Z4724,Z989,Z989⟩,⟨Z1797,Z5829,Z1797,Z1797⟩,⟨(R u56 Z2813 56),Z6940,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z429,Z4098,Z7679,Z429⟩,⟨(R u21 Z1164 21),Z5112,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2170,Z6136,Z2170,Z2170⟩,⟨(R u121 Z2974 121),(R Z7054 u77 77),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4288 u48 48),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1362 27),Z5360,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2417,Z6328,Z2417,Z2417⟩,⟨Z3239,(R Z7176 u77 77),Z3239,Z3239⟩⟩,⟨⟨Z804,Z4504,Z804,Z804⟩,⟨(R u30 Z1514 30),Z5600,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2646,Z6664,Z2646,Z2646⟩,⟨Z3417,(R Z7314 u77 77),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3754,Z7508,(R u65 Z129 65)⟩,⟨Z1028,Z4999,Z1028,Z1028⟩,⟨(R u101 Z1891 101),Z6032,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2863 56),Z6973,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z492,Z4142,(R Z7756 u98 98),Z492⟩,⟨Z1202,Z5136,Z1202,Z1202⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),Z6186,(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7078,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u30 Z685 30),Z4336,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1389 91),Z5420,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2485 u104 104),Z6380,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3265,Z7203,Z3265,Z3265⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4548,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1564 27),Z5655,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2682,Z6701,Z2682,Z2682⟩,⟨Z3495,(R (R Z7357 u77 77) u98 98),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3574,Z7402,(R u1 Z11 1)⟩,⟨Z921,Z4620,Z921,Z921⟩,⟨Z1631,(R Z5737 u48 48),Z1631,Z1631⟩,⟨(R u101 Z2734 101),Z6900,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z294 u72 72),Z3854,Z7557,(R Z294 u72 72)⟩,⟨(R u21 Z1099 21),Z5077,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1998 101),Z6080,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2930 121),Z7022,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4196,Z7842,(R u27 Z531 27)⟩,⟨Z1238,(R Z5177 u48 48),Z1238,Z1238⟩,⟨(R Z2354 u38 38),(R Z6245 u77 77),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3142 121),Z7117,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z737,Z4412,Z737,Z737⟩,⟨(R u91 Z1426 91),(R Z5467 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2568,Z6480,Z2568,Z2568⟩,⟨(R Z3311 u120 120),(R Z7255 u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R Z7447 u98 98),(R u65 Z30 65)⟩,⟨(R u27 Z945 27),Z4674,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5780 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2798,(R (R Z6922 u77 77) u98 98),Z2798,Z2798⟩⟩,⟨⟨(R u8 Z355 8),Z4050,Z7654,(R u8 Z355 8)⟩,⟨Z1137,Z5096,Z1137,Z1137⟩,⟨(R u44 Z2129 44),(R Z6105 u77 77),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2946,Z7038,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z593 68),Z4250,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1307,(R Z5295 u48 48),Z1307,Z1307⟩,⟨Z2379,(R Z6290 u77 77),Z2379,Z2379⟩,⟨Z3201,Z7162,Z3201,Z3201⟩⟩,⟨⟨(R Z774 u77 77),Z4464,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u30 Z1502 30),(R Z5546 u36 36),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2621,(R Z6558 u98 98),Z2621,Z2621⟩,⟨Z3376,Z7292,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,Z7480,(R u65 Z67 65)⟩,⟨(R Z1012 u4 4),Z4910,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1813,(R Z5851 u48 48),Z1813,Z1813⟩,⟨Z2847,Z6944,Z2847,Z2847⟩⟩,⟨⟨Z459,Z4116,Z7683,Z459⟩,⟨Z1182,Z5116,Z1182,Z1182⟩,⟨Z2214,Z6156,Z2214,Z2214⟩,⟨(R u121 Z2978 121),(R Z7062 u77 77),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z672,Z4304,Z672,Z672⟩,⟨(R u27 Z1371 27),(R (R Z5375 u36 36) u48 48),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2429,Z6338,Z2429,Z2429⟩,⟨Z3246,(R Z7185 u77 77),Z3246,Z3246⟩⟩,⟨⟨Z810,(R Z4514 u36 36),Z810,Z810⟩,⟨(R u30 Z1518 30),Z5606,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2651,Z6670,Z2651,Z2651⟩,⟨Z3443,(R Z7318 u77 77),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3780,(R Z7522 u98 98),(R u68 Z177 68)⟩,⟨(R u68 Z1032 68),(R Z5022 u48 48),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1895 101),(R Z6038 u77 77),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2868 56),Z6979,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z498,(R Z4150 u36 36),(R Z7760 u98 98),Z498⟩,⟨(R u56 Z1208 56),Z5146,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z2284 37),Z6198,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3089,Z7083,Z3089,Z3089⟩⟩,⟨⟨(R u30 Z690 30),Z4352,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1393 91),Z5435,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2516 121),Z6388,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3271,Z7212,Z3271,Z3271⟩⟩,⟨⟨Z883,(R (R Z4564 u36 36) u48 48),Z883,Z883⟩,⟨(R u27 Z1571 27),Z5661,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2689,Z6708,Z2689,Z2689⟩,⟨Z3510,(R (R Z7361 u77 77) u98 98),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3598,Z7408,(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z4640,Z926,Z926⟩,⟨Z1649,(R Z5753 u36 36),Z1649,Z1649⟩,⟨(R u56 Z2754 56),Z6905,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z300,Z3861,Z7562,Z300⟩,⟨(R u30 (R u21 Z1103 21) 30),Z5082,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨Z2064,Z6088,Z2064,Z2064⟩,⟨(R u121 Z2934 121),Z7026,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4208,Z7849,(R u91 Z548 91)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5182,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2359,(R (R Z6256 u77 77) u98 98),Z2359,Z2359⟩,⟨Z3155,(R Z7133 u98 98),Z3155,Z3155⟩⟩,⟨⟨Z747,Z4426,Z747,Z747⟩,⟨(R u91 Z1430 91),(R Z5481 u48 48),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2580,Z6486,Z2580,Z2580⟩,⟨(R Z3316 u120 120),Z7278,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7451 u98 98),(R u65 Z34 65)⟩,⟨(R u91 Z970 91),Z4686,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5794,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2802 u120 120),(R Z6928 u77 77),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u40 (R u8 Z362 8) 40),Z4064,Z7658,(R u40 (R u8 Z362 8) 40)⟩,⟨(R Z1144 u85 85),Z5102,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2150,Z6112,Z2150,Z2150⟩,⟨(R u57 Z2950 57),Z7044,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4264,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1331,Z5322,Z1331,Z1331⟩,⟨Z2401,Z6301,Z2401,Z2401⟩,⟨(R Z3208 u94 94),Z7167,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u8 Z779 8),(R Z4476 u36 36),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1506 30),Z5587,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2630,(R Z6564 u98 98),Z2630,Z2630⟩,⟨Z3384,(R Z7298 u77 77),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3743,Z7485,(R u1 Z104 1)⟩,⟨Z1016,Z4954,Z1016,Z1016⟩,⟨(R u68 Z1854 68),Z5882,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2854 u120 120),Z6950,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z480,Z4126,Z7687,Z480⟩,⟨Z1194,Z5124,Z1194,Z1194⟩,⟨(R Z2221 u108 108),Z6165,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2982 121),(R Z7066 u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z676,Z4318,Z676,Z676⟩,⟨(R u91 Z1380 91),(R Z5383 u48 48),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2433,Z6344,Z2433,Z2433⟩,⟨Z3253,Z7190,Z3253,Z3253⟩⟩,⟨⟨Z819,(R Z4526 u48 48),Z819,Z819⟩,⟨(R u30 Z1522 30),(R Z5618 u48 48),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u56 Z2658 56),Z6678,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3449,(R Z7337 u77 77),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3792,(R Z7529 u98 98),(R u68 Z187 68)⟩,⟨Z1037,Z5058,Z1037,Z1037⟩,⟨(R u101 Z1899 101),Z6042,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2872 56),(R Z6995 u98 98),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z506,Z4158,(R Z7764 u98 98),Z506⟩,⟨Z1212,(R Z5152 u36 36),Z1212,Z1212⟩,⟨(R u37 Z2296 37),Z6220,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3101 u108 108),Z7090,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z712,Z4364,Z712,Z712⟩,⟨(R u27 Z1397 27),Z5441,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2532 121),Z6394,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u56 Z3279 56),Z7229,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z901,(R Z4572 u36 36),Z901,Z901⟩,⟨(R u91 Z1585 91),(R Z5690 u48 48),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2697,Z6884,Z2697,Z2697⟩,⟨Z3519,(R Z7385 u77 77),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3604,Z7425,(R u65 Z22 65)⟩,⟨Z930,(R Z4652 u48 48),Z930,Z930⟩,⟨(R Z1653 u94 94),(R Z5760 u36 36),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u56 Z2766 56),Z6912,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3868,Z7566,(R (R Z326 u5 5) u39 39)⟩,⟨Z1108,Z5087,Z1108,Z1108⟩,⟨(R u121 Z2100 121),Z6094,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2938 121),Z7030,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4224,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5192,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2367,(R Z6276 u77 77),Z2367,Z2367⟩,⟨(R u30 Z3178 30),Z7139,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z758,Z4436,Z758,Z758⟩,⟨(R u30 (R u21 Z1455 21) 30),(R Z5493 u48 48),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R Z2590 u98 98),(R Z6534 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3325,Z7282,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,Z7458,(R u1 Z42 1)⟩,⟨(R u91 Z979 91),Z4700,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1765,Z5814,Z1765,Z1765⟩,⟨Z2806,Z6932,Z2806,Z2806⟩⟩,⟨⟨(R u40 (R u8 Z373 8) 40),Z4088,Z7675,(R u40 (R u8 Z373 8) 40)⟩,⟨Z1148,Z5107,Z1148,Z1148⟩,⟨(R Z2166 u108 108),Z6122,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2954 57),Z7050,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z631,Z4279,Z631,Z631⟩,⟨(R Z1355 u94 94),Z5334,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2409,(R Z6310 u98 98),Z2409,Z2409⟩,⟨Z3232,Z7171,Z3232,Z3232⟩⟩,⟨⟨(R u8 Z788 8),Z4490,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1510 30),Z5592,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2641,Z6590,Z2641,Z2641⟩,⟨Z3394,(R Z7304 u77 77),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3749,(R Z7502 u98 98),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1022,Z4983,Z1022,Z1022⟩,⟨(R u37 Z1885 37),Z5946,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2858,Z6956,Z2858,Z2858⟩⟩,⟨⟨Z485,Z4134,(R Z7739 u98 98),Z485⟩,⟨(R Z1198 u85 85),(R Z5128 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2233 44),(R Z6172 u77 77),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7072 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z680,Z4326,Z680,Z680⟩,⟨(R u91 Z1384 91),(R Z5401 u48 48),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2471,(R Z6362 u98 98),Z2471,Z2471⟩,⟨Z3260,Z7197,Z3260,Z3260⟩⟩,⟨⟨(R Z827 u72 72),Z4536,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1554 27),(R Z5632 u48 48),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2675,Z6692,Z2675,Z2675⟩,⟨Z3469,(R Z7341 u77 77),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3823,Z7535,(R u68 Z191 68)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5064,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1904 101),Z6048,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 (R u40 Z2876 40) 56),(R Z6999 u98 98),(R u56 (R u40 Z2876 40) 56),(R u56 (R u40 Z2876 40) 56)⟩⟩,⟨⟨Z510,Z4166,Z7784,Z510⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5158 u48 48),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u101 Z2313 101),Z6224,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),Z7094,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z721 u77 77) u94 94),Z4380,(R (R Z721 u77 77) u94 94),(R (R Z721 u77 77) u94 94)⟩,⟨(R u27 Z1401 27),Z5452,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2551,Z6458,Z2551,Z2551⟩,⟨Z3294,Z7235,Z3294,Z3294⟩⟩,⟨⟨Z909,(R Z4588 u36 36),Z909,Z909⟩,⟨(R u91 Z1592 91),Z5699,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2703 37),Z6889,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3525,(R Z7390 u77 77),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R Z7397 u77 77),(R u1 Z6 1)⟩,⟨Z916,Z4604,Z916,Z916⟩,⟨(R u30 Z1620 30),Z5730,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6897,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z247,Z3835,Z7554,Z247⟩,⟨(R u21 Z1096 21),Z5073,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1995 101),Z6066,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2915 57),Z7006,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4184,Z7837,(R u27 Z524 27)⟩,⟨Z1228,(R Z5172 u48 48),Z1228,Z1228⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z6236 u77 77),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u121 Z3136 121),Z7114,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z728,Z4398,Z728,Z728⟩,⟨(R u91 Z1423 91),(R Z5464 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2560,Z6474,Z2560,Z2560⟩,⟨Z3303,(R Z7252 u98 98),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,Z7432,(R u65 Z27 65)⟩,⟨Z935,(R Z4668 u48 48),Z935,Z935⟩,⟨(R Z1658 u94 94),(R (R Z5768 u36 36) u48 48),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2788,(R Z6917 u77 77),Z2788,Z2788⟩⟩,⟨⟨(R Z349 u72 72),Z3883,(R Z7649 u98 98),(R Z349 u72 72)⟩,⟨(R u30 Z1115 30),(R Z5092 u36 36),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2117,Z6102,Z2117,Z2117⟩,⟨(R u121 Z2943 121),Z7035,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u44 Z581 44),Z4236,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5272 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2376,(R Z6285 u77 77),Z2376,Z2376⟩,⟨Z3195,Z7159,Z3195,Z3195⟩⟩,⟨⟨(R Z771 u77 77),Z4448,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5525 u48 48),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2600,(R Z6552 u98 98),Z2600,Z2600⟩,⟨Z3372,Z7289,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3668,Z7477,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1002,Z4728,Z1002,Z1002⟩,⟨Z1799,(R Z5841 u48 48),Z1799,Z1799⟩,⟨(R u56 Z2815 56),Z6941,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,Z7680,(R u65 Z434 65)⟩,⟨Z1173,Z5113,Z1173,Z1173⟩,⟨(R u44 Z2175 44),Z6146,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2975 121),(R Z7056 u77 77),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4290,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1364 27),Z5361,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2418,Z6333,Z2418,Z2418⟩,⟨Z3240,(R (R Z7178 u77 77) u98 98),Z3240,Z3240⟩⟩,⟨⟨Z806,Z4506,Z806,Z806⟩,⟨(R u30 Z1515 30),(R Z5601 u48 48),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2647,Z6665,Z2647,Z2647⟩,⟨Z3418,(R Z7315 u77 77),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,Z7509,(R u65 Z130 65)⟩,⟨(R u68 Z1029 68),Z5001,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1892 101),Z6034,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2864 56),Z6976,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z495,Z4144,(R Z7757 u98 98),Z495⟩,⟨Z1203,(R Z5138 u36 36),Z1203,Z1203⟩,⟨Z2276,Z6188,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7079,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u30 Z687 30),(R Z4344 u48 48),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1390 91),(R Z5424 u48 48),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6382,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u56 Z3266 56),(R Z7205 u98 98),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u65 Z859 65),Z4552,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),(R Z5656 u48 48),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2683,Z6702,Z2683,Z2683⟩,⟨Z3496,(R (R Z7358 u77 77) u98 98),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,Z7405,(R u1 Z15 1)⟩,⟨Z922,(R Z4624 u48 48),Z922,Z922⟩,⟨Z1640,Z5750,Z1640,Z1640⟩,⟨(R u101 Z2738 101),(R Z6901 u77 77),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z295 u72 72),Z3858,Z7558,(R Z295 u72 72)⟩,⟨(R u30 (R u21 Z1100 21) 30),(R Z5078 u36 36),(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u101 Z1999 101),Z6082,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2931 121),Z7023,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4200,Z7843,(R u91 Z541 91)⟩,⟨(R Z1248 u72 72),Z5178,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2355 u38 38) u48 48),(R Z6246 u77 77),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u121 Z3143 121),(R Z7128 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z739,Z4416,Z739,Z739⟩,⟨(R u91 Z1427 91),(R Z5468 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2571,Z6482,Z2571,Z2571⟩,⟨(R Z3312 u120 120),(R Z7256 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z7448 u98 98),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),Z4676,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5782 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2799,(R Z6923 u77 77),Z2799,Z2799⟩⟩,⟨⟨(R u8 Z356 8),Z4052,Z7655,(R u8 Z356 8)⟩,⟨Z1140,Z5099,Z1140,Z1140⟩,⟨(R u44 Z2130 44),(R Z6106 u77 77),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u57 Z2947 57),Z7039,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z596 68),Z4252,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u30 Z1318 30),(R Z5296 u48 48),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2380,Z6293,Z2380,Z2380⟩,⟨Z3205,Z7163,Z3205,Z3205⟩⟩,⟨⟨Z775,Z4468,Z775,Z775⟩,⟨(R u30 Z1503 30),Z5557,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2623,(R Z6560 u98 98),Z2623,Z2623⟩,⟨Z3378,(R Z7293 u77 77),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3727,Z7481,(R u65 Z69 65)⟩,⟨(R Z1013 u4 4),Z4912,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1814,Z5854,Z1814,Z1814⟩,⟨Z2850,Z6945,Z2850,Z2850⟩⟩,⟨⟨Z471,Z4120,Z7684,Z471⟩,⟨Z1183,(R Z5117 u36 36),Z1183,Z1183⟩,⟨(R Z2217 u108 108),Z6158,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2979 121),(R Z7063 u77 77),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z673,Z4308,Z673,Z673⟩,⟨(R u27 Z1377 27),(R Z5376 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2430,Z6340,Z2430,Z2430⟩,⟨Z3247,(R Z7186 u77 77),Z3247,Z3247⟩⟩,⟨⟨Z813,(R Z4516 u36 36),Z813,Z813⟩,⟨(R u30 Z1519 30),(R Z5608 u36 36),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u56 Z2652 56),Z6672,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3445,(R Z7319 u77 77),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3784,(R Z7525 u98 98),(R u68 Z181 68)⟩,⟨Z1033,(R Z5029 u48 48),Z1033,Z1033⟩,⟨(R u101 Z1896 101),(R Z6039 u77 77),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 (R u40 Z2869 40) 56),Z6980,(R u56 (R u40 Z2869 40) 56),(R u56 (R u40 Z2869 40) 56)⟩⟩,⟨⟨Z499,(R Z4152 u36 36),(R Z7761 u98 98),Z499⟩,⟨(R u8 Z1209 8),(R Z5148 u36 36),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u37 Z2285 37),Z6210,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3096,(R Z7085 u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u30 Z691 30),Z4358,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1394,(R Z5436 u48 48),Z1394,Z1394⟩,⟨(R u121 Z2523 121),Z6390,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u56 Z3273 56),Z7213,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z894,(R Z4566 u36 36),Z894,Z894⟩,⟨(R u27 Z1572 27),(R (R Z5665 u36 36) u48 48),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2693,Z6709,Z2693,Z2693⟩,⟨Z3512,(R Z7369 u77 77),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3601,Z7409,(R u65 Z19 65)⟩,⟨Z927,Z4644,Z927,Z927⟩,⟨Z1650,(R Z5755 u36 36),Z1650,Z1650⟩,⟨(R u56 Z2755 56),(R Z6907 u98 98),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u8 Z306 8),Z3862,Z7563,(R u8 Z306 8)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5083,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u57 Z2080 57),Z6090,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2935 121),Z7027,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4212,Z7850,(R u91 Z550 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5184,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2361,(R Z6258 u77 77),Z2361,Z2361⟩,⟨Z3158,(R Z7134 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z749,Z4428,Z749,Z749⟩,⟨Z1446,Z5482,Z1446,Z1446⟩,⟨Z2582,Z6488,Z2582,Z2582⟩,⟨Z3317,Z7279,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z7452 u98 98),Z35⟩,⟨(R u91 Z971 91),Z4688,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5796 u48 48),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2803 u120 120),(R Z6929 u77 77),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4068,Z7659,(R u40 (R u8 Z363 8) 40)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5103,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2162,Z6113,Z2162,Z2162⟩,⟨(R u57 Z2951 57),Z7047,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z608 68),Z4268,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1347,Z5324,Z1347,Z1347⟩,⟨(R (R Z2403 u39 39) u48 48),Z6302,(R (R Z2403 u39 39) u48 48),(R (R Z2403 u39 39) u48 48)⟩,⟨(R Z3209 u94 94),Z7168,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u8 Z782 8),Z4480,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 Z1507 30),Z5589,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2632,(R Z6568 u98 98),Z2632,Z2632⟩,⟨Z3388,(R Z7301 u77 77),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3745,Z7486,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1018 68),Z4960,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5890 u77 77),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2855 u120 120),Z6953,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z481,Z4128,(R Z7735 u98 98),Z481⟩,⟨(R Z1195 u85 85),Z5125,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2222,Z6168,Z2222,Z2222⟩,⟨Z2998,(R Z7067 u77 77),Z2998,Z2998⟩⟩,⟨⟨(R u30 Z677 30),Z4320,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1381 91),Z5388,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2434,Z6345,Z2434,Z2434⟩,⟨Z3257,(R Z7192 u98 98),Z3257,Z3257⟩⟩,⟨⟨Z822,(R Z4528 u48 48),Z822,Z822⟩,⟨(R u30 Z1524 30),Z5619,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u56 Z2660 56),Z6680,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3460,(R Z7338 u77 77),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3810,(R Z7530 u98 98),(R (R u68 Z188 68) u72 72)⟩,⟨(R u21 Z1044 21),Z5059,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1901 101),Z6043,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 (R u40 Z2873 40) 56),(R Z6996 u98 98),(R u56 (R u40 Z2873 40) 56),(R u56 (R u40 Z2873 40) 56)⟩⟩,⟨⟨Z507,Z4160,(R Z7765 u98 98),Z507⟩,⟨(R u8 Z1213 8),(R Z5154 u36 36),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z2304 101),Z6221,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3102 u108 108),Z7091,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z715,Z4368,Z715,Z715⟩,⟨(R u27 Z1398 27),Z5443,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2537,Z6396,Z2537,Z2537⟩,⟨(R u56 Z3282 56),Z7232,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z904,(R Z4578 u36 36),Z904,Z904⟩,⟨(R u91 Z1586 91),(R Z5691 u48 48),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2698 u120 120),(R Z6885 u77 77),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3521,(R Z7386 u77 77),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7428,(R u65 Z23 65)⟩,⟨Z931,(R Z4656 u48 48),Z931,Z931⟩,⟨(R Z1654 u94 94),(R Z5762 u36 36),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u56 Z2768 56),Z6913,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z345,Z3874,(R Z7643 u98 98),Z345⟩,⟨(R u30 Z1109 30),Z5088,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u121 Z2102 121),Z6096,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2939 121),Z7031,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4226 u48 48),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5210,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2368,(R Z6278 u77 77),Z2368,Z2368⟩,⟨Z3179,Z7141,Z3179,Z3179⟩⟩,⟨⟨Z759,Z4440,Z759,Z759⟩,⟨(R u30 (R u21 Z1456 21) 30),Z5496,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨(R Z2591 u98 98),(R Z6536 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3326,Z7283,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,Z7459,(R u1 Z43 1)⟩,⟨(R u91 Z980 91),Z4704,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1786 u36 36) u39 39),Z5816,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u56 Z2807 56),Z6934,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z4092,Z7676,(R u8 (R Z374 u4 4) 8)⟩,⟨(R u21 Z1151 21),(R Z5108 u48 48),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6124,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2955 57),Z7051,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z637,Z4280,Z637,Z637⟩,⟨(R Z1356 u94 94),(R Z5356 u48 48),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2412,(R Z6312 u98 98),Z2412,Z2412⟩,⟨Z3233,Z7172,Z3233,Z3233⟩⟩,⟨⟨(R u8 Z791 8),Z4492,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1511 30),Z5595,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2642,Z6594,Z2642,Z2642⟩,⟨Z3403,(R Z7305 u77 77),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3750,Z7503,(R u65 Z125 65)⟩,⟨(R u68 Z1025 68),Z4988,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6029,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R u56 Z2860 56),Z6957,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z486,Z4136,(R Z7740 u98 98),Z486⟩,⟨Z1199,(R Z5131 u48 48),Z1199,Z1199⟩,⟨(R u44 Z2239 44),Z6173,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7073,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u30 Z681 30),Z4328,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1385 91),Z5403,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2477,(R Z6364 u98 98),Z2477,Z2477⟩,⟨Z3262,Z7198,Z3262,Z3262⟩⟩,⟨⟨(R Z828 u72 72),Z4542,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1558 27),(R Z5636 u48 48),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2676,Z6693,Z2676,Z2676⟩,⟨Z3472,(R Z7342 u77 77),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3828,Z7536,(R (R u68 Z192 68) u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5065,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1939 101),Z6054,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2877 56),(R Z7000 u98 98),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z511,Z4172,Z7786,Z511⟩,⟨(R u8 Z1218 8),Z5159,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2316 101),Z6225,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),(R Z7108 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R Z4384 u36 36),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R u27 Z1402 27),(R Z5457 u48 48),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2553,Z6460,Z2553,Z2553⟩,⟨Z3296,Z7236,Z3296,Z3296⟩⟩,⟨⟨Z910,(R Z4594 u48 48),Z910,Z910⟩,⟨(R u91 Z1596 91),Z5700,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2708 37),(R Z6891 u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3536,(R Z7392 u77 77),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3568,Z7399,(R u1 Z9 1)⟩,⟨Z918,Z4612,Z918,Z918⟩,⟨(R u30 Z1621 30),(R Z5735 u48 48),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u101 Z2729 101),Z6898,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u8 Z261 8),Z3837,Z7555,(R u8 Z261 8)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z5074,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u101 Z1996 101),Z6068,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2923 57),Z7007,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4186,Z7839,(R u27 Z528 27)⟩,⟨Z1229,(R Z5175 u48 48),Z1229,Z1229⟩,⟨(R (R Z2351 u38 38) u48 48),(R Z6238 u77 77),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u121 Z3137 121),Z7115,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z731,Z4400,Z731,Z731⟩,⟨(R u91 Z1424 91),(R Z5465 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2561,Z6476,Z2561,Z2561⟩,⟨Z3306,(R Z7253 u98 98),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7433,(R u65 Z28 65)⟩,⟨Z936,(R Z4670 u48 48),Z936,Z936⟩,⟨Z1659,(R Z5774 u36 36),Z1659,Z1659⟩,⟨Z2796,(R Z6918 u77 77),Z2796,Z2796⟩⟩,⟨⟨(R Z350 u72 72),Z3884,(R Z7650 u98 98),(R Z350 u72 72)⟩,⟨Z1133,Z5093,Z1133,Z1133⟩,⟨(R u44 Z2118 44),Z6103,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2944 121),Z7036,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z586 u4 4),Z4244,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5278 u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2377,(R Z6286 u77 77),Z2377,Z2377⟩,⟨Z3196,Z7160,Z3196,Z3196⟩⟩,⟨⟨(R Z772 u77 77),Z4452,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R Z5535 u48 48),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2616,(R Z6554 u98 98),Z2616,Z2616⟩,⟨Z3373,Z7290,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3670,Z7478,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1010 u4 4),Z4732,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1801,(R Z5845 u48 48),Z1801,Z1801⟩,⟨Z2824,Z6942,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z441 65),Z4104,Z7681,(R u65 Z441 65)⟩,⟨Z1180,Z5114,Z1180,Z1180⟩,⟨Z2207,Z6153,Z2207,Z2207⟩,⟨(R u121 Z2976 121),(R (R Z7058 u77 77) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4292,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1367 27),Z5364,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2421,Z6334,Z2421,Z2421⟩,⟨Z3241,(R Z7182 u77 77),Z3241,Z3241⟩⟩,⟨⟨Z807,Z4508,Z807,Z807⟩,⟨(R u30 Z1516 30),Z5602,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u56 Z2648 56),Z6666,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3434,(R Z7316 u77 77),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3757,Z7510,(R u68 Z175 68)⟩,⟨Z1030,Z5006,Z1030,Z1030⟩,⟨(R u101 Z1893 101),Z6036,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 (R u40 Z2865 40) 56),Z6977,(R u56 (R u40 Z2865 40) 56),(R u56 (R u40 Z2865 40) 56)⟩⟩,⟨⟨Z496,Z4146,(R Z7758 u98 98),Z496⟩,⟨(R u8 Z1204 8),Z5139,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z2278 37),(R Z6194 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3052,Z7080,Z3052,Z3052⟩⟩,⟨⟨(R u30 Z688 30),Z4346,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1391 91),Z5431,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6384,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3268,Z7209,Z3268,Z3268⟩⟩,⟨⟨(R u65 Z866 65),(R Z4555 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z5657,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2687,Z6704,Z2687,Z2687⟩,⟨Z3508,(R (R Z7359 u77 77) u98 98),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,Z7406,(R u1 Z16 1)⟩,⟨Z924,Z4626,Z924,Z924⟩,⟨Z1641,Z5751,Z1641,Z1641⟩,⟨(R u101 Z2740 101),Z6902,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z296 u72 72),Z3859,Z7559,(R Z296 u72 72)⟩,⟨(R u21 Z1101 21),Z5079,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2000 101),Z6084,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2932 121),Z7024,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4204,Z7846,(R u91 Z544 91)⟩,⟨(R Z1249 u120 120),Z5180,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2356,(R Z6248 u77 77),Z2356,Z2356⟩,⟨(R u121 Z3144 121),(R Z7131 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z744,Z4420,Z744,Z744⟩,⟨(R u91 Z1428 91),(R Z5470 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2574,Z6484,Z2574,Z2574⟩,⟨(R Z3314 u120 120),Z7262,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7449 u98 98),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),Z4682,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5789 u48 48),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2800 u120 120),(R Z6926 u77 77),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4056,Z7656,(R u40 (R u8 Z357 8) 40)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5100,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u44 Z2132 44),Z6109,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R u57 Z2948 57),Z7041,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z602 68),Z4256,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u30 Z1324 30),(R Z5297 u48 48),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2381,Z6294,Z2381,Z2381⟩,⟨(R Z3206 u94 94),Z7164,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z776 u77 77),Z4470,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u30 Z1504 30),(R Z5570 u48 48),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2626,(R Z6561 u98 98),Z2626,Z2626⟩,⟨Z3380,(R Z7295 u77 77),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z7483,Z88⟩,⟨(R Z1014 u4 4),(R Z4914 u48 48),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1815,Z5860,Z1815,Z1815⟩,⟨Z2852,Z6947,Z2852,Z2852⟩⟩,⟨⟨Z475,Z4122,Z7685,Z475⟩,⟨Z1184,Z5118,Z1184,Z1184⟩,⟨(R Z2219 u108 108),Z6160,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2980 121),(R Z7064 u77 77),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4312,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1378 91),(R Z5377 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2431,Z6341,Z2431,Z2431⟩,⟨Z3251,(R Z7187 u77 77),Z3251,Z3251⟩⟩,⟨⟨Z815,Z4520,Z815,Z815⟩,⟨(R u30 Z1520 30),(R (R Z5610 u36 36) u48 48),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u56 Z2654 56),Z6674,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3446,(R (R Z7333 u77 77) u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3786,(R Z7527 u98 98),(R u68 Z182 68)⟩,⟨(R u68 Z1034 68),(R Z5039 u48 48),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1897 101),(R Z6040 u77 77),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2870 56),Z6981,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z501,Z4154,(R Z7762 u98 98),Z501⟩,⟨(R u56 Z1210 56),(R (R Z5150 u36 36) u48 48),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z2291 37),Z6214,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3099 u108 108),Z7086,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z708,Z4360,Z708,Z708⟩,⟨(R u27 Z1395 27),Z5437,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2525 121),Z6392,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3275 56),Z7214,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z896,(R Z4568 u36 36),Z896,Z896⟩,⟨(R u91 Z1580 91),(R Z5669 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2695 u120 120),Z6710,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3515,(R Z7383 u77 77),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,Z7410,(R u65 Z20 65)⟩,⟨Z928,Z4648,Z928,Z928⟩,⟨Z1651,(R Z5756 u36 36),Z1651,Z1651⟩,⟨Z2758,Z6908,Z2758,Z2758⟩⟩,⟨⟨(R u8 Z308 8),Z3864,Z7564,(R u8 Z308 8)⟩,⟨(R u21 Z1105 21),Z5085,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2093 121),Z6092,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2936 121),Z7028,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4216 u36 36),Z7851,(R u91 Z554 91)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5190,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2365,(R Z6270 u77 77),Z2365,Z2365⟩,⟨(R u30 Z3173 30),(R Z7135 u98 98),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z755,(R Z4432 u36 36),Z755,Z755⟩,⟨Z1447,(R Z5491 u48 48),Z1447,Z1447⟩,⟨Z2585,Z6490,Z2585,Z2585⟩,⟨Z3321,Z7280,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z7455,(R u1 Z40 1)⟩,⟨(R u91 Z973 91),Z4690,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5799 u48 48),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2804,(R Z6930 u77 77),Z2804,Z2804⟩⟩,⟨⟨(R u40 (R u8 Z368 8) 40),Z4072,Z7673,(R u40 (R u8 Z368 8) 40)⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z5105 u36 36),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6114,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2952 57),Z7048,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4272,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1353,Z5329,Z1353,Z1353⟩,⟨(R (R Z2404 u39 39) u48 48),Z6303,(R (R Z2404 u39 39) u48 48),(R (R Z2404 u39 39) u48 48)⟩,⟨(R Z3210 u94 94),Z7169,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z783,(R Z4486 u48 48),Z783,Z783⟩,⟨(R u30 Z1508 30),Z5590,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2633,Z6578,Z2633,Z2633⟩,⟨Z3390,(R Z7302 u77 77),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3746,Z7487,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1019,Z4979,Z1019,Z1019⟩,⟨(R u37 Z1882 37),Z5894,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2856 u120 120),Z6954,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z483,Z4130,(R Z7737 u98 98),Z483⟩,⟨(R Z1196 u85 85),Z5126,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2226 44),(R Z6169 u77 77),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7068,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z678,Z4322,Z678,Z678⟩,⟨(R u91 Z1382 91),Z5389,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2464,Z6354,Z2464,Z2464⟩,⟨Z3258,Z7193,Z3258,Z3258⟩⟩,⟨⟨(R Z824 u72 72),Z4530,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u30 Z1526 30),Z5623,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2662,Z6682,Z2662,Z2662⟩,⟨Z3462,(R Z7339 u77 77),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3813,Z7533,(R (R u68 Z189 68) u72 72)⟩,⟨(R u21 Z1051 21),Z5061,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1902 101),Z6044,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2874 56),(R Z6997 u98 98),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z508,(R Z4162 u48 48),(R Z7766 u98 98),Z508⟩,⟨(R u8 Z1215 8),(R Z5155 u36 36),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z2307 101),Z6222,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3103 u108 108),Z7092,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z718 u77 77) u94 94),Z4372,(R (R Z718 u77 77) u94 94),(R (R Z718 u77 77) u94 94)⟩,⟨(R u27 Z1399 27),(R Z5447 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2541,(R Z6454 u98 98),Z2541,Z2541⟩,⟨Z3291,Z7233,Z3291,Z3291⟩⟩,⟨⟨Z906,(R Z4580 u36 36),Z906,Z906⟩,⟨(R u91 Z1590 91),Z5693,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2699 u120 120),Z6886,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3522,(R Z7388 u77 77),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z7429,(R u65 Z24 65)⟩,⟨Z932,(R Z4662 u48 48),Z932,Z932⟩,⟨(R Z1655 u94 94),(R Z5763 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2771,Z6914,Z2771,Z2771⟩⟩,⟨⟨Z346,Z3875,(R Z7646 u98 98),Z346⟩,⟨(R u30 Z1110 30),Z5089,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u121 Z2106 121),Z6098,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),Z7032,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z560,(R Z4228 u48 48),Z560,Z560⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5238,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2369,(R Z6280 u77 77),Z2369,Z2369⟩,⟨Z3186,Z7142,Z3186,Z3186⟩⟩,⟨⟨Z760,(R Z4442 u48 48),Z760,Z760⟩,⟨(R u21 Z1461 21),Z5497,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2592 u98 98),(R Z6546 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3327,Z7284,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,Z7474,(R u1 Z44 1)⟩,⟨(R u91 Z982 91),Z4708,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z5820 u48 48),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u56 Z2808 56),(R Z6936 u98 98),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z406,(R Z4094 u48 48),Z7677,Z406⟩,⟨(R u21 Z1152 21),Z5109,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2168 u98 98),(R Z6130 u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2956 57),Z7052,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4284,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1357,Z5357,Z1357,Z1357⟩,⟨Z2414,Z6325,Z2414,Z2414⟩,⟨Z3234,(R Z7173 u77 77),Z3234,Z3234⟩⟩,⟨⟨(R u8 Z794 8),Z4496,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1512 30),Z5596,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2644,Z6654,Z2644,Z2644⟩,⟨Z3410,(R Z7308 u77 77),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3752,Z7506,(R u65 Z126 65)⟩,⟨Z1026,Z4989,Z1026,Z1026⟩,⟨(R u101 Z1889 101),Z6030,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2861 56),Z6958,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z488,Z4138,(R Z7754 u98 98),Z488⟩,⟨(R Z1200 u85 85),Z5132,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),Z6178,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7076,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u30 Z683 30),(R Z4330 u36 36),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1387 91),Z5405,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6366,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3263,Z7199,Z3263,Z3263⟩⟩,⟨⟨(R Z829 u72 72),Z4544,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1559 27),(R Z5653 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2677,Z6694,Z2677,Z2677⟩,⟨Z3488,(R (R Z7353 u77 77) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3829,Z7537,(R (R u68 Z193 68) u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5066 u48 48),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1940 101),Z6056,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 (R u40 Z2878 40) 56),Z7003,(R u56 (R u40 Z2878 40) 56),(R u56 (R u40 Z2878 40) 56)⟩⟩,⟨⟨Z512,Z4178,Z7794,Z512⟩,⟨(R u56 Z1219 56),Z5162,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2325 u77 77),Z6226,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u57 Z3116 57),Z7109,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z723 u94 94),Z4388,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1403 27),Z5458,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2554,Z6470,Z2554,Z2554⟩,⟨Z3297,Z7237,Z3297,Z3297⟩⟩,⟨⟨Z911,(R Z4596 u48 48),Z911,Z911⟩,⟨(R u91 Z1597 91),(R (R Z5710 u36 36) u48 48),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6892,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3539,(R Z7394 u77 77),Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42847 ok42847)
