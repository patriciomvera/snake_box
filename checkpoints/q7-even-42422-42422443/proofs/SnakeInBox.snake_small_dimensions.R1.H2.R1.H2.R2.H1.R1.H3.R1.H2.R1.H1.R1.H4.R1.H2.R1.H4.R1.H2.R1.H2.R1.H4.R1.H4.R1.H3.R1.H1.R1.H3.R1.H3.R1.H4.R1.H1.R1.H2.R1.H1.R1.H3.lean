import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s38116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 8560118009301034123428) (lf 1144050657881211000) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 9372081021903331885156) (lf 1695823) (lf 1695823)) (node (lf 68726792429613) (lf 1153042459476590606) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10109185075051814371347) (lf 3539307) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 132504104607919) (lf 7084387479601361141788) (lf 132504104607919) (lf 132504104607919)) (node (lf 16846135515) (lf 1112511164489383968) (lf 16846135515) (lf 16846135515)) (node (lf 2056419) (lf 1071944679626932256) (lf 2056419) (lf 2056419))) (node (node (lf 121506840682651) (lf 878294296917508126) (lf 121506840682651) (lf 121506840682651)) (node (lf 11585104751532957909018) (lf 9297996775047603634216) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690051105) (lf 6051252709085342334988) (lf 53332690051105) (lf 53332690051105)) (node (lf 8658067565) (lf 8560280138883256778800) (lf 8658067565) (lf 8658067565))) (node (node (lf 11208532131) (lf 878307492936286266) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231119024) (lf 1144024268595511348) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777123) (lf 738675003700232206) (lf 131407277777123) (lf 131407277777123)) (lf 141303956250849))) (node (node (node (lf 106663500726406) (lf 3293509) (lf 106663500726406) (lf 106663500726406)) (node (lf 59926672416781) (lf 1080987066072563736) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513262256791076940) (lf 76971183071244) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 8855504637150434525356) (lf 8560009910810986151962) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 116560313385106) (lf 3408249) (lf 116560313385106) (lf 116560313385106)) (node (lf 1466531) (lf 1144024266984898588) (lf 1466531) (lf 1466531)) (node (lf 105181121531399715726917660) (lf 135802974158916) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980582645) (lf 9445732852826087604256) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882915343) (lf 878304193193394216) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389140533) (lf 1135039058768003112) (lf 8389140533) (lf 8389140533)) (node (lf 70925010214945) (lf 8191093036038052151308) (lf 70925010214945) (lf 70925010214945)) (node (lf 2089087) (lf 129749620490308) (lf 2089087) (lf 2089087))) (node (node (lf 99517145063587) (lf 1035935129564659776) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681115943859833552900) (lf 9150611986836148224064) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500738601) (lf 999887084514967566) (lf 66527500738601) (lf 66527500738601)) (lf 3178765))) (node (node (node (lf 13423149190) (lf 3244369) (lf 13423149190) (lf 13423149190)) (node (lf 1433647) (lf 6420223628153316507676) (lf 1433647) (lf 1433647)) (node (lf 6376054867) (lf 96760446189582) (lf 6376054867) (lf 6376054867)) (node (lf 140203773452463) (lf 999883785980477466) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261038684137005078) (lf 878287699444989976) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1564851) (lf 8486529180390187106332) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 135805524607056) (lf 1826911) (lf 1826911)) (node (lf 2089207) (lf 8117459195324550135844) (lf 2089207) (lf 2089207))) (node (node (lf 999903581619609754) (lf 954870334929666092) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8523358271) (lf 8265105209906579554348) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 990868890010025996) (lf 15772475619) (lf 15772475619)) (node (lf 9408965512754617893054) (lf 8781650087062056714310) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6912598055) (lf 1026937276360065108) (lf 6912598055) (lf 6912598055)) (node (lf 876621) (lf 1035953272043389028) (lf 876621) (lf 876621)) (node (lf 132506789388489) (lf 891809487940616206) (lf 132506789388489) (lf 132506789388489)) (lf 3162395))) (node (node (node (lf 5301985295) (lf 3293535) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176731410598) (lf 7822194192156302082076) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510272537) (lf 135805524606990) (lf 6510272537) (lf 6510272537)) (node (lf 141303419314353) (lf 8781388857392947822624) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 981871590655615122) (lf 878294296783290396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120705081) (lf 1026930676807270430) (lf 8120705081) (lf 8120705081)) (node (lf 123710025097375) (lf 76971182768140) (lf 123710025097375) (lf 123710025097375)) (node (lf 8389615723) (lf 1044931877553078320) (lf 8389615723) (lf 8389615723))) (node (node (lf 106113677910169) (lf 131954482987054) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325151) (lf 7896071250339426730030) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132901) (lf 1071933684510752780) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304359002361) (lf 8781650099156684619868) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10920940892388331929636) (lf 1117015865977405536) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1053962173398220994) (lf 1080987070233313366) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 7449976939) (lf 108857020432398) (lf 7449976939) (lf 7449976939)) (lf 3522857)))) (node (node (node (node (lf 90119) (lf 3277117) (lf 90119) (lf 90119)) (node (lf 12550774947) (lf 9371720692151699734552) (lf 12550774947) (lf 12550774947)) (node (lf 5436465167) (lf 1144052859924365436) (lf 5436465167) (lf 5436465167)) (node (lf 13429788191944845393964) (lf 1153043558988234766) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10403111059) (lf 3260781) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607913) (lf 8412553052910864777244) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967070875) (lf 1071944679626792992) (lf 14967070875) (lf 14967070875)) (node (lf 1728691) (lf 990879885126402080) (lf 1728691) (lf 1728691))) (node (node (lf 10805813389) (lf 109964250300446) (lf 10805813389) (lf 10805813389)) (node (lf 4362559541) (lf 1117002670025932840) (lf 4362559541) (lf 4362559541)) (node (lf 70925010329681) (lf 720652911562194956) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768237) (lf 8781650074967428808752) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1859747) (lf 1008913531397734458) (lf 1859747) (lf 1859747)) (node (lf 1153027619828400288) (lf 1080969476167958586) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108608413863) (lf 84667764260878) (lf 128108608413863) (lf 128108608413863)) (lf 9482770506747171700960))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 7315234829) (lf 9372062965723380514840) (lf 7315234829) (lf 7315234829)) (node (lf 14698586323) (lf 1112510063635562508) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 8117306067439661121562) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 3539321) (lf 2080579607) (lf 2080579607)) (node (lf 11363716797751741530148) (lf 1080980469271134236) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709890928845) (lf 135804584968260) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980549861) (lf 7305703376888051138596) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572614550798358) (lf 963877533915988008) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 3557138461) (lf 7084360466799689891884) (lf 3557138461) (lf 3557138461)) (node (lf 141302345474209) (lf 9445471633052583362572) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358985967) (lf 1062970465587003460) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 99517413531813) (lf 1144021520621748288) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736546106338197510) (lf 9298276011418640646208) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598295080) (lf 1153009474127265806) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3293453))) (node (node (node (lf 122891) (lf 3162451) (lf 122891) (lf 122891)) (node (lf 11142112670088899641358) (lf 8264898035527627112476) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609976631495) (lf 16576446478) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372026984762365821102) (lf 1153006175592775706) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1319065) (lf 878297595049787416) (lf 1319065) (lf 1319065)) (node (lf 1564823) (lf 9371972895929856196636) (lf 1564823) (lf 1564823)) (node (lf 69825498701903) (lf 140749501890640) (lf 69825498701903) (lf 69825498701903)) (node (lf 8121131113) (lf 1062939679261327396) (lf 8121131113) (lf 8121131113))) (node (node (lf 2214846493) (lf 1035935128222482476) (lf 2214846493) (lf 2214846493)) (node (lf 4228243487) (lf 1080989266438029356) (lf 4228243487) (lf 4228243487)) (node (lf 59930430971973) (lf 1071933684510654476) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023841345) (lf 1071977664975962192) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15503532199) (lf 1135023667417153620) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 131956832010342) (lf 876635) (lf 876635)) (node (lf 128108474212521) (lf 1044931877552914446) (lf 128108474212521) (lf 128108474212521)) (lf 3473695))) (node (node (node (lf 5435940877) (lf 3375461) (lf 5435940877) (lf 5435940877)) (node (lf 35737416622121) (lf 9150359765465805717532) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120868889) (lf 140749501890574) (lf 8120868889) (lf 8120868889)) (node (lf 1153054011731804336) (lf 8117360113933724549152) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1286173) (lf 878304192388087836) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 1080987066475216926) (lf 12953526453) (lf 12953526453)) (node (lf 122609976598687) (lf 1062926485121253388) (lf 122609976598687) (lf 122609976598687)) (node (lf 16980599019) (lf 891809488611885104) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863938201) (lf 878304193998700596) (lf 123705863938201) (lf 123705863938201)) (node (lf 8657575985) (lf 1080980470479093806) (lf 8657575985) (lf 8657575985)) (node (lf 1062977070778040484) (lf 8707854071681992327180) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141304358969585) (lf 9445804943405474496604) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11342766245) (lf 131956697751652) (lf 11342766245) (lf 11342766245)) (node (lf 7315529805) (lf 9372062999808240975958) (lf 7315529805) (lf 7315529805)) (node (lf 13355992209000642732130) (lf 1071965570347876366) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3211569)))) (node (node (node (node (lf 548883) (lf 3408193) (lf 548883) (lf 548883)) (node (lf 128655344107682) (lf 1008916277895102488) (lf 128655344107682) (lf 128655344107682)) (node (lf 7449862223) (lf 1112473779751305228) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639725) (lf 1071986461069115406) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147990675) (lf 3309935) (lf 12147990675) (lf 12147990675)) (node (lf 1080969475564880040) (lf 954873082634993692) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1810525) (lf 135800692539428) (lf 1810525) (lf 1810525)) (node (lf 8121131109) (lf 1071944679627030560) (lf 8121131109) (lf 8121131109))) (node (node (lf 990879889489084556) (lf 1026927928028200990) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3959857197) (lf 8265105207707556298792) (lf 3959857197) (lf 3959857197)) (node (lf 8657838173) (lf 8707583855704349605900) (lf 8657838173) (lf 8657838173)) (node (lf 141304224719069) (lf 108857020432452) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 55528894308389) (lf 1116999922454822970) (lf 55528894308389) (lf 55528894308389)) (node (lf 680003) (lf 9150611983537613340730) (lf 680003) (lf 680003)) (node (lf 9076870068535266394278) (lf 1071941381091704846) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 9482770504547611443392))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (node (lf 11611185293) (lf 7895918118056491204636) (lf 11611185293) (lf 11611185293)) (node (lf 8043744303020015894674) (lf 1112518859728715788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503584176538449985582) (lf 792718202181648410) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429659287) (lf 3359103) (lf 14429659287) (lf 14429659287)) (node (lf 466983) (lf 8265105201110486532124) (lf 466983) (lf 466983)) (node (lf 139103053717709) (lf 135802974240838) (lf 139103053717709) (lf 139103053717709)) (node (lf 16443547829) (lf 8560081973902582349860) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326811) (lf 131954482937896) (lf 122606352326811) (lf 122606352326811)) (node (lf 11658630516849915559964) (lf 9150449846254446313516) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1153045214564941984) (lf 8117360102938608271372) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887615) (lf 1062977062656868420) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 810742502202319010) (lf 125357748936804) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7896134315035445444742) (lf 1008923977697722454) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659625) (lf 90165322481678) (lf 128108608659625) (lf 128108608659625)) (lf 3244303))) (node (node (node (lf 81000834017453136196747268) (lf 3244381) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11142328850567594819598) (lf 9150341751067296202780) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951382) (lf 7986610190) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419363565) (lf 6493992592248802672672) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269787) (lf 963877532842246168) (lf 1269787) (lf 1269787)) (node (lf 2023575) (lf 1135039057962696732) (lf 2023575) (lf 2023575)) (node (lf 105784551419033653416149022) (lf 1112518865902731368) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141303956283625) (lf 8707854084876131860516) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4362346525) (lf 1135014320024813612) (lf 4362346525) (lf 4362346525)) (node (lf 12953575599) (lf 1117024660526923820) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280644) (lf 8191246158425383026700) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70926889590881) (lf 1071978764487606352) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15503581351) (lf 1035945575126450262) (lf 15503581351) (lf 15503581351)) (node (lf 1794253) (lf 139654084493438) (lf 1794253) (lf 1794253)) (node (lf 136904835670185) (lf 108856349327374) (lf 136904835670185) (lf 136904835670185)) (lf 3227941))) (node (node (node (lf 3288604685) (lf 3359079) (lf 3288604685) (lf 3288604685)) (node (lf 4362477613) (lf 7822203199355556839452) (lf 4362477613) (lf 4362477613)) (node (lf 6376104027) (lf 1071941381091909658) (lf 6376104027) (lf 6376104027)) (node (lf 2023669) (lf 8781442900588476366880) (lf 2023669) (lf 2023669))) (node (node (lf 51129237069837) (lf 963877533110681628) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526441) (lf 1135039058096914462) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 6051225687487578062860) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816731) (lf 8781541988576371720240) (lf 17114816731) (lf 17114816731))) (node (node (lf 1008894837821505688) (lf 963877534721294388) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115691323553) (lf 1117024660661141550) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 8707863078881247084556) (lf 1892455) (lf 1892455)) (lf 141304358904001)) (node (node (lf 11879653541) (lf 131956831969382) (lf 11879653541) (lf 11879653541)) (node (lf 5167947789) (lf 1117024664016584800) (lf 5167947789) (lf 5167947789)) (node (lf 1941739) (lf 127550328799246) (lf 1941739) (lf 1941739)) (lf 3424565)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 8265096191712208519192) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 806241099718197260) (lf 16040714439) (lf 16040714439)) (node (lf 139104396091565) (lf 6493974574551758274586) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295670937) (lf 3473779) (lf 14295670937) (lf 14295670937)) (node (lf 417827) (lf 1035937875927810076) (lf 417827) (lf 417827)) (node (lf 68725718556701) (lf 98418102501424) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389566549) (lf 8707854082677108604960) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636831121423) (lf 1135014319085289502) (lf 34636831121423) (lf 34636831121423)) (node (lf 8389091373) (lf 1080989266169593896) (lf 8389091373) (lf 8389091373)) (node (lf 70925010313249) (lf 738667309266403340) (lf 70925010313249) (lf 70925010313249)) (node (lf 1153060609606975708) (lf 1071965570347876420) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88255274378863047984037892) (lf 954870336271843392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940565911115702338) (lf 1144024269400817728) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1908841) (lf 87965493886990) (lf 1908841) (lf 1908841)) (lf 3326211))) (node (node (node (lf 13490135175) (lf 3293515) (lf 13490135175) (lf 13490135175)) (node (lf 130304007577765) (lf 9150296715071022415900) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832804051) (lf 98417028366350) (lf 14832804051) (lf 14832804051)) (node (lf 132507192058031) (lf 84667764604954) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429708439) (lf 3178881) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 1080987066340999196) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344028) (lf 122057803939920) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1040503) (lf 90165322743844) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592731) (lf 878300894926897196) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564735) (lf 1035937877001551916) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 8781442889593360089100) (lf 7181475939) (lf 7181475939)) (node (lf 9445881521099734106334) (lf 1062958370958999622) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1026919682631073957) (lf 138551888470140) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15638012103) (lf 1026943873765376096) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 1062939679260966926) (lf 136904835915977) (lf 136904835915977)) (lf 3522835))) (node (node (node (lf 112161730035853) (lf 3162463) (lf 112161730035853) (lf 112161730035853)) (node (lf 131403519221927) (lf 6641602571436743295004) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510272597) (lf 135804584968206) (lf 6510272597) (lf 6510272597)) (node (lf 141303419363505) (lf 8117306070738196004896) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 85232590957988797898440714) (lf 1116999920173121560) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639449) (lf 8412490003615593103390) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195679) (lf 738667307118739468) (lf 123710025195679) (lf 123710025195679)) (node (lf 1121531563521933496) (lf 891809487940780080) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6510092321) (lf 109964250431534) (lf 6510092321) (lf 6510092321)) (node (lf 12819325087) (lf 9372062976718496792620) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132963) (lf 990868890010124300) (lf 130307766132963) (lf 130307766132963)) (node (lf 14167680482238421467232) (lf 1153049056546455632) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 26940786663461) (lf 1144031966183538774) (lf 26940786663461) (lf 26940786663461)) (node (lf 1925327) (lf 9150548947436481200212) (lf 1925327) (lf 1925327)) (node (lf 9150634525732254580904) (lf 127550328700942) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408169))) (node (node (node (lf 1225005489071439884) (lf 3539303) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 106114751783085) (lf 9150368772665060474908) (lf 106114751783085) (lf 106114751783085)) (node (lf 8255168603) (lf 98417028661280) (lf 8255168603) (lf 8255168603)) (node (lf 2007219) (lf 990879885126303776) (lf 2007219) (lf 2007219))) (node (node (lf 6241394717) (lf 131954482839580) (lf 6241394717) (lf 6241394717)) (node (lf 16711622825) (lf 1080958479843557416) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 8117261023746805940236) (lf 1843297) (lf 1843297)) (node (lf 9372081034554964132026) (lf 1062946276331094064) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1008911880453062808) (lf 131954483036212) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197695665) (lf 7084387492795500675124) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 8781695091172493295628) (lf 61029808136231) (lf 61029808136231)) (lf 141304224751809)) (node (node (lf 12416589993) (lf 136355549569144) (lf 12416589993) (lf 12416589993)) (node (lf 15906611405) (lf 1117024664285020260) (lf 15906611405) (lf 15906611405)) (node (lf 1925347) (lf 999920069864292366) (lf 1925347) (lf 1925347)) (lf 3408183))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 11745468579) (lf 1144052856904466556) (lf 11745468579) (lf 11745468579)) (node (lf 5436465223) (lf 1117024664419237990) (lf 5436465223) (lf 5436465223)) (node (lf 13429788191944845590604) (lf 1044957166320730126) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1237139) (lf 3178861) (lf 1237139) (lf 1237139)) (node (lf 106114751766697) (lf 900822190524940316) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832853147) (lf 1112516662047604768) (lf 14832853147) (lf 14832853147)) (node (lf 2056403) (lf 891800692518862880) (lf 2056403) (lf 2056403))) (node (node (lf 10537361549) (lf 878297595452440606) (lf 10537361549) (lf 10537361549)) (node (lf 12819325083) (lf 1026930677478359080) (lf 12819325083) (lf 12819325083)) (node (lf 6510338129) (lf 6493974566855176880140) (lf 6510338129) (lf 6510338129)) (node (lf 8658067549) (lf 8707854091473201627184) (lf 8658067549) (lf 8658067549))) (node (node (lf 1351843) (lf 109964250529850) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119008) (lf 1080987067951611956) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108608643271) (lf 792718200033984526) (lf 128108608643271) (lf 128108608643271)) (lf 141303956250817))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 3020201997) (lf 9150593950447406153752) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 98415686582284) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368015970476) (lf 8707583863400931000346) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 116560313417874) (lf 3424633) (lf 116560313417874) (lf 116560313417874)) (node (lf 1466515) (lf 8265096193911231774748) (lf 1466515) (lf 1466515)) (node (lf 105181121517887267174711324) (lf 12013142084) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16712114405) (lf 8707908125872637149216) (lf 16712114405) (lf 16712114405))) (node (node (lf 52231030431771) (lf 878307491728326696) (lf 52231030431771) (lf 52231030431771)) (node (lf 4362444829) (lf 1144046258022760488) (lf 4362444829) (lf 4362444829)) (node (lf 141302345490653) (lf 8560027917512914272268) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023726687) (lf 130849266335812) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 99517413499043) (lf 131954483134528) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 1117024661869101120) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311524) (lf 1044923081459761166) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3195149))) (node (node (node (lf 109962438312070) (lf 3260753) (lf 109962438312070) (lf 109962438312070)) (node (lf 61026184060967) (lf 6862945485923151052828) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839151175) (lf 98418102239246) (lf 5839151175) (lf 5839151175)) (node (lf 9372026984762366017742) (lf 1044919782925271066) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805780631) (lf 878288798956634136) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 1080989265364287516) (lf 1466535) (lf 1466535)) (node (lf 69825498701915) (lf 130849266335795) (lf 69825498701915) (lf 69825498701915)) (node (lf 2023655) (lf 990882084149657636) (lf 2023655) (lf 2023655))) (node (node (lf 999903581619609750) (lf 963877534184423468) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228341807) (lf 8412724198492798189612) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 999876089398984716) (lf 15504007331) (lf 15504007331)) (node (lf 2105473) (lf 999920069864292432) (lf 2105473) (lf 2105473))) (node (node (lf 11342766243) (lf 1035944475614822484) (lf 11342766243) (lf 11342766243)) (node (lf 745551) (lf 131956697792612) (lf 745551) (lf 745551)) (node (lf 132506789388457) (lf 96762392346638) (lf 132506789388457) (lf 132506789388457)) (lf 3195163))) (node (node (node (lf 81605370723245044522893318) (lf 3318163) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1450033) (lf 8264916049926136627228) (lf 1450033) (lf 1450033)) (node (lf 8120885273) (lf 130849266098190) (lf 8120885273) (lf 8120885273)) (node (lf 1153054011731837160) (lf 792721499911225376) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 981886983952629915) (lf 878296495806578716) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825541145) (lf 1035937876062027806) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862815) (lf 990868890009583628) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615675) (lf 1062946276330995760) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863954585) (lf 1116999921649516590) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581121) (lf 1080969475362652206) (lf 1581121) (lf 1581121)) (node (lf 134705812644005) (lf 1152998479011381260) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304359002353) (lf 9445732885811436437596) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10920940896786378440740) (lf 1135030264486920288) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1679437) (lf 9150593984532266614870) (lf 1679437) (lf 1679437)) (node (lf 8255283307) (lf 990900775847247886) (lf 8255283307) (lf 8255283307)) (lf 3440943)))) (node (node (node (node (lf 155655) (lf 3309885) (lf 155655) (lf 155655)) (node (lf 102266259734690) (lf 1080959578281459736) (lf 102266259734690) (lf 102266259734690)) (node (lf 6375989319) (lf 98415686041612) (lf 6375989319) (lf 6375989319)) (node (lf 110016824868412175078228012) (lf 1062977062656868366) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14161240211) (lf 3309933) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544936) (lf 1080966175619760156) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569883) (lf 1071955128343183392) (lf 14698569883) (lf 14698569883)) (node (lf 9224480056518695862450) (lf 999887084515360800) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832378013) (lf 954870333990141982) (lf 14832378013) (lf 14832378013)) (node (lf 4362559533) (lf 7896161319033439420456) (lf 4362559533) (lf 4362559533)) (node (lf 53332689952801) (lf 8117288045344570212364) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224768221) (lf 8707908134668730171440) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1351717) (lf 1026927929907249210) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1144024268998164538) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 990876586591076366) (lf 131407143526599) (lf 131407143526599)) (lf 9482770506747171700928))) (node (node (node (lf 4764852231) (lf 3260743) (lf 4764852231) (lf 4764852231)) (node (lf 11879686309) (lf 6198817663272125448220) (lf 11879686309) (lf 11879686309)) (node (lf 14698602707) (lf 1112511163147206668) (lf 14698602707) (lf 14698602707)) (node (lf 69826438324327) (lf 8191093043734633545754) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5838675991) (lf 3187075) (lf 5838675991) (lf 5838675991)) (node (lf 12416622757) (lf 9150539909450900865052) (lf 12416622757) (lf 12416622757)) (node (lf 139103322218709) (lf 135805256138820) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549845) (lf 792723699739787300) (lf 16980549845) (lf 16980549845))) (node (node (lf 86441664369572614550765582) (lf 1008913530189774888) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8389042221) (lf 7084387488397454164012) (lf 8389042221) (lf 8389042221)) (node (lf 140752589668572) (lf 792710504794947596) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358985951) (lf 1044957166320730180) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125905692598437) (lf 116561655914580) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486189767) (lf 1035944475950366804) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404901) (lf 792723697592205326) (lf 132506789404901) (lf 132506789404901)) (lf 3326221))) (node (node (node (lf 221195) (lf 3227993) (lf 221195) (lf 221195)) (node (lf 11142328850567662002214) (lf 8412471988117571960860) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 118211661586583) (lf 135802974158862) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372026984762097385646) (lf 8191345245313766752282) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12416458905) (lf 878307490654584856) (lf 12416458905) (lf 12416458905)) (node (lf 2023615) (lf 1080990364875931676) (lf 2023615) (lf 2023615)) (node (lf 69825498701855) (lf 140754065293392) (lf 69825498701855) (lf 69825498701855)) (node (lf 8658034793) (lf 1071946878650286116) (lf 8658034793) (lf 8658034793))) (node (node (lf 4362346527) (lf 131952938606636) (lf 4362346527) (lf 4362346527)) (node (lf 8523341871) (lf 9150611975841031946284) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 1152998479011282956) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023808609) (lf 1153042459476590672) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11745419427) (lf 1144030866671910996) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385855844362) (lf 1117019164847833190) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 136905372803273) (lf 1062946276330831886) (lf 136905372803273) (lf 136905372803273)) (lf 3490079))) (node (node (node (lf 3288604687) (lf 3391845) (lf 3288604687) (lf 3288604687)) (node (lf 3288719401) (lf 9297933718055750565916) (lf 3288719401) (lf 3288719401)) (node (lf 8120967193) (lf 140754065293326) (lf 8120967193) (lf 8120967193)) (node (lf 1153054011597586608) (lf 8191147090228696973344) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 2214830107) (lf 878307490923020316) (lf 2214830107) (lf 2214830107)) (node (lf 12416622761) (lf 9150593953745941037086) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 1071933684510212108) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599003) (lf 8117459201921619902512) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454621) (lf 878307492533633076) (lf 123708011454621) (lf 123708011454621)) (node (lf 8657575969) (lf 1080987067548958766) (lf 8657575969) (lf 8657575969)) (node (lf 1099005867797004452) (lf 8781641047976964751372) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141304358969569) (lf 8707908159957497610334) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11879653543) (lf 1117018065000661092) (lf 11879653543) (lf 11879653543)) (node (lf 5436448781) (lf 1080989269927690336) (lf 5436448781) (lf 5436448781)) (node (lf 16040960235) (lf 1153030364848504846) (lf 16040960235) (lf 16040960235)) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344124066) (lf 1117002668952191000) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989263) (lf 806232303625043980) (lf 6375989263) (lf 6375989263)) (node (lf 139104396091621) (lf 1153051255569743886) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14295670931) (lf 3482023) (lf 14295670931) (lf 14295670931)) (node (lf 1080969475564863656) (lf 963880281889751068) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 68725718605853) (lf 1071946878650048548) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121131093) (lf 1153009474127659040) (lf 8121131093) (lf 8121131093))) (node (node (lf 1302559) (lf 1035935127282958366) (lf 1302559) (lf 1302559)) (node (lf 3959857181) (lf 9150548923247225389096) (lf 3959857181) (lf 3959857181)) (node (lf 6510321697) (lf 8781370831999322030092) (lf 6510321697) (lf 6510321697)) (node (lf 141304224653533) (lf 990900775847247940) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 55528894341157) (lf 1135014320964337722) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 1080990366889197626) (lf 1630403) (lf 1630403)) (node (lf 9076843046387410583718) (lf 1153006175592333326) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 9482761497348356702400))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (node (lf 15906218149) (lf 8264852999531353325596) (lf 15906218149) (lf 15906218149)) (node (lf 1744981) (lf 1071933684510515212) (lf 1744981) (lf 1744981)) (node (lf 13503584176538181550126) (lf 8117360110635189665818) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10671546515) (lf 3383707) (lf 10671546515) (lf 10671546515)) (node (lf 516135) (lf 9298122869240100470812) (lf 516135) (lf 516135)) (node (lf 139103053717661) (lf 1071965570347876403) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443416757) (lf 8707655926492527198244) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606352326807) (lf 1116999921246863400) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658900736126495391788) (lf 9298023798844391161900) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 140752589668512) (lf 8191147079233580695564) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358756543) (lf 1153049056546455620) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1026915284316102818) (lf 126457260564582) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8486430125394151096454) (lf 1035945575461994582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 990882084149297166) (lf 136905372803303) (lf 136905372803303)) (lf 3326223))) (node (node (node (lf 11544002701) (lf 3277149) (lf 11544002701) (lf 11544002701)) (node (lf 11879702695) (lf 9297915703657241051164) (lf 11879702695) (lf 11879702695)) (node (lf 1108003719927611542) (lf 16576544782) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132507192107185) (lf 738678304382681120) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 32437673631771) (lf 1008913529116033048) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 1144046257217454108) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 1071986461069115443) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315284712) (lf 8781641061171104284708) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6509830173) (lf 1144021519279570988) (lf 6509830173) (lf 6509830173)) (node (lf 12953575583) (lf 1135039059036438572) (lf 12953575583) (lf 12953575583)) (node (lf 107598678076773038304280612) (lf 8560181039900245147660) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889590849) (lf 1153043558988234832) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15503515783) (lf 131955758227542) (lf 15503515783) (lf 15503515783)) (node (lf 1925325) (lf 1144050658216755320) (lf 1925325) (lf 1925325)) (node (lf 9150666052579048063176) (lf 5369266190) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260709))) (node (node (node (lf 5436088333) (lf 3408231) (lf 5436088333) (lf 5436088333)) (node (lf 4362477609) (lf 8264925057125391384604) (lf 4362477609) (lf 4362477609)) (node (lf 6241869907) (lf 806234503990509600) (lf 6241869907) (lf 6241869907)) (node (lf 2056437) (lf 9445525687243228184608) (lf 2056437) (lf 2056437))) (node (node (lf 6241361947) (lf 1008913529384468508) (lf 6241361947) (lf 6241361947)) (node (lf 12953526425) (lf 1144046257351671838) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 6493947545257412608012) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816699) (lf 990888681219424304) (lf 17114816699) (lf 17114816699))) (node (node (lf 8265006124671624773784) (lf 1008913530995081268) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744817) (lf 1135039059170656302) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029942616135) (lf 8781650055176219508748) (lf 61029942616135) (lf 61029942616135)) (lf 141304358772929)) (node (node (lf 128104984289445) (lf 1117019164512288870) (lf 128104984289445) (lf 128104984289445)) (node (lf 7315628109) (lf 1135039062526099552) (lf 7315628109) (lf 7315628109)) (node (lf 16040943843) (lf 129749620490254) (lf 16040943843) (lf 16040943843)) (lf 3473717)))) (node (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 9150539907251877609496) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040845519) (lf 1112485874379390988) (lf 16040845519) (lf 16040845519)) (node (lf 139104127590573) (lf 720660607338283034) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295670941) (lf 3539315) (lf 14295670941) (lf 14295670941)) (node (lf 417811) (lf 131954818383900) (lf 417811) (lf 417811)) (node (lf 105181121531399715726983244) (lf 135801497845808) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389566517) (lf 8781641058972081029152) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165839) (lf 878296496611885096) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389091357) (lf 1080990365681238056) (lf 8389091357) (lf 8389091357)) (node (lf 8657838161) (lf 7305649320498383061004) (lf 8657838161) (lf 8657838161)) (node (lf 1153060609606910172) (lf 120952453726276) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88255274414894044026257412) (lf 963877535526600768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953868503918561476612) (lf 1080981571198697536) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66527500755045) (lf 891800691847462926) (lf 66527500755045) (lf 66527500755045)) (lf 3514795))) (node (node (node (lf 13490266265) (lf 3342667) (lf 13490266265) (lf 13490266265)) (node (lf 130304007577741) (lf 9297870667660967264284) (lf 130304007577741) (lf 130304007577741)) (node (lf 16443482325) (lf 135800423710734) (lf 16443482325) (lf 16443482325)) (node (lf 140203907735759) (lf 990876586591420442) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429642887) (lf 3211649) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 9150593952646429409308) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811278492) (lf 127555362160720) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 974951) (lf 999889283538518052) (lf 974951) (lf 974951))) (node (node (lf 855771900802187414) (lf 878304193461829676) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362592315) (lf 131954818514988) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 9445525676248111906828) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099734106302) (lf 1071965570347958342) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1368103) (lf 139651400097918) (lf 1368103) (lf 1368103)) (node (lf 15570903238) (lf 131956429357152) (lf 15570903238) (lf 15570903238)) (node (lf 136904835915945) (lf 1071946878649925646) (lf 136904835915945) (lf 136904835915945)) (lf 3375385))) (node (node (node (lf 112161730035853) (lf 3211615) (lf 112161730035853) (lf 112161730035853)) (node (lf 131404458762415) (lf 6862963500321660567580) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885333) (lf 127555362160654) (lf 8120885333) (lf 8120885333)) (node (lf 141303419347177) (lf 8191093047033168429088) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 102815008792731) (lf 1135014318682636312) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639541) (lf 1080959578684112926) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162959) (lf 792710503452491788) (lf 123710025162959) (lf 123710025162959)) (node (lf 1153058410315186360) (lf 96762392510512) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88521357631641) (lf 963877534318641198) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325179) (lf 9372080991117006307372) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425509) (lf 999876089399083020) (lf 128108474425509) (lf 128108474425509)) (node (lf 14167680482238421270592) (lf 1071986461069115472) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 31339370061861) (lf 1026943873429831776) (lf 31339370061861) (lf 31339370061861)) (node (lf 1794243) (lf 9150593983432754987092) (lf 1794243) (lf 1794243)) (node (lf 9150666052579047833768) (lf 129749620391950) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424553))) (node (node (node (lf 1225023082331373580) (lf 3211625) (lf 1225023082331373580) (lf 1225023082331373580)) (node (lf 132503030849709) (lf 9297942725255005323292) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376087579) (lf 98417028759584) (lf 6376087579) (lf 6376087579)) (node (lf 2056439) (lf 999887084515262496) (lf 2056439) (lf 2056439))) (node (node (lf 6241361933) (lf 1116999920441557020) (lf 6241361933) (lf 6241361933)) (node (lf 16711622809) (lf 9297969753449839362088) (lf 16711622809) (lf 16711622809)) (node (lf 6510338141) (lf 8191048000041778364428) (lf 6510338141) (lf 6510338141)) (node (lf 2072701) (lf 1071953475720052784) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 1116999922052169780) (lf 1335331) (lf 1335331)) (node (lf 141300197695649) (lf 1080966177230372916) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214782563847118798886) (lf 9445777877827245113356) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304224686305)) (node (node (lf 128105521225897) (lf 138554572824700) (lf 128105521225897) (lf 128105521225897)) (node (lf 14832738445) (lf 1135039062794535012) (lf 14832738445) (lf 14832738445)) (node (lf 2056427) (lf 1044956066809085966) (lf 2056427) (lf 2056427)) (lf 3424567))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 155653) (lf 155653)) (node (lf 12550791341) (lf 1080949682676662296) (lf 12550791341) (lf 12550791341)) (node (lf 6376005711) (lf 1135043461646352504) (lf 6376005711) (lf 6376005711)) (node (lf 13429788191944845590572) (lf 1062971565098647566) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1269907) (lf 3195245) (lf 1269907) (lf 1269907)) (node (lf 132503030833321) (lf 7822257242551085383708) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967070931) (lf 1062947929088426016) (lf 14967070931) (lf 14967070931)) (node (lf 2056371) (lf 8117459193125526880288) (lf 2056371) (lf 2056371))) (node (node (lf 14832345243) (lf 878300893987373086) (lf 14832345243) (lf 14832345243)) (node (lf 16845856923) (lf 1035937876733116456) (lf 16845856923) (lf 16845856923)) (node (lf 8657838175) (lf 720652910756888588) (lf 8657838175) (lf 8657838175)) (node (lf 8389566557) (lf 9445723854422925869104) (lf 8389566557) (lf 8389566557))) (node (node (lf 15235063971) (lf 954870335869190202) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231053472) (lf 1135039059573309492) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407277777095) (lf 84666958954510) (lf 131407277777095) (lf 131407277777095)) (lf 141303956119745))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 7315234853) (lf 9150611964845915668504) (lf 7315234853) (lf 7315234853)) (node (lf 102157552558725185994768402) (lf 76973800554508) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298226494919463764140) (lf 6493992588950267789338) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116560313417880) (lf 3449251) (lf 116560313417880) (lf 116560313417880)) (node (lf 1482805) (lf 8412670146501176623132) (lf 1482805) (lf 1482805)) (node (lf 105181121531399715324264476) (lf 16576544836) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16712114389) (lf 9445804910420125663264) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882882575) (lf 109964250382376) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389140525) (lf 1080959579623637036) (lf 8389140525) (lf 8389140525)) (node (lf 123710025212065) (lf 8707601870102859120652) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711704186634747966) (lf 140746078945348) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125905692565667) (lf 1116999922857476160) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736550504854511682) (lf 1135039060378615872) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621353597059760168) (lf 1062937480237678606) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3244301))) (node (node (node (lf 13423149208) (lf 3293521) (lf 13423149208) (lf 13423149208)) (node (lf 61027123601455) (lf 900812294920142876) (lf 61027123601455) (lf 61027123601455)) (node (lf 6376054855) (lf 135801497583630) (lf 6376054855) (lf 6376054855)) (node (lf 9372026984762366017710) (lf 1062934181703188506) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1253527) (lf 878294296514854936) (lf 1253527) (lf 1253527)) (node (lf 1466519) (lf 9150611967044938924060) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 130853897093200) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023639) (lf 999889283538616356) (lf 2023639) (lf 2023639))) (node (node (lf 999903581552459926) (lf 1008913530458210348) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228341791) (lf 1080987067414741036) (lf 4228341791) (lf 4228341791)) (node (lf 8634112179769926238370) (lf 1044912086343778316) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841401) (lf 1044956066809086032) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11745435815) (lf 131955624009812) (lf 11745435815) (lf 11745435815)) (node (lf 876623) (lf 1117018065336205412) (lf 876623) (lf 876623)) (node (lf 136904835899593) (lf 990888681219162126) (lf 136904835899593) (lf 136904835899593)) (lf 3326235))) (node (node (node (lf 2214715405) (lf 3342687) (lf 2214715405) (lf 2214715405)) (node (lf 26941189365801) (lf 8412490002516081475612) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967253) (lf 130853897093134) (lf 8120967253) (lf 8120967253)) (node (lf 1085498367919587504) (lf 7305703374689027883040) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 981886983818403986) (lf 878297595318222876) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639529) (lf 8265096195010743402526) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612375) (lf 999876089398542348) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523833403) (lf 1071953475719954480) (lf 8523833403) (lf 8523833403))) (node (node (lf 123708011454623) (lf 1135014320159031342) (lf 123708011454623) (lf 123708011454623)) (node (lf 8657575999) (lf 1026930677881012270) (lf 8657575999) (lf 8657575999)) (node (lf 134706081079461) (lf 8191345237617185357836) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002337) (lf 8707908158857985982556) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10920940896786848227366) (lf 1144037463741677664) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5436448837) (lf 9150611998930776129622) (lf 5436448837) (lf 5436448837)) (node (lf 7449960547) (lf 999907975236206606) (lf 7449960547) (lf 7449960547)) (lf 3457327)))) (node (node (node (node (lf 286727) (lf 3326269) (lf 286727) (lf 286727)) (node (lf 128654538801314) (lf 9298023787849274884120) (lf 128654538801314) (lf 128654538801314)) (node (lf 7449731143) (lf 135799081385996) (lf 7449731143) (lf 7449731143)) (node (lf 13429788191944442740780) (lf 1071984262045827086) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10537345171) (lf 3162479) (lf 10537345171) (lf 10537345171)) (node (lf 1080961229026328744) (lf 9150422815860589019164) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16846119067) (lf 792723697793630244) (lf 16846119067) (lf 16846119067)) (node (lf 2007157) (lf 1044923081460154400) (lf 2007157) (lf 2007157))) (node (node (lf 121506840682637) (lf 963877533244899358) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362559517) (lf 8265096200508301541416) (lf 4362559517) (lf 4362559517)) (node (lf 70925010329633) (lf 8191075021639542636556) (lf 70925010329633) (lf 70925010329633)) (node (lf 139105067180253) (lf 8781713125362212110384) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 29140078370853) (lf 1035935129162006586) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 1080987068354265146) (lf 565315) (lf 565315)) (node (lf 131407143297191) (lf 1044919782924828686) (lf 131407143297191) (lf 131407143297191)) (lf 9482770506747171569856))) (node (node (node (lf 1237127) (lf 3293511) (lf 1237127) (lf 1237127)) (node (lf 11879686285) (lf 900806797361922076) (lf 11879686285) (lf 11879686285)) (node (lf 14430134419) (lf 1044933529236733964) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 792718201376342042) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838725143) (lf 3219847) (lf 5838725143) (lf 5838725143)) (node (lf 16443154597) (lf 9298113862040845713436) (lf 16443154597) (lf 16443154597)) (node (lf 123709890928797) (lf 130849266237491) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549813) (lf 8117360116132747804708) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357615255) (lf 1026927928699289640) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389042205) (lf 9150422824656682041388) (lf 8389042205) (lf 8389042205)) (node (lf 123709958095008) (lf 7305703363693911605260) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358985919) (lf 1071978764487606340) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 125906229469349) (lf 117661167542358) (lf 125906229469349) (lf 125906229469349)) (node (lf 113812943986823) (lf 1117009269243183188) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835916005) (lf 90164517175310) (lf 136904835916005) (lf 136904835916005)) (lf 3162383))) (node (node (node (lf 1155085) (lf 3178845) (lf 1155085) (lf 1155085)) (node (lf 11142328850567662002190) (lf 8486258964412544385052) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 122609976533143) (lf 5369126926) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372022478413690945710) (lf 8560280126788628873242) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1515673) (lf 109964250251288) (lf 1515673) (lf 1515673)) (node (lf 1368215) (lf 9150620974244193681436) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 1112516666074136668) (lf 69825364418591) (lf 69825364418591)) (node (lf 8121032761) (lf 1153011673150914596) (lf 8121032761) (lf 8121032761))) (node (node (lf 6509830175) (lf 131954482970668) (lf 6509830175) (lf 6509830175)) (node (lf 8523341855) (lf 9298185928430976794668) (lf 8523341855) (lf 8523341855)) (node (lf 57731139018789) (lf 891789697402585100) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023808577) (lf 1044957166320730192) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15503515811) (lf 1008923977362178134) (lf 15503515811) (lf 15503515811)) (node (lf 1695949) (lf 136355549610104) (lf 1695949) (lf 1695949)) (node (lf 136905372803241) (lf 1071953475719790606) (lf 136905372803241) (lf 136905372803241)) (lf 3178789))) (node (node (node (lf 5436088335) (lf 3457381) (lf 5436088335) (lf 5436088335)) (node (lf 4362477615) (lf 6862972507520915324956) (lf 4362477615) (lf 4362477615)) (node (lf 1549291054145634328) (lf 1112510064575086618) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 958563) (lf 8560081971703559094304) (lf 958563) (lf 958563))) (node (node (lf 51129505521691) (lf 109964250284060) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622745) (lf 9298167906335885885470) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 1152998479010840588) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980598971) (lf 8191246178216592326704) (lf 16980598971) (lf 16980598971))) (node (node (lf 123708011454617) (lf 109964250480692) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862469153) (lf 1080989266572247086) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099008066820260004) (lf 9445723834631716569100) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304358969537)) (node (node (lf 15637749927) (lf 1135032463510175844) (lf 15637749927) (lf 15637749927)) (node (lf 6241755205) (lf 9150612004428334268512) (lf 6241755205) (lf 6241755205)) (node (lf 15906726115) (lf 120952453726222) (lf 15906726115) (lf 15906726115)) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1144024266716463128) (lf 1417261) (lf 1417261)) (node (lf 7449731087) (lf 1112477078286237708) (lf 7449731087) (lf 7449731087)) (node (lf 132507057823949) (lf 1153052355081388046) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12147990681) (lf 3359091) (lf 12147990681) (lf 12147990681)) (node (lf 434227) (lf 1008916278163537948) (lf 434227) (lf 434227)) (node (lf 68725987057749) (lf 98418102403120) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121131061) (lf 8191345248612301635616) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454287) (lf 131954482855966) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389091381) (lf 1080987067146305576) (lf 8389091381) (lf 8389091381)) (node (lf 70925010313297) (lf 9445453618654073847820) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527069) (lf 999907975236206660) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88253503491431971867082756) (lf 1144021520219095098) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 9298194943326812946490) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 738678302235164686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162371))) (node (node (node (lf 13356032135) (lf 3244363) (lf 13356032135) (lf 13356032135)) (node (lf 15906218125) (lf 8412426952121298173980) (lf 15906218125) (lf 15906218125)) (node (lf 5704933445) (lf 1153019920293822476) (lf 5704933445) (lf 5704933445)) (node (lf 140203907735787) (lf 8707655920994969059354) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 9371909845535072895004) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344076) (lf 120958292295760) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9298276040562678857908) (lf 9445525689442251440164) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122608365609119) (lf 1135014319756378152) (lf 122608365609119) (lf 122608365609119)) (node (lf 11658900736126495326236) (lf 9371810775139363586092) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 140752589652128) (lf 8560081960708442816524) (lf 140752589652128) (lf 140752589652128)) (node (lf 140204578824415) (lf 990900775847329862) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1026919682362613922) (lf 16107765955) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466154191170060422) (lf 131955758268502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 999889283538255886) (lf 132506789404873) (lf 132506789404873)) (lf 3440913))) (node (node (node (lf 13691486349) (lf 3293533) (lf 13691486349) (lf 13691486349)) (node (lf 12819243183) (lf 9371702679952213475356) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553853078) (lf 120958292295694) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419363561) (lf 7305649331493499338784) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 85232590831888008332066826) (lf 1035935126880305176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 9298275991627431346204) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424395685918) (lf 693631310173945868) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445854497302812360888) (lf 8781650068370359042084) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4362346521) (lf 878300895061114926) (lf 4362346521) (lf 4362346521)) (node (lf 17114341567) (lf 1144046258291195948) (lf 17114341567) (lf 17114341567)) (node (lf 107598382910851810972958756) (lf 8707754992490189996044) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70926889394241) (lf 1062977062656868432) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8486285992611741450374) (lf 1117010368419266646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 1144052857240010876) (lf 1695939) (lf 1695939)) (node (lf 9150666052579048063144) (lf 120952453627918) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309861))) (node (node (node (lf 5436219405) (lf 3424615) (lf 5436219405) (lf 5436219405)) (node (lf 11215908654132681343016) (lf 8412499009715336232988) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8255152219) (lf 806241101060374560) (lf 8255152219) (lf 8255152219)) (node (lf 2007267) (lf 891800691847757856) (lf 2007267) (lf 2007267))) (node (node (lf 2214830093) (lf 1026927927893983260) (lf 2214830093) (lf 2214830093)) (node (lf 16711688377) (lf 8412490009113151242280) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 693631312992616460) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16846250171) (lf 999895880608383024) (lf 16846250171) (lf 16846250171))) (node (node (lf 1008911880453079196) (lf 1026927929504596020) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744801) (lf 1144046258425413678) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029942616103) (lf 9445732841830971326476) (lf 61029942616103) (lf 61029942616103)) (lf 141304224751857)) (node (node (lf 12416524453) (lf 1135033563021803622) (lf 12416524453) (lf 12416524453)) (node (lf 6241755149) (lf 1144046261780856928) (lf 6241755149) (lf 6241755149)) (node (lf 16846282987) (lf 130849266335758) (lf 16846282987) (lf 16846282987)) (lf 3522869)))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 3288702989) (lf 8265105198911463276568) (lf 3288702989) (lf 3288702989)) (node (lf 130856783569094) (lf 135799081828364) (lf 130856783569094) (lf 130856783569094)) (node (lf 9298240007368016167116) (lf 720660608143589402) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 98966516727954) (lf 3252619) (lf 98966516727954) (lf 98966516727954)) (node (lf 1482931) (lf 1117002669220626460) (lf 1482931) (lf 1482931)) (node (lf 105180088500219139439820828) (lf 1112510066051481648) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 7852564533) (lf 9445723845626832846880) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044242358287) (lf 878297596123529256) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362510381) (lf 9298194933431208296488) (lf 4362510381) (lf 4362510381)) (node (lf 6510223393) (lf 738667310071709708) (lf 6510223393) (lf 6510223393)) (node (lf 1139548161054703836) (lf 122052099571780) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414894044227608580) (lf 1008913531800387648) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940561512599404548) (lf 9298122889031309770816) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731273498665) (lf 87966299193358) (lf 57731273498665) (lf 57731273498665)) (lf 3547567))) (node (node (node (lf 11275534470) (lf 3178833) (lf 11275534470) (lf 11275534470)) (node (lf 130303739076749) (lf 9371657643955939688476) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283858) (lf 98417296834574) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203907735727) (lf 891797393983979546) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7895918115861830975622) (lf 3309953) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 9298167905236374257692) (lf 1515671) (lf 1515671)) (node (lf 9298154428528259072156) (lf 135805256138832) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 974935) (lf 1071946878650187812) (lf 974935) (lf 974935))) (node (node (lf 999887088878043286) (lf 878307491996762156) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4362592303) (lf 1135017068803883052) (lf 4362592303) (lf 4362592303)) (node (lf 15772459235) (lf 891789696731480076) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099733975230) (lf 1153030364848586822) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3154452519) (lf 963886881576763476) (lf 3154452519) (lf 3154452519)) (node (lf 647245) (lf 1117015866312949856) (lf 647245) (lf 647245)) (node (lf 128108608430249) (lf 1153011673150554126) (lf 128108608430249) (lf 128108608430249)) (lf 3424537))) (node (node (node (lf 3154370575) (lf 3244383) (lf 3154370575) (lf 3154370575)) (node (lf 16040452263) (lf 7084324429206577840156) (lf 16040452263) (lf 16040452263)) (node (lf 5839167513) (lf 135805256138766) (lf 5839167513) (lf 5839167513)) (node (lf 132507057856689) (lf 8560027928508030550048) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120409073901723) (lf 1144021517937393688) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543145) (lf 9297942726354516951070) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862871) (lf 76970377461772) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056315) (lf 990888681219326000) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910173) (lf 1008913530592428078) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819226783) (lf 1080962878292787246) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681061) (lf 1044912086343876620) (lf 130307497681061) (lf 130307497681061)) (node (lf 14167680482238152835136) (lf 1153051255569743952) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 57727649128485) (lf 1035951072684589152) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925315) (lf 1135039061720793172) (lf 1925315) (lf 1925315)) (node (lf 9150666052578913616040) (lf 130849266237454) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457321))) (node (node (node (lf 1204243) (lf 3228009) (lf 1204243) (lf 1204243)) (node (lf 106114751783081) (lf 6862999529118679597084) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967087323) (lf 135800424103968) (lf 14967087323) (lf 14967087323)) (node (lf 2023651) (lf 1044923081460056096) (lf 2023651) (lf 2023651))) (node (node (lf 10805813403) (lf 1135014318951071772) (lf 10805813403) (lf 10805813403)) (node (lf 1531963) (lf 8412553059507934543912) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 8559982881516640485388) (lf 53332690051153) (lf 53332690051153)) (node (lf 8389615725) (lf 1153018270220681264) (lf 8389615725) (lf 8389615725))) (node (node (lf 2617548835) (lf 1135014320561684532) (lf 2617548835) (lf 2617548835)) (node (lf 141300197630113) (lf 1080969475765305396) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214755541699262988326) (lf 9445804899425009385484) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304224686273)) (node (node (lf 15637815465) (lf 139654084452478) (lf 15637815465) (lf 15637815465)) (node (lf 15906480269) (lf 1144046262049292388) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 1062970465587003406) (lf 1941613) (lf 1941613)) (lf 3473719))))) (node (node (node (node (node (lf 286725) (lf 3195197) (lf 286725) (lf 286725)) (node (lf 15772016813) (lf 9297861658262689251352) (lf 15772016813) (lf 15772016813)) (node (lf 7449747535) (lf 1144050660901109880) (lf 7449747535) (lf 7449747535)) (node (lf 13429720636300764741676) (lf 1071978764487606286) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1728659) (lf 3244397) (lf 1728659) (lf 1728659)) (node (lf 132504104607917) (lf 8264979100320919928860) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846151899) (lf 1112518861070893088) (lf 16846151899) (lf 16846151899)) (node (lf 1859795) (lf 8707755003485306273824) (lf 1859795) (lf 1859795))) (node (node (lf 121506572230797) (lf 878307491057238046) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126004372998078618) (lf 131954818482216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338081) (lf 7305631306099873546252) (lf 6510338081) (lf 6510338081)) (node (lf 8389501021) (lf 8707863098672456384560) (lf 8389501021) (lf 8389501021))) (node (node (lf 1368227) (lf 963877535123947578) (lf 1368227) (lf 1368227)) (node (lf 9445602264933327044768) (lf 1144046258828066868) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777063) (lf 891797393312530446) (lf 131407277777063) (lf 131407277777063)) (lf 141303419248833))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 1135039057694261272) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 135799081926668) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 738675006653104154) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1237015) (lf 3473785) (lf 1237015) (lf 1237015)) (node (lf 3825639461) (lf 8486457122796149047324) (lf 3825639461) (lf 3825639461)) (node (lf 123709890978005) (lf 135804450734148) (lf 123709890978005) (lf 123709890978005)) (node (lf 16712114357) (lf 792723698934480932) (lf 16712114357) (lf 16712114357))) (node (node (lf 52231030431759) (lf 954870334661230632) (lf 52231030431759) (lf 52231030431759)) (node (lf 8389140509) (lf 6862999537914772619308) (lf 8389140509) (lf 8389140509)) (node (lf 141302345490593) (lf 8781388846397831544844) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634616894) (lf 999920069864292420) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125906229436579) (lf 1135014321366990912) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027664488512300269574) (lf 1144046259633373248) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598311464) (lf 1071944679626637326) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3260685))) (node (node (node (lf 106507) (lf 3342673) (lf 106507) (lf 106507)) (node (lf 61026184060943) (lf 7822176177757792567324) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839052823) (lf 12013043726) (lf 5839052823) (lf 5839052823)) (node (lf 8855513644349823500462) (lf 1071941381092147226) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805780631) (lf 878296495538143256) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 9298185919634883772444) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 135805658841168) (lf 53332690001951) (lf 53332690001951)) (node (lf 2039929) (lf 1044925280483409956) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 1026927928967725100) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 8486529189186280128556) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 1062926485121695756) (lf 1876069) (lf 1876069)) (node (lf 70927023841377) (lf 1062970465587003472) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11342766215) (lf 1117009268907638868) (lf 11342766215) (lf 11342766215)) (node (lf 647179) (lf 1135032463845720164) (lf 647179) (lf 647179)) (node (lf 136904835899561) (lf 999895880608120846) (lf 136904835899561) (lf 136904835899561)) (lf 3359007))) (node (node (node (lf 3288457229) (lf 3514795) (lf 3288457229) (lf 3288457229)) (node (lf 3288719405) (lf 1080958479038251036) (lf 3288719405) (lf 3288719405)) (node (lf 6510256153) (lf 135805658841102) (lf 6510256153) (lf 6510256153)) (node (lf 1153054011731837104) (lf 792721500716531744) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 981886983952621714) (lf 878300893853155356) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639513) (lf 8412724190796216795166) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612319) (lf 1044912086343335948) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114833147) (lf 1153018270220582960) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677893785) (lf 1144021519413788718) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362477601) (lf 131954818531374) (lf 4362477601) (lf 4362477601)) (node (lf 1099008067021611234) (lf 8560280119092047478796) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304359002305) (lf 9445795936206219739228) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10920940896786848227364) (lf 1035953271707844708) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 6241787981) (lf 9298185951520720978006) (lf 6241787981) (lf 6241787981)) (node (lf 8255299691) (lf 1062958370958917646) (lf 8255299691) (lf 8255299691)) (lf 3506479)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 128655344124076) (lf 963880281621315608) (lf 128655344124076) (lf 128655344124076)) (node (lf 5302181903) (lf 806229005090111500) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091627) (lf 1153049056546455566) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12147957907) (lf 3285391) (lf 12147957907) (lf 12147957907)) (node (lf 1080969475564880044) (lf 1080969474154692636) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9224371956933029675162) (lf 98417297195044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389599349) (lf 1062937480238071840) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832345229) (lf 1008913529518686238) (lf 14832345229) (lf 14832345229)) (node (lf 8389140539) (lf 9150539916047970631720) (lf 8389140539) (lf 8389140539)) (node (lf 6510321745) (lf 8560009903114404757516) (lf 6510321745) (lf 6510321745)) (node (lf 141304224719085) (lf 9445795912016963928112) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 55528357437477) (lf 131954483085370) (lf 55528357437477) (lf 55528357437477)) (node (lf 581699) (lf 8486529196882861523002) (lf 581699) (lf 581699)) (node (lf 9076870068535266394310) (lf 1062934181702746126) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9482770506746634698944))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 15906250925) (lf 7822131141761518780444) (lf 15906250925) (lf 15906250925)) (node (lf 14698569875) (lf 1112516660705427468) (lf 14698569875) (lf 14698569875)) (node (lf 13503516619794991923246) (lf 7305703371390492999706) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671562903) (lf 3416479) (lf 10671562903) (lf 10671562903)) (node (lf 1098979476296319140) (lf 9371900838335818137628) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218653) (lf 135805658841156) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443547861) (lf 8191147092427720228900) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282395) (lf 1035935127954047016) (lf 105014166282395) (lf 105014166282395)) (node (lf 8388976669) (lf 1080969475228434476) (lf 8388976669) (lf 8388976669)) (node (lf 1153045214564941984) (lf 792710505600253964) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358887647) (lf 1153043558988234820) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229502117) (lf 123158725681248) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 1144030867007455316) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659657) (lf 891802890870751246) (lf 128108608659657) (lf 128108608659657)) (lf 3211535))) (node (node (node (lf 3020136461) (lf 3195229) (lf 3020136461) (lf 3020136461)) (node (lf 91277957943850287122137102) (lf 1080956280014962716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108007568553951430) (lf 12013142030) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507192107241) (lf 8707854079378573721626) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12416458905) (lf 954870333587488792) (lf 12416458905) (lf 12416458905)) (node (lf 2023591) (lf 1117024659453181980) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664186958) (lf 1071977664975962163) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 113643749955258445950943288) (lf 8191345250811324891172) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214830105) (lf 1116999921515298860) (lf 2214830105) (lf 2214830105)) (node (lf 12953575611) (lf 1080990365949673516) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 8117459182130410602508) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023611969) (lf 1062971565098647632) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 11745419399) (lf 1026938375871692886) (lf 11745419399) (lf 11745419399)) (node (lf 1679555) (lf 138554572865660) (lf 1679555) (lf 1679555)) (node (lf 132506789159081) (lf 1153018270220419086) (lf 132506789159081) (lf 132506789159081)) (lf 3195173))) (node (node (node (lf 5436219407) (lf 3539301) (lf 5436219407) (lf 5436219407)) (node (lf 3288703017) (lf 900815593455075356) (lf 3288703017) (lf 3288703017)) (node (lf 1794139) (lf 1112516661644951578) (lf 1794139) (lf 1794139)) (node (lf 111830139851395718072385586) (lf 8707655924293503942688) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1946378253) (lf 954870333855924252) (lf 1946378253) (lf 1946378253)) (node (lf 16711622837) (lf 9298185920734395400222) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 5903651734897633214476) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816747) (lf 8707755012281399296048) (lf 17114816747) (lf 17114816747))) (node (node (lf 864779649745649816) (lf 954870335466537012) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 96718788228421268019740704) (lf 9298185929530488422446) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1099008067021611172) (lf 8560289126291302236172) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304358904033)) (node (node (lf 101716705222821) (lf 1144039662764933220) (lf 101716705222821) (lf 101716705222821)) (node (lf 7315497029) (lf 9298185957018279116896) (lf 7315497029) (lf 7315497029)) (node (lf 16846266603) (lf 122052099571726) (lf 16846266603) (lf 16846266603)) (lf 3391797)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 3288703013) (lf 7896161310237346398232) (lf 3288703013) (lf 3288703013)) (node (lf 14966972615) (lf 1112479277309526028) (lf 14966972615) (lf 14966972615)) (node (lf 132507057823917) (lf 6051252716781923729434) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295474329) (lf 3391859) (lf 14295474329) (lf 14295474329)) (node (lf 483379) (lf 1026930676673052700) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 135801497747504) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566565) (lf 8560280130087163756576) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165851) (lf 1116999920575774750) (lf 52229017165851) (lf 52229017165851)) (node (lf 3959791645) (lf 9150593959243499175976) (lf 3959791645) (lf 3959791645)) (node (lf 53332555735073) (lf 6493992581253686394892) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153060609606975724) (lf 1044943972181000260) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88255274414894044227608610) (lf 109964250579008) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1859779) (lf 1135039059975962682) (lf 1859779) (lf 1859779)) (node (lf 9076870067985174806694) (lf 792721498568917006) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163))) (node (node (node (lf 11342651527) (lf 3260747) (lf 11342651527) (lf 11342651527)) (node (lf 97318390243469) (lf 1080950782456741916) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241820741) (lf 1153057303689166860) (lf 6241820741) (lf 6241820741)) (node (lf 140203907735783) (lf 891797393312874522) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546503) (lf 3441023) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 8412724189696705167388) (lf 1515699) (lf 1515699)) (node (lf 8265136760400524181660) (lf 135804450734160) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 991351) (lf 891802890871013412) (lf 991351) (lf 991351))) (node (node (lf 122606218076311) (lf 1144021519011135528) (lf 122606218076311) (lf 122606218076311)) (node (lf 11658900736126092673052) (lf 1026930677746794540) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 6913040483) (lf 8707655913298387664908) (lf 6913040483) (lf 6913040483)) (node (lf 140203773386943) (lf 999907975236288582) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1026919682631049378) (lf 136352865214584) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466157489704943750) (lf 1117010368754810966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 1044925280483049486) (lf 132506789404841) (lf 132506789404841)) (lf 3490065))) (node (node (node (lf 13691617421) (lf 3342685) (lf 13691617421) (lf 13691617421)) (node (lf 16040468655) (lf 6420241642551826022428) (lf 16040468655) (lf 16040468655)) (node (lf 9076798001593970114710) (lf 135804450734094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192074417) (lf 738678305187987488) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85232590957989897477251082) (lf 131954482806808) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639465) (lf 9372062967922403770396) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195735) (lf 720652908340822028) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153058410315284664) (lf 8707908128071660404772) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6509830169) (lf 878307492130979886) (lf 6509830169) (lf 6509830169)) (node (lf 12819325103) (lf 9298276000423524368428) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304034852) (lf 9445624755439914237964) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70926620958785) (lf 1071984262045827152) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1384489) (lf 1135024766928781398) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 8265105231896812109908) (lf 1794255) (lf 1794255)) (node (lf 8855486620552901755048) (lf 122052099473422) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375401))) (node (node (node (lf 5436219425) (lf 3457383) (lf 5436219425) (lf 5436219425)) (node (lf 97318524526761) (lf 1080959578549895196) (lf 97318524526761) (lf 97318524526761)) (node (lf 6241869851) (lf 1112485875721568288) (lf 6241869851) (lf 6241869851)) (node (lf 2007251) (lf 87966299488288) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521677) (lf 1035935127148740636) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416524441) (lf 8486276985408123666472) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 693631313797922828) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16846119099) (lf 1044931877553176624) (lf 16846119099) (lf 16846119099))) (node (node (lf 1008911880453079192) (lf 1035935128759353396) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115288670369) (lf 9372062977818008420398) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808365639) (lf 8707908114877520871436) (lf 61029808365639) (lf 61029808365639)) (lf 141304224751841)) (node (node (lf 15637749925) (lf 1144040762276560998) (lf 15637749925) (lf 15637749925)) (node (lf 7315496973) (lf 1080990369707769956) (lf 7315496973) (lf 7315496973)) (node (lf 1958123) (lf 140746078945294) (lf 1958123) (lf 1958123)) (lf 3359031)))) (node (node (node (node (lf 1597603) (lf 3260741) (lf 1597603) (lf 1597603)) (node (lf 7315267629) (lf 9150548914451132366872) (lf 7315267629) (lf 7315267629)) (node (lf 6510223439) (lf 1112497969007476748) (lf 6510223439) (lf 6510223439)) (node (lf 9298240007368016167084) (lf 8117288053041151606810) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 116558702772370) (lf 3375481) (lf 116558702772370) (lf 116558702772370)) (node (lf 1532083) (lf 1135017067730141212) (lf 1532083) (lf 1532083)) (node (lf 105181121531399715726983196) (lf 1071953475719815216) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 7852433461) (lf 8781650066171335786528) (lf 7852433461) (lf 7852433461))) (node (node (lf 52228882915351) (lf 878300894658461736) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362510365) (lf 1117024660258488360) (lf 4362510365) (lf 4362510365)) (node (lf 8657838113) (lf 8117306059743079727116) (lf 8657838113) (lf 8657838113)) (node (lf 1153060609204256988) (lf 127550328799300) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 95119098552483) (lf 1026927930309902400) (lf 95119098552483) (lf 95119098552483)) (node (lf 11953940565910645915652) (lf 1080987068756918336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500754985) (lf 990879885126008846) (lf 66527500754985) (lf 66527500754985)) (lf 3383707))) (node (node (node (lf 13423018118) (lf 3211601) (lf 13423018118) (lf 13423018118)) (node (lf 1062946280693858444) (lf 6346436651858344083484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 135800692178958) (lf 1761367) (lf 1761367)) (node (lf 131407411994799) (lf 990876586591518746) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1253401) (lf 107214463729675) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 9371954881531346681884) (lf 2023609) (lf 2023609)) (node (lf 9298167940976408625308) (lf 129754385449040) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2040055) (lf 891802891542118436) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140627843104918) (lf 109964250415148) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 9371900847131911159852) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 76971183210508) (lf 15369789603) (lf 15369789603)) (node (lf 9445881518900173848766) (lf 8781641079862801956934) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6912548903) (lf 1008922877850550356) (lf 6912548903) (lf 6912548903)) (node (lf 745549) (lf 1144037464077221984) (lf 745549) (lf 745549)) (node (lf 136905372803301) (lf 96761587040270) (lf 136905372803301) (lf 136905372803301)) (lf 3490073))) (node (node (node (lf 5301854223) (lf 3277151) (lf 5301854223) (lf 5301854223)) (node (lf 16040583343) (lf 900814493943431196) (lf 16040583343) (lf 16040583343)) (node (lf 8120967255) (lf 129754385448974) (lf 8120967255) (lf 8120967255)) (node (lf 141303419347121) (lf 8707601881097975398432) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 837756402579759250) (lf 878288799225069596) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543129) (lf 8264979101420431556638) (lf 4362543129) (lf 4362543129)) (node (lf 123710025162911) (lf 891789696731037708) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523849851) (lf 999895880608284720) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863954589) (lf 1035935128356700206) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325167) (lf 1080966176827719726) (lf 17114325167) (lf 17114325167)) (node (lf 134706081112293) (lf 1062926485121794060) (lf 134706081112293) (lf 134706081112293)) (node (lf 14167680481138641207360) (lf 1153052355081388112) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 89464347826477860678582308) (lf 131956429316192) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925339) (lf 9372062998708729348180) (lf 1925339) (lf 1925339)) (node (lf 1925227) (lf 140746078846990) (lf 1925227) (lf 1925227)) (lf 3506473))) (node (node (node (lf 1812127763) (lf 3309929) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849705) (lf 7084360458003596869660) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832853203) (lf 1112510064977739808) (lf 14832853203) (lf 14832853203)) (node (lf 2023635) (lf 1062937480237973536) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397517) (lf 1144021518205829148) (lf 88521223397517) (lf 88521223397517)) (node (lf 8254873627) (lf 1080966176425066536) (lf 8254873627) (lf 8254873627)) (node (lf 70925010329693) (lf 8707556834106585333772) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889492573) (lf 8191345257408394657840) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6644080675) (lf 1144021519816441908) (lf 6644080675) (lf 6644080675)) (node (lf 869299194036617376) (lf 1035937877538422836) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 108203214782563297027211302) (lf 720660604922314766) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 141304224555201)) (node (node (lf 15637881001) (lf 1135043458626453624) (lf 15637881001) (lf 15637881001)) (node (lf 129757137707148) (lf 9372063007504822370404) (lf 129757137707148) (lf 129757137707148)) (node (lf 68726792478821) (lf 1071977664975962126) (lf 68726792478821) (lf 68726792478821)) (lf 3522871))))))
set_option maxRecDepth 524288 in
private def p38116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ac44787c110a63f2c79a90ab1c7a03fc029848901fe04c4200905901c61c6c1028adca1570f1c1e183bd01e6420e06a84a300fa10cc0849082a153107c853cd4d00ce3782852c189042541662939058a1471cdc27950a1819e07d4022509f8cea1a0438e509d8d421c7284dc23100b542661cb868aa11f107c847806b1bc1425e2fb83e0a12b08c47e95093830606c2843c0ff210e0152403c8ad100d4246179837ea11f107c741508d89fe1282845c3c707860ef4441888b1156218c3e087a901aa00140285089819a0b4a843c3d101c14216064803ea0f3060c83c5075843e3ce2835c88f10111eae40787aa883f0f141de8409080a41d48358de71bca1824444888f10a6107c03a807719be366c0988d87210a03a4079805507f6378a842c3c3077a12847dd8de2a107032404f507f8e5e11f41fd810f0a4612dc83f84ec909f22b4427507f8872114a835c409080e41d42028401078a0f0c1de906b1bd2379c6f28deb20ee1cbc3048de31112223c429907f1b36149c27984891b0e03cc20f84a0a103075c01e507f87860ef428b906ea0fb222483dcfa9094141e611881b0a0ef11f4397852309e541d610f8de6a0d71d0c2028407081210041e283c3077a41ac3048889111e214c20f807500ee366c6f48de519be41cc6f184a101d203cc02a8d8707a23f32839c52507f6043423e84f3096e12ec39a90718d561c5a837c0f9094141b6042871ea0d710246f350698bee084a833c085091203827e5c3fb1f95419636286c109ed418e1e883cd20c31b1436084ec90ff21fc1ce505f830608fa82ec6590c91416e0c18212a0b31cbc2795057830606ca82ac4f510a9414e1ba837b05a5414615182a10041413e7be8608a09b143c28e8e94a097143c6b250498df618223f5c8630fd5411e82390490a06143c7b15049a08e3d2c27d8f52a08f141428d85111e853dde1c98f7705a60ecc1da81c3082e00842168450a08b07fc06680429f4b0fe47d25043837e3db227ac863111513c627a83d709e141061ec83df09dd40fe05a84509fcb1b041ad8fe48e7b1b0439e503d8dda1c5a81dc2bd0572051281cc525097520ee41d83caa06f206c41f503586aa0e0236bc6bf0dad2c4635f8b10a0671b2c6e450318d7e172c58b46db8d7e1b6a817c2f3205b0bc401e502b915a22127cac6bf1f2940a617d8f94a03f173480f502786aa1dc41c348b1916622c2812ccdb00e6370a811c5cd2043172c020501f8d7e0be436a501d88f6048406a501b82d60e1240dc8ad103540667bf87a0962317445885017884e114a80ac7ab101e208a809c0691df9404642c88ab10791fc645287f0900322cc400500f9b3240360348e76a01716dc804c1c90b25401e2ac868a9fc31afc17c8fe0a00b1afc2e386d4a0071afc7f050018d7e0be435085cd0da93ffe178835505120e027c3c099096d1fd615a8f870fad1e763ce87f49ffb1b0437387389ff73fc40f247dd91261f727fcc6190e353fde40988a3914a228a7fac6a90e313fce37387169fe31f7444988a68283186438b413d827a0b240a04fef8d5a1c627f6c6e70e3120563ce88149fd714ec2b347bd914a1ef243bc89310ed3fa635f86a31fce0aec36a48958d7e1a9c17786d48f3f1e7c44a866e9fcf14ec2c947ef915e1fba7f2c6f30e791fde3cf87f705693f8e40987db914a1f6a438c8b310e13f8635086d49fbf1a141694fdd8dce1a2a3dfc0bd05a51e6e3cd87be9fb70a7c36086f30d150abe14e82ae9fb31b9c39d4fd78be23f4a7eac10b02f13f4e0c1820c8e3f120c070471b8e3e19cc38d4fd18d7e1a8c50d4fcf8d7e3f3a585c6ab0e3915be35f8b0a8ad31b0c0e685430b210e262b486750add0e161c482b907093f3e17c86a50db12e8e5d18c050e92301a7e6c08501c13f2e08680549f931abc2b34fc78ee60d5439e4fc5821201527e1c37906e60b4a43fc8210b4a1e5e3cb887e9f8308f41fe80569f7f221c40ec89d10393ef616383809f770fec0878054962f0bd436d424f849e1f8e15a87e3114a1fea1d9c39307652c4e35f8b1185f21b6a378c54917f118d6362863507c210ac27286f108a20b2439e4b0f8ce61a0c21e4a23846e015a3f2c8930fc9287e0e4859494370be436c4a199432286c50f845914452c3617d86da96170bec36c4a1d943a2c4c58b8459161d287650e8b1108b62c3250ec45f08ca2c2a50cca17143a116c50c4a1788be119450b4fb983a214ec2c84fb78d461b4a7dac0b909d60d8422886830e793ece1c687a110320e6c219805101d212f27d8c2570c8d3ebe1f785490c0d3eb617483829f571e9c7d4c88f10a53e9e1c683ef0a9e009c1ce4fa58be20f827d1c0c901393e86013838d073a066c7cfc8210fab218c3ea4f9d890a1a2a7cdc2350c413e6624483e09f2f070c1004f958d421b5a7c9c02703ba15340cc4f91808200fc7c7c2f704013e3617983869f1722bc44b4825915620927c4c01700811fb615a87ed1f0f22cc3fb4f8583e201027c1c1f700813de61b086e71ef11eb645587ac9f03031c1694f7f91561f027bec88b10c61ea23e8c89d0fa13dee2a586069ef31b0427187650e79023604680209eef1b0c0e482d29eeb0d6c37983068c831b043208c0383a2165a58fcc030b3a2c7a7b9c1c90b213dc605884509edf00cc1db4f6d8a6e15ea0cfc19f0041) (ReplayFast.packedGroup 6 0xeca44dc3b9008922660f581f905a5225e0f98292912700c41c990e890ff0fc47d9463b871a21fa31ac63b0c69223620d90589103106c851487d80964072436c6bb2085219e2358a16902f1aec7b6457d8d7615f22bfc6bb0afd15ee35d857a87370e341cd439f871a0e7a1d0c38d07410e661c68398873b0e341ce4301852e0c02367c6b70d9d1c9e35c87268e4b1ae439240d98096036206bc04b01ad0e961c783a487530e3c1d4441f8b362f3206ac04b01a90aa614a82a880c7012403143a7871e0e9a028c04700a1018620f840300c1203e20d90768103205c04047e1902e1f823ccc8a50f31004e4078012901b203c40647c5901e1f123d9c80f0f651ff645687fc8f9f22b43e747b790ce1eda435c89310d9218e457889690b322bc4354803915e200a3e3c8b30f8d212e43188bc9017218c4054849913a21f241cc89d109520a644e8828884b22ac21247b991561ee23cac8ab0f2920de455888c906b22ac42c466f913619ba419c8990cdd17a644085e8884b212421243cb906e0f2a418c83507951ff641983ca8ff720e41e547b990620f2a15ac7fd05691e663fd82b481031ee404040138f32004a3cac795002540c61f790c8a0531afc814500b8f0640c2804c6c320114016361900aa00310b481f4fd98d823f627f4c2f9200916b62d68fe89fcf1b0c7f34fff8ee23ffa7e3c6c11f8d3ed63608fb49f6f1afc7db4b178d7e2c5a50dc6bf14353ee63618fb8943f1b0c50f43b787260eda7b7c3931edd1ce636087388e831b043a0473b8d821cea218c39508611b6635f86d88dab1afc36a46d38d7e1b4a39fc6c10e7d164e361859298071b0c60145978d86165a2c7c6c30b1d3dce3618f728b231b0c2c845958d8616521dac39307690ec61c983b08a8b0e5c2a24f718d8a3dc2227c6c5089d115e362845688a31b1422844558d8a11527ebc77520013f461198fd6911f171c7e8485f911e217a87ac2850419082600d820901c943ce1158fd2a1e31b2c2d450ef85a6032c876c2ab013943ae20c83e09ea312047a850e983060082873c1f903d604bc09682d2a1cb0c1434550e38a7e0082870c0cf03f200f286fc44507960e9c41988ad104d43761e683d7096d22464318890a1a7032486950db86ee435601690d4a1b342cc33150d786e2096c14850d5805e0b4a869d0cb013d18c62f08630a1a3005c10550cf8ae6168a866c41b08fa149427750cb802a00f2864c39d217f3efc30350b583fa0112859c5f704ae08327c5c70709411fe615a866f1f161fe2852c2eb01393d4623f868a883f107c205840d1ea1427617982e9014107fe0ff82d2a117422c07a90b4a11734240778e1c8fff0ad440b87fea1071e3c84e87908f8722b43e1507fa0fe03cc07c8e1ca0ff3a240758e3ea0fb006c05050738bf24292833c5dd0bb614ec2cb47a3915a1e8a7bec39507c13dd614f8f749c9726744d4874b1349214e429888f103d2c365868d6501e633ea586c0ef01f6392a404c7070c110c1e14f8359060d1fa63f480f501d603e467c47e98fd203ec0798cee8fd3342c0778e1e8f830f141e183bd0e0e41f239ac6bf1619114e14f8306878f17ec345405fa166017c206840f0816100c2008c531bde37d46f987e9026204cc6c483c701d203bc0798ce11bda41fc1fd852508fa12dc25d86ab08721c5c229873509d90f1e201840f081637bc0988d890226087c2068df5078e0f141e183bd10123df46f687070c12220c44488ab111e1f0442990829efb100c207840b1bde10346fa8fbb101304c46c481330226087c6298401078a0ef4670908b0c121bec38087071bee37b4293872f08fa13b44048df11efa374a404c6550f1e114c0ae842709711fa602f840d081e100c6fa840b1bde42cc20087e901d241cc67088091bda03cc8338d88a0e703a407780fb1b1241b46f647e980be103c2018df3043e10346fa840b1bde42cc20083c507860ef43f48ce1101237b438386091112223c42984a109f204240648170911708c4442c1830421202683b90728fd3087c13183c7078a0f0c1de90c91bda1c1c30488851112222c456888f10c61fa440488530f521284251805109f210cc0118db1019205dc1b18335066e0bf415280a10bee060c00a90bf04254326200852508fa41dc851810b2189431e362845290eb229443a50c582ea05c4861c2f30701430607d8f46a1770bcc01e507da0fa182244bc8970cdd42ce02f84032166103c6f950b78bee1922859d0b300be103c20183c507860ef410f90b71bda1c1c07c90baa17f00f412090bd83ae09d285dc6091112223c4298513094142e600b81b2a16f017c20784031b391f2e43387caa16b03ac67b50b39f76017c2078403215d42c60388d60a15f33840388d9ca15b144c24e50ab909e20fa83ac885115a20fa7bec3c7078a0ef40128faf1efa01427a0c6c50172114a79ec183036938f62fd8add8bf21a2a02fc05f0df62b747a08f3920ea1c0471e8f3d07f611f4291810f09753d0602f84091e822b747e590aaa07311f481c50ab881201dc6cd50a9a11e0f8280bc6c5202d423e2fa85f30d1541d679c87071e693d066f387071bc538f679b84131bc12b76853840900ea337a20fc0611e76104479b4061880e10147a0405fa152107c8479075078a0ef479c8de10c12017c20a80610826220c4448f3b1e6e)) (q (ReplayFast.packedGroup 6 0xfdc8278050a4f704d40998898a4f3040438f5277888a49d601583a6a4e709fc1065271862a128a937c5f10421499e42984a29d63499c7588e5ca4cf36dc0368ec6901b203442b4eb1a4ce0424758526d893a49ae7d4884308411f1625087c510ad499e9338d228197032c1bb8178a4d30e6c429849ca4cf3b1c0348db6a4cb03241b8837723324354041916ea4c70fec02a526187ca0e6a92fc3bb00893f8e16e8fe29d63014c7638db7045a01bc758525d8406008292dc10900a547a61fe91e8a4b306fc2ce81e2a0a306c40d985bf1129286e33986d68c4f174450d461f8c3e0f4c3134fc789ba3f1a0e5c02120a2072c1694fe383ca3f8c1b752578dd21bac1f046158c2a17042b3525586961c92929c59b102d22761dc8031113949463c8878f0d42286a927c5f721e549361a78452979705ac1c14bc18ec60d7c31e8fd896131ab4376845305720d5c7e882ae960b19cc33b84dd08a20b2439e40db81b60c1a581cbc116122c142cd8b0297832f2c2d0859f17812f2e5e5859d1789404620284212022133a925c5eb0c454926373873ca11b11c4846524788fa106c1f0524584fe06ca8ffc38f23fd490e27e8420a48315cc2d28797105948fe376821080b708dc02d523d8a2a108202cc4af00b148ee3dc88830c1141061ec904109da0d8439d52398fba1fca8f5d1eb1f9948de1ef8620a46b040424184b6a4670f7c25b52318a4644c2917c489245b040c7e65131883644c21e5c3cb1f52126a915c0fd02623f32914c6bf0ba9466e31386210dd2466a8f3d12108e2479a913c7130a5212ec1ef861c8f8f1f1c094522586fa0a4a423c7b3108d47fe85185e123fd488e38984b4a443108490fc8291081487621090ab0949486e23b87fca433148c25d50a9872642a290bc58905a540c61c69030a42b12240a151f7810a47da7ccc5f71f31484e2f58648a3f71ac48fd419f83ea07a40cf921181060b4a907c43722a5483610d920c9f27009c7c9520d8bc21fec8f0520b9f3e0662904c021012206da903d0ad10a60e6a902d14d0739480e00a80a0890f121c2fd83e08ff713d43fd5201804e153c1d051ff905220c28fec10300a947ee0d782aea3f317ac328872f0c8542a620c90a8a3ef0824010515387da454c1cd51f587f6041c02a515390a6454a8f9c2db0d9d47c608980d49f27459c7cf8f92a063152481851ef87de0e6a8f6c6f306b61cea8f5c35901c947a611d8056a3cf3ea41e551e588b20e9a8f1c22d00ad42b621b90aca3c3153c8e051df87f218828eec0b908a907fe0f681fea3b7197c311511b9efe446a8ecc4110f7146768ce8050a3af10e42f751d5830608cc0d9442d885a431a8a9c50122a5474e08291d1810a03928e7c1a70041473608b91cb88f60352851c40d2145472606690d4a38f061c16951c5802e06d28d8c393236122b608288aca38700d416951c18bc2181a86dc18321b546fe1fc8715087612f28dec1890a8946ee8be868aa373083410881c5236f0d5c130489d883222728dac3fd047a016a8d9c3fd046a01628d8c5eb21d546be1298f80a2ff1a9c8bf51ad888a467a8d5c2f1040146a6129820ca34f0274359809ea34b1bb418351a38ae216928d0c5290975467e20685730749467680a839c8bdf17bc8cdc5ed0d15460e1fc9182a333027404f91978d660aba8cac1890ad5464e32f87130c4546464148850a31f1e5c2d4518d888a0e9a8c5c6ad0c4946267a8868b0bde0f828c3c22f0c4146163fe885aa307188431287130cd1452e206914aa303123418280e4a2ff0bbc36b517d810e10c28bdc2a5014945e62f8822f041945de386868aa2eb0fe430e8f7d8e2a1c347a88f7d0d1545762f5823922b945ce1fe823500ad45c611781fd0cba0a328b7c899007945b6387868aa2d70fe48b4c7130c39459e2a6839ca2ab08e48aa474186b61bcc3a050078abe401a8b2c53b0b2120ce2a9886b1065458e3b08718a2c30f341ec8620a2bf17ac8aec6530c41456e32e856aa2b301f406c515788ee03628aac65303e20a3486b829304b222f67c088bca2a711c424e4f81819e3e028a8c44d017944862389120a29f45341cd514b8a9a452a8a4d149073945364128818a2970e742b99149903220941d451478cba1584310514584823f428a1c35708a54506268913f90be20aa89ec6ab0e3144ee23e84171f4944e611b8052a26f00c489ac1f7007944ce118818303ee06ca898c72f09d944be37b8306a25b0b4c895c0b3016e0082894c3b90081449e1f986ff0c19449600a803ea24708b48594f9988363e62890c4fb0939447e1f986ff0c1144761e68054a237213424e5119a1aa00f288bc23100a544561168052a22703a4029511184ae0a422c0c1850b01443e1be816ea21b0df40bb510b81fa3f32884c25505a5441e0fe8290a20b10dc1cd510383020082880c37d0cb20a4287fc433013d43f630483c9094143ee07e88ac911b122444650f9818e226287bc01721b708ac0d940119efe11dc00880d4a19307c4157401180221ee2851c573075141de1d4862f20bf2244416505983e20a4a821c0c9207f07c401e501d830e07527d9c37121b53db6064803c916722644594a1784a60b4a45ed0db007922ce1698259052122be20c83b08b03156c2c08544915b021404f48ab8b0e0752452c5f720d2417c107489d8b0a) (q (ReplayFast.packedGroup 6 0x3f487c8fb325fd1f3606490fa85330a643e645b18a7616c47b94c3388fa1f4e29284b68f8b02140728fcd06b2032497e916e85330a6464f806f19850a66661829923d2334c02b805307f6333c07483e9052e04240818c8918e2145c38384770f8a4c023e8c10520d90a6614c8c9f045a1f36619806919850a669cb823119260a640138cac8f2b03a402a4299a72e08d46698231192608549cd804905360a5c14c82952732066c3e687d30f2a41ac014802b19660e4c3e88707199e3f2c6448367066203a40758c71090647da3e8c7d1110e18129cdc54f19594e661c68caca72f019c61951e1843647829cad037084143e69ca803f21f201029cac02f005a3e0444c8044a727332c664cc3700d231aa61accc918d201a461a53918a0e111420584d0a71f044c1208062a71b07dc0c1938b8ac206ca9c4c2fb0dad4e1e2b9863aa70b0fec02b50ad87da42b29c1c43722414e060478020a3bf17c48ef537f88e212829bec3e121330e5484c537b8bee083a9bcc6a50da54dde2fb86571f614dd61c7847108161ee22fac6470c8a0d842fa937389c61cf2915c489245544be2f8820c81bb0374897520ba4160e729b8c43325d1476623891d88c97058496646458c960f6432252eb89fa4a4442692eaa6df021406f5103872600d4881518d88164632927c257249d4db634885a126d70b9436753698c521c929b3c6a50c4d4d969938668a6c71734589536185d24d7e35682aea6bb1de417a8f94a6b712bc29a535983e206ca9abc6a10da54d561af873ea6a71d249a8c6df0e4d225e3308896a4f749ec01e534f8dca1c9a595c65316554d2e353934aa69b0d4c1c1534b85de1b629a4c2ef0d4e0aba9a3d06b0f4d4d161db83baa6871c5c3408566a6830fdc028533f87260e54965533d85ea1db481a533b80824a1c0ff53398d4a15ba99bc1d104c14cd6399813509e54cce39a8b13008921963d98864a6632c44997c73500794cb61b487030eb54cae790931ba6363b8c994c06f1bb54c9e01f85cf00794c96345908f072e491a991c3dd0c99456617e9158a64308c402b531f8efa05e298ec30304154c6e790930d1a8e376c0368e7f2633042488a47fd87ce1ff298bc02b21454c561f3850f08414c4e1e98210a62342ac250530f8b820e22986cf2100d2376a985c3dd00414c261118050a60f0d64169471f810a442c245871f234e10f404f530580620eca981c53b0b1d4c0623b811501ad4bfe097816ea5fb022409680e0a5f707a40c081b0a5f3020c06280a0a5ef15942ae868a8b4f1b1c44a85a70b46075c2a381b8a46f0f4491b52f585b60aa2979c7070bc2413a978c297068a1ffa2bec1bf0a6e15f2442c23311094bbe23b80ed01a94bb607c850125d711c41f98f8aa5d30fc4973c02507354a3e21f928e877b0f141de82270c0d4b960c1820aa5c70e6c429849aa5c3158430f52df81d2448296ec85125b720741cc522388fa148c91152d988fa3e928e1c03323854b5e4408596a5ab11f420b84eca5a73cf411f52d186d60da473750eb872643aa967c5370ff14b361798382a59702c486352c9831e064419b52c781424ade00d81b4a4eb471401e5203a40600f25bcc40f24e9297627183610e7d296e52d8dad1b6e15246dc4a5b94b615342a78e0a94b7376c2a58dd88f331adc17380a90f310ca61918329062e2de252cca5b165229641848a5c9653296c186831316512cae11c924a964f0fbc1f28d5e94b7296c593831f1655286695b8a18a58b47cc69b5293a52634b2961cf750c9118367ba864c8c0b18141e0860ca583435401052bfa57e30340378c26a57f019c03a8c52816f032405b52bd84ba097c16952bb83ba2c6295cc567046615aa60cd2a918314ade11091f2a56b153c2a58d44a5670dec88c52b187de4ab2957c65124954ab62a4839ca557405402840b7821602da60ccc99188601a460c52a9a552019c03a8c4ea553308c0378c0aa54f34fc0378cdca54b0e747cfcf9f03394a8e2ac8f5090cf1b1435f8866a54302d40104bb18a0611145d8503b8d861b0432640b7890605c489780b708fa120c0b8903b07be084494fc01b0306466294dd25d1a6e33a40378d5ea4bb497477c80691b95497603a80671be547ce10e82231d65286610f8203842e349205bc48302e244bc05b8711040502de241847d07b64a6c0a282d1016e02cc92e8a18840705e4241847d07a20f6c1ba837d00aa051416880b7016600840c18203047e286450991f29a47348c2a78d76a53b01bc69a4bbd80ea37225dbcbb71aba0f946a24bb787e20fac78f4a138e221abc25c4a1186ba0d648344a0f941e2edc508845f14252ede23184611779283e5d88a0f08d62eda94dc2cb06ba28627b7c02b081e018a2c5c58b1edd4a660338dd2a52f10142818420a3e70f7c1e886510c392f8e34a91f297b7167c5654bd9881237025ebc6c30d82190a50cd06920e60a847a848679432219c5eb846108ba2f6a5ebcbd908ce2f8a433c46910ce118c5eb5211814a027c14e9210a52b2c1c5e185a117994a4e2228d32a523178420387b8a0bb1cbc82e528f822613ba946c47709411ff623884050ff94a2e1d7864c897f00ac1d444b989720f4425f528986060c1439d5287816e02bc01f52858dda036a941c03f008207147c752818e46134a93fc3fb23c549f641a8818a09f) (ReplayFast.packedGroup 6 0x178420a860aa3b319840fe837d29463b2c20a91d929363b0a8ecc5e1004a0fc4023838d086e47bc40c87b923b211dc76294a5a456389aa51c37d22215286a4c837d0cc207f41499107290e00941f88db11f4e314c627821506fa208c3d5805101d209541298f8102f2527e07d85291bd9526603494952932153c1be866103fa0a4c10a9107004a0fc47d393e31046319463387ab00a203a412a82531f0205e407d85291bfd5266a4394991b5e52761dc803121095266a43837d293236cca4dc5291fa95266201949787e2143c9ca8c9ea92b0df433081fd2221182e02388211032208c27a87b90f56182c2498050a92700941f892ab993e03ec9554fd581923f52594c0fb165152461159058a91f096c3988644a90f19841be9486a91b10642c29376a91715c49bb548783e6521aa44c1cf0395521e115829298ab315462b8a16a0e7009425a84bb086603a48c343c7842641cc1e35485a28e40dc9d852c787e200941ce92e90a8e4b1aa41c02507e252067d388230f5603d4028547f8a4a51f2847c3df0862423a9bfc50126fd3ebe2f08faea55b0fc401292ac81c70404071547d821612e2a3dc397030a0082a3cc29d014151de2a785491d8d11e62f384790f7151d65e4947383a21652a38c6a90ad951be08580a48bf717ec106546d85d20b4aa35c54d241551a69338fa6a8cf149423e8880a8cb4ffc68e5463a0aa1812a30c109222d514e7d3854f044a514aa2fc10902f1517615580a4a8b740dc9305459a0ea1082a2bc21f0e0e1812a2acfa70a9e086ca29c707281151460d480a4a89f10cc930544d8ae627c2a25c1ff1f020112a10c70701e61282001c4370a1e0f941c69297107e206ca10926100061ff2a24c23f0419490e2029242a88f1d9c7ec54459fd20eda9d2c0cf2749510e0e28200a88341d4302543f86a20e02a1ec841252d50ee1f7839d28733efc305543786d23a4a8e6c7c3239950d62f0840d0f7150ce3c38384a863087c383923aa85f0d5439f480d901a0cdaa16c10300a54c963858711264950ae08b847b09a550762c683b6a093491c2ef9385283a0854824542987a64252a13c1850a894b1e21992c6a827012ca09521988fa4862a12c2fd0669508e2f08608a0af08c482b50fd843e1c1c07c90fca8430f2440d884f283f0e642ff849aa83b0fec08784bca3a3040c8e853af80964ebaa0dc86310e621b2a07c5e10a9e009ca07541987260eea8c2c04b230943b606690eca30b11ec8c293caa82f00049fc52ef800a3dfc977520787da10dc23b80ed240d50561fd9320a82711dc94854118bc2503e11290bea7a34f44210540d8bc24ffaa05c46313a5502641084f50c09501e2a7920a9cbb153c2a48e5ca80b4e547d354038a9e4f8a044c089004150067f886cea7ff009c2a7821b217d4ff620184051dd94fee2a489e8a7f320948c6479587f61e529fbc3cf00ad4fd60628083013d4fce074849ca7e307d40f482d2a7df0da43808332a7db11149e553eb904a428a9f4c0c5010602f29f3c4370a1e4e541cc53e5a06e3e9a9f1c5e1217d4f860ee863aa7bf40dc94b53dd88660e6290bc3b9208a485c1d953db880a142c21053cf83ea4f3a9ecc01b0361202610f8808a7af11dc9eb523b8bc248ea9ebc0ed09394f560c388aaa41b0e3490653d3909a4bb29e8d29110794f3e15581b0a79b13d430553cb822e11ec26853c9810a040c04f40e38906038a9d6c04b2759039e24480e6a78f153c10d8606a3a7120c8e941ef83de0aac0dc53c581ea03ec74453c381ce04429e0c3f1004a03c49de93bf9f5601429dec47701e212829ddc3d107be188a213c42708794ee620393b78a3610828c3c051202b40541cd41fb86ee07ec1494ea58be2461a74fcea50a123a7a750c4fd0a2a3a829dac6c3076d4ece1dd8040a3130fe48c45397879a4e5a9d8c40708414ebe20293ad88f61ee29d5c47b022e035a9d4c2a3053e03929d3c0b3015e02727b1c50b0a423d8a9a3c65b0c390cc6028934706614e960fa803ca74720d426751438422450c10653a1825e440c877539f803e06c2073c08501cd4e761e683d90c494e6e35882aea73319cc340856aa4531b0c914538d8be208444429194917b45c4149825304aa22f29c1d2cd05254bce354856aa417009c905471f81fa1c7a594c22925e50046025801086530ca4594529187d24a42913c3f9244d4cd6203923ca297009c8a550fb847243ea93bc3ed270547862939334a2a3103c93b40b78a5202da5e5c2e91795451e0139166806700cc8a844258472451a14dc3ef23c1020614d808087230e44212535384664e32325c3530c954d3e1a09352897f103c25f52f5868e4d3a2bec59d0af9480634a92f48b1710642c54b2787e22c9a8dec3ef24012236098888c90db167443650bf87de42fc1ce48858be22212800c777205117e62fc91bc8be702c480b45818be616027f4c6c52001318e3518fe885330a64631539787b2188a8aed037073944a60189128a1f70fe40fe865d0ac206e48ae81b30302061430f87132602005c87d53018772165c8bf85d4a1f743ec02152ff815e050a89dc393227547de2418101097543ee81485dca0db0d441304cd38be2188a667c1f70089330e23884d0996717841e54cad88661f3264fc43725d1324e07e812f26de0d3c0b94c898d62159a638d0850192)))) (q (q (ReplayFast.packedGroup 6 0x153ca1d54ab8a121082a48c4130f71509644a81b4a813005c01f50d983e644a21dac03107691bd6a04839c8c1709047b74207a38611341db40cf8dea081c067802507e208a430594910a920e740349425249e4362a12c02507e252442a49424a95307c485c9042a92347bc03494911eb147be2a38add830608ac9ac460b84521bd4067802507e2182c2a4839d104213d47d7924f15ba3852305c2070452033c70786f50c16493c706460b8e0200941f885e12846182c4438d8d103a32b48f754a79f6640fa9c9c1f103064f3c12a9118986b178430146f5819e081c37a8069004a0fc402682291b0e0e7441187ab00a203a4a5380ef01f630d49c98e491e961f162418c7126721f12a53c207004a0fc41148d872849528638092c6a1b3208427a90d8a92300941f89425873a208427a8adca1b33d647d78f5ea19711c424d4d878a9e152475846f58dea00941f885fd040e296c1ce882109ea033c11486050e0237da37ac0cf040e00941f885fd14b60e7440e884110461eac41084f5071208a402884e101d213e437a8d87019205e41bb8283219646626c3d0d916911bd6103802507e217f452d839d0452208c3d5805101d2005c00d80c9007a07e48cc44e18c0e0f1421042078452081a199c3c90935081e6c38333019e0094270820700d23b34a018f5e840f195c2708d870666033c103949089c3138419980691b0e07f40128701019244a401e8015003200b437a94a7258e2ca476144e18cae0fc40128d87019e17f402681fd0192081c1ff803d09c2005c074805122221ea41b1870104ae202ca1290689b0f52840f980c9216a361c01e54a7a9263d22a51c22b042152860f98333004a493c0348183045606c49ac81fb20b20a742a3837101924f8c6639118a93f45fc0da54998216434aa48c02507e25244a4ac0fb00a21e9440e843723dd52460348f4aa603032485a52c78a9e50247d351af804a0fc428d8421078a100c85f854f1b5d43de2a78add8e021812199c229066518fe7d99058866707f4064803d005a006400a9129066618fc10386570deb042c04e829d013e10e48d39199057e0ae4174817902de149425384a9028a10748e983e10dea2b72103c0c903fa00f400a80192252042c04e809f23320ba40fd829102f244441038525094e12a420e83e08c7f0ccc0fe912921ed13860fe80c9007a00bc00c8015216a027c04e91a7087a0a748bf867f0d0e10a4932856d052205e40b785d5260214ac270863f07c143de064803d005200941f891d923de3e9c21b8db2866707f4064803d216a0ccc6c3c5c121ed0cce0fe80c9007a00b401780152252033c01283f1235e042c04f843323de2084411881d10161eac42080510192042c04e829d01de4b1c38083331b12361ca3bc51b2743100c21043338192042c04e82a523a60bf4115833306c64162963c10b18d6364c877812f0fa146be014802507e246bc8ecc819104620943d5805101de03ec6c58de3245646346fc51af819207f401283f1073a4b1c2a3829d24523ecca48510f873a442e2a390da9e7715c420d93769d8f453425f4cc589064bf40858483221602149d0460b8e0203bc8274497903a21049dc41758d7e1b043c840cf8c16033c32c849702ea08a41be802507e201a4a3b839d217e20842f084f50c0a1c1ca4d8f4882eb08a401283f10bfa125c3058a5b073a207442088230f56033c32c837d217e01441e285e101d237d421084f902e9125e06786590c16125c114802507e201a47638549073a42fc40c8823078a177c2f087ad0f5601441158fd304aa03a41208cc5207e443c014811300c53b1e0348f57004a01a41be8b2929363d1224bc229092d36de86a81ca892f033c32c860b004a125c6f88df50c6315249f144978cb20df401283f1092e4ac42a49031104620749f183c50bbe1eac4208c6518ce0144210822b1fa6095407484f904a63e040bc44978cb2182c0128e0d1652182c1be9498819f182c1be802507e252540678497042a089c149828f03ae090403494771d8e0e7412b88211d9613d444887970bc2105431886030b521c8437d86c70f15125e01283f100d251dc1ce88230f56014424b85270a5203ec01283f1073a20644128ec31e86454479a8393006200941f8839d10461eac02880c9007a075ca03817b0042021462ac0ef1c7d125e01283f128ee0e7441187ab00a203a41be8174819f5254305837d0bfa00941f88a5b073a208440e84f50f2e21040678215044e0a4c1478db11b6e075c12b8dbb276213e48d740cf804a0fc42fe94950c16296c1ce88230f560df402880cf293e03a40bac0c902f1033e01283f10bfa182c52d839d10461eac02880e9103a210441084f507120df4a5090310c0a2f0c1e286fb084213e424b817902ea47643c7803b019e3cec1b08c55052152861be80fb2933526c6fd549586fa524299cc031077547668ec81789e773cec25c51d9815e05d28d7c5e10b52180c36386fb0f253cee99c87928c17521ca4c94a1292a47642a7837d0cc207f41498215220e090401283f11f4e208440c88230faa1eb43d5805101d2182c294825502f205d40898cc50bc21054a1d8063001a0cb40cd4cc5998a331c8d7460b804a0fc41be866103fa0a4c10a88230f56014407488190f5a441c120838d293a182c7b781130192443a305cf3b1e6a) (ReplayFast.packedGroup 6 0x44a42008c7d1d0631ec8458b791ea2474c21f94d518b5100687d81fd0cba0324a4c803d0872005400c8029013a466414e82bf06ee4624883816f08024e3a8ddc65d0c3e18848af8293051a17b49ae8c030ba9406637387198d421c62707c08501fa03926c6d4bf10fd316e1fc91bf097a1c348dd407d987e21fc8ec807d1bf60fc40128df100e6368c07d80510f4a1e8c40e883f073a0e6c2a38433203208bc06487cd1b1a4b040fc81f118ba316c91b861f22c21bec9af93c125f2145427e88991c1e478470152c198ba316ca705019a98e197c28a8e0e80fb21fc61f91d91be24b0462e8c5b07e20094064810b294e05bc99c8fd5022607c40fc85252332380c03e80851b1a03bc23d805120320352960c0731b45480e1178622a3b34e0c8ec9203292637b2901c0732926367a8ecd38303fa44a41f88025019200f401492030a8e47641ce520383fa032401e8029270644a41f8802523b20e6c2198437240637b28ecc3f1004a4762901c1fd0cba48a4064803d00524e0c89483f1004a434c90191af01d24b0402882390f421e949a48825103a17541cd8571086e378c20183a8a9c308bc960538383fa19741f8802529c2534c2a385590abe0e7441187ab00a203a4a718073270630ec61c80ef087235fc34580852301538e07a8d9ca70703a41fc8073187630e40778f511afe12f48e987d1115a1c4c30d83592705538687d81fd0cba0324085803d002a466411781fa8fa711f408587d2a9bf532c1ce54dd87e20094a6dc0fb277e4236381908ca9b3045c6c454d588724392a69c3f91d4952fe1fc865d1d494e4e1ef84bc90ff30fc43f8f3b272601a47aa54a78192529c932539383fa3cec1f8802529aa534c0329393073620640348825225232fc6608e8f1e720324821810b22a23ecca5f54d583fa3cec1f8802529aa0e6c40c882300d2019441287ab22523a3c7a380511e7203c48a88e4524563d3aa6acf3b086e01a47a354d383fa3cec1f8802500ca4e4c1cd881900d220948948cbf19823a3c79c80c90216454493294bf82f214947a7539383fa10cca4c8f3b29a521fe61f8f3b1c1637cc79d939303fa318462f8025008e01cc6d2904321b200a47d98de7292637f4a4c8fd50a4a129c25484ab10fd4e4e1f88025297e0e6c411881d0f56210402880e91e76318462f83f11be64e4c0398da5019249940bc84f9084121fe43f93f91c0952fe21981fd1e7637cc0398da521a610dca6a5393880e100c708889d1bcd3b5e0c38212987f536410a94bf03e2531461f8ed700d2019465e8e8d1fa203249c954d9842a52fc0f894c5187e3b5c62e8fd10306094c12a93cf05a603149c954bf987e088c7584c3f9dae4d4c0fe865d0446085461f80650446085432e94bf00d2395aa5fc1fd019207ec149803d00d20dc46478c9121a930fe61e8c3f295252fc6ca54a981924b0276bc2231e7652a433e8ed6a9af1c0c25254d5821637f2a54d4a900ca3cec0398df2a95307f411182151e7652a40348e8f197e3304a6b80c929aa4b02a6bcadd1d91535679d85c12602534e0348e8ea95307f46d28c5f18c236e406493012952170496054d1810a533e07e809ca997151c75243b187720ec299cc0c9008a4ce401e54c78ca610842038e0ca95f032432e92c1807a3ecc1494a17a232031450b52818e121a2a8e4c67f087941ce20a847b02424a0233ec22b03e2531456e818303624f3c35885670cfa0e5c340853d22860834042825525813cee1148f3b07e2009483991c901ea01443d2881d073a15240328df0a39301cc839c2291e76033c1f88025009a41cc7468c7b18fa15241ce88230f560144074908b278a02143e891d306b247240fc8899018a07c48cc51c998fa31ec8e391110775471e02091c9008944461c98031007a008406280cd238d41ce114911104523cec06783f1004a39741ce882110462074a63806909ea1eac4208d9500a203ec07783bd258e10846cf8d7f0df61c0419684f9090602148398da91f420f3c32c817b00424ce4a5754ada95a41d49dc54c38ae200a41d4548380d2369a888c0cf07e200949278add0a8e0e74410807300d213d4a65510f845609541464f3b845244440fe8f3b004a0fc407a80510f4a2074887548185a64f54148947986aa1922888d111249e3cea888d11104523cec06783f1004a2b742a394c307394f8e0fe9128a22301cc79d924f019e01a46d381fd1e7608a4012910b27c53cee79d822907e20094a4094bf1e77520c88880cf28f23e9c40c8825113a36747419151097e3cec74554838452533ca4194bf299f444411480cf07e251e47d3854f2987208427a91c11d2151e688880cf1cad44460399110a7ab0964a6151af854651e2888c22903fa033c1f88025299e0e74411881d298e01a43d588412252195c61d8c3900a203a407d80ef298244446cf8d7f04f2021424180e5060646bc6d483792232435406293d51f85533e2a794bca99b146c9ca54cba382369aa64c6c30d7e176aa63c02500d23654a018da6a98b0a7415081b09f6317dc7d854c384b60b4aa60c65704ae0a32a5fc06500e636c2a5ec0691b2952ee7ca86d70d4a12f2a36c29d28d942de12b90b6a97322c439354b78eee45faa5ac1f1276552ce1be8661220d52c614f82a10425315607d8c54a95f17f41c48d87178552b63809422a877)) (q (ReplayFast.packedGroup 6 0x454289843707da11dc856926925de2132a95c08523d61a22661c40b198554a63658bc4aa4f048423d8503228154960229125233206a404e52178062485aa1ac38f2869417620d905c81cf04e418180e6aa4707dc89451898ab24622a90c65f2a3f1c4c9dd91a0aa3b042489c551b83062cfaa8cc0fb2611545e10e9492a0bf4c5c82f9516a51f0f441e68f6f251e2de2a8bc5730bc21034317551588ee13eca89c1212281544612b8d72aa1f20644128b78aa1b18f41af873aa56b4ad468c4bad88be2eb28f9c22923e5542e1a8835d02ed54265d195092a0f1d34a8355098e8a2e92a83c7531811541613e82f1287d4b0601292c09a47541469152c1a5820142a82c5490a9a3492a21c27f2885540e0b4803ea4fb120c08284b69987111427d8c9f24fa330a9c8d18d227e4e42a80d21f22a1468638991a0a9ff4e6c30e54fd88361934323872f0cd549e69cc861c906700c41d985b1008120262f086e187e620222ffc13124f114e629c85ff0dc220ca9dec3f5277945ee8bd8336a4470fe49114543839a150c2c95141882611148a08b78885b02c41d7842d0b2600e40e68020a8370bd435191c98f0a1b5a874c16d259a0e141a8828c85b30b641544a818d7614dca0d4a7f843a088c7534689810a43b453e8689161e435453f8099018a0b4c9f88181036a0084357909894ff021453e8689161e469c84c90e894fb19c48e446898d1219e421e4a5995a62b3c3a58ab8865329641948a8114fa0c2c53f4a81863a0c4454051c5a38a010aa7cc3f90e264abaa67c6a50dad531660586790d120a7415180c9235e0274085843c990b3eec0848c8499170a7415180c9299d321633c8689053a0a8c21e80a298f308e40f98561037131d61fe8fc498e70404a7c4c658bd60fe49234c5f81fe0152623c47d0979302e605807700de30e261ec97918270c244c74b7b86420c3c5bd4c0b981601b463c8c0b00da31d40348c13298a31cc8f48c851f4e208427a854f07d20a8411291c12246322a605cc7505420a7c61c8073181647a4a628c5f187a311c632821529f74c4c02b4c65854230448918c64a98b08dca62526f85420a7c117926ea98b07c4a6251b187f246c2a7cc483275131d6621806d18e953de1fa83f11e3546262af9188a9c703e4a7154f58a8e180aa5fcf4b0a023d4a9f5c3ef297d3eae9848fab09494f762a393dc9f5f18c47d7800127d6220aa6fc83f1036537a951c55f254553ce50f93030ad206caa78c70309414aae1f892aaa9df0f9c3fe883f24854b0696087a4a9d7197ca7554ed8cbe187a99ac3e7266953ae389861ea9d311146ad54e78dfe30d2a72c2e503bd538e38384a489ab10343918505088a1352a70c3e907ce3ca2a6ac0ef2613008c98454c788be1082a5fc3f707d234faa54d07527614f6e1f493da80230044426543da87a46b28c9c3d9079a464aa1ec8292879521649c8191128d500e28e850f1cf14f2e2228be0a71f02c422a485d8a662fd23e1c57313cd19fe2228117279611ec075885b10ba1f0c414867f01a94e1e28e94849823009ca014c0f9822303c16952f3872e0f3c1ee862325e618829c1d037228d4c762a69386a58320741d052ab87ca0fb46ac5245880e10146b94b4781d6343a57acb4715ea167c5a54f9fa28e15347cf46118e1a1c54308937c88db02fc236523786fa14a40bc50c1a7364d7c30f5071a59a00f280ac56b0d621abc83e4bb3888a2eca228c4df08a13d8e28b8f629fbf14647a14cc18cf63f7a61fc3d7079a437483884ba960f03ec07a8d9e810f10e4043809e90ff2f345e4859f160d1f162f890f303060fe49228ea488031f1461f807d1e7601a42008f3b07e2009443f90c11e8e014421b901490ff03246608cbf0b32042c99c94a703e207e47ea83891d9246642a6808510fe03bc722521581de03ec72747c59e7630fc03e859907e200943e287a5103a0e6c90a84371bf9485679d807d0b3200941f88c3f0f8a1e9440e839d14b607c41cd84331be601cca4c8da48f8b37cc6308c5f00a201cc07480fb01de36946fe87c51b1d1f4e21987d2998b042c6625205a42a03928ecd205262d2a9e5238aa70b3e2aaa6c6c1d70b5132f6015914a987f01f42cc867d187d316e12a931c987f30fc03482231e763b2243fc5990a522c4c43f8f5c987f01f42cc867d1e76088c6dc487f8d962b1233fc00b2319100603480651d1d01f603e8401141200941f88c3f10fe01f4200867f0a8e0e7441187ab00a203a40348c5a9977044c3054c5b81920e7441087d5197632f499c81d703e23ac40ce920b054a05ec117809d225e020c12a8898941301a4504467f8cfe0fc4012806925563d1259fd23f228519fea6986530cbe01a433f8a0980ca3a3233fc0690cfe3d140648cbd19760fc401284370736208c3d5805101d203c4a538e4302f248ac295467f819232f465d8f591eae042c99c94a703f20a147ea816f0db6149452e8f4d0e4628245ac8b350ea611a45ad84ab167d100643f807d187e0fc4012840118b6151c2af839d10461eac0288069278a07f4074865d21a610f433f8689045e52a262dcc5b00d20194a498e8898b707f432e92291d4a07f432e83d3019200f400b822f04220a7ca54440183fa01f443f8c3f07e200940268d8d0a8e15642af839d1032208c3d688250f560144034806501d2) (q (ReplayFast.packedGroup 6 0xcbe17682af0cea19c404a936126924e6c2cc805b159a51b41a9835506e22ad410a8ae3065e4b742c8432f865e2bd45c7831715812bd657a859f15fa0c5c5254af597220c5c5624ae385da0abc33a809526924e6c2cc828915ea430401d8bc31dce107c54d814915c52ad655a8289050600ec59d4af59ee6164c20c90b6956b02541aa82ed055e19d49b093492736166455a85930b22106485b828725b92ad62fc8287156a2bd2566c2ed011e4d249cd805b18c2070c5ed85f9050e0a0486882ed27364d2402d8c61030e4e0255acacd0b36168455a4acd96ae29a418d8b2c94872b342ce8a50865f2c0418c832f148616845464b0196020c5c52985a115a92c065ca859d1601037e90280de94cb2b1c544831914c92f6e0e68bda98c3007c1ee8c6104fa084a630c01f003231840ea82810bf131860e88b1f87ba2c7600f82129633168449845f996322c7c5fc40dd85da28ea02dc34f00b60bb4157867128da061c2fc80dd147703241bf45f985da0a741c991c3270103761a782ed00b60abc338946d0ce6061c1299179249a19dc04a93612692026414e92cb18c248ac24492cd21aa44549c083cf07ba03742fc84bd041a417410a8287163a126451d89c6963b2c746a080f51cf13186a368187012a0a74932809505da0a7486a938102860f6c7e64bdb83a64e025d6c0f9044a1c1c8094b1d8802347c6b48c111ad52bde0368d5c956b293457b832f163928ee4e9845b138917e64e489d708b627fa06ec8f111de116c47d405b85da0d3c064837f030608ac02d8cc104a617ea02dc34f0192025402d8143069e03249668a3b01ba1e1c176818306fe02542fc81ad0a4644e462c8ab5007223e49c04ab58d7e1b0c2ed8a93185e282462e4a93949e2f6c5674a6b999a30bc5358cd094770bb41a78183055a0a7484c90d5270103761a780c905da0dfc04a913901320d3c064809500b6037451d86bf0d8a060c62c814320c20f549c08039152a2eb45494a3ba1ba41840a145f995ba0dfa02dc05b05da0d3c064837f030608ac12985fb0bf2493202dc2ed069e03241bf92cd28da330492680950fa23f3411583d107be12247e9805b05023164aa0877f27762ad46308c1518523034618811b0e0e28ea630cc6118fe019462b4c6198c201945358c8698c33184535c2290e0e29aaaa0c05b18b21b043628ab11569316662c8c1501f230a262cc0fb01ea31fa55acc811856019462c45f9859e0ab414e8fcd07b61bdc2458ab527021a2c0d781d30bf12ad61ed83df2702073c7e94ab1aa822ad455884cd157d2ad626584c7156955065198a31098a28f2a9fc6ed249954f6698806f19c54a9ea9e9299a54e01d494c553d9a563b6ca9dc0691b7d54e61f983f71a8122ae0ea88ab0b1a4ecaa9bd1cf2735071e14e88988387071c0e15525a4ee46448c653d187d24f4288dc3e708ee21f427e911aa877032438f5435808a44948529524a82b0fc41ce54138be208cc44281830c42188c2b2855d167e1bb484c868b09160f829f6c6d31f6e1a8430e537d9fca19129bdc1f126714b7612b937a96131bb45848716a50306a4a9841c383860082916c23111160f4c02b46ef8dde1ce20cbc65b032d412601280fb2339310e0e28260893b310c66d849d1b8e490c238883f107a206c940449d9886336c1f2850f086e4ba4039881f103a365c7d4884108420f0c915849d01e2360a621c3e5188a310c0018dc7082e4b7421b883f2092206c6c1839909121524916810323d6372409b9216a5bb4df440f8fa9104213d41f292dd1b9a22746e4854927da37142878437084213841e18215222612729f6d3851f9608546cb851d09c14df61f292dd1b9a22746e48549073210dc94852dd880e108428792919f763712824c3e5071a20fc41e881b1f4e36ac8248dcd282650546e25049903640ac1c9889d1b9215241cc8433086e371423e83fb20914a061c68047004a4ac46e492910fc722746e642498fc60922919c3d32465477617a94ba8ab312bc38d419d8be2083a0cbc1970bde1c3c2af861e832f1884311855f0ab24a02003c19d000e065a8e6d151229a3e9a33fc40b0cfd045e283847b022e102c9f6939110b6002c8e64ea39dce39f226fc4df23b9397672e8ee71d4549461f6907b886e4b74252501387de3e9c782881f079241ea782c02728753bf633986810ad92dce5b9805d15e104fe05784e3027d2fde928829096370fcc8094b1997ee2c642cd8b1a97ef16842cf8bf69dcf3b9c72f854d1cfd3b9e2a4854b1ca53ad62dd90089ce706447584d3b9a763bf26e7d02b0c0934ee6e78d3b1e0a01b47398d3b02123b9c88b8eb48c1f1c34307871526f94f4e099813527e134ee69d8dcea02711c4a1a93d29e0b3eec7824f0f86a60e0269dd0131a753b9e6e7806d00d234ec7738e731f8a04241fe80531e1e0854a9ac707258d54ce1f79406aa630bac9af552f853a0bac169550986a605940a1550783524d225d1d5091746541c5d352e787ca4b9a5d6c459175954263909508a5830fc496051a187f24682a73c3f329cd54b61f491c0a9ef0fa4a11524387ce490a750c5171d4147ae04291ea85b31a7c16c54e187ca5382a51c3eb29ed519e0c194a2a7d304d4a3352ef805a4fa263dcc0b18f532fea628cbea5d70f9c9754f77a3863dda2d3c5990b4d47fe20691fea15b) (ReplayFast.packedGroup 6 0x176c01c808f2702016c14e81a3055e19c47108fc294df0f641e785db02da016c01d83d3079a0cbc966853506a23eec5c890e914de28245a34b91850e083a1ecc09501322e449b08c6f07b205b43c38c4687b30bb45c882af0ce2023c2ed805b053a3dcc7f88c6f05020a1c1768b91055e19dc04a805501be0cbc02d864b01924b34107819d06aa0f641ef84f31ee22ac47b58f2b1e7635ba806c31914c53fc604a8b9100b60cbc06f8c6f050e0a0414486610c960bb4157867701324d849a48055019244a496692cb06aa083c1ec83df14d613dc29a8f2f208e2aec55e8fb98e8a2afa637c2ed17220abc338808f0bb6016c14e8c6f1ee73f0c01c8e2184a6061c9858212999b00d420c941c98df192c1768b91055e19dc04c9361012a015406f85db065e31bc7b98ccd1c420dc401d8f3322524b2c7978c478a66311c29a4f339e6601f46bd4f2f956213c46ba807d1e5d3dce1aa8e2181924b32666cad10e8a2b4a637cb912692025406f8ace950b2a145468465150d2e46176809901be02541568c6f0bb600e45c84c6f91de4cfc478845b08b223ec8e488f29723060c9c0457b90ea15ea57bc3fb144528262468a0915ed2d1e67386eb80fa3762246cda31412343a06fc6eb091a03a402980df065e03245a341c785da51b40e394890519082e67e80f31acd037e06480e9091a037c029805b0cc2192c9b7820b050202645c89233041d2e4606f8661259a0d54074848d00a6016c0fe864b26de082c140809905da14cc894847d25ca0abc9b0867717224b2c27b4c6d81ea03bc70d4bdb99d601b4689420b85da016c06f86610c962f6c140848d0fd20dc4a368187041531660c081b297b703a433882af22724dbc66680fb01de31b206fc1fd01d2176c02d82ed17b61ac49cd81a70b8a158406f82cb0cf61b0462c8c6f0e3a1e2432592cd26de44e46668e21019e4852710c0fb194d333616782cb185203cc6074c6f85da07f45ed939b034e037c62c808f01d2176c04c8c6f0072473a637c3cf07b612da62cc2cb01d2176c04c816d00724b3489c93810efe31641e783db0979037e17681fd17b61ac49cd855b034e12340748099053a037c7a8828d06a251b40e79381079e426425b84bd0e1643a206fc2ed03fa2f6c9cd808f091a03a402d828d06a2032406f4bdb891a0a749148bdb0baa4d240d9917f03023f0a5edce21091b0324074805b091a0f445ed808f01c92f6e5ed822d0fd12f6e24683d3079e0f3419783fb168e29be14382830bb60bb414e803922524e0404781a32a6e0abc9a492290cea17540c394810b2d12360748099091a1bac02a87e9097a0f6c24686eb050e0a0c07485db065e0264176829d097211f401c80552702023c5a381a32a6e48a49a4853317b61752375c0e90a8b016c0478a6e891b03a402d82ed0d5a4d7c11c808f0a8a474c072848d0e39151607482ed26be44e40d18c6f047206bc356828705060cbc04c829d168e1fa491484b724660f6c3758f510e2e15145edcbdb1f8531be2ed80390efe4e0432592cd07aa0f6c99f835509ee14ca2edc5db05120a04143805b1f12082a537d36f0bf305842fc4a6b87a64e4a2edc32f00b602642ed86ad0d4e1ac404a8a6b23a63eec5378a9a98c329845428319155929be25c816d168e07f42ee4a6b8bb629ac04a8671053a49946378095011e176c35886a70d5a19c4197805b053a29bc1b98c5c94df4b3466682830bba08b4966835518c229645378f32999b014c6308a5e98df176c338829d02da31741b9853494df17e49b78b4718ba0d445374c5d9132471a535c2ad0bb70bb4157805b110a0bb41578c5d06fa45fc2ed805b012a05849b7913906e2023c1978f730e363ee413c827d1fe251b46668c6f185e03c45354ff18302073c0d9947b0acd3ee617682af00b62e527b9c2ed055e317402d809502da026491994668bb707cc2ee85db035e38825cac22b25c929be5378a2d00fa2e52710cee705192d1e7108b4719f9388607780f51c41320e35f86c10f11317662e92cd05da0abc641910e9e531c0c3808f289c9b423c3244cd195222a7c24a8a9495072a0c71080f31d2d320e17690c898bb0bb415781f105da0254157832f19a25324641913918ba01946174cd1853a0dcc8e34b9580ba339a5c9cff129c92a0e07c80eb1c99037e89c80de865f16649a5832e81bf037c3f44a5f953e2a0c18c8a5e959716342f58419159a19222fcc35318fd0cbe197805b159617e414392e4948b29142cf8a9897230f341eb8b4f897a14d257fc4310df21a2a566c6c106aa51b22fccacd172a0cbc565828d035e17e40d1929515fe074c4f4938095ff0cbc2cc803915f3023ca3d93810726164a565cb91172a016c13c82811dce025457c859f17262d3c18b8aca95f3293c57f831715f12e465ca8b9105023b9c66885f89dcf0d4436181d128d933461978b9105022e542cc82ed053a023c668887f007227e48e74cd18d864f547dc4b91865e016c5c892e498ff037c09d4c6186a60dc49b787e897232e54566832f034606bc14389eb17224a525cac32f00b62e52566c32f00b62b345cac27d05060684105441f883e2f225c8c03927012c6658c89f8971f2cb46cc80731ba52cb6032900c960301a46cc4afd9a0a34fc57ac06d19b92b8e6888d5f00da33a2566d10b065d2ad652285a11539))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8e50e9523156919de0a68465145d175e06f84308a8b05b43bf8384878f083c04a80df15760f1c3a1843181920e121e3c20f012a016c19781a301be0f1c69d877d159d0f1e176935f25ca29e404c92810861068e2eb8677012a083c566809903460f1c2a28fb91575176652a84cb145510c61358a5108ca291a0d1c5d70132016c566832f07b20ce41a9820f093a025417686e90cee200404780df03460324157823f070a1a343c4865b040212e454283c70bb210c45178aaf15561b8c52345d994662aec52486e3157d10c624a8e970a3a3d121e3ca2d1559068e04c82cb03462a0c0648031055a06a40d1809905da47ec165829d0bb2084c1e383df086117661a982cb01324b2c9c786870856220454185970072176455a4a1d89824e3c55845d78cee0bb437491fb093a025410783d906a60b2c56680df00b6026414e86a72692068c0d486d720a61e0c9a591290bae4e3c5588a1c8baf0d4c16584f115064b2c01c868708564b5c2eb4a1d8972287474a8d6500e23bfa50eca8300723342400ca7114e6119453c8a770f0645fa33bc6e9012a083c1ec8353065e2b3406f805b02da1e541c287430f0a29dc1768099067247ec5688801151228d45648aa5158a19dc3718a4b00762a5a400c33915a21a5c5678a8b146e2b4c3718a4f00762a6a371c6e3052e1adc0de82e526d6227c40088b10fee4d4408f83008dd3127404a820f065e037c02d8a310a8e1ba450e87950c3e2b44533860125ca4b1250ec09918c212e45438a1d092a28fc2328a3914d128fe300819d1e0528762328a3915a91ba602d832f041e025437482670132016c107809501be0cbc6308a3f143a1194531879514cd28fe9a488e314ae09ac51f81a1006e4e0251cd2e5269128c604a820f065e016c1768a6525ca4e6a50eca8d15aa0c6453446e994da29ec18c8a568cef1a4c34c8ad4893b3eec24e832f05da4d7c3568095236a1c743749094893b083c1ec8353065e2b3406f805b01320bb424e838502da059c8bf8a85143a19dc516cad508ca2af233bd17f145a2afc5398abb0e8a2a5469d831904d6298c55c8677149128b6232849515ae2bfc3a38e00943b2a8c5388aad155e1d1c69d8a9118c209ac5548a470cef06a42e782008a8b1d443a38ad6893b023c10783d906a60b2c06f829d20a6025424e854511be026451782ed145a00ec56f82af26922ad433b8a392252116c9658a308a8b151414e83d90596414c04a832f0132083c06f91b3143a29c453d8a9d153e2b9403681151c612b9652c84371cc52a7e035806f14b210dc73b4a9d953a2b9421b8b9114b12876566820f053a0f641659053012a12748d9805b01be0cbc1a9808f0132015402983cd07c60f3c1e883d3042a28740eb8037007606a4010817b00ba2a7c54e8ae515222db421b8b9180ee37125b6cd95280e3692572cdf30e0e37b250ec09501320bb41188213055e4d247c48677156a01741dc92cb09ee14b45588a1d04d6371a54ecddb0e0e3752543ca87201a2af2522ca45153912762cc82ed07b202541078353065e037c9a58ae5273608042ee83bb23662db453a8a35149609ac02e849d1b952db62cc8a5b15fe1684520805d14552bfe51c805d14f12b96118809500a52b7e01c80210346014a55acab7156912766e28dc3093a36fa55bcab700d601bc7464ab79be201dc6d14545812a151255ace6d1b9201b477b4a6b9d1639ac0378da08f2b05b4a1945dd956a2a5a24ccabb156e1684524420f87b20d4c02d80e926de083a20fc41f1785083e04c849901be05b41c2877f01d217741e982ed00b60cbc3c38055041d1776176809900b6037c197849902da0e143c3877f041e03a42ee911323f61e549318ae48f2b0ff430e45dd85da026402d80df065e12640b683850f0e1dfc107911305da026402d80df159a0cbc24c816d070a1e1c3bf820f0f2a177456f864914d52b7e074911c8bbb0bb48fd809900b6037c566849902da0e143c3877f0f0a0f6416581a30352177401c8a8294d70bb453791fb042a0a94109817b15be03ac0798e691cb23a6c5358d9e95bf2bfc56f80f91c2d2bfe1f7854f1f4129ae123854f16d9083e07487e914d62bfc107905b047d2bfe8b591fb07f2188a24cc0e907b20d4c197805b01320bb4064936f09321fa425c923320b64d7a572cae501f203cc7114aed8a064132572ce9901d6393a56fce5901d638a2541c2ad011e0a749c0947b07b60f7499f8afe94df29bc73c80eb1c7529be07c80f31c35126602d83d906a603a49b780df01920e14165832f159a02641768fbb00aa014c1e683cf07a647ec24c935f0efa4a040d1864914de4e022eed2950bba2a0a537d35d007200c494a906715051266537849901e641fc6bf806f1c3112660a4815315ca12645764a6f94b205240a98adf06362bb252cce691d1201bc6cf4671aa7a35622fcc0fb01e633ca2edc3cd07a213ca1ecc0df01b90cbe06f82ed06a228ea0e3c351039e51b206fc5db00720f641e9805b05da29bc04a911500b6025404783d9079a176c14e86710bf2071c353867707a60f4406f832f0076311c7b88e21159a3f0ca368f2f06a22e4452c4c4789de13cc8638355222129bea3382ae838f29bc3c3837307b20f3c17685db0072023ca9b803b079a311c14681c71dce1b149149344988f29bc1ec83cf05da) (ReplayFast.packedGroup 6 0x1a2a55ec611003e42cc2cc83931b360e5c55e8da68c230e4c6cd83970c22043c5728da715f22b2a55ec58f15792be632d89a28c230f6c1e7839507aa30ec61c86111b3e2be44cc8aff8d5610f257cc4371b312b96087865113452b7e10286f8959b1c243879098832f043c0cb8d95046a043c1ee83cf0c4624f432f82171b2d065e1c98d9b079e0e5461d8c39047a065c9578da329e62af46d34acb8b1e368c55ec5731341043e6d48abd0e06367c5658d97070a0da456f8acd065a23ac0878da9070a0cb410a87011b4a366466b802507e201443d2881d15ca08cc6ca4ae59b32335c1f88d9706d20c544c0832d11d61c0c6cf8019228e368c0828f7513521d144d1902313492b3656f82151b522b2c6cb8369070a2af43808da51b3200644b58acd13020c6c475823519ae00941f880510f4a20741198d95012a451c6d1932713452b366d48acb1b2e0da41c2896b15be085455e87031b3e1c046d28d9907b60f3c1cb839505fa08d466b802507e20cc407484bd087645fc7ed8acc95bf36a45658d9706d20e1455e87031b3e24f410e938519ad2b3651689a4959736a455e87011b4a0e4c6cd83dd079e0e5c11786230ca619746d3858f1b4615cc4a4832506560c644d08977131a2b261a78fac957b366455e8ac9157608bc6d24ac9879e254455f8da5158b08a4560c05719ad2afe1c98d9b07ba0f3c1cb86230ca619746d38da30b1e15cc4fa4abd9b52365c1c28369134d2aee79d822d19ad2ac61e48602955f07043168816955b3f4c7cb820c95570d4c0a14269837a09a40ef4aa588e210441e5460d8a861832551c1f11f12011404a81b0953f07f454ec22d29812a6e12a9178952f08bc1494a95967e188a548c10323652a361e6864c95171db439d4a89a04a365a543cda500de3a3a542c06f1b492a0e05d92ee8a731a5c29c4035806a16341d94a7b8a1e29e61f3926c94eb151c82b4a6994d2386470e806f1afd29ce85c81b914e3025481f4a6da31e2082534ce1d1afe29a40348cee94d335fc204911523c647a4074810f07c6388c70f8e1b0e0e143c21b921c94cb03ec8904a63804a03c423b926894bf0124a484a4f949e09cc5474a57869e1dfc1c14a5585ea1b52529c2f50f0a533a528c35d225929363529388817702ec9504a4b8dde3ff43114a498e0e53da02cc5f1046a01643114a4787920f0427d84370935290e22283c907820f142818a4310be133c3159297243e0e92521c3c110864a5a51cca39005e00b4a254a39807e01040f68f80946b10242038cea946312ac21e483b8bc2105441d42a18dc60a8414f8a35045a28c251ac6e324de28e465f8a41019e28d2520d4c5184528fea628c4e94770fc465e4a39a98a328a51bd14d22a128d66058c7b00ca313a519c471228128c698991e2945f16747394a1da98a28745178c23045a53145178c2305420a7ca7d4a2fa98a313c50e926f197e28740328c7b019e328a516c745135128ae3f088a926d52876a628c99189e30640358c8518f5220630c8745134d20062b989b28dd30a741518fa28dc7531464c4687984601c463d415b82b60152341d26b09411256275836101721cf43418456841f1254107467780da336a2eec6f9213117668ad856c8baf0f3c311856c8b2337dc67680731b5115161a88281070d13c60df81e4892b125463b807518f912e60c78eb0893b3acc6c38ea68933152c770449580e201cc64d443180fa2e3a215c0731b310f660368cd8878f07a462c432fa1720102107cc15183601dc61341c39a1635640368ce2834f0f3c1ee8624834701cc03a80691b2d037e0b68787070d016e1e781c28073132c1a69350806f0bb406f8037058e28ea01bc1a30b324d2c0d18599012a023c10783d906a60cbc56680df01320bb41e38037034e0f341e783d3007254dc215805b0c921e5425c84990bb612742188a4114a628ac52385d9092a01746fc405b8ad24e0201cc20f011e02540d180df006e016c01c85dc80b70bb402d820f012a0f1c8fd803914bd00de2cc82ed040200dc01d81a1075723b401041a7878e068c04a820f07b20d4c165832f01be026414e83ab0f2a12e40d38499093a10c45208a531456291c3a8849500ba053470090531b3d10c62d08ac714ea28d4552849500ba10c224ecaab15aa29e457f8a51092a10c61358dc4885710ac5218ac4885710ac525859b149910ae2cf85a11581069e1e383d905962b3402d842b00720bb49cd81a701322a0a216c3d5264510ae17686b123f6037c1e381a30b3202541078a451fd6459495784308757068c04a820f065e0bb41d586b108564e6a1d5c20f093a02540d18a930b320cbc06f805b05da0eac15786750b22164c56588a48757083c04a81a3252a2a4c1e381a30b32023c1ec82cb065e2b3402d809900720ab414e8a8328f6007c2a18569085a0eac72643c7841e02540d182ed26be0f1c19786ad085613c42cc81a1006e00ec57c841e89e30cbc107809503461ab4176935f078e10ac94a8a930b3200e40c18af8885716640d68a931fce14ec2c88acb1fd50f1e06f877d0861092e3f2824a83470bb40d186ad078e1de436b43c781be068c2a28095041e0f641a982cb159a0a741e385d720a61df4176935f0d5a02643718ab503ee44a455c867714d6176c27890c70d061a1c2158881096e165c38e85610ba9)) (q (ReplayFast.packedGroup 6 0x41dc2cc83bb210941de82d8d63204a01f469d50678b3201f282dd025209b34ec1e791e2a05f01bc6765025a04a0f3c817806f19da0f3c7e2502f9f8a358a812c0752047019c6fb50138bc2361c85f500d937e3fac4e34ff180324cc27f5c395072611ac22f88cf259626f27e1c6a90acd3ee621b88ee9f4723ac4c0831b134d3e5e06280329ee72c9c9f5932a9ee300c401690c6876300c41d84c2faa024a5a616c2251d612ede24191b08cff14947ea460f8a0e19fa25ac4b5013612ea151c5611a8a15742b28547176e3574673840905464f9c6b342a3985e30b47a8806d1a1e042c8d08d7b0546207442093b91af24a746178c2d22a90a8e0858c2f073210cc064860e81170a8c04592f69ed70fb423884ff25c53cbe20294aa9e570fb49714ee78ef22952375c6eb1b912d465a88b550e962d1274bc39721c515062c985950a821cdc20d86489ce74d240504e4f8ad608e42b34e4d81ca006c1094e298be21872711d02b109e0fa428a86ff0666447a710c6190eea1c6a70fc40d20ed387637386a10ec21c5a70cc4b32279385e1788289204d36a63be82e917ab0a04a1f4bd38dda1c725dfce690a1e399a5d7c9650ea6258a5ccc1f5008a3e2417681b0971750040f34089805a0222418d2db106110a6214843c95f70b9416d8afa816302c405784f697030b8c0f1923905b12a860858ef2911f223c30f46d785ea1b5a50ac14d00ba3672228c0b908a105065d78b9917a628545ea8bbf15420c3418f8b8b17021bb43568bd10ef605025dfcbd317322ebc50a8bd5095e2f443bd8ff8942b0c9c1908aa1170202546d48a14975f2f4c70c8b81177e385c5df846501322eba70ccb99177e2f4c18f8e191541386e2598b0a9c3311ac2328a15012e2eba70bc46b142936a604d8da89bb7101c9e84da988d22eba6bfc6910d9d0cf6136833d06dd33be1788283070133460b3909099470bc4141837e99334db445387dd03cd31be174837e98c30d4413c837e98b32c5c5074c47921a245c23188c2987302a49784b9185d20e02061c0c3006d2e3e2e083ba83a3190c0e8864896db15a432c90b696b7150c2c98397004119b62f5864f0c85155e28c94d68aab15543368556957708541064611957618425abc47701e60894a3184a094db29b41d046f58a921bd2598d1a10cb62cc259ac0671b112cce0278b5896634a8c9134af983ba4c72572c6fb20712b2e329924a958b0af415c8142958305a49ad4abb95762ccc3a28b3095771d343a48b568c232d6c59a875316b1183e8d78f5107f2021c8bb84bc853711fc1eb91888477143c9d84197847636941e7829b032e183c560429b879e365c55d8cd700ae18446cb823b1b4a043c6cc801f1f4e208427a829b1b4e2b2c562837e95970d3c1a89068958b043c00c902e957f0dfc848902c957b0f7400f87c3869e10961a88212847708ec66b810f1b3a10942a38abd0f86069c14380751b2d1f0e55e85470476335c0878d99003e30ec61c8acd0c320e14144807d03661f0a55ec5470476335c0878d9907ba0f3c61d8c390c421874566838500fa08e43e1c54d1b2910966ce8d990476335c1f8802507ba0f3c1cb83d5187630e41ce88230f5610943e1862122ea085458380508f87366411d8cd70726366c1cb81a300fa19743298da70b1e1f0a212cd990476335c1f88025073a207442088210f2e0e4c6cd8d9d08062af421286170842068c03e8abf0cbe194c6d48da70ea2433a55ec3931b36100c6cc823b19ae0fc41cb8395187630e456686a91b521a2c386923d1b3d109611d8cd71b3a043c1ee83cf00320e4c31180751b2e10c414180410b320eea11dc23527ed043e6ce8abd1b2e08ec6cc84251b2a009c1f2839d103a210408783931b360e5c00f8acb045e45e48598c031b4e47a466b807d0b3215cc9798ac513cd2b2e1e7819723c6335a55ec23b1b3210946ca802707ca043c1e7807519ae09cc1388057254a08d46d28321258d08ee6cc84251b2a043c2a7854d1b4a368c11d865b0cba36a41b48d96847710946ca8d990a9e36942a68547021e0f741e78c3b1872188430e8acd1b520da46cb807d0476335a4a3c0190081109621289471b2e08c455d8cd6928f08e411b819719ad109621285471b32043c9fb8cd707e200941ce881d10822af44a38d971b3a065c1498ac58726366c201865f0c2610846d48755157d2af62a38d9907e200941ce88230f5600740d681f11b2e087449f8051007603a404e4947843a09cc48d4425821e109466b823127ed109600f8425042a08749ac8d96884b2af421283dd079e007c5628239231606da212c3dd079e30ec61c8abd128e10946cb83691b522b349a34947987230ec6d1894704722b166cb8ac506d236a24a3c3dd079e0e5c00f83950726251c0d9919b0c4a40247eb89490b36253a562cc3b18722b3411981a6957b065c55e4abb80ea36720cbc4011b31043e55d8cd7021e36940cb860f157b068c6ce4abb821e065c4cb89a31576267c118930e9577043c6d281971b32153c308c2311b29183e55d8d98832f043c6d283cf158a24f2087c3dd07b60f3c00f83d5187630e4308893d021e365c10e8cd7032e085c5668d9528260844309860f0dda3fbc0db410f8c220f741e78abd23b6043a55ec61107ba0f3c1cb801f072a30ec61c8abd1b461974310855f247e) (q (ReplayFast.packedGroup 6 0x4c76184897aa62709dc46a8abd22224c4c98e89330b9e26da98ec74d126e173c4dd531387ba0f3c31092db13f1444655e926d04ee184c888926d0c3623542af83dd072e007c1ca930b9fb6084255ecabd11aa248c4d192f38b9e265a944c619134528c63558a30a4db2af446a8277251249b4972d11d0b9e442a96bca010e9227fa944cabd11aa09dc8a6893122eb172c49249c3957a23548ba892307ba007c10682131386186449849c384ee270c7ba89310c9e4a2238cc6bf07ba0f3c1cb83d50dda3df438c517591aa0f741cb801f07aa52c410992d70d7e17342e3926d22ea1bb438c52d787ba007c109820d157a235413b92d711023dd4944864f134522064d289a91102268a96bc8d507ba007c106827725ae4b6c50089f90e9218644ff52db8ea61d34501861913f94b5e1ee801f04260f547ba92890c9e191c957c5bd13693f661b08fd8a54309dc4d389a50e8a1d444d48a5d133949b61ee83cf0b9a171c30e526b80ba36fa85dc36906d6398a55ecca107ba007c85d82f1157949961a78b1ea177328445580192175492e22d8998a4731d4c3aa89e09b531bb47f74cab88b6266a55ed43f0daa0e0246ac2651e3e3284770806f1bb122ae55e83808dab0d3c10942659942166465586d511aa22ac30c86131b520e5c00f839313e627ac4a7858f201218e449981b312c6063c1328ea69b531b5445586130c322874655859919420f741e78397003e0f541c992390b4236a436086e71efa3fbc0db924b24c718dc2c7524b879e46c44a44da98c26186413b92630e9a492c932892f1b5210b43344da985e2007c6d481b7288549961cb83930b263ef615d8fbca4c70e5c1c989f7201224da925c397072626848048922a473184c13b83970726279c2c785930c6e0aec16389ef07021d344cf48ab8daa0e4c2cc83971956235491c924b0b1e18e42c981d7003e0064455524b872627cc2d089e7171e26ca91cc8d50daa32ac2cc827724721b2c4f95239872e0e4c2c783970726402431b8933126a1d1449b48d58b320e5c1c988d50b260aec36d49c3926a1d2449b48d58b32225436a8cab12ee235430c86a112923b9c18e89a091ab1664655827713ea23544fb8749162e268246accab13ea166465088d5267a268246ac277072a0e4c3aa89dd0e6a4de446a89c308ba2744902c4dd089d1b562cc8cab072e0e4c4f8859305761b54902521f82da00f290ac1ab040145ae8b589f8995732ac2cc83dd079e4fb490a521d8b3a24c290accab240b27e43658276a3671b043739098a31726942cd899e995746cc2cc839323160eec65551c993720c844b651c3aa0a3ffc2164cab995626c28c5d363236616641c991c30b3a462a8e1c599003224b42cd932f126546ce6508617233546c602b8a7f94fe34ac10b8d18a3370f3c02b92a6a31f26dc4dc8745137532be5d7895699530e4c77285731db1328600f8ca1195209fc8bc4ca9994232bc3098617195209dc8b2918f0632466c8d7893d0ea625428d7c397072a46c44c989a7063a1d344be91af140546c61cb839506560c943a2896b130226a48d7c6b11fb5466e8cd894ea29b453449a519b93fe0c944d2518f803e0a048bc5165872e007c828911f8d4615aa657c39319520e5c8b2858f223e32bc1dd89b2a23f3c7c8f4911f1a8932be1ee83cf195e08bc3124caf995232841ee801f07261864106827f195e462e1dd89b0995f0e4c2ce83bb124932ae2cd89b69943098c15083cf1952459411792f319420f54a094ca187260e5c2c78ca1195651346575189803e225463181b0a2d7167c498500387ba0f3c311827922391b561ee83cf20061b54351861ca2cb32a4329839322b70eec4da515580d23772896d12d13e945364918753126544b64f987531341447e0348dd8a217265c4db8753137132a632e827707ba0f6c1ea910b057e0b2c35f86c117ae32bc4fe89f90e461d2c3a68ca913be268c8328165070544764fd89f90ea6268a889d11313bd442e32e83dd079e442c901511393f61d444fc510b84c60a84885511193fa1d344fc510f92e61d3c4bf510ba216443a28cc5191339443e1ee801f045e0842885c65d079e0e5437690071d4943a64fe874913f5438e4db845f1359437600c803ea1a30f6c1ea933f09ed41de01e805d0c9624526abc1c90b2d09de6ab8277212241da864c6ad036942462c8908f80d201b468a50779aae09dc6b18e9300ca164282dc2fd2755355e1e78057045a355c13b8e931a7601ac6fb504da3d20e12812c96b062a26026abcd5720990c6618c830b061e254218cc93d0632269a188cf33127a0c444b54f3386160c2449c4d5784ee01dc037819684ef09dc6ab905b1a95355e13b8ddf00d23c9213bd0251a760f3c8f183931e66355c8488d7b20ee0f948128d3b003e00649d981f119da34a4015854d228e452c13b8d7d071227a414290b29e67424483b90251a7600641c98025211e4ecc79981d703e201a41f28e151bd64c746de508fa12240941508d3b08020f541ee865317ae0e5c00c839327664554804908e84ef409469d90911af60e4c6ab8819104a43246be865304ed432698b8cec84ef33b440c88250726355c61b90911af640941508d3b07ba00641ea9317097e35f42b886472766455413b5091a04a34ec00c81fd1ed9423e323827784ee4bca83bc3930032) (ReplayFast.packedGroup 6 0xaf4863845d11e112f613b83db079e007447e84bd0ea623ec526917f01391b5e0f382770e363ca447e469d91aa2bf434e816502d600741ed80e10dae3dd400e83db01c20f3c02a88f9122a263c0698cf51b0a0c5c033805d129a38b413c89608daf2bf434e816d11aa079c1ca83930dae1c6c29284ab089e271446b907188ba274a36bcafd0d3a23540f382770dae05ac1e783db097a294c3cec9f913fa1d144fd469d8d3a23540f3879d04ed1a7657e810b15fa23540f38277003a277c34e809d014641c452686ab0e2e1b9c90e469d95fa1a7400c801d05d2030c89a9198a43b27f4909c74b13f141c613b801d013a028c0b68a4d22252bf61ee801f15fa08341c2801904fa0d448384afd870a1a742cc822d15f9432600f86a9219146c600c803ca35f007c859519b87ba0f541a89478a27b43442995111820604141c1934d069e4f0a75ec3510419235646a8d4711aa1a7475e8384a0ef18f43334ebd8b322bf62188afc9a8f0f3c02b8a7f850e0e1246ac8d514fe0bd414388aa91ab0f7400f88d514fe007c17a83dd287e083253fca7f07ba007c46a919b14ff0a1c0f38a7f0e362c667e592a694ff0a1c34e81e704ee0f741e7801f0cce29fc13283551ffe18f45c88b191943015407f8c959eea084a58cc3dd072e007c1ca823f25a6084c2b18fda94ff0f3c0b58055254d28b62718fe490df0f7400f82108d3b0f7400f869d10de270e14388d585020832440c3970726498a437c1e70cd61a7634e886f045a220234ec86f110209e414181e704ee235434e89fb0e024c346a3469d87ba0e5c1ea83930d3a27c42c786490dce387438b86a90aa92356437888104f22584141801920ee3762440c86f03ce0f741e78397003e0e4c02b894d216608342c7827d13e21a7479882291a8921be1c292a703ce09dc7e5879d8e361b5e79489fa8d3b48748b589e90d4629522afc9e90c0227ea2aacb1913d1079e0f388d48617075c17cc01907264eca154c1670079099613282a913ca1d144f142a98e961d44501426593fe28043a389e083cf32841858fbd055209943278a1d07ba007c0f3861705f20f741ed839505960d541a786f9200d0be6130820c83cf0aa41ee83cf0c4a079c11a929885530994327830b19420f7400f86191f7a41b4106426586160f741e782650c3a157c36b83dd079e099430e855f0ac20c2c65082f904ee444c1c282af02da0aa22a8c46913890be61858ca105e60ba4154c2772226007480d809c84cb0be40eb8ca1079e09944e191b112990996185935d19420c2c7de82f903ae186c13285fd072e0f541c985d50aa2165c9098351287e2e4416a897913d2064434e855510de1e74154455185f2075c30d9229061632841ee83cf072e0f5400e83550dce2e441c082b705e63df489e80a086170f3c2a88ca1061624f417c81d71102270c53f89a304ee0f7400f8211145a18945488b3e945b0e5c1ca85bf0c26157c4d289a71fb628b24e1c01f2715220618582f903ce154449e89a303ae099413b83dd003e085c7589051036608444d2861305fa46ba2a8c9c31d7a44449a4921f061609dc4d389a50ea2267434782f905ca1adc64a899f1102447413285fd040a18e41af863d1302268439f92a1052e06fc29b84dd120e15444cd834510d602b415a521f8616079c90f82f8a2230c2c0f382f92222487e1358956a223270c0d783dd1d7a0f3c30e86390616270c0d7899f05f209940c585fd0aaa268443787e122fe269417292588c730e5c1c9863918053af6185928893870c2c944830b12d60be40eb827707ba0f3c00f8ebd036a270c30b93ed22393af618589a705f20b5c0f382650bfa0f741e78c95133e18740c88eb10aaa193c18a886f1d7a26043f0820503c6090c4ab4c9585f2075c13b83970032185c88e86a325720ac69c485c50085079e650921f192a4c4a0f0c1e70562078264ad21f19420c2c17c8c952512267c0eb801f036624f40c78ea6992f52140c6818f12e932566508c95192e0e141ea83cf072e0f747be827711560bd41749110a43f328464b8c9504ca3b841ee801f072a401c90f861b247d487e65082651dc2157c185827707ba0e5c00f8395157a487c99885bf0c2e4c2c8c7533184ee0c2c1328ca11dc22af44da921f9942099477082770b8a170488982f903ae32841c28019243d2af64cb933d0b8a4472185c265194209dc1b1830b157a3b84998933d223a17144da533d8b8216fc88553318616328455e9313834e3b6c11a92dbaa7634aa965d2cb14061d3c4f152cb8eaa1d244f252498eaa1d5c4ff5239a47227fc3ab89e2957b09cc17c471986d23b82185cca104ee2af438c829d0d5a492484c86e70dda49b418589910e9a2652936d26d129e18644fc526d8e9a4b6c4a9524986d2325a38ccca104ee1c6455e8ca104ee0f741e7839707aa42ec1b48c971efa444676e83950a222bfc1ca801d0726028405192cb02d227848068f9588b6273255ec3dd079e0e5c1ca83d5003a1afc3508f9522fe40a415b8f7d087a02824e1c01f0ac206d2310c62112551c661b48c948c431d3c4988bc1126d0be69368621157a3e548bf82b705f2247c38c83091241188655e926d1386235413b83dd079e0e5c1ca839322224c4c5e0864106be18842ea9249040a4a04991875713be13744e9845b265f28c44e253239322)))) (q (q (ReplayFast.packedGroup 6 0x48e42978abd1eea02fc13b80eb18da1d4c1584c6d861a264a55ec3db003a039451680e08a5f4b5c3a9874d140503ae2978abd03ce043405f869d04ee1c6c14e86ad2366007407483db01ca40f44d4874b133a12ac04f80e9079e01540648c6d1a0a03ac67a503d853a1ab48d9874d061a265255ec0bf01d21a7413b801d0726028c04e86ab0be62af42558f1726de3fce36086e71f93287484c4f179336117c4ce4abd817e03a400e80a30e331aac1ca843c8a5f02fc34e89a50a5e1b5e18f897a8a5f02fc34e89a503ce0434158c30d13210436356903c817f1a7413b83dd079e007c36b852f157a043415880bf0e323c5c25784b326de1b043738fc913c24d7c50e8bc1213243240f990ba9f9309dc34e86d70a5e2af408682b1017e1c6478b84af26de1b9c360875713be287484c90c90b9e26ba78bc01f223a4b9499e81b48e3302fc1588abd03ce0e5c38c85670d523c5c4bd832113fd3c5e0f3827705621a7438c83970ace1aa488e932b157a3f242a3810d07261d4c3a692891392280c10a81ab110218148a6912d1106167c4128f171bb2116c5bc4719817e0ac40868abd0a5e1b5c34e81e704ee007c0da81b7246a3fcc3ab839707264024257931313be2774142859b0e3148d605f810d003e06dc0da82b1157a14bc36b827707ba0f3c93184af09664dbc4f086e726be543414290bba17648d464a5263821a02fc00f81b5056206dc34e81e704ee3fce88e82850cd502fe0f3827726561c0405f4685872e322205fc2770562079c36b852f157a1ad4342810d24d602fc11590ba8d0b079c13b82b10dae14bc55e86b5265604340d681a925121d4c4f58601129d0ac608681e7003e1a141588bafa93e2bf61cb86a30b7e159a158cabd0a5e1b5c0f38277056212bc70e87168563043455e917f26b20ac2342d363268d04360869349021a2af429786d70d3a079c13b83dd003e1a143a9874d0d6a44749318baf14051ad635a82768d0b043455e852f0dae079c13b86850d6b12bc3568ff326dd1a1613b81e70d3a2af4086852f0dae02548d8911d265627fc0eb93310216180485d8285129d04360f382770d0a043499586b50e0227fa35ac68515fa151c08686d70a5e09dc55e9239095a1ad41cb83950ea61d344be8a031fb60c244c9410d8d0a2af429786d704ee12bc086938f93be4d7e3ab89f8821b09dc55e86850dae14bc25784b315fa079c9c5875712f64e3c0c8819326be253c142823f021a42ea9c7d36f079e0dac1848e53132248d47ba538b937e2784234845b11a64cfc4e6538586b6084a9b7d36f13ca1d344f0536f8eae1d3c500535f92561d5c499534592561d3c49b471793fa1d3c4ef4685a68a1a8436b852f095e2af40f3827726be1a1438b535f8d421afc84c8e1d0dda443c184898926b71d3c4ca5345a68a26e492489faa68b2af49a2935903ae00649248040a6b30c844bc5345a68a24c49a3cb1113694d169b1921da492249257ecabd0a5e1b5c34e81e704ee4c3c57e9331243a4c2c4f45331a23a453499889ed0ea627aa998c5c307114c3e1cb84af261e51c4989c9db0eae27aa987d21d13b61d3c70e89ee95fb2af413b8afd13da1d4c4f489eb261726c4924c3931fc3172c1dd4afd83ae1a740f382770032487488e930f00812af634e81e704ee0e5c7f08afd0ada0e243548abc95fb14bc36b869d24922bf44d384af096626744cc930b12463f5c986530b8d3a267c34e86d70a5e2bf44d384b3133212bc4ce930d1fc21a7457e89a70dae14bc257899d261625ac0c8924903ce0f7400f86a10e2e1bb44c08311042609ec11f8ea7021a394c03b8eb8a6171a740f382770d5a4d2438b89a50dce1d2c4d452498d3a268a7f0c69d03ce09dc7f088d5134d3f86924852f0dae1a7425784b3133a26644d1869d003e4c2c23289a51fc25092985c69d26164c3623289a4a617172c4cb52498a5e1b5c34e81e704ee0e5c92484af0d521c5c4ce85670dce26a43a589a30b7e2692924c69d134e2bf60f3827711ab1c04995452f8a5e1a7457e88d5134d487e902899a8a5f09dc0f38f290a5d48161ca8393240914be46a921f0a5e1b5a05fd24913c605a405f88daa51309dc4ff874d14061a7488e83dd003e2eba935c27713fe1d34501869d072e007c1ca81b303621ac47ed8319132514be13b89ff0e9a280c34e911d07ba007c2978baf975e083283bc6b10ad92ebe1ee801f2a1a1bcc108452f84ee27fc3a68a030d3a447483b82850a5e0d7c31e8c428a5f09dc34e911d20ee0a144ff874d140649244f18baf0a5e057c48c826d24d514be34e810f1232138c297507784ee27fc3a68a032492278c34e911d03ce02fc46d816920ee2ebc087891906c202bc2718142a0ef09ec83b40bf817e46c2931d11d012a46c41e78285047e3f1485d521f91aa0ac490f82fb0db626e491fc5cb13f5487e1ca921f24531a9421e521f803a39ca90ec39724390ac60f383970032487c63186a30562159a90fc01f22fe06d458889b8a43b1a8c2b648d583ce1c6a36bc8d50dad2bf60f38f2904ed043e0a5805d021d235634e88eb04ee0f6c00e84bd11aa23ec3ab874d11e623fc3608f790dce287407090991eea1ab4474830911cd235634e88eb097a079c13b88d511e61d3c70e88fe91ab1a7447584bd2002230425588ef07b60f3c1ca83932976) (q (ReplayFast.packedGroup 6 0x58448383450bea0c621a2c34501520a5c173911d04c61adc15a87dd09be0c6649182850631137e17386cb03c90946058812913523f9426e84de849f09dc25e87510252267405889a902d22af47ba824882c309dc25e8751028e02c40948161223a26a44ce824f0de63f948f68a2d2a1a130426e86290c6e241c657899b225a0d2405681c100ba04ac3e487e504a1177623188ca849f04a40b08277097a1d444ce824902d2232c13b875102522674058824f1351137e231899a849f118c90f424982523e8a0b0c277097a1d440b08249049e09948898355163e18f424acfbd04c1093e35b80b102ca05ac0b688df11fe23e447488c1068a137c24a829705ce02a4314863711ca23dc02e81c11872093c43c826704d6494c47188e111ea15162e1861703560e22124c0b107b600742d9824902ca05ac0708f7511fd092635b827704ca444c4b988f30de647b414a82db02ce0574a86863711a6243c8e1895d13ba02a4495805d06920704135824882c309dc25e875101d215141a785dd04ca058486245dd82da03a400e809d0b670d3c5c8454581620c6c4ca835517220cb44b444df82da00649b2449586aa05b400c863d04c2071401e41618726058424a88d308c6273225ec0b1025226945008355097a0ba41c08129134a12f4174829d016228041aa86c104ee137c0b5816722260a2488c44df825226940588a0104ee23ec2979113157a3dd418d8990897b04a44d2827712f612f42d9816b22260a1c195894e897b09dc09489a5016228044bd85dd2226006425e8fff007912f609489a5016228041aa90c2816304a413b8721097a09943ce80b10e8a269426f897b0a8a17760b585b3865a23ea2a2c3850a5f0f7400f89c289bf12f4094827701621d144d287210f3a09941ee801f05d2137c2a28ac90425137e17482770e8a0f7400f816b11f60c6c4c8834f13860e02058c277097a1c841328129134e27fc26f852f139202c423488da81630f6c1ea816d006e02c4299452f89be14bca0c809921b916b61ee83db05960d3c2ee452f84ee1c8425e84df01321e7400c932689bf12f413b87210f3a137c29785cf231d14be13b84bd0e4250648c744df85f224d425e89ff12fa1a5416d8129134e09dc390879d0b32137c4f68191231e16d44fa853724b21f5c3ec887110b22abc436855312ca18a42fe82810ccd137e25e82770e421e742e0918e897b09dc25684bd09be0bbc4e2917f0b5a25f434f8b172836166429789b88b5b09dc25e84df05de271434c84ad162e506c2cc89b50a5f2c442dc827713f61ae436f897913d224c44f88295032214dc0df852f267e274c211879f10d21c042a9452f92f22e0446b44df93f61d1c4ef44bd895a402c4dc85bf261612b480582770e8e12f44d782ef135512f613b8747095a0bd435c8395072626bc58b85990b6617344d98925037e45fc4b6829505ae064425e89ad218e4cfc26f80a7119a242416c834d0fd912f60c882d7037e09dc3a389af097a1f8422e81df119a098c3ca44bd90f22abc5ea8958895b04a44d18269a492265a094c27702521c843a4852f21d249244dc412986c609dc0948a03095a44744ff84bd13da09a42cc859b110244b2134c129140609dc256923906c627fc17084bd13da442c90289d7223a0e4c34e863d0b5a32bc43c87e108c6116c1dd88db1392173c04c914d12fa0644134469d8252280c13b84ad247227fc90289d723da264c231845b11b6272404c830912f916b688e86290c7a18dc657912d0382205a25ec363095a12f42d645ab8b5622022fad11d037e06f48968639195d16b68858276897b12b413b8363223a0e4c5c744ad825212b42df89fa895b04a425e89fa85df007452694cf095a0bbc04e44bd825212f42e589b8897b04a450184bd13ea22544dc8b1112fa27b400f8935036a28ba25ec5b311010cfe2e59378825309dc3aa833f02524b2c34e950d0de60c3c4c44129867e0c9c09484bd0b5a1f2c924863913764814a8686730dba1bcc9c4901f124a26ac4d888cd135a260c4d982dd037e1a6405586bd08460a5c19d92ce8b5b09dc35193890b7e43a44e288d7240a41c219fc327025209dc19f86a5097a1d4c2d690e9249226ea2d6c3dd07aa0e4c9028a2d14ba0ac436e85f50fce16b42df86468beb0f547f892490b7217d23f3c629136a24944d589b1135a260c31b869908460a5c54089b28ea72c444dd82b10ce6407c4da46a584ee1d54352433f825209dc3aa833f0d4b4b2c34e93630fce1a944ed85bf8ea616fa3f3c2770d3a172c4d746a58a8e24ac00f8895110206d44b98a2f13b90cfe19f87e6897b0e5435284ad097a10f22dfcc630b7e45923f3c1290f9745fc9ac433f864e04a492488ed0252492419f87168ea7185c57e44ad872a12b4914471786c625640878908867f04a492480192a05092e1cb83931366401449241638f961f9a094c2770ea60d8c88e92390a5e058c48b833f061e26443798fe506b6543426084dd0e7632bc4ea86290c6e02b489681c108a6034438b814702521f24136824a8e2f0d8c087416384ee14bc91c8753145a0c3c4c8413f86c2058c09f42b186c24dca075c717134502fe15880eb017e03a400e80a3149a027234ec9fb0eaa277a158d17f01d5079e9b78e4a81d71a74158827701d6269c0f388d4856302fc074827701d6) (ReplayFast.packedGroup 6 0x9e6504848d1be201cc673413f814e0acc13c81ab027d09e61ee83cf0c4609e2159c1fd014d09e60f88388837b0e5c34686970d1e15b44f540a7a362029c069868506fa176417c86610b321d0c1ed83d5267e0acc3c2876d09da131c21889e5139a243c1a684cd26a222dc3ed80d30f0a098c0f0818b269225cc16b832b03ca25140de827912b910c62188914898f02bc5554431829a065c02e8431079e274c4b084c704f2015c68642b3814e034c17c866105664cfc4ef89d308be27e2159d33f0d0a176405380d305f219842cc874304c61dcc4fc89fd0d660b94347936b0dbe02bc44f88a72a1222c43ee84c103ca0acc39346b79402276422d89ca8d67034c3a189d313f227f448a868f26d61b7c1a684cd2972227a352c3210d3f0c3c4b44685814e034c17c8661052217642cc874304c60e5c1c986850f1619044d189f913e20b74347936b037e3fea342c263014e034c17c866105260a44342876b0d7e0a841cb83950da21a2c1ee83db15bd1a161cb80a701a60be436883950cc21e3c7ed869f072e029c06982f90da20e547ed898100323e8c18a868512d51a7e00c830f06420c9c4b488e90d0b29c49a445d985f2029c0698661126116ae48f8321124512e63838d40868711c408d9140852f3c6c0348dd485030e5c88f413f845e0e22053c397072624d414089ed052e0d0c0538eb10b3a27d44fd858f0cb204fa053c343050227b405389ff126a06449a5897c8687029c4ff923f128d0a5e86d8281814e27fc1ee83cf072e1a8c14082971c9e159c8ed9188852f0a0405389ff003217147c14281814e27fc3518397003215ac2e28040814f24d425c80a7050225940de89fb0e86098c1cb83930cb2197c33093030ace0e244fa868d0316167c5c9936a8503029c25c801f13f6197c13d86610d0a06c41c440a789721b1c1cb839504ee04a405889a714060d54053828104f2444c8018951052e4e7c3588bcb1fb623f418b8992852f0f741cb8efd0bae3f1c35789d708b62722053c129134e02c450183550d8212e449a82e50d6e098c1cb801f0032259409f81bd23da1cec4c98673052e0d0c4fd85d9050e16ac0c5939f03aa27d4a36859f014e1fd4a7244b987ba007c25c869f027e02c450191ed04251a7e49a84b912ca06f44f685a10d3d12e649a84b9037e27d431c89fa897327b449a86c70b4212e434fc74326da229c3ee82e504c6079225cc9ed126a0e5c00f8393025202c44d38a03050209e432085d512a206cc25c469d87be4102162c6e9294d081e16282068b5b0d542d6469988ca3faa31ec0831f2d08ee1f3823a8c2f4aa41504601804a505201cc747007117d61f795388ab31dfc2ac45dd8d423b9a01ac419006914fe1aa944681a71bec06944e187d2138226fc3f321f912f623892ea895b009c7cf447987da49a21c3c3e92959081e15e820687030fbc906434987f254821a2c3f92a3d0cfe07690ac86330fcca7142fb8a7e405217ac2330f890b6e6398cc484cb104423c424987de4f1a0d3cc8b18e104fe0698129134e04fc06989fa82c30e5c1c98eb4827f0a2406fc65705f1034e124827705b6034c1328161063209240b0827705b6034c88982651c2e46c2069c24902c2034c09f82f30a66069c143902701be0d4c86841a781a609240b0813f05ea0e4c1dd8d470b322e3c05880bf034e0bec18cc35525990bee4f789530c020bec94d413f81a60bd400c8393264e0eea069c319016227f41a288d7240a274c0b0833f08b6271404b8abd027e245447c839707aa0e4c0a4819714d201740698961131e19047d891ec868b0c6405889fd240a502a19fc249016227f41aa8161070e0bcc23188d686330b6c4fc42fb80fa2b8a17ac9b505b609240b08277128e385c8c742db84920bd40b080b107060d541a7917f12fe0c544ca42b5992e24b448f819312350aa64e2846711ad0a560de81bf12bd09262568277025205844d28751133a0924299424f824229a2124c12904ee26943a8899d049e25ac16d8295016226a426e84e31336241c154898104921772154c0ad0252269435b8277223a02c44d48397072a1bcc7ed91ed2a1a18a431b8caf225a0d240e082b510ee494c22d899f0d5e2662124c129016226a413b89a50ea2267426e899b0492025c925424985fa0922128c0992495093e1ca8397016204a44d482511fb645fc4d282770ea22674127824884a304a40b0917f134a09dc3a8899d049e0f6c1e786b3169d093e09480b11352026c4cc89a5240a32aa0b0c12902c2093c128899d13460aa4158c2fb132e172c36d42a99346232c154846713310aa619f899684a302c4094824f13520584902899b05520bbc4cc816904a10aa60b082ef003a45fc051425188ba232a127c1610162093c1608355069e16b44ca86a7062a25fa127c24f02c20bd41c0424f816214bc4fe837102c20bd41278a1b1515093e1ee91af04f22c74058852f13fa0f6c00f8019003a3dd47f291ed026242cc070828305510586127827702c2444c3ce816b157a3dd447c831b131d05860b0852f049f058413b84bd0ea21adc0588129072e44744d4899d049e232c173825113020a5c18c92a102be0d8427182b10c5218f431b86570ca62af40a28673195e44b42b380a7068607044cf82b510ee494a18cc129097a09dc3a8899d049e232c1288981223a))) (q (ReplayFast.packedGroup 6 0x258436f89f1038218b42a888b710ea27e492989e8853301b47384165816227ec0b080b10f12029c0b282c10b5a0d3c358898f062a25e20b2c74305e20a644b3837f07b60f3c1ca801d0726149c294816b02ca113c02a88e501c2240c4ad84cd16190a661ea83dd0c921c5c4f889f913fa070436f862d0696154414c88b70b8e05b40b288d70f3224522e3c2f106fd0a062e3828082c3058400f83dd2709058605883dd07aa058432381c9072e0e4c957859282c305843a08b1e8e5701ac0338d0882c3050406981610e56029c17883dd003e084c229922b06fd05761e787511df637d4035806700ba3a446b0815d12291d461e787511b9a01dc03a81971f8a33aa3a8c3cf00de01b402e80691ce2245469c815d82ba015238bc3970726355a0b0c0b102c2268a26ec6c1003200741c983bb0eaa07fc01d84e309ba02f20b0c75101621b440b0814101a6029c3a9871702aa235c01d89b48e2f0f3c73381a31a0601541ee8397003e0f541c982130de61d0406d86470e2e07242de85928ea7043c05886d1014e0f7400f872f0ea6398c7388e670346340c106909522e608547288c111cdd1d4e0aa815102b21d4c3aa89ae8ea71dac27184dd1186245c48688df012e116c485475181621b440b080a70726255c3a98e65029605643b987508ea7255c05886d102c2050406980a70eda1d4a3b9c90309c625723b6c9590eaa1dac26e896312b6118c01d88c88eab02c41c987930ba20eea3a9c39507261d447358445089e256a3a8c1550296232497f89028da3258413689a282c302c40a080d30e42029c1ca83930da2058427c876b0a4e14a49fe844f0ea61d54953876d00d234cc949953d08e21d423b6ccdb1b8e371464f8471088a4e8c40c475587ba0f3c00f8ca08ea70e4c1ca844f079e370477680691a5a015462f816902be38bc0908c4682c3029c05883d50282034c36886c107ba0f3c1c9879302c2191c3a98dc100d23f1469647538162034c3c9816113e2029c1ee83cf0ea60a0430e87550ae632a49fd8f0c8eab0f3c6e480691f8a34d23a9c2a10ba228e2368c0d307ba0e5c00f839507aa370c3a9879302c2191c77d86d11fb6084a368c3931dd21b4477b83bb10011d4e1c98ee900563b6c069839509f2149c294844f1dea3bcc222952509261d464ad805d228105064fd80b1828202c44dc4749933a2574087890e88c34034230846908ce2782230c8d30d3223620adc46111a2056c46744618e92056c23089be8e93273423389bc86731d2419c89cd08d627523a4c8d311b2117c468474787b60e541ea8393089e431c05c84f288af0e541c980b908ad1cee50084c513c11af634d868f12f50ce6231846113c1056e22e845911a502c605883930776056a125c3cf2642083a0adc0b10672075c053824b02b618a4316866512b2071486e8f8f0bb3098417bc3571109056e00c803f0672176405383970726401405889970e420f741e783d505ee1af439d864d12b2373477d805d00da01a44848e7102b634e239dc2f728860c844b681a9064a24fa35ec27104da24fc4ac94430352472235cc06b1ba517660a086b906a20bc42ec46b98282006405380b106721c84178803f072e0e4c80281d707ba0f5432686650d723e3c06987830dbe1d0c50e824b136e25640e0862d0aa222dc43a9253136217642b285ac8d73050417882c70bb3029c00c85cda10a0dfa2e1c3cf19a201522a8c62d24a90ce6058839306720eec4dd433981620e4c1dd80d30ede1da400c803f072626dc4d78465135617cc87141418162506209fc13f02aa055c4ce413f9196056446940b1827e1544069865501620d3c2e782f1014e310c0a080d30cb6006419c84239f0608fa19cc34f06fe0f3c00c85c300a902c62e789b90b9e04fc43780b10cb6029c19c898300320c6c18a84230b87059c01f4423879e015447381a9047d0ce609f82f1014e0f7400f842506fd02c609f80d301623ffc501414187ba007c55d893e827f029c0948655027e0f7400f91b8827f04fc97980a704da05020dec9ff1afe27b20a0c1290caa173c4dc8959038a09841ab830f130504fe09f92f303ee04a432a865b0e86170c2e685cf0b32075c053824b137226dc4d886bb037a0b8429b86cf113e22a440a833902b2052c0a88155135e242447688cd0ede025c34f85d9028226ac03689ad0dbe108c620879e8d3f3b6c2a78ef886730b8434f833d0672310c4ac46b38612263234fc2e106de204c45186cf0d1e1a444f6468d9fee0dba342c3931db2153c77745d9872a0e4c7a0413f8b9e04fc4cb455f9b5e01bc75f413f8aa207dc094865b0e8617342e780a7136e17340de859905c21b3c45488150642173c09f895900320814993869f064e0c3c04a88e88aa3173c4dc413f84da0cf4755806d1b55029e09f80a708630a141ee801f24e504a609480d3134d0be606980b114050ace4f6899f064225d2140c3dd079e0e5c14086a303560aca09fc393072e029c09f8599201207c44f882f913f2166c4da89e9007615ac46b86af0aa10be605381f1003a26d401d93671ce50ace3118566827f029c0fe813e84fb0a0c13e820c827f0f741e7813f0c3a0be4218822d056510c605382f9027e27a411684311a8a37640348f1e886307c46c342f9827e0f741e7861d00ae0acc16bc55f12990ace6bb84011e61) (q (ReplayFast.packedGroup 6 0x2c400c803d267e00e40f1c92908be24aa06ec3930cb60eea01cc27305ca09440de868f02521d0c0588019007a010406980a705ae171c2cc85b50b824dac45387dd04de09ac01c89dd13b60c8492c819106a203744b9403982521d0c0de868f0b8e16649b588a70fba02c400c804101a617042da803d05ca09ac01c81bf05f2078a01cc1bd025200e44af42f9a67e117c34c89cf013206444b842d784a202c400c803d267e3c5a14ac45f133509460de868f0162006401e933f02521d0c02080d307261e1c3b78b8f077616642da829505ae0b949b588a70fba09cc4cd899f134249640c8825112d50b5e0de80b1084a248a14ac1bd0d1e04a43a180b1052a24bc4918937125a0b84367889f10e22abc192837e852b06f434781290e860b949b588a70fba07940df829513420c3c192898d040a25220dec1290e8602c400c804101a60e4c49a82d70f021e1c4ff89a707762e3c17282730b3216d427881bc85af02c400c803d0192278c0588129003200f406982d70ed227fc99f845f13ad0b5e4f182f9134e0564058893504e6029c1ed83d514060b5c3a384ed1cd50be609480d30ee21e0c18d89fe825302c400c803d014e04a417982f889331304262845712511096136827106ff247448d8205061e2482190c95d0f0e255a01cc74301a618e44d089490ee21e0c4fb89f30d1e4dac44f88b10072244c19092f5040a2632190c4c1098a115c4e8431b93c6117c3a389d685af130426584c51232115c4eb42b385d20f741e7801f055e08fc3398fc523fa31bc926842482bb057424c932a82bb15342a78f0a81a7034c05880a7079e006401e809902ba0acc94d809500a90ace0588019007a034c17682b282bb02c400c815d267e00f20aec3210162137416b80d32696006402085b9053a0c6c09484cd072e0e54353868b0dba16643a1815d07ba0f6c49889a313a627144f882dd08b206fc4ef81e50ed61f5c37c89fd040a22c42a88960864327140e0c9f908b6274a0d7c1af03810c6e06980b101860c6a17cd03505f10c6e06982e9014e0dfc16480370b590ace1ee83cf0c3a47ec31140c38032030c01e415d816224c44fd80b1017a09bc135894d12c20d44102898f02ba0c6c47c415d816202f405380190a59034e06989fb12f20c540ae826b0642263c102896082bb02c449840d38162029c00c80d3126a247c0ae832d062a15ea0aec0b10b56034e0ae89f90b8e029c0ae82b301a627ec35e859926d6229c3ee82e5016200640f285cd0b5e01022e6c1bf13e113c645389f50fba13c2069c743223a444c06982f906aa48144eb85cd08c6236a2e6c16d1f1915ee4708921069e14b6668803c869700948ce42b38b8e16640ae80b1014e0f741e78397003e00641c9861d036a175429685cd0af64b4c3a182b31d66190401e834b0bad190605380b123ea3ab4383893512fa27fc57d869517150ace1ee83cf0c3a029c058852d05664b4a2ebc78b0c8232522e8cec71f4d173605380b10a5a0f741e7861d00aa4b4a296c01f036a0f741e7861d0a5917260898cc28b8f0e4c0588019276516ae2d589348b8b258c4d2810f122d170e8b589f08b5b02c48d8457b84ee04a480d911282bb02c40ae84dd8d460064020803d0b8a15ba0aec0b1014e0f741e7801f0c3a06d40ae84dd047e14b616b82b51d651376053815d0162007c0da8019007a0acc7558dab00da032472842b3814e02c400c803d06960acc498819112f1057605883dd079e18740538019017a0574969803d06970f3c02a83dd003e33440d486d482bb02c400f81b507ba0f3c30e805705ae0ad476480751a4905061ee801907aa00741c981d116b6190a05ec93104e6268a058c0b102ba050405e834b12f20c541afc205131d05868048160869702f40a080b1064325341958978850316648ad41a986a2170a083c067184502f605e80b1020e06a20e0c39720ed06a61ee839705ae06b435885d6820f0a7405e85fd02ba029c1e780190352541c11f8fc51f76015404a803f020e0d4463741078282034c0ae80b10f161e4c1af84dd0a5902f6053814101620f741e780bd0c3a0a042bd832102ba034c3c584cd03820d7c06981070e52310a190c29d053e16b2083c39500320e4c80383bb250502f60e0815d038a029c08380bd0401041e2bd81c10282057405383cf05d616b41028057040624f41908938817b32fc2bd81c10282057405383cf069608fc02a8205020e02f49a485ad8d4a409205ec15d038a029c058814101a615ec266878b06be0b4c621872f003a0e5400c8393089e02f401d80950d4a265a083c0a702ba07041a58cbf01620504069857b099a00641ae933b0ba21e2c3c984dd079e08fc02a815f0a5a041c09e457b8382057405383cf05e20d442bd929b1f8a0dfa2bdc15d038a029c178820106a202c41ee83cf003218742e485cc840747cc10192c483830f3c05883dd038206ac3118057014e4a6a266c6bf0d821e2a1a5c3cf00ae4a6a0e0c3dd01620f3c30e80a726424a6a0b2c9f902c327c42cd89e882bb02c44fd80b102c227f4058816107aa0f74324871702ca0a040ae86d1079e187417c8743014e1b7c4b089f113d2070431685510a6e3b9478688b70a9215ea0aec3dd07aa19244fe8961014e27c4316815c82cb058417c80b107aa0f7432487170f1605944fd89fd0e86) (ReplayFast.packedGroup 6 0x1b1c0b342dd815e029c09f80970d8e078a16cc46103c7403499f81e285af00e435686a10d560074050900d267e078c125c9e108b227520f1c4651f2906f61ed83d50d8a418464084c511e102be05780390e32007404f4197a61a26620b3c0a702ce00e20c7c6910b361b3a0a4c0a7007209dc0a481679fe6079a0a4d0290071037635f86c103cd02be057801d00720f6c8c080e52752029c1cb8395267e052435682ed1fde2f4c34582af02ea006406e90850495052601c8719029200e438c80a702ce063c18f899908b2266a0c7c97108b225ba0b3c99d063e25ca0abc99b098a26a20a7c27304e205349408943098a254a0a6c18f126d02be06480ae829323c4477845911e502be057803b014e00e43f488eb11e6238413981590132398c38c8fb8815f007c00c801d01921fa41d540a787ba007c3e180af00322afc0de8039014e006400e83930192027401e936103ee0eea057c03902ce1dfc3be837306fa1de43b383cf014e015405780190292328c01e89df029a065c0a78b2d080201f430d8554829b00e40b3877d0efe277c0a9814c829f0f6c1ea8393138a27f447c85f302a613b44e984c51a190526131803902ce1dfc150837d0ece0f3c0538055015e0f6c1ea839302ae23cc4df89450d56013c0f1814f0292234c16b890e83c70e5c1ca8c15062e1a2c376898882af098c01c81670efa0a841be83cf014e015405781e311f1053605780a711de059c1be80390efe1d9c1ed83d50726055c0a688c111be0b5e2f984ed098d078e0a981e3009e25320f1c3dd072e007c1ca801d182a2714355868b23022cfa0b3c3dd003e270c0b3827705ae078c90989de85af098c150803905ae1aac8d989fc85af02bc29789c485831a848d941678a5e059a15ac03904a30e5451841e58e3200e20b3c0af0072034e1ca932e814f00e41ca801d02ce079413180d30542029c2578559209a0b645e592cd15fe0282053c1e504c6034c15080a702ce00e40578019137e12cc04b871b209a0b64816838281a7029c01c80af072a034a0f2c0a702ce00e40578395070a034e3bf8251137d029e0b38039015e034c05381e50709029e05380d3015e00e40f2c77d03c9029e01c8167056a098c15082d705b20b04053838285b30f741ed83cf072e0f54165834f06a63df49e142d781a600e405782d905ae0dcc1aa871b0966272a16cc2c1014d0b5e0698167007202bc1ca83830ece09444e540d380720e541288039015e0b5c069827685af02bc01c877d13890b26942821085830b2427c8167007202bc04b82c107ba007c75e92cc8593059c01c80af05920b5c04b89c485af059c8d882f11946318493242c98efa29fa15ac039072a3eec57f82b483cb27f43b381e4856b13e40b38039015e0ad4160c77920190ad60578d471389059e01c816702d60e549ae846104a31aac259843c83cb27144fe86e71c31034e3a5935d138d02be05781d70032034c0f28095007907960698433003a027c062c0c5006d034e219801d014600e41288433003a0284179816701a6192c1c182b506aa351c86881e481a71df406942b5803a10cc050816705e600e405783dd07b60f3c1cb83d5017e192c1c19111070a0b2c160835502223df486881e5050e063415a41e586aa0d441638251072e0e4c4b08915233627f44ef814d0b2e079474f8a14856b02bc0eb801f072606c42008cf11a3634043078d2084a310cc01c83db003a1dfc128816b095e15648268111213a4442128c4330072007415a8251013e0b2401b42b588660ace00e80a2831b075c00f81b1072e0ad4354856d0c2625e40c6894c84fb0b643f987dd03c109463bf801d17963eb40b6809e83530e5c1ca85c30aaa1b0c09486a91fb9050623488dd08b64cfc4ec4129872e0e4c0a0858e815f04a405781a907ba007c13e41e58c5a27c20f1d35d007106f600c908483530bc43a188aa815f00e41cb8395015e24dc36086e7037a24ac50e868b0d4206a20dec0af126e0d540948743003200f40b692cc815f24c40948743007206f4495921d12661c84057816d08d22312057c0390032007401e82f31582295c89e8353015e31fa0dec74b126624c48ba85dc83531194499418f8932132c4804129807209dc3be877f01a71de44ef846513f1030e56680b1a57e311460d80691935029e17891b0813309cc0ac8e68807302c400c804101a60e4c7f080d3016200640208393171e00e40588019007a4cfc4ea893303c606f409480d3003e27ac2ce80a7031606d404c80c3138e078422c87d713c221c445887870ede15f44d28a01088a4d3a053c1e30a6e02c401c89330b3a06f434b81bf003200f499f89d50d76034c020812901ba029c0d4825103221a140c7897b088a253c04c82b3138e269422c82dd13c207943b787d7140222c49a7425187263acc0f08ea9191a1f8422186fd0cdd06a605880391266034c00c80410252037401e80a704de09ac139894f12c626940d4823e818702c4053826b04e6258c4d28351018631ba0f1c03901a602c400c804102520c6c06e80a7003e24bc4f9878309ba172c4d089e7269609cc0ae81b5093900e606980b100320104094831b007a4cfc0de87430d1e094401c81e305f20b5a18dc3930b6a0eea17cc2e5037e167c51581e485af277422f89d083c709440588019007a4cfc0f1403984a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79a09fc6610615036e0688a1d0132029c01c80190726036c8d9843112464d1413b86612765036e06d80390d421aac0688099086224cc232892681b70344053899d01b604fc0a888f3012e00e49c587752051036e06880990072036c4b980eb0d561a849c540eb814e267450e8039072e0e548d989e5068203ac34581758dda0536184898881b7034450e8099014e00e435691b301b6197c32e8277112a079a06dc0d100721ab4053899d01321c6c50e91b313ca0d04131839707261d0c32c86610eea159c2c789e113b6036c4ee40eb933a098c1cb86c30d7e03744ee89e104ee0b8432f866106de159c40989db1146063a068c0a71346026406882630542030c13b80a7015e00e484186ed01d605340adc7470e32261c22c8984829b026406882630542030c13b80a7015e00e484186ed01d60c34184819311f104463a3871902b503ae053899d13120c244b9830d11e6025404d874702b5034606880390132098c15091b30d5a030c13b80af0dce2c2c1ed83d5003a03ac277933f014103ae075809904c60a8406182770072029c0ba80af0dce2c2c08880c902ed044601c8263054246cc35680a707b600749e180a125f203341ad88b30e8103ae01c809904c60a848d986ad018609dc05786e716160aca068c0d10072026413182a123661ab40618277015e1b9c5858761003a0acc94280a103c64c8a068c0390132098c15080c304ee029c05786e716161d840cb899c8187029c01c80eb05820442057c0a7007205d45664099814e030c4d18039029a029c0688277018605d40d58a1d159a08fc4c780a701a209dc061817500722b3404c80af0dda4a145e9908302ee43241ad81e91f0106fe053835f0da106de01c86ad12f106ae06180af0612277c0c9c979012a026c1544167a9263bca0a6c0a701a209dc061817500720f7400f81af05422b340a686ad02cd0536061894d063a25e20a4c09703c5036e170868d031d030e0618039013202bc05383dd003e036c04a82c902ed036e0f28099003a032405040c380720e5c00c8619047e052401c80af0c3208fc0c580c301a209dc3b187750132051c1ee801f01b643240da8bd30e3a084c36e8639013605344f589f3140224cc0df859d068209cc7f1414d85c2064c0db81ab114e05343ee89f724b224da0dbc465138106ae9b6818f125d05361a0889f115222c440a872706de09cc0a6419385c224ac4ed85a104e6326206dc0390186034413b87630eea0e5c1c990052502036c4f089e513b625cc4ee82e10b36063c44f830910e22624557820512b9036e01c9281072e0e4c80280af0c3208fc0c582150186034413b87630eea026405383db07aa064c37680db040a2c2c0bb84f3085a078c4b189f31402245c136862d09963c220c9d323032625d4184898a8327064c359897683271a4417086fb0b3614dc0c7889f114e2284458886b0fde154c2fa8193240225a20c9c38b06760c2445f897f0dca4bd439284c9098648ea061c0d104ee00e43ba80a7072e0e4c4d280c30c3208fc0c581930356401494089a112d6462c5f188a10fde48020d5c0a7133e062c13b80390eea26941ee801f2192248c5e982e526da084c45386390fba49644d0419380720e5c00c81498d524ae40d585c10081030e50e80d104ee00e406180d104ee052401c83dd003e059e5e982108293029c49e8039003e1aa4356870f133e25ac0db820323e6064c10f8d1681a3029c01c83dd003e1d0c06881e702223fe40a4415787ba007c01c80a703ce04440a4cbc1041904469c789a281a31d0c05380390d4203447eb8fed01d5034601c86a10e8600640a4803c8133029c01c82d701a21d0c50e91b303ce0264814813e813300e43a18111014e28748d981e705623f5c0ab93450b7e059c288809882cf00e44ed8167041d0ac67eb801f1ff24142107ce5103224d244b9416784da09cc310891c82af00e47eb80a7029f0064158803c8223029c01c8111236603aa088c2a1181631ec65a836d0a31034616b8039072e0e54068829f041d0346057811101a209dc0a780a700720f6c9e181570eea1d8c4d2899114020cec3728301100622d439384c10e76115c4ea415782ce055a0d7c2711299059e1508c0b0d0d055e053827702ea0f6c05793c305ae053c0ab811101a200e41cb839523661a2c36e89a3131e27f419d8301100622d439384c1098a115c4e94157807227843ba89de829f0b5c05780a700720f7400f86c702ce09dc16e8c7b23661e4408882f3029e03444a2899d13ca1864170834117a61c7411f89890dba062c10983010c7220144ee87f1114648040c78973035e276a0a7c0af05ae059c13b82dd18f6029c363803923661e440ab8397072a0bcc0a782f91276083e376820f0d150be679980950136231c2348940829f02bc08880d105ae059c13b82dd18f6029c363803923661e440ab83db0c322f4c38e823f27861b740c5814f0fde200c90082f906760c0217cc6c712d2025404d8460829f0b8445a8465029e26541a087270982131422b8986829f204445a803906760dbc184874705f24bd4262814f12e10be64bf809b1395055e01c91b304ee029c1ed89a902220344179893d0c322f4c38e93c313021b741a38301100622d497a84c108ae055a179c2f318ee340c56682291cdd0bce10e8c15159a0bb610f8a8682cf) (ReplayFast.packedGroup 6 0xf7408793851f01007604c80bd015e00e41c983bb00324c9c56080bf143a09dc00e89c70e9a272c8d986ad014502fe05380bd013209a44d2803900320344993933f1336116c05f40d1a832029c4cb40bf84a2266205ec0a7134600e405f80d113f2034c2cc80af04ee029c00c801d07261d344fe91b3056e0b0c1508b5b04c602f40d7921502c9034e2cc8397072619e435481610351034605f8599015e026401c801920023fc401f40bf814e268c04c80af04ee02fc4fc874d13fa030c4e292050381030e15a8098817f02fc4bc80af0132029c01c82ef2002271446b80c313d226d458880bd1262064413e40c38072026480088d7015e0bbc4e286a10d7e02fc4bc80a7072e0e5463180bd12620a8413e868b0316063430d8efc817f02bc13b8099014e00e414e86ad2366268c4fe874d296e27e2057c03901321dec3bb80c301ba1ab407580bf015e036c170874301be0d04069836f01a20442075c571072e16648b58165035a15aa069c813114602bc06d82e1007202643bd87430d9e1a4c06940bf81ba02bc01c80990ef6029c05f40df813200e43b2877b13f9037604c80390eca1dec4fe803901321dec05780df035e03740df40df81be04a407541118222263a094c0af0682036c170809900721dec3a18393131e04441b7881311460a045f1411182a2052c47c9285122903ae04c80390ef625e206fc0af013200e43bd80dd861225e206dc09900721ddc3bd89f88187026401c87770ef627e4057809900721d943bd8743072e0e4c17089f113fa04a41a0859901b625e45f1889f114e22a445887dd102a0374061829f0586263c2cb86e526d1030e01c80990ef625e43b281290b321b0c05783dd072e0e541ea868b0d520c744a68309131e06fc10286490e2e030a06ec0af013200e43bd86ed1825036e01c80990ef61d940948599015e27f41a086c305c21d0c0538397072a0e4c14e86ad0d161b74376870b131e036c44f88a91162205439280d10c52300c36840db8d9e1a4c58789c481a30dbc186815511f2025446b40c3803e1b0c057809900721d943bd8743014e0f741e7839707aa0e4c324829101b6165c150814b03762b34969821300aa4a1448089110322077a05fc0bd250206ba057c0a7007202643bd89a28133029c01c80af017e09dc0618775134a029c05780bf04ee00e404c870b0e2226741cb8395143a1a2c3628294817f029c0578039143a02fc0f389a523661aac16c40bf81861d0c05f40c3815e029c4d140bf814e02bc01c8fd7029d02be04c80a700720f741ed83cf072e0e541ea80af0e8603741b482a101863df405f8055096e1aac8d9868b03ce1bb48bf8fd715fa0ca407592d2817f0e5c1ee8099014e02bc06e83d5079e00e41b5836905423df40618743017e034402b8fcb01be288c13d930f02223974075865703ce3f6409f40df86d60da43a180bf25a208c4987854f1ca103461cb83dd0132029c05780dd07aa0f3c01c836905423df40618743003e007406880df03ce2f0410992851fca3dd42ff813f8b8a1d5c3a440df8072007c00c8fd715fa06d404a932711290346068839707ba026405380af01ba0f541e7803906d20a847be8743072a08fc088815706221a8470e868b221e1bb418e893a81a30e5c1ee8099014e02bc06e83d5079e00e41b482a11efa030c3a1801f01a2044407581e7178243d401c8bc107ba007c10980df23d903ae1cb83dd0132029c05780dd07aa0f3c01c836b06d20a847be80c3072a1a8470e868b221e1bb4184935b01d504469a486b481a30e5c1ee8099014e02bc06e83d5079e00e41b482a11efa030c3a1801f01a243248d98baf03cd03460578369054210c406140af8132029c01c8397072a09dc388870b015e28748d9868b01a212cc0888fd507b60f5483086c5190204fc0a4831f037a23fa0a4c97f098a25c209fc973063e23ca088c15102b223ca068c27701a21afc36281e304964032068c0d110ce00e404c870b0e223f22068c0af013200e400e84b3013902be01c80990e161c441cb8395053a1a2c36286bf06720f6c1e780951f0d026601c83cf01320154057829d0d5a02548d98110815f02648b980a7015e00e41e7809900aa03444d4813f134a1b9c0ad413f8dce1a848b140d18e42029c057899d0e8e266c068845f134903460538039079e026402b8e21134502be01c83cf0132015c02a80d112e6052413b80af027e38844f0814d02b7386c16c414d81a200e40ba8972827f05340a48277015e00e405386ed027e420a0a4c039079e026402b87431ff2277a068c039079e026402b80d10e861d3c3ab8ff913fa40644fc40d1807209dc05780d10dce1d8c38e81b7027e0c2401c83cf0132015413b80af0dce386c3b082d9132104fe1e7809923fa3dd2068c03901a2044206dc36f067a0d044b340d184ee02bc06d80d0815f00e41e7809900ae186450e80ae81b700e43768c3d00720f3c04c805700aa388406d81492639036e01c86ed02b5034601c83cf0132015c02a83db07aa1c7435080d112f628041848991250a0814279891712c60174265826d045a371a068c0390d420f3c04c814900a9026604c803901a2036c0c786a1032604fc13b419383ae029c01c874303ce2f047fc828a831f036c0eb80d1143a02640538039003246cc09f827703ce408405382770da6)) (q (ReplayFast.packedGroup 6 0x2ac415942cb85a20b2c09d906485c34a8c10742dd8bd645a216cc36706d634ea16bc2bb053d0b2617e86f88587089452442b38e0e41ba13bc41b04ee0aca160c5710cd90ade07c8556856b0ff42f88f9a8567106c5eb8f9d021d0ac607c880d26fd0706025921a81bb070406e8d0700d2366a0e9c22f29f102f62f083eb0806152c05e822703a5006600c95368113006404442a9803244aa14fc0191b6d02ee00c80ba853b00649c0429b8032319214ac019239d0a0600c92d884fb006484b427b80323e6213bc01924ad09ce00c9246839700640e542598032121a0cfc019033d083e00c8fa483df006431a410f80320f82046c0190119008600c802081bb037408780711e76403a0ddc3e9276d043e0e080dd021e06ec92781bb021e341466b8d011f4e089440c8825097e15c40f78fb10836454468641ef8cb24b1c3808d148377043c6828d13281e340410781ef045607c46898c1518160a341498351037634541bc90d52232094600c81f103064e04849420f8bfa19f20f7c6611a2a06ee38085e107d24ee40dd883e82cb3a8474e40dd838209440b280dd00e21004927807d0b3207c411c80691b4e52d401490b92146151c413881b0c0103760b281c11a220704107823903e207bc1fc90fb1a1e09cc3298b2b05260a342ee825907760372139c1c107ca335c0f790fb1a1e08e468994f3262e15cc41488412772423c32f83bb179107be0e081f1047230546058d0b04e6194c149828d04b6471c1dd81f10472158463c81ef018a4462139ccd70806344c9a9848d262e20a4420931482cb07041288165041e09cca5e83e5181601f42cc914710461eac0348c3b261253540748a6909061f448f583bb250e3172139c165041e07046888d01045e07041fc82731a262b2c8af87150bd6095c8b880a684e700640e08cd70056009c1fc8c1507ca302c8a58d0f03fa197414691bb0482151c14d839d103220743d6882510823dbc5bc91512772044c21f8d0d2122464c29184ee82cb07040b28251a01e34120b2c1c102ca083c12894bd00d201f4134cb070a9a0976111834a84a30704201824b9a02342c124c02703cd084e3978154841f070407541e7886e516c98a41d58a9a4122075c1a301d507360d18d028383073473a81c1181607540d78e5483ab07340e081d524fe3a120eac1cd038247a4a298e8683a70fa47bd41cd8382302c0e681af8306478c1e9822d23d250b40d781d4839b07040e681d303ce08b4024802b23d244548f183fb285a39e40748a6908ee394c1128e790e0e0fa41078e7d07123a8c8ff8b4d16923a0432c871a841f39e40fe94c11d02500c2f0815683cf0704116942d038207348f183cd07f60f4c11683e900560e3c204804914d2083c383945308ee079c0fe94c11cc210dc2878cb283cf08b475891ff03ce3982107ce59044a3e9c60888191d36209496e8257097e3dd42b8864c841b499c1cc41d3838249fc0e0822d285a074a101c6591f61074e0e091e91cfe44540748e99190e302c534847703aa074c72f41e7a5ba448c12b860c83cb1cdc32641e383e229ca0e9c027032507360e0927f1b3e36648f48da51876302c88a91e307a6514c6ca81f121e641e412a8095055644620e0c1c1039a3eec52c81c100de1c1c2fe8e6318ee302c0e981d51ca2077e11292c683ab006488b8231245a060c02b93cf07a63f4c8a183570ce61a0486a9209011a44d42b341d38206014c88b8215258e39420e6c06f22e639ba0e0cfbb1b3245cc00c8a591b2e369461d8c0b05da1c1c9638d95222e08c4916818300ae0f4c7e9835702062cfc8a193cf167a2d4c339868121aa185490441bfa7e244620dec477032506ee56e902b29e906de11b942c836b11eca8941af8cf6450a0d6c0191fa2060c9e7825d257a294454141ab88ee50c20d4c47109fa12820cbc02715f1064e21b850f08f1063e2f88a94831b3dd496e4175803205547cc8f7482cb0f9c1f58d0a82c31c0c946415b88fa48c20acc0fb1f15055e38383e90c121f04a2c4155883642da0a8c019010a00820a7c5f10425053632c864516da10642a141498e0e2d5a0a0c06d1b8d038600c808501c247ac0a18209225504fe00c91ed1f323f92094c2eb035a4e6a088cfbd20d901c6038811100ea019c6ce411180e2068c733407180ca01cc0388dc2821f3424075cd0300de335a06fc019039a074c01040dda52a3f9c43f40db871e11c486f40d3824214148a040d187ee4702061c0651b8502fe0348dc0817b220c44384f5104a2124422919f298e433a057c0691b91029e1068fd323290266112821f1d4d00e628d85111d85007e1f79422803b46f47df8248803302f404c801d0072492400c9001007d0076061801d136e030c05f80af04ee1d3400f81411395007e061801d143a02bc04c803923662c144d5845b1359007604c80bd015e00e41c983bb00324c9c560933f017e09dc00e801f014e1adc3a688fb061a0c8c4c8926d0219029e04c80bd015e00e41c983bb00324c9c56080bf04ee029c3a68140814f1b5c47d401f814e007c01c80bd143a46cc35680991ef202bc1c983bb00324c9c56080bf11be0c7c48240a7807202f450e91b30d5a2f0404c80af07260eec00c9327158202fc4aa831f11c9007e05f8039017a0e4c1dd85cf143a16d400c801f178207543609327014e) (q (ReplayFast.packedGroup 6 0x36c40328e56829b03541d180dd00ee01b4039853901aa0e8c06e807300da100c069865323d209e40e18cd9072633748a3881d108248f42c88257045e42cc0a6828f0a861d9c9cb8fb08a7345cc66d437384b61cc41b98bf68a5f096c1b8828e81ab03547e08539183214ba2a8d0371e5d06fe08580c90906021497e91eb21da06fa29cc0d501a60e8c29bc1f107b914be05881ac8a5b02148768171192604b40df451981de0d2a279c0fb0695035606983a306de0352278d22b1b1113be6a18d212096359467d8437004e131e23b847888b7032407e94d108be0ba40fc816f19760a421a5c54d05ff0fc41a540d5a2e603520eac3e70e064c4491e40d58c52034c06a92a705fe0f9420181d519ce336466d81dd228e153410b8821103220747c98797104a210400685a9298e0e9a0eac62901a6035495382ff07ca100c1d1806f1a2e34d4013916710322074412884116f212fc2b881d52a7a4a4c20d923d23f234ea0eac3a303a90bfe95383e500d201d46e48dab228e208c40e87ab108215341f2822329aa4c248248d8301d23714241834723423cbc69d41d585364a4a08ed22b08ee362206ac4c701a617f431492a725560e3c06481d51a5e33843388d1d184a3574024840f0a9a009c10b81dd228e3e4c9528819001e05f40bf82a5054e3dfca688cf701e611dc06a91570f72047417f845a89bb03cc43e41d5896637c46e18db11bda08740ea44b380ce12cc7558ef303aa3bda263c0d3098d13268c68ef4898f0e8c064810b0776011489290a52331122e2638cf281a74d4c069443d87f2042c30e808722ed034e1b684c91522132406983a3254e133426e843d19b63714064922b0e3e17246e3443da54e13bc26e83a301a6133460c80b1099201d466c8027019202143e6922b01fa469c21e8ce5091613c2277d2a709ba0e8c06984cd099233846f680c924561c7c2e48dee89bb0e8c06984cd254e306405884c90c520404241829b166213742778cdb068e0094278d2fd0f9a47ac21981ff24c23db440c802927f113be1f2807519b233946768f2f004e20fc40d944f0f99137626483a301a61334080848325fa02c460c829b08aa2cc43278dc31bde11146fb810109064bf41b480c9010a47ac22f809d057651b45cd44c9a2e6132406983a3099b2a2485784cb80ee0372264d1730992100c069864f0bd602c495384cb099a19c466c8cd501e6009c0de44cda54e01d40128d83098e3712265c3e5019253141fc810b1662132c66c8ced004e146c210883f103649841ce84330a8e434c05295310c39132e08583f907ca032403a80251b0636ac07794d504461e941a5881d0a8e498430e843321a654c405244c9a2e6034c6e980d319c213246e195171bd9132606480d30c9e17ac1fc8ce102161ba46e18c531b62374c6c482191662009c1f880ef29aa0d2c6fb87a90f4a151c1b4880b103a18741cd86fb086645ea262c0c90f9a03f438f812f0d11034e9a9836d22e6034c034806f1a2e4a9c01383a300da037426287cd245610cc6998a3724c11316069806900de345c953802719e61314a9e84c78bf206f2262c5eb07f209cc069806900de33cca938d328987019c68e40d3a2e6034a160ceab00d6395a0b3cb2d1a7d034e1b684b7254e034c955802b081e130c20d922b02ce19c468e8cf7086e009c23b80f3073611e440c8511104a358c16083a88987034c95380c9098603f4042871f08be027408982e902f213e40b386711466356a0b3c0670966059a261c02b098619c46ad8cf701e65492261c02b00ce3bcc77a85f92a49034e06984b78e5634bc0618e6681a70fe460c80b10c9e17ac14d810b01922cc404380d323a622b4042845f013a0ba47ea84ab0c3a0c1480340d381a6019c25b40d39dea38c40698d3a896f12746ad44b380ce088c755449d99ee358c069c47b01a512667c090b4891b060c1198b3f0c3d121e0798cf68863144c218424f8236093a234cdf10d9637da232c0bb08a911869158e3088bf021407e919888b74bc42f4445989fe358a22bc2c502dd110e28893bc8547151c151839d004e3ac2218c43708f10be616c94371ccd024e04982f8885b107410744258b8218fa1f0cc5b21aa05421eec0c924bd0cf6064833c87b710ec8eb43d5886e15241cc43cf8bd6194432142dd87f2194416e43c787ce13f486541ad846606b21d5c47728410e5e28d8d6c872b08cc7e88885078e46da1c9c3e507ce35021c5c5ed284d0e0e08591a081bf037c5ad437f8d9a1b243fc427787f217ac3298257045e3a948978acb29f21aa42a1818904ed0de61bd86d884ef095c96e827726f90dbe3298257045e42cc96e828f0a860dc41be8fb10c8a106c379873c86db095c8b8435f9f021efa1adc10b058a19fa1a7c2a902850b8617091de868f371c14d8dcc868310dc6e2433d82b6203c08580870266431a160c72f05810cee384878a86730404862419581f642320a7c19505fa05ec0a7433384822292194c021064b00bc13042ef87920bba191c5f704e50c8628b80dc863f1984912431b8bee095c82e43178306063a188c71319062cc2186c25725ba3dd4322430b845a50b2180c0c928a2434a17cd45d24210bce2218538826b0f441e68737026a13da177c3e90a1e10dca0f42ed8e0e0ccc37042e5a852426a0e3c017005a071c0d842d18e0e) (ReplayFast.packedGroup 6 0x1b2c78041d38a3634ea0d4c3e70351059e23b80f303a9001e8b9800681ef35743658d62800f0d1c07b84190502001c1a3821301ee106414d81d304ed03de109825d01ee47a40b385531bd9059e07b91e90426001c0b382c11b61059e12e80f701f20ff41a385eb21d611bc0b38027086103de12e8213061a09a40b3825d04260e7c07b802500ca362423b8430873f09a40b3825d0426347467b8027240d0c366f680651ab10a6e25b90af151109a60038347113a09e40b38213061a153401392ab04ba15b46ac8ce101f209a4289907b0e06358c39784b7068e10641e7889d00622db40a84269a41e356a0b3c25d0426059c8f486b91db5059e109800702ce374a12ed173000e084c6848e891cee0d1c44e8e8d029a395a109d173068e22740038213176e09a41cf825d00e600941f28d951b4629a48b388230f56535212ec269068e084c44e80070536335c12e94f900ee08bc544439f873e09a4003842a873f3374134c06904d10dce01a8f9084d30d1c1098419050209a41a38213113a001c03683e51a02343c686802700de459c681881d10823cbc0e98d1484d301b41b9421384d201cc1cf8ce309660d1c277826907ca22746738cd9228e207c7d4800700ee336c329843701f2155c109859084d30d1c25983e5073e2274003826889df12cc1cf8347113a001c2778073000e0d1c44e839f096613bc1f28ce719b2338c672802722ce207c7d480f924ed13be1f282699b2a335c1348da289670e7c003842b19b90e7e036839e891734848a38d6e873f001c1b9839f081201a41248d00873f01a46854373800e01a4682436f958a4d321a3c347000e01541b78de11dd201ac741436f80aa001c06e8347031a01dc6e041bd80da06f21a3d1e9000e01541a38de11a9a01947414347a3d203740c681bd80e6337a0c6c06d01b9001e8b98006827f019c6d840b79a763bcca6e8ef480673d147ac94dd1e99001e09f8033176e063444e8419037a02dc9538007068e0dcc6d84347868e3bdc0338df0868f088c1a580ef1b12019c71840079a3a35746978d63004e153410b81dd0d9616a443d87cf1036001c1cf82a508660324a3741bd827e06f4019c18d027e22740198ce11b6237c46f68dd3029b088c2794033831a04fc44e8031029a00cc1a394a309664a9a019c263054210642f5865317ae095c11792dd216e3ec413b9179051a14bc7ba858d0262006c44c8f81006505360c6813f113a00c40a68347294612cc1b7437380ce3aaa1b7c14d254d0d1e68e8d5d1a5e356469f80270a9a077410b843725560e74952946b1032207c007817b1efe3ea40a88cf701e611dc9389156857b36ac6e393df22cd09766738cd919ba339467680270a9a0f948ae8f2e831b0af409f818d176e22741a3825d177a4a9c03a836d1b5614646c141bd976e22740de4347857a063409f889d0832339c66c8cdd0a9a0f948a388210f2e097405b8cdb19da0b760ee90f0837b106414d81bc857b04fc20c818d04ba02dc44e92a700d24a741f2840900de345c69d8027299a459a05bc0b7041d097609f8419031a0a6c44e8bb7037b06f413b420b826600ca0dec65305ba14a4389837d037a1e4c15e86a30db106f632982dd0a521c4c1be83730f260514351856f221906360c6813f068e01a41b7825d04160db444e80fb177a00941a581bc84bb0fac03e848b1b66362c2a680ef04b9122e07d802500fa15640dec1bd1b010dbe0c6834700d236b49538d851baa0faca6a87a71f52143c9de8703029a377a1b6c223043a36aa1a3c13f00620db2105c0751b8906360c68393027e227420c803106da0d1c953820b19b2347c6788d29081203cc23b8515086e29e2105c4ef19ce336c6718cd503ba143c10b847704150d1e1c985eb0ca24a9c1a3836f0e5e190c2b8848b19b2347c6788543881214e60798477086e29ea245c0270916339c66d854d27c1122e2a1802700de122a1a3c539068e336229cc405004e14e42aac1e719c514e629c854380de34c229cc02708e201bc2fc819289df4a74204914700de20746988d3b108248f2266c06f19c90db606494d108be0bac7b6434780de345a0c6c13f068e194c1b6836f02aa08bc0c6436f961a13ba1b6c4190bd6194c5eb94c504ae08bc85992dd216e0a34297814d0036061c7f288991f0204c40194347883213040a682778ca608bc96e8fe5216d082e013843703264b8c105832d095905361be865304ae08bc147413f80aa02fc1b6836e81a7034c65840bf817e429c77440bf817e337c0378d2c817f01d405f40d5880a10246f240d3983e01a4625405581aa034c1d180551f8205342a18653047207c41468293027e31f4613806518a504fe0f8813e829b015406a8fc101a60e8c06e806d00e613346068653047207c41468293027f071ca5a405581aa0e8c02a8555027e034c1d18263054209da08bc02b02364e4202ac13f07f203541d1862901ba01dc036814d099a0d1c8fa80551b0603a408b414d8746531409f80d304ed04fe06a83a3029a15540a680d501a647a413c830d027e33842b68dd2827f035409f8166861b14e468e413f81aa034c13c92ab0ca6451c40c8825097e15c412b822f25ba3ec41868645051e0f349cb8767027d15b611193c506951566111834a8aab45cc2a1455380d63bca2a1c4b709990d0e28983428a73)))) (q (q (ReplayFast.packedGroup 6 0xcc3a18263054200dc18e81910546116c615832688b7009c1f283f929be3cba151c191004e0f941518d730b9235ba151c02707ca1544797883f10360a8ca694191983a0644193c1fd02160b1454b41919a86352439183f90e86351414b86cb180e4d245898fb7170e2c8c0c88bfc863b001c0ca80330e86098c15080371a3233646938d2107ca1c8c18e85dd185e2f441dc8d1a863b348428480071a4e1c8c68c83e5182e0fe43a182971d623cbc422810b058a1b2c4258ad3174e0c9c3ac419589fe419c27f83f1063a1d0c13182a1006e166c11181951bde3d348a3834b103203bc3d68e4108b6032422f8f37006243820cac74304c60a8401b8033063a13fc2cd85ad0e46001c111874307f206522d6c223000e331c7ab834b01de391c06494d305f6069c1dd803102a1166e003874304c60a8401b803307f20a5c18e8ecb1d8a3ac439186cb180e3edc75244ff800e00cc18e83f90e86098c15080371d72329411184ff26020ee420e82e1845e0b8227fcf1d000e3c8c3918743032b0a5c0ca431d863a166403e84ff000e0c743a18263054200dc2d691550e46088c2ee8194863b001c019874304c60a8401b831d0b3616bc2e285d700d2380a2ebc02507d6172624b85908b8b01a470345af80d236d22cdc3eb07f23cbc41f881b2996180218ec31d09ff01a46eb431d8e860fe414b85ad22aa1c8c1118194852f1bbc39c8ffd24f106561178b5480671d0c13182a1006e0a5c0198d1d1ab2356c2e48d3e80670a5c0e7874304c60a8401b80331e3a3d0c76290470e0603ec21b8faa80670a5c0e7874304c60a8401b831d0b8a1c8c0ca90671d86088c3a18007006615341178b490b5e2d520cac4110e46009423884ff0b6206543818db110aa21344288891109620d440e84d300ba01f43ac86330b360e722e2c31d052e1d0c13182a1006e001c7a485b11d950c7614b81cf0e86098c15080371e36171475c42978e86098c1508037000e0a5c922831d1a8634841248d64863b0a5c0e7874304c60a8401b80070a12175c391831d0bb2347c01385511ace14ac5fa85dda85e4d5488345d9800e1d0c13182a1006e0a5c2eb87230a121d0c381852b17e63ff45fa431d800e1d0c13182a1006e0a5c2eb87230a12350466e8703063a1cfc1b08ffd26aa2dca18ecc1d17ea3024117831d02d60b1218ecb5505260c745d345d79a92349c6b585c9804e1c0c21b8f6a852f001c03482971bae381c6fc8025080e079a14bc069039e1d0c13182a1006e0a5c01285c91b66173603e85518aa216422e4c0250b8f10140f34297839e16b414b85c58046088ca6d45c3882a0484839886500c50c7618e9531170d16fe07481a88b63088ca6e45afa7321ce2019c0331d62088c6ae45ad9b5a01a468c457d843204fa01bc037000e07cc44282331fa20d5c6218261212647540178295010a15f227bc0691b89120655c8b8d06262e0a0f9d37b0ac207cc8ea43df959e1d2c569403789ee00da133cb6b04d62c520e7d4a325560e4c69f4037806e0fe4069412987f20f7c240847f25ee1872069c5f10466188a01bcfc1000e073c01b8fbd20da3f42030cd6100ce37d201bc007039e04a4030823906ee0dc430f8547006e034c1338f5f1eb237dc6b18f250ae600aca5180252291099e0f893b319924352069c129039e08e430f80070aca2954a1783bb179a2f443a28bce806f0dc41bb80d303e200da0e7c233000e187c0e787410aca4e320e7d05902ca001c5d18d3b039e16ac13341cf825241640b28ba31a76001c9d98267039e17622d5c2f7188504a61198031000e4e5c30f856510663db42d8812900760edc7f484270141168644285b3212500de01b91188b3f0f9c91e448d8be212321eac3f307a90c5e119831685670fcc159459d843e4fba0acc3f302b1165e1f2842082cb3edc0b2448787e2121a0cac3f503290eae1f983aa8b230f948b34207882e081a2c7c659291d035620180d48afb1ab4584438b8aba0e2a2bdc027254905261f981488adf0fbc37a456d800e53f22a0c00723050b1e1638540891f012441d42a987ea298a02cc3fb00b109de72e8ea283eb0fd482441ad8552051202ac13302ed001e00381ad00aa09dc247419f83ea43540cf455781ba3a0a247cfc1017d10be217848e808301045cc90d48aa722541dd8b130e6a4712297d2b7013913be1b484ee89ef08cc970444b88961a2a127d0231ac506e6282851b1de9059644a8b130371031e0b284f70a5e3f7c7454043849e53646ce4035883200c419d80351f02010a01bc0c7006e4bec7c0416582ca52fc749452f8a1a13fc74444f78a423a842848e94835b1064018833b000e28740d6409181224f620f7c031083218dc0f783b686130c24277cb8916fa0c545d240b7816e3b6a25bc1711e1e05e2259c031083218dc7da83b6890f00948c3446f9a7601bc03a8cec88b300c47b6433b8d8a4ed214dc33b22da1e2a136c369173d099e136827104ce2d8a136cb2504da2cba0d1c29b01d703ac0d180770ced00ce6ae80331e3d0c265bd8b8506122e5a186c41906ba1cdc186435d86c20d7432443cf98aa121c6ac439f9ab211646ad439387d60e4a1a3c72f0a4e1e42186c4190c860ebc27b4277a49e001a134d07d25f24222051c0852a56028a0b2cf6302c9097621b820c842703cc71841d59a76) (ReplayFast.packedGroup 6 0x42ac0d4430f84622d4a17cc3f707e63562177c54b25750b6692091ac856b11c41f984fb0e0e126a153c0f1209d0a662228de0821f38f4087426d805e00b4829426580ce37b20c8c72d0f21052e10d82211a3905060a581411e0e371c76f80691a6601b47358fcb1dfe514ca308eae828305040a5819100ea01bc6728e0507d23f2c7018dd71bf21524a2a8db528ae221c40e8243873210cc084830100a50766118894a8283052c0a081d9064e371c7e58eff08123b7c0f39461004e3aba11ac4090491076e0348dc683b305040a581d900ea01bc7e58ce483b3052c0ec806f1c0907660a5806f1bf2375c0ec80d5080e227470341d98a1e165c41f884f2056206c17786e08283052c0c881411cd506460a5807714d5052e0ec814b1f9606420eccf4f0322052c78e8ef503b2518476241d9a8aa3d0a0cac3ab23ca128a0c8cdef1dea019c6ad414b9dea37bc0358e8a823f15241f98437020f0e6441084f528ad031e08f8bda80871d0c0198043020e030c0a58fbb1d16031c29881948297041c01987430296053e29082648297030c7dd81070066010c7358743018e14c41c2826c820f47a4061c0430186041c6ad80651bdd041e02180c300b201cc061c0330086343474580691b4101660368ce480870644021823507f2015a021c04303220fe40a5805900661d0c003814f0e460e1416c81d9020e030c69741078e862e9c39f87410dde041a0ecc3f90e86001c5258ba6829f001c0ec4043a3d2001c02c814b032200cc0a7872306d614343a185d7008608bc1fc80071496090c08987d08087001c0a787230e86422c021813d045e0fe45258a3d095e334a0c8c14b0a1a00cc3a18531032206520ecd0b11df506468f4814b00b20dac01987430a6214340038191000e053a0c8c7230bad053e6b080651be9052e02c80330e86001c748872302960fe40a78e67070a0be45d3873f0e821bbc7fe82b909de2214a7f414f806601643a180071d221c8c0a58505045e0fe40ed414b8e8614c4063800703223a4202cc03300b2098c2848743070a0da42998b9e824701bc6d340598066048c0a781d902960164284874304cb14cc0ca4059800e39c411a83f90e86292c02c414b8e86001c69c8d030e46052a0ecd1e903b10166284872300b22fd20ecc14f024600cc0ec414b8a6614243a1814a83b308bc3a18509000e2f6c39183f903b1091666e806d1a09090e579836f174d053e09180330e86001c298814e832b0e1416c8b9e82972fd42eb873f06c2052c574414f8a121d0c0c8814f053237320a7d1e917b5048e0a7803302460654039804d01d6009439183f907d614243a1806903b608e42e68d9483b7001c0ecca4b10b9065601980731601053e28480330e86001c298814f03231c8c5fa85d70e823ff45c6830f17e5053e0198123800e047e03994828223146c2cb41079ffa0ae427791fb0c3901fe9a98eaa806f009c0f38d6a806700cc0ca807f1bde3bd40338d5b1f963bd43a18cb9006e3b1410b8369000e08d415a8111165d01fe8b9819500661d0c003845b0e4610f40c8838d0986041c2aa8ce107e208642f8836902460904122824304d601fc6c4810109061f44726812f23da2d545d38cef164501fe1f8802729aa03bc3d487a10faa01fc153814f066101fe7bf80ef03b2047c03f91ca83b3313462881470fee1eec060810b01922812091c72306d233843a18007024636243e8812f0e7e2dd424a8ba682470da410c8047189a3144208872329aa11ec3d487a10fd6212c41a8265275a09d42f281db03b21414269875d0eb6133c091811f0d1e11043fc4555832a10f4261800700ce309c2aa8cf70202120c10792fd083a00c406491eb02a23db4a6881872a5d155621e845b048e0654261810700ce1c8c208821706d2155423d850509a6170c43080290fd642f47b64555822604843e88cf68987064421e845b032a073c261839f1bda16c4670439f8e461d0c0338d59073e11c4381932d1176213c846849b195a0f3a261c43d032a041e3a18107189e00dc6d841078986041c01b443d88b606540198743000e0a8476d8c9b006e15542f881b90202120c107841d0062054484280c9237e06241dc856b087906e67558d2f07e2370c71894d50f4220d40dc90728aab00cc0ca8743054200dc7558d2f1db616c4779445b832a00cc00380611df506568b98194856b0ff411a85f1056a188c0ce86ed1fe906560198195064e1334019819500ea0c9e2aa8dc6832b116c1fc8033000e14240ca8723064e16bc03a806f19ba0f940138369277220fc422881b10960e743ad85470df638a22ebcbf5285e2e7a2d7c327006616bc6958cdb07ca009c2a88d350b930f9461785c5a93a02fa2d7c327000e00cc0ca83eb00d236fc2d6d3b9107e1e8c40d94d525d232b46c1459b80d234e222dc03308b6166c6e3807519c9166e037855580d234ca22dc19100661014193802708b6166c03a85548b37101466d84ffa92e371222dc06f064e06440138033080a01a40f38d30864f00cc3a194c5006e0c9c6d5807519b10c9e0198743298a00dc037831d80d2345a0cac1951b9a0a5e03a8cea832b01a40378d3883234a9c019d1730e86098c1508037000e00cc1fc8195032234746b08d5b1a7e309c391832701ee357414b854d17fa3edc60342a38906083a0c8c195000e)) (q (ReplayFast.packedGroup 6 0x3fc69d814101ae040466d82db19e602cc0cd9527017d02ce0588529054234d42a4810b01923f5414c817106ea0dec0a290d50a060b340598beb04020a5404e42db82020b6c0cd80bf19b602c415091cd037e345a16dcd350a920c7405f82db1a2e0cce112845a85b702c416d431d99b60fbc617410187de009411480690202360c07780510f4620fc94b410184520404018831d0772108c59d41018202120c97e8229016214a415080bf08aa140c2228b41037e08fa18ec069045202c41508dc90a9206fc22d419b8a520ee42aa40d781fe34ec00585290922050406b8aa101923f540b8837506f64a7c0d640d79b86326c294810101ae0b6c04280c91faa0dec8cc40d7820214a47748c9b0542473475580c90a59002e0d183ef071a03fc0a080d7080a066c18e867119b633cc238870709fa17e40248121094212f44268d390f5a3dfc00584dc863b08a40348dc51b061c1c27e93c085df01a43f186ea8337066c06b40af815e34d20cdc2ef00d2066c11284c51a2d0bbe6e28cdb0e0e03ec193419b80d219c438392c7098a0c7206bc3ef071a3bcc6978dc308e21c1c07d80250452104c02887a10f4e1eac3d68f7f1f52123c2518efb08661f3471884dd0242002e06b800b05fa0ccc0314035a7e200d207fc2ef033603fc2e28fcb095d17160cd92a685df066c6e9819b0b8a0bba1a7c34f0fa117160cd8b1901fd066e2e3819b01fe17142af45c78b8e3eec07f45c78336171c07545cda06e165a2e3c5c7033603fc0a085cd08de0f94202852900ea140c2cb883f0306206c06485d319be11949e545d3944244dc4498ce71fd215245f0845d07311736237821f047e14a42818b448b8f01bc0cd45558a062eea0cdc19b1be615540cd80ff0b8b3f2c94d434f890604148f5834e8337066c07f8fbb0345170e2f0801c8b633f348f593f5028506962c185d2833703fc7e5824f01fe3f2c0a081a50c2e02c40cd840b83ee0a662948fd504da3db20cdcfcb0336338468e91cd0b89066e7e5814b00ce36c4a4e80670a9e009405f840b05323e9c17f882110321f5441283a7001a066c19692c68b5f040406480871c1e534415690e4834b03fc7e581a50b5e33846298df10442152422d82ff01de0b6c6c445af834a03fc7e5861700ce02c46ae8549043e116c01885290192042c7b68fd502e207a482980b31125076650881ac834b03fc7e581d9034a313c6708c531be208842a482ff098703bc0df8d88834b03fc0ec8fcb0282019c05f8d5d0a92087c1dd8b3b178611140d28465176910f61c48d87087907666c383891f96052c21e40ff81fe07649948f2083b303fc0ec8dfd00de3d1a0ecc0ff098607642afc077150907660ec94610282130c07f806f1b72009c2e344c381fe37cc261855580d63a3a261c14101fe0764a308ec90986142627d803108e2085c28085311ea9140621b802707da15340ee857b1e560cb423c44c3804e37cc79c838587da10dc8a7915083b34a6c07fc0ff03b20e140378dd4870b03fc0ec8385095f01dc24dc06f1b310e1607f806f03b205041b7c4fd248620fc42783ab056a32b46c241d981fe07641b7807714b10dbe1c2946106dd0e160ec80ff028210140378db30567140c158d3e50b2d076607f8003028103fe1b7814105623c6c15983851ba611c42098049043e0764383821f07e648ec07f8f2285670acc1c2cdd305df01ac73b42b39e360bbc018853105650bbe7888dd31e360b0627d847101924504a8a81130e3e38e2159ceb904363c7c1c4854b05de2d243838bfb2502032408494d1158603cc71c42b186de05041588ded00d63a24a3082b3006214c4761854f004e086c1f78f4503ba54cc31d901302f615c47a4802108325112159cec3239a3cd2158c36f095e0b041589523156e1524118849a85630b0425783ef06de05041c28d9d05662ad40fb821f0e0e0d9c15882a520f10ace28084710a920aca1c2c06b070a155a24dc21f0e0e2d242848b52858312bc0a0849b09de0b02257c36f028212bc2aa95230abe37c421b854909860ad22aac49b00621434298c3b9210914366c3847107de0e343838530895f0504238836f0a1a1c1c2aa84af1bc115562af81f714ea15522afc47108260fbc1c6804928621c1c10f85550a923d5c07fc5f701fd1556383821f08e20fbc1c694571106297c2ef80ff8462060c88b8b5301fe2cfa286c14109361c1c1f784ef0a1914c6a2b88831112297c7d48a468a1b0de42af4509a13e3f0a277c437237a214c15a43558f260d543c442b38566130e82a9456895f10dc27d82b51e56505c426449b88e236c40138381886e13ec3838f2a86f300ac024840b22a2036c8c88a4686df4a9c1b7814100ea0e021b7c37902824a9c1b78ce11ab235341c2d151086e209c42782b486df4a9c1bc814100e20dbc1c244959bda37c42a481f4870b019c6f680bf04420e1424a8819193d1256014840b104a0a641d3437982820de403a92a70703000ca9e4379828200c41bc814b254e068c1c28d1d19c219c42a78049082611c41c08d61113a116e1c4843d847e2d221c2c0671b6237b42a78f6d03ae54cc17f817b01e205446c44379a7d64a9c0d1836f0ce20de4a918d5c86f313ec21b83d51042207c27a8fa905d90dbe0338ded086e13ec26282a91b110d860378ce686630de43c44327a486) (q (ReplayFast.packedGroup 6 0x74644683ce825f33840e88d61082a091c6af812f082e149c10f825d1ab211f48f080c902162ae45338a0514ee119c11f846b04c22aa489b8acf057610ec36c425d8bc200c44048883110e20dc40e862f0ae20ecc69f83b907aa35720e8cd5f025e22746ae8c23184e34fc2a493eb111a33dc10f81ab06fe35620d5c70708ee0972097cce11a9a03fc6b0838f081e48ac67b8d5f19c201246138c23043e0dfc6ac82f9035503fe07f833d1ab103fe446872f0836149c6138c23092217dc07f864303a2097c0978f81147216e42de92b3068d047608e902282bf03bc9158e48823b4a6c0af80d3023a0cc40338ded06c2313c0188417067608841bfc5270192042c14c817114ce4f4c11f433180ce37d459480251ba5047608e80671bda0cc41b0c0ef09e10cc66fa85e10442149c6e98025209e121c37d843328f90c469158b34823b0fdc02380671bea37841c7840d023a50c2175c0fb044200949a087a5103a327a0afd29b01a6057c175889d044222340338d891be203bc16c8dd285d7019c19e8dec85b3152417f42bd804a15ba0afc15f2535090e21b848682bf088403394931ba504be2c986750d02427c1989082824b35641328ef281ff17dc96188a481a700148b9800501a603fc0928d3b0dc634bc60d812905d634c2096d3531a2d04a66998cdb08e2140c0948cf32a4e527469641298192306c371943b022604bc096914103fe226c696412581fe034c0028129024a4a9ca62815f1aea30ac175415f87ca4a5c41f881b02be11ba092c125254d076e52181da824b034c09484cd01a600140038129248a54f41248124834b009c0f3953c825303fc06980051846358c61382eb1ab633846ac812919ee5454a4e8d4c8253032427d8471184e308ca1d8113025e04b48a081ff1136353207fc0d3000a001c07f8d3b1a5e34ac69a8d391a660f9428193b1107e213c40d914702be345c69884c5086e17e489040ffa54e034c07f8005000e49140d28129099a0f942818421107e206c0afc7130a52042ca3e93dd244d04a606980ff099a001406980ff07ca4a5c41f881b06c2451ca9e812587ca4a5c41f881b109e10dc1e383990df6151c037861f0466336207fc0d3000a358c6ae80071ab6049407f41279aba35841dd8d4d16ce15cca3a41258e2614a40038d61184e356c611810b2342489c50983d702523d442a38d1d0a76077416c8d4d00620edc7f48e9681ff03fc0188d5909f634fc21b8471039e358467082471aba30846128f6d03ae049468e84c50b5633dc1e78b6b14ee04840af8ada824b0124208838d0a9a451c01388310c76208440c85e50bce15d43158797106a134c2d484cf024e0494220837e81ff073c69f8d5d1ac2353407f81971a39076e1c794ee81fb13f49d840d3800a03f40ed82431a76034ca62852902160c42069d2a7004a1c4c1fc83eb00d21bac06982bc83b703f412181db254e10141a2c06909fd090e03a80fd800a03f41278d3a81fb03f476d8ef504863bcc29483f90e2647dc7188aa128fa0d142198215063b03bc243424384863b6a07ec31d01fa14a43898c8300ce313c175c10b166103f60338def26a6374c0128ded039e36c410c80c901fa362407893bf24ed03f6a6880fd08be0bac17480fb149d0c7618e852907f21c4c8fb80671be2034c6e98d891b62086428c431d80ce37b46e98def048711c4012843709f603ec23c40ff898a03fa0d2d02f1ac506460f681ff20a6064480381a50d15080607d80ef1c7505062a3854d072a3aaa08bd4731fa103fe1e781cf254e03fc08b800b19c2048467b41179b86048471840ff879e02fc07f8d2f1ac233846ae9317048e20bc3d98f6e81ff002c77d8ef71b8600ac98b914b105e3aac3d9860b1fa1002e033821d1be20bfc1a58547091a36c2002c14101fe002c08b80051cde3be4059c06d1b9500167e58ef91e06372c77182011dde10dc0598e3501e613f42388479000a446a059cc5f00b700c406494d1010a13148428f6d05d6016c059420189fa11c4a93914108aa38d208bc00b2535040697690ab27b5002e100800b01fe040408b824300da4a42121cfbb1cd1045e7dd8ef28203050407f8201022e0404121800305b701b46df42438006398a080ce671db613ec6e18049082610dc1c683f308e21c1c97683cb10a2178440e8efb113a040208bc471022e03740368dbf1b8203e416d80012a49045e7338ee9022e370a100c14101fe002c1008fcb07d210141c0831d2a46123c76e8f010a061524210883f1036090a247c707248620fc42785bf222d0c767e583e9080a0c7476e8ead0a06501218ec31d091e0ee4211448f8e0e000c7708ea70a96510492143819f960e042478eeb1b8a549c2628e32891f0e0469d870709fa11c47e5840505423f1408480c908460f341e98053077608541809135086629f400a802f005a0f1c876905305a62154426816f09ea20d4089835d29ee13442228ef088470424064943500a50e067e58381084637146df84ef1b55108e7e584231dba4734756442388e213f42119527228238b422ac113010a421a211c70707d20de21c0ced91dd613bc754431d842a496a16dc4710701080676d8dc303373f2c779843707e61c1c27782b506f23aac4288ee92a462074080c3d51ded035e22f9199003606b2059c3b90401002e95381a30016) (ReplayFast.packedGroup 6 0x16640348dab044e146c608819f05de02fa088cd870c02208440e84f5108201a46d583bd0221067e1f48403280902de05b929a82830eec5e68fb70aa503fe6c68f6c816f4a9c02580b7043e007c03a806f0a360e1c1b48701258e33ac66c889d03ee017c66f81bb107e211441e902b10962094302875f0a8e1b1c2ea94c31ed902de025801f043e01d40378ce70a36152436583690e02067c3af404b816e3f2c00f87430e36012c77c8ef30dfe3b6c6e1819b1dea0424915821315a102de064804b1a5e3be400f82290e0202dc08580ff1c6203bc76d8d2f004a15bc77b92c71d5607dc8698433090d02de76d87431de602dc288922b278238c2025c04b03823f141e880c91f96007c0848f470e861c6c1b4870315a22e9407981411c8907060258fcb03823c6c00f86ff1f8a03241e881c48383012c0848053042a007c7e58701258e08c438087430e3600e47618bf30382529429541c582123c6c3a1871b06d22b445d280f31c720506a6885b323a1045e6c3838917f5012e94d811719c2088400f83691ba6007c38080c919c24fac02580ff1b1203bc069404b9bda012c28893c11b11045e00f83690e02019c08b8d3f043e4fac3a180c901fe33dc0a081c51ab607b40ff913701ee35749ab86f10d524d0a0ffd2c71a3907b629280c916a6289ca3f8bf3047e10ec23591370da630120e2c38d00921d0c209850508f648ec6b0889d01ee35743af8549033f373c45d4141803e0da43808117019203fc085821f0e86353424e92c71ab6347429284b721da00549d2410d95a228140868a8e822f1d0c38d8d59174a14445f9852b20360744568410da6ba2ae42358ace81ff1d0c91591d329a23f948bf810d0b662e8a069c02500a21ea43d284f5101620743028337255a151c2a782a51be236c40fb8f3c809748ac6f78dd329ba37b200fc117003e034c07f8d3b0282377c7e58e010a1e0e346358c691f8a48ac08483d107a60ff46c980531c26012c23b8ddb1c2a14e41e2840327fe37ac6de80311eda4214186819e828303fc0a08d3a81ff034c07f8116828301bc00f4117803e11bc0e280d3003e050400392a703da28d408b8417050234c40c8d22b025b14e4679411781a607140f68cdb003e4a9c0a080bf022e0644698922b19e617e423b8193004e04b208bc02b000e34e41f283bb1a6a15cc8a58bc9022e345a0f6c01f01a607140a092a7032201a46e283410a1e0aa49158d8283d303ec24341c581a6007c03a806f254e05040038a352456335429c81912a79050694d81c501a6050469d85270dc6032400f80b1254e07a4698810b1faa0a640b8837502664f4c0ff8d171b0e0cca0f4c5270dc648ac064822900d237146c1810b1faa0a64077817106ea0b6409981ff1b9107260f49052838b4a6c0a080d3245617e400f83e70e0e4a9c2878437094a21447d4881d10864ba466d84090b2d050600f846f2536050406985270192007c10f8c1900ea54f405892a702163f5414c817106ea04cc9e981ff0879050694d80d32456007c10f807500de4a9c66a850f086e11dc07987c114f1007e00f9173003e034c0a08fcb1e963d7491581091c92070638d870701e62b420a0c0d3003e03fe2938fc5019248ac0848c8508460f341e883d320c605e40b891e106f604cc169911921aa07fc0e281c907760edc2758ed7234a49343c486730c4d007e069801f01fe34ec0a0849108fa2a848d041419db63bcc697811d19361b8c064807f1dd2105c0a08ef707720ec444d9305089a11240f681ff0b0616ec12f414180fe3ba401885f1000e050417f8f6d042a088c8dc81831d5501fe01283f52926057c111807f1ded057e0038efb1b8605048ec40ff803e034c07f8d6302be03a40e8847d2341057e06980ff1ac6007c0af819188fa0e0a0afc0d301fe358c00f8d591a7e073c0af84170062149c6138c23019248ac0e083b90762226c8229305089a11247bb85bb03221c3c1aa41c199ee11dc21b8d5d03821bec10685470a9a123468e41c1800e3584064803119c2091c0e083751eda310c5b48a0b16d63f3c2358b7083831e3c3c98f7526960c220afcd59039e34fc6a684370a4e001c6b08ce1082a091c6138c21184a308c064922b02be33dc2cc81c11ede044c0bb837506f6435488c913503fe34749778027087e543c1cd41c188ee10dc1c687af0f62213c40d81c11052128c1cd839916f2009c179415f99c235340158d3f000e35846138c231aba452c68e8fd1030608cc2d5950b279e446207fc01f01a60aec07480ff08fa46840af42bb803e034c07f824f07f21c4c9118433043a4a9c96085471c510a6e132821d0485097e8298733053503fe953951704c9007e06980ff1a5e007c097c0ef08c104760788460803f034c07f8d3b1a5e3be4097811d04523bec69d85271db60094243934108661ea4a3e84f50df6007a08ecef9023a3bca0cac707071e11dc0e087b9104e21340ca412f9a5e3be412f812f067a3bca12fc89d1dee3b6c12ec22905b104be6978ef9023b08a4a498eda81ff034c08e8d5f1ac6149c09780ff1ac2097401885e101d2309c61180c91a7e3db40b893d328c909766a681d119c2091c82f8d5d0bc2309c6118d3f27fe102c68e41d1a4560f3a07fc12f01fe074440793e91abe22746ae8d3f0a9204cc0188c271846087c22d93f11ed9))))) (q (q (q (ReplayFast.packedGroup 6 0x3db46f68df11b62075c1a584ad01e20a94a688d888077001c01d413f8296086476441118cb6093a086c13f00ce37d46f081971be100ee94d80670442125200fcd8728ad002e005803b003e00cc20b8281007645cc01d801f000e0584088803b021a001c0d28d2b1a62345c51a8248834b4a9c086803b0222001c27b8165a92e101c0934111821a0444697411daa463aaa088c03b003e00cc0868ef3023a002c003949d1dee04440b08eaa8223156476d410d801600ec00f8033082e0a0401d9173003e043401d8007022205863a18fd1110a060c11993530b5647b40d881650b4236a45d141118222101c03a806f19ba04c666c824919c504460378296821b002c01d801f0066105c140803b22e6007c005803b0062001c3a1810d228a05840339523022211a409841618076007c0869145001600c400387432a4603dc088813196e216ac7b6410d8016007ca4e81cf0e8604c40338dd31be237b46d88469004a15340ee810c8263073c69f8d5d1a3a356407b854d03ba009c086c43714d9038e0e894d6801700ec00f87430066043400583f901c60c5a005c01f026200ec0058033021a3f0405f8403254e0d140b0416983ce37120b0c3e50076001c7e08127003e34c428a9335107e213c9158cf30bf20582098c03b021a3f040058edb1a5e0fc401293531dd2057c77b410d8076007c0198743021a04c41fc852501c6146c0858fd5207254fc9b084808263043401d801f0016001c8b992a7017e0e4c2018127277220fc40d813100d20d049734131834a345a093c59b1b99043601d801f0066002c76d8eab004e05a469783f1021a0fe4111812f00a21e9440e87d325d104360058ee91db600ec697807f1de5002e01d801f0e8600cc00583f9021a038c18b803b000e007c1fc85250e86032408581271faa12dc120851b05e2099a086c03b00160fe47e5801f00660da40988ce102162b940864131803e1d0c01d80330016038c1fc83170076001c00f803300163f2c030824707f2049a071c5250262038c1818338824f11f42928743021648ac7ea90391f7a54fc29f91dd26c241b42408b5f07be0c4c5ae410d8a4a0324085831101de0432005c03b003e00cc003800b00ea01bc0938fc1039e54f46758515266a20fc915884f19aa11dc07994f0824f00ec8b9800b00de01d401d8007254e28d40d28cd8801700ec00f803303aa3f0495381271bda00ec7e08ce12456362407893530015049e01d800703aa3f040308067048e00ec7e093530076001c09341d58076007c0198169254e48ac0ea8ce11b6237b46c4821901e2090a0eac01f00ce34746ac8cf7004e10dc2888477079e11e20b4d1730075055e03a867082231cd48bf8b131f6e49d205bc3e902ae1f041e48682815310242028ce48097102466f403f8d96152c5fc403b809602dc01f803b1dc6372ca3084091f963c0c1248eb2807702a441f801f009602dc01f803b1f963b7428a94e11b7e102421040a9803e012c05b803f00763f2c76e8515109e3b740b48079875648ac716403b8096007c01f80b71f9653843a181110e361c040e98bf30a5601e40189523082e4e9419d86db180a07548198701179e13043a181d30dc6051c2048421107e213c1d581ed00764f4c5138af116e60b9c054950501822e943dd83650f8d01e67e5801f0e861c040e9818b009a051c5e783bb0b3207dc59081e10fbe1edc3cd80790812108441e882503da3bac5bc84470192289c17180c083db445c82b80e902db151c92841118096007c01f80b71f9604446d58dc5004e145437f834103ce0f0c795411180961024025803f003e1d0c05b8fcb03a6538438d870117e614ac210883f10363e9c75685392456389201fc04b007e4ca401f804b003e02dc7e5874302da1c6c1b4806f1bfa146c21b870317ba2fcc5e78111174a294c1dc8c050d96382a0b6c03f0096007c05b8fcb29c201bc6dc8dfd004e10dc0f3839b0806101c4108de71c221e5c44e8e0b14b60b720b4c74303d900fe05b8fcb003e1d0c01f871b009601bc38081110062548c9d286db180a05a43658dfa82d3007c3a187010a2a2fcc118911716a6406c1388ba482232f3c1dd81f7164209bc187403f8096007c05b811100de07fc0378fcb1baa145437f80311f961d0c38d816906d22e940b68fbd007e00f41dc91aa83ff04447e594e1028107b6823852b02d31d0c794871b17e505067e5821f1baa374428a8403084220fc4278e2308661f341d58d8482233f2ca70806f043e050401885311b0e044489386ff110e4b1c40e83d51d6105060a083c508064ffc6d74141828236bc1248de2828305046d9851b033d050628a8421107e10dc7114111a94236ca05bd29b016e012c96d81110096007c1f480b70dc605a460d8cdb081206ec42287970192050489b8d2d185e34cc89a922b002a00bc0168cf30a7234c4085867f0a4a43bc1a981708283032400f87431a6a152436581410b5200c484041c58dfe51042cf41698096007c034816903ee08a40e0c51b004a0fa48948dc10806108441f87a310364d0497380e90866434a0b4c01f00d2146c01287431b92152436592b10282208440e803109ea1e5c42093a50b52168c27086db03ae15c40278bf1007a05a45494111809602dc96d804b003e02dc0888cdb1a2e146c20482b08223012c00f80b70222) (ReplayFast.packedGroup 6 0xed200fc00f001a3f2c005801d0cca007c6708d1d1aba358406c80bf2276035e29480c902163f540b8837506f6035a06cc247032e00ac2b983c11c3d007e389852907f247dc10e80671b6237c428c8d88801f00347e59299000e00347e5929b0016003400380d9113a00747e58f73003e286429480751b0e0e2411f8b4300de336467393ff1f4e4b1c28181dd1f260f2440c8ce50af6003c7bf888d101e0cb48f88cd4803f036444e8d87001a001c20c803107463f2c7b98629003e04fc6128c211a3a357401381dd0ade451c7c990310af618ec40c800f02fa05fc1e485e30d3615c42bf83b710e610fc4318435072104fe0068fcb000e036444e8f73003e361c0338db11be207741a582bd065a15ea06cc007001a3f2c94d800d1f96036403a806f017e33640cf851b0a0611bc19e8ce481b300347e580071ee617dc00f80d919c2353468e80270a9e47341ce8d5b1042206429282730faa1eb4412928f048209ac0cc817b289103660068fcb0016001c00f823f01b219540338df7294236c206cc3bb0712361c59b401f829604fc6af400d82ae45cc0ab9461040a007c6ea800b265600340a080d9077244a42db9305082e086206cc01f040a00346ea81570282143c52d8dad1baa4cac7e2805b0292361200fc141006214c40ab8141001a0814a70803128c2007c6fd8dfd1b66087c0ee914728d64ffc0e892c71032003c0bd83c9065a0c547bf815101b2362a00fc01f1c1636e410b80270a1e079c1e18500803f087ca9a801f1d62221c40e83d48427009c9ff83c503cd07fe3839535158e03cc6c0414182ae45cc005821302ae00340ff806f1baa5384084911701924c9c00a932b0212032404e919905d205040bc8ddf0a4e08661b78dd68427055c8b9800d03fe055c005821300de37f46f180c902124c9c0298015002e00bc0168215013a086488b8db28433315c0cf8c1109f237fc0b88179142251b2109c15728c207fc0ab800d001608140648109264e005404f809d04260f142018daf27fe379a109c109019210cc1f2919705d205e427c8421107e213c815881b24c2009c1768db8840b01bc00641ff82ae07861dd842282af4a64006815703c2001c006807500de28d40f381ff004e131466c41ff8a7233520f0c00d02ae0324006800b03c200c4993929b00ea01bc08f8ce683c3003402f929b00ea01bc10f95350a7233642628cd480c3469c214809e801b00348b9800d001601846e981e1021203249938015013e2c3c8d3842700623c447908f1b08460b0458587070b963c749158e3901e62acc503846315a907860308f21001a3c6c383800b003a3c7c7e280c90212108c02983bb0062016c7b68e390a8a03cc0d28ac70a96445c75c41a58ef64c7a030c061034a078400587430cce22747a3800d0e02087c96381ed1d850786030800b034a1d0c333889d001a07840f6c1f7026b28747e280c902123db48698015005e00b453e901721da43bc25b81350a5507860d2870306d21d0c38d80610016199c44e800d03ab03240848423264e173c2e58015005a434c8cc809d202e0ba45ce8a0d08c62ea2072c0530bee421c0728a2d040a19320d2c00d28c206947a58f5d28aa3b320d2c061001a002c32a8a1d019204249938015006200bc016809f086629f4829817902de13e42938113034a3d1c7a485c31d8507462a7857a834b042402982151f8a0f8c0d28df31e7228cc7a741a58e0e54d46d88ebf06f23b120b0cccd1fd2440a071c03106e50186006946100c2038c7a38ec31e8a361c1f7802703ba15bc85f920b073a15ec19683150792003c40c82a51efe032406c94d11c7d038e006800b0cca17dc00e8a1d1f8a03240848423079a0f441dd80310676038c293872f0bb613b40bc811182660ebc1bd810da57a15b2071c06101c636c4764850d1d89038ea9a85091e9d018610b821f1d91003694c800b001a1d0c00e80e326a6038c0308ce11ab2002c0068743003a073c50e83ff1abe199c37f889d1a9a0de46ad841b0b0207dc613827d04b2121434582ad0ac63cf2071c06119c2356400681cf1a3a04342888437000e358412380271ab20da410b870302220744071885510a21fac405881d04ea4b241d04111800e04446b04125882e4c12088c39f1ab5043668e8d5f0dfe052c96340db8192226a030d5170249007633580070cd1003694c800d00c2358c0058d59086e196c6af86551ac2178400e8d1d19c2105402481cf021a353401580db1ab6074401584150bc201246ac81cf098a065467b410d9ab210dc6b085e1003a548c68e4061801a002c088826505d64a6a01dd29b00c2019c2f093ff1b61003601d8d59086e003408681610016199410a8d5d184e287426283cf03063f4444285f123724f3c17b933708a6424c0d990d5161e4d2c14a8091154d0586003821f1abd0436006803b1aba356421b800b021a19946138a1d098a0f3c0c18fd1110a08cc2f893cf23720bdc22990d5161e00840488a60821b3564003811f1abd003601d8d1d042e00ec6ae81cf1a3a451c40c87ad10421fac0ee854d004e356421b8ce128d615ec00682a5021a358420a824704ea018c1b181131ab20324a68817719ee0f3c27c84c6821b00ec6ae81cf1a3a451c41084f51ab2001c00f8d5e8077073c01d810d098a0f3c14d410d8afa0324086803100ce)) (q (ReplayFast.packedGroup 6 0x34e49dc883f107a206c41280c9021601fc0fb85610a5e17241558d330a4a12da03fc10b1a2e03640138d2d24c22de42198c332525017e02d801f07ca0034005800f003a196c69d800700be07dc09393b9107e206c085937121a5017e1f28069024e16b46d5405b803e0034007801d000e016c51a8d31032204a202dc0070176088c9a981651d59007e006800f003e5274774401f801a003c00e801f0016196c69d93531b8600ac2488d2f1d56088c550805b08664ba42438819025e2094264405b87f2001c77d87cd186606e477a401f801a34bc005800f003a196c69d8ef300fe3ba41f880fb0e0610dc28884a510ae1eac984811c803b0034007800b143a3dcc00e805f003e306c66d8d3700b6345c0fb91291a5a30bc69980b10282199a00fc00b24ba08a40348c45003e36ac0fb81c1015e34ea00fc069258e3044380801f1b99017e00e800b001a003c05f8cdb1a6e34c4204805b00bd02fe05d822924b902ee0348dc5068207a202dc225258e30443808d39003f1954237401d9ee600340078a1d193634bc77c8229003a3bcc00f8d3b0e024b1c75581f7154206fc8698e3108660c7200fc025001a3be464d800b143a195477d85e1217e1a7c2058eaa803b0094a4a400f801a00740078d2b22e6003400e8edb001e34ac7e58edd1b7e102400f803b89ea211498a401f9dc61c1ca308ea7044a0574302401d801e002c00e800d0076016c00f40b5a7be451a02dcfcb0e260fe460d810b243202bc06b401f807645cc006800f003e34c401d8007146a092402f403b80161994007801d001a00ec02d8fcb0163306c057c529143a032408581bf1faa0a640b8837527a64fc40d681a1274d016e7e58c1b047e17dc2948a1d1faa0a641bd9443155900ee0579461003e003401d8dcb1e0608d4759403b8016003400f80af007619941f2805b1b8a32747568409228e2074420842109f202c407192971dfe002c00e872f0bee28747e280c902120f442ed8179022244c2058c1e1015d016e006801f015e514c6d584091f8a078402d85391c4902be006801f001e336c69b8d310812514c02fcd17098a04b201dceb11e16514c780401f801e00346979173001a003c6978ef71f963bcc1f68ef90a923f140f0805b1c6203cc0d5400f809a4a9c007804d001a007c057806900764a6c00381830be208cc7e891b905ee0c947b6403b809a02c450e8549045209740fa80ef1b8a06fc6c14035880e373200fc00d001e00941f8804d1dee00d400f929a806b326c50e8549045209740fa80ef1de606fc718401f8306001c2f8823302be46e47b680311dd1003e007800d003e0134005801d015e01a46d5836d069603bc6c1922b01ad007e007800d009a02bc0348dab1b8a0db4279400f80160074007800d1dee3aac111834b025e035a007c00d1d563bdc0a68ef2801b007c01d800f001a02d401a95230016017c03780bb26a6199a05dcfcb03ee303450e829880bf07dc1f28fcb0016287400385810caa017c0378ce9181a33b410f870106d2146c0dd883f108a40ac403884b0c1218143ad85df0a8e1c840c18f3d03660324085808705560a941568301096e16747a8868b09560b2201ac00d001602d401d800f017e034c01884190676001c005801d1f9628740c185f7006a224c0378ce919ce15249d2812502b60ebc05d810c824b3f2c0188419067614a41f28ce5252e21143cb80c90216069409240bf801e003400580d3007600347e5800b003a02d400780b1017e3f2c0378529143a060c1dd90a1027e4fa440790d527a64eca09fcce508ca2ec205ac03b001a003c05a9353001604fc3338a1d1f9607dc6138298827f02d401d800d1f96338401d800d1f96002c32a889d1a9a003c2c081f7184e287409f8d5b028314949f48a390b823cf45c88fd4827f3f2c613813f093902d60068fcb0076309c007800b143a00740698529016a224c041829903923f52092c419006228740b08fe9076e15c431b85a50b46075c363803d0f1a0dd47c040b58a52060c064810b010e0eec19e844f141e1e0c9a5817329a2076201dc075007500d64498031143a22bc05a803527d23fa201ac03108320cec01a40d38306287400e86650a52049201dc00f001a002c50e803b26a6034c333806718a6102a069c00f001a00ec9a9800b143a160432a821d00ce37dc6f98c5307e20da438080d301de362409fc4830b5d00ee0c1800b143a0074294803b0cca04961fc85f104663f44389854123720bdc13085650aba424c1678f51096900ee50e8007043a019c6f88df305b2314c261401f801a3f2c94c400f801a3f2c94c800d001604fc06c800d001e007c01d8125027e44ec00580d7003904fe006800f003e00ec0928fcb001604fc32d8fcb07ca01bc66c8ceb19da009c9dc883f0192042c40d932724c2005487f413f87ca01bc05f8cd919ce065c67541259f9628640378ce919d6304466c40d98772036c06c85b7024900ee03a801f801a3f2c94c800f001a007c01d949d1f96002c09f865b1ac60da46708d61048e35347e5800b0192042c0439327002a00bc7b8809d23320ae417482610cfe53a45b0413f9f96358468e940d1abd00ee00f800f001a002c01d949d0192042c9938015013e02748cc82e91faa19fc253842c80773f2c01d40d9877200c4064810b208a036c8cc85b71fd2) (q (ReplayFast.packedGroup 6 0xc6c29a81d48097012c08b40c78e0e031c51a811727c60fa413c8549295230d208bc3e901ba108441f843701dd02b6000813f02e6055444e8165083618a40a383ff04c613049278257063609f4691838903561c6c3838b6f022e2fbc0f784d709b230045f38aef069a02b402e824d02c604aa0b2d24f0636347c0b28d6c83ab0004927831b1a460e2438d8bef03be1454694404b8806012a0aac1d502e6106c09f800107fe098c150924f0bee095c18d827d20761c6c38381e903fa195c9bb817502aa435c148858720d2139427383771f66006c1af41e98776348c1c48bc683ab05cc0a3924f033d05ce09f800102e604cc0f481939ad6503c68f4173946a04fc000819302e607f40ea81e915ba08ac0c1904324564c042e093cf051a00bc01682550a72303a0f4ca3503b3079c0138197a456065a0eac14704c60a840008c29033e2b741159043084a4c020b9c67d02e5064e1f485990a920eec33e81c907121c1c5e38bc30e361dec2878bb8827f00041228d41032604fc41f419399ba102498a8d40827f143c42783ab245633d2000c001027e0fec191413f83aa49fc000924f000204fc0c98245113a0fa413c81d900da031466c83c5004e089481841d99a02335c7d38409103a210418d81bb2121064e12280dd07b203740de84031f4e207442081d907d2064a0ecc31b212100067dd8000824701dc0914001827e000407541d5827e03aa062c06d0a3a33649c18596800349fc06280010267548c33e40c5827e031c09f8245018a01b4a078cd8818b503c680400182662bdc099813f146a031c09f80dd15ea19f40de85e10a3a0fa49d0883d104a20fc40d902b03e22b7411590930a8e180c1ce83990e02000484883a70cc2148c44b845d018a2882099c13f24fe037457a83d9044a30440634055a7d200c420b833b04c60a840ea805506ee0a1c5e18fb10b1a0ebc1698133219901569f48031082e0cec13182a10a4a07640f588991f0201520ecc2570bee4fa401884170676098c150829103b23e042c6901c83b3105c292804502ee12cc94592d483ab00c420b833b04c60a84859801b030e43847c0820b05a506b668c8cdd256a352c11284090e0206b209fc1d9027d05ce0ea8eb0827f002c09f924f03d104fe00581e9027e07b4115904306b600b433d922b030614940b990170d3a450a0f6d487001504fe00581e903e24ecc00a85ff002e07c456e822b027e1a0429e914283d3051c248819e83b3002c018841706760d6a0e9d48b097d067e06e819f03a607640e9800b2632002c6a08fa7104213d418d8d6d044a43da0ecc0dd0016347c0ec8a9f1d6107662cc81e083a7002c23e841b0a4a41841ad419f81ba002c0e981d92632067a0eec00b03fa4b1c6088701045a0c7c7b4419f801635046b58d671a9e347c0cf8c1103fa06ac10a831e83b3002c23e852501920d6c085867b20c248dc61f41d59af230b460841d381ba0fa42cc81d103c207260e48d1e83a30324005852506b6042c33f83bb0d8a48dc62c41c99a8235ac6718cbd1a9d070601386308373002c0c641b3a9aa362a0d6d441037506ae287839681c70fa40718606833b0fa4617414f80160672002c00b000a1d0c0a7419da2e6068a01dc03b0c0901461f38023044e067402841a58a1e147468541a18a3a143c6cf419d892653da0aec41b02b9066e357856a832f33c429c8d1e83271484210416188fa106c165852302b6203c32c872f089a112409d932502c106462fd8b95249a0a2a0bfc5e10ff654b20bec7130cbe04320b9c10b28fa48cca8d41658e02077a0b0c3530f1d038608191fd00a60f44070415f806a079a0aec72f0caa190a0abc409080a371a0a6c5a7160503f607e8d5081e703cc0c9414b877e134a0a0c65d05c104fe86d8c89212504d603980be825f18949ce833b0bdd04b62818d708253140c825412781f203cc53441258922145c5df4035881200d208ed221262d044602e8632821b17c490140ef909e0c62072c2c30a1e038e83a93a081b31c8485b40d7844a02da069cde9000e379a05fcda5000e369a05dd24f1b5902c6117819c815f040ca95408b8e0e01e61f6854f237a01e441083c9279901fe3a18655000901e61f6946880c7105c1d8844d01ce485a02fc183110a0c14044808b27e2475202dc23d236a3f440c185ab05ee0244194401d8306445c11880910041003e3818442801b1c1c28780b68017002c0069173254d0036007800d0772108c00592a6801b002c0068edb1dc60fa46df84091db230bc9538edf1f963b7498a850f107e213c03c400b803a31d4005401f88062f62005c00f293a007c00e800f00b6002c333800d07ca3f2c50e80c90212108c99385cf005e00b4869843314fa414c0bc84f90a4e4ff4210883f109e206c9308027222e3acc75682b51d5d016e006801d1f96002c00786551a76016c38d801f03a60f947e280c90212108c1e683d107a64c9c02985b50b82173c00a8029042a04d40ea836302f205bc29584e301ca044c326824100be372c6e28dab0a9e07fa02fc40900c6211c210405b8e021c0c781401f803a003c0068dc322e6003477c8c9b001628740cd8ef5003e199c29380c902124c9c1368178803f003477c8fcb1de6002c44e865528a607b4755401d801e0034005801d000e196c69d801f07ca016c1fc805f19b6) (ReplayFast.packedGroup 6 0x2c6a056c1fd1f96375427e80ad016f2a746ee40ad87d2516416140a983fa375c6da940f153a381a04cc00d00b202649f1951d031902660008059001a4f8c04c80a9015a06349f18fcb016e032c27793e303fa2a7479f40cb80063b0205bd1cd1f9607f454e80031da502b69f1818d03fa02640548fcb015a514c0fe8a9d1da902b654e8f60815302649f180a9031a06740018fcb0c524f8c760822503b902a604c93e3031a4f8c06a8fcb281e3b3c29c830b1c55026604c80a927c607f40ce8a9d1e3102a604c81fd153a3cb204cd3e3013206349f18fcb033a3c4c2818163056a0eac21987cd1c6d02669f183e91d763c5404c8fcb01ca3c9a02cc04b016e00040568059015201b40a38155071a0fa42f08003252e338c41e93af19aa060c1a740a9815a016405b80010196336428580a90561032e03680ac80b302b40008058815b003405680dd2a4602b400680b70002045c05480ee815b000400680b7022e032c05680db0006338a0aad24f19d5036ea9180031a9e549c2628cf8815b02dc0568cd909de338a056c00d016e000c68f91cd0159032e000800d016e045c06580db181a049a06dc00d0196548c1f48c2f183e049a065c001016e02a406582b319b1032e00681fd000202dc05480db0192042c7b680152332032c27c83e9056230bc68d41178152343408b81551aca14e42628cfa82ab02a408b8c2b024d04ce08590ec824f08ac56e9301021617041629058822f07f46908fa7103a21040dd8d7529660c7c10a8c112a2102de00680011a86091405b949d1a7902de0ce8cdc803f07f406d400d8002003405b801f0016045c55a806d1f7601dc0d58dc4822f000400680b7022e007c7dd81a0822f045c202801f024e142c03682b100ee36aa093c40500163eec04684fd056239440378d94824b47d45344117803e035c03680771b8d035e0058a6a818f098c15081ae803f098c15081af018e101498c927f01c22bb415880d7024e007a063d3191f76031c38381df1b6a01b472d40c79bf201b474a40b7816e012a062cce7185e11646a940b78cfa02dc131804a816f0034691800101520fa405b8129272a3e9c1cc84371a3d02de05b804b001a348c00080a907d2031c07780c504f103be1f48503280a3402063c3e90a06108441f884510361e5c7d383991d6210cca4c80c90216075c91b85a90d9634a205bc00d000202a41f48ce51a6634840138fa703ce20740368d651082343421081bb09f235d41be8fd48077098c00584ca801b003400ec26303250036000800d018e3eec1f4801d26322bb4210883f109e00d401d913901d2026438381a8813339ec0368dd6806b045c6ea401f8e0e0c9a00ec4050812375a006cd2b001a00c412290430002350c00e83e9252e20fc8158d19256a12e40aa401d9a56003409982450002350c1f49297107e40ac2818389256a34640d682250a5254b45f586591a91003600083e9001a007493f80d5003e37546eb8dd91ba2143ca1e8471088a377480892970e4220f441283a523c6095c2fb85711519007e0f0818c803b0fa476f8ed9185e36fa006c3e91a7a350c6178cdc800300d403b8035003a0004006819f013214740368341003e2274a91815f004e36aa00fc01f0b2e03bc41f4035803a0004006819f0016037420b83b1087e00d404680dd00de548c0b240358016037444e8e69024a00d421b9315027e210489b883908d9003600e81a5001a00040d080b700ee002c55a81ab8a92145c1f4806d06820e64410881f09ea3ea416840b78002007400681a5016e0686046804b0356002c55a83e900de068421b83d5103e20747d4884108420f0c9f991168357002c73481251b2e39b41ea84090b99069600e819f818e064e03b8173818e002c24d40c79b7e002c0368e62801b00740068001018e05cc03b81730a2e01b45d68daa82e7002c09f806f02cb084c6ca413f8016394411a8d96818f023405bc077013301b46e2408d80162962025c00b0345003600e80010096023400680990a1e02da006c00b01ba00c47318e5304360034074812700a612241048150816f1c1c07c80b6811b002c73c80771db9012e00e800b01d50076025801d0096031c9f1808d000204fc06e816506422eb4185806d1b5e3604201853882cb05940fe940f153a01b46ff416580da36ca09fd3190095031e046804b0002031c09f822d00a650b407481730e0e361c0b28d950a8629a20b9c225086e022a0b2c51724a104fe6c380d71f4e503c1128821103a13d4420816500da04fa0b2c1a109c104fe1128e9b063643dc74e40d79b6601b472c40c7827e012a04bc41700620cec13182a1018d023602580d7003b0074a8e8a2307a20f3489c8237285a2a8c0f8826305420b2c0f180910b820a4c1468351038e40fc0468295012e0604134401d846e44e455183bb006207c400e411780da39e206bc04b01ae045c98c93e301ba01b46d680f9044a00320b1d3e303fa0fa442a8fa909ea210c9d08eb7153a0b0c78c4155844a181206bc04b022e04fc01dc7070a1e035c6cc8e5304ee1024112803a81af1c1c03680f901ae36b209fc2630542078401884170676031a095c25b058e163a08bc04b04c60a840008ca71baa01b473c819f0062031e064810924f6115a056cd4f113a064a025c001015a070c09f81a5018e012c44e87070002)))) (q (q (ReplayFast.packedGroup 6 0xce000800b045e47a46a18d41183a073ca62865f06fa489414781f903d6095444c8f810002001c6a4823b107e213c86080830142027421992de805b005c005801f0002002c8f48007005a35246938d731af20f9401385511afa002c1be949a805b000400591e9005a0f941fc817d006e009c02b80590066154406281f904fe45e4064810b0036466202cc3e5016a35ea02bc3e51ade35d424b9146806f00041fc800b02fa47a401683e5002e00c46908d29252e140c41e8835019241cc870845f19e100b600b80310002002c8f483f902fa352c01980c902164ce4870827f2332006c8bc40178002002c8f48409000e00b400b80371a91005e000800b23d200b40e7806f00ae04a40fe840900b2009c210883f10360e6c21987cd002d01be000800b23d200b40e7800700de35246938d6b1ae635e49c1924280df000400591e9005a073c054806f015a354c6a79147206e03f2056c027071a000400591e9039e1024024802b229635bc6b394ef09fa11c4921883f107a206c412883507360ea4219862b0f9a134c0908cfc80df073c2048eb11a36347c0378d208153073c2048d3d1a82350c6a2806f89fa047202cc0491a7a35040ed8d42805b002c0008007083a00b432e803300020fe48f494c5028205f461b40579a3630bc690402d877600041fc8007083a002c107817d08fe4ccc22780c90216449450784a7013d000e204800300ae01bc01680590133092c04bd173000101be20b803107720ecc2c4833b0002531400581fd0cba12641b882550521015e00184090002015c0168097049647a404c806f027d02660378e68812f000c02b8058805b00b40014059800234148f480ac80af1024000800b23d200b402b81cf0062105c19d94c500b2009c064933924f618f444c837102ee13e4210883f103601c68a3839b086e359a02cc001001647a40cb4057805a000400591e9081235042878031082e0ceca62822f01924ce4915927b21c207ac67a863d05a6059c1b882551a96197c147402da2760002001c0dd005a000a01bc001000e00dc693402d801607f491580179eda005c017802d0016000432e85f1045e45c40fd914304aa330202ac0c906b6042c7b682bf002a466201ac001001619740fe94c5045e22f2001c001000e002c8f4800307ca10240e881d90392359a001c001001647a40038d49183a34f46a293171052210411d835b1a810006000800304c6002c2af4003800200d4059803500e6000c00094c500aa06bc674405580da00d2001c03500e600d400080b3006a000c000805500da36e4674802700ae0c2c6c74055800201b46748fbb1bf900d602a80030802015401a94c5035e0004688803500aa01640008d69000633a42048539098a33fa02cc001000633a461883e520860d6c0188d71185e355202bc47701e500d601a80558002002c7374035806a000402a84070806101420480d3017e381404b8ce880ab000c00081e7004e397c98c8d24806b000401a8ce91bfa3f2c6d240358812000400183e5006a3a646b48ed1004e01542cb883f103616441cd8f65086607f408490d280ab000427c851b1ece0df4064945e806b000c20483e5000200d401380550b2e20fc40d8591073610cc02b8fbb1a21015e7e58d7703fa526202ac0011f7630c4688835b025900d672f8fcb1a49000e98d80018002000c0028071000210040014005819e002a001c00300ea0002001c003000210ac00280031b7e00d401dc031208500d60028003000237440398d990016062c0048229006a178400581f104562b7418f85471bbe146c0714009a6f6002a002c00100e6000c0048d99293a0e2400080031b5a089c1f4800b14b637640028ddd0832095c01d8dd7252e20fc422902b0f2e18143808ddf2202080c0eb91a28077002c00082270046000c026831b1bbe01541ff8dd504f6071437f8d85078a0a9a002c00b1892089c1f480d109ea211411d92970009002600080031b5a089c15080dd001600246ee803b0016195c0fe8c4900a3095c023d1071f663db201dc003000201345a3838914b60eec59b8bc3050a19640228ddf0e6a54a2004cdd11b5a02f4375800b03fa37441c7804707d200249d08ddb107e20f43d1902b104a01446ea803b1bae46340148f6c8077002c006cc4906b500260058c490a06143c002cdd706b63752001c069000300340019523007602640008009001a000c02c80b70462015c0fb90570ab6158c83c9117012a333c30a8004813301b4001800900160034a9180dc80070004004800b013202a405d80771b32367c0018da0817702a404c80010012055c6d58dbf004e05a205bc00b1b2d02a67dd8058813302a4004800d016e026444e80bb00da002c0638409009201bc1c6800b07d23944734854f044a11c40bf40bb80da003404c889d0012002c05d80c780de39c205dc059001202a405b84090092002c05d806f1ca102ee1c6800b07d2153c112817f08f6049205bc06d02e502b600e8e6281530004004806d01ad02660dc800980b2031c004403581763772004c001001a016404c80a927c60354004931901ba142c0fe80b7006a032c5d680ac81972a746dd4035820200d205bd27f00b102b654e8dfe806b503c6d9400983fa36b405680b727c6178406e850b1ba20e3c1f48445252e461441e8d85104a47d48c680350012) (q (ReplayFast.packedGroup 6 0x3160008eaa8187000476640bf8002395a05ec0011d8502ee0008d1c816f000476540b58002323a059c001192102c60008d2e815b00046ae40a98002309a050c0011be902660008d9c812f00046f74093800237c2048c0011b61023e0008dec80ef00046704073800237ca038c0011bed01a60008dc280af00047e5800b19c207f48948001001607f47e58c23184e353408580c906b60a64162816f1ab6358c0899151227e135201ec00100e200f40348d591e8a3a247798c752a3a496c78d8f471d8608540e0403d80023eec02b8d09007a00ec68e403d80023eec6ae8d3f00ee042c117834901ee358c6138629019201bc1ad803121c20b1401e808702de356c02186db04fe114452e872317d22ddc514845d00e501de00080271f76357c112863080e7000469f803107f23574314824102fa44ec8bc80b11fa2358c07b8d5b03121d0468e872321c2153436d8bff03362f7a038c07100d2098c7dd805680e300040388e8900e201ca03ac02b214620ac42f882d112215cc20a872302221352039c0011ab23d1479a8c7524b63c6c7a382151f5d01be085806e80e300047dd86291a1234bc6ae8d4d0ae600041dd8fbb1a9a042c61383dd06b603248428a1f010e356c7b88bb280d30004744805984c6002a02bc0010016342201ac0011ab1007e0008f1a803b0004792401780023c42006c0010016399a001cd3f0003000c131800b001a000400381228007005c0068003003e01cc02c4003801a000c000800719d647a46e64017801a000c00080071bb9003600b8073002e0134006801f0095003600e8001001a4d4c00b80031b3237546d6800b0cba07f411780fb0a1e0a4c1118a6702d62d1200ec01700e6007400b804d0096007c260800107f200340018d99001619740be80431bbd007600b80730006000400e800b00e2368200ec01d003f419c006401d801a000c62480351b31005e00b8097003e051c0754017802e007400091e9001a101c9a98068803f005c00e84070006007c0058cd700ae024200fc017003a101c001800123d2335c00f8068802f005c0a78000802f00048f48017001a01d49f181bc80eb0074001800123d2003487d8cd9004e005c28e865d07f20f94a6f93a0802f000c00b800b1f76335a00bc001001a000c8f48c0d006a335a006c0030002001c0068e0d00ea003400180010bfa04d400680030002001c00b8dff00ea002c03b8031011e410c6dd408f800600040038ddd004a164440f8fa907d6143c21b82a91b2248ac5328e0680ef005c03a800d0006000400580071bfe319c6ee83bb0a1e10dc15481a71b21005e001800d000201d42fe8135001a01d400580770062410c00580030002001c6ee802518ce0fac6dd80171c2a15441ad8e0680ef002c0008003001a17f406985370006003400080071bba01d401283eb1b76164440e884100ee005e0058017000101de00680030002001ca3b8e1480eb00340018001000e33ac8f4800b0246373202bc0570001007600e8003000236fc8f48cdc801b003403a800d00ee023a048c00b0131023e00682630016000c04b8cd6806f08448ac8020801b00340478073006d023e048808e806f00dc0018cda811f003404b8073011e0f9401b800d1a6a4e1c68b40919f820002047c03705b6003201bc00d014201cc054800123d2000c6068001047207c44428fd1006e224c849825306ae02440478092815300048f48003168e0f9428e93b1107e206c8a3807319b1028600091e9001a000c0398cdc80b7060c14e9092801b0004006800b22e60732006c407000600048f4800d00b6028466b94971b3d02869bd800123d2000c5a383e5080e032499c81f900d2525c6d991471046117c3d581b280d3000c098405b80d2016c000800323d2335c1f280a11b424a5c41f881b0c02151c17a40a1800201c689d80dc80b7000c00091e901ba2d1c1f2805b1b2901a69bd806880df0b147ea406980d24ce2036c10b01923f540b88371028901a600083f903f2032422f810b2332006c117917904fe063a02dd147103a21049dc929700020fe4001817d22763822006c0031b320034018805b1baa08ec41f87a32086000c00091e919ba0fac6d680c921c2117c100930880b70034001805b006636b202dc00d0062000c6ec8c49000247a400380c91eda0d6c08582c5246e05bc5898dd702f2377c52e86cb01861c8c1428b59000600048f4822319b900360018dd9000247a466e83eb07763744a1e8dd7001a375411d883d104a428c0149084801b000c00640598002001c0058e70800701b40014057800e016a01bc3bb000208e40f894c51fa2095402040338076002a00fc1f30001000e00180011f82012c00f8031000640fc000823904a100b632f9224803f000c0008fc101ba07cc025400380da01a4001401787f205f2001c097003e000c00b80ea803f000c00b800123d234141f28d011a1a037420485030b2e20fc40d914727c6343a00bc0170016007c2048001001647a401680330252073c210883f1036015c117803680af009c03840378002002c8f4802d039e00cc2048129084220fc40d848b109e0e340248c171a3e1ff40649277086e291c07483990df60b140bc854729da14aa019c0170016007c000800b23d2001c6a4802d1a82351411d88451096350c09480331a961c8c36587030eb1) (ReplayFast.packedGroup 6 0x2a01dc2a102e2051c99585e1000600040a7800d009201b400f84fb08e20fdc0ac884d26ea00ec00b406d828e0034000814f026206fc037803b020213e40da80168003051c0008055a632002a027c3f3032900e6937804e806f08940454033800e01fa016c735014900a61f69104801f0fcca184001801e0034014802d00660fd424884150092002c86c9353002e4cac01585e1245604040008194805b00b4019c59900fa002a016c00b0262049c00f402980120032007c00d006600bc006800f0922000c0e7800b086e4d4c0d481f704562b7418f8547033a0e647df94e6801f14dc005400d801e068c00781a1001a04441fa80bf0052036c09f805527c6155a014c11107ea04fc21b854d0732208c3d580a6801f002c01c802d04c60a8404f800f00524f8c0364029801e00a4036807d026208bc03a4029801e063405387a101f60fd420a804903fa3db401484012656005c2f0819526ea0404915814e801f02cc05a85990c5203ec11180a706961e843d381311efe3ea42f8822f019200c4870845f020211dc0078037003a006c0c482fb0ad20df432f861f051e4584387870904aa072c22583b6816b008c2008b29265502ce07d8223014e0d2c3d081cd002d029e1fa9518813f00b401c800d003e528c02a80d1019200c49f190e102c6088c22f800106950156015914b00f900b6005802f0072003402a822f00aa000c21b8027039e032452080a900ea02b41cd8819104a4c5c069803121c2117c000819f08ee00b203ac1fd295d00b60018437004e02b42a68479041a13e428886fb033a0df432f802d111e1e4a02ac1a90bc21c1c1128f05000500e600680bb0016074405e80fb01920fd405a80b31d62032c21b92e91032207c4128fa9262e448401c80d5018e030c018837d0a4e49ec0bb404f8be208bc89791a9221100f625283bf093d00e605e803929ad0036006804f034604fc2cc849100fa00f2027c00b001a124401e82630542042c2cc8629260207f406483b921a6021c03e843b02620d6c037841d094e12a4087400d892200f402780bf01b6071c09f83f1228e019c4108819001a212c41a840107f205f489d81170a66055436587230a0a41cc3ac8a690df6120c0a5404f8016124401e8263054201d40858629019248dc05281d900aa035c31480dd009e01b603e8144809f00c47b6810b019248dc0528629009e1f349fa809f00da006c05386cb00861c8c144828502de29740ea40a783362a6c8b7404f80623db408580c9246e029431480a70d96010c3918289050a3f540b784ab14ba18440278ad6814f10ec0188f6d07f2042c0649237010e066c03783db095608bc086812f04fe029a06ec10b019248dc0528087077610742279125141e027c253820e81af03740a7815707e2153436591470282208406b80ff8f2e00c407f405587f2042c06492370a4a19fc1ad805520720a2429f82830336088c5a841d98c5206341c486630802007401f932a814b22549bc80a480eb042c248803d0c523ac405980cb019201bc1ad82c5080248dc063816f0186297402180c30e461b2c03a80d500623db49b1828503ab2ccc56b41d18b3201f406541cd904a4c5a0e4c401027d071e09f8a3b0aad06360a280cf031907167dd802e838301ac0b841b1844a009c809402f805e00d20a0c141262d064610382d28297041425d4141905a1e5c867405f8ae62ce2017c057028e068c02b802f00be2904054811b83fa044e1158183279e0f8404ac18304564f3c04a8255142d02560c1822b0321017e02b802f00be4f8c04a40458226045402240958cba0fe45208077015218a40a0817d021a3a941eb841d033a1c3428f9007087245f426d84e924fa067c08a8ae880bf02ec0018b27035208942a78fa7104213d48e0402f828e00bc0d1405b91262214181805e808b1f440cf402f811a051c017867d047200c40f8805b207d01060a887d123a60604983402f815a29040548629077619f411c81f11f0a01147c4802f0b2a0e2c020832f173206c42b286d9012a3d4452291eb038102360a381a3011a02ec0018077015a15340e280d307f210540be913b033a03dc0af851f06d6046c391875d117622e440d88350296451a0e2c3f9015a4c5c416879702fa03dc867408d8176000c01380ad0a9a50440d44057807a015c08893190119015e01a803d807a3eec0d0403d80ae00f2000c001079d03de00080f68387000483f41c18002422a0dec0011eb506ee0008f568373000465b41b3800230820d6c0011ac106ae0008c24835300046af41a580023a420d0c0011a11067e0008cf6833b00046b1419b8002332a0cbc001198d064e0008c7c831f0004629407b800201ea0c6c0011ea9062e0008ec882ff0004747417380023be20b8c0011db505ae0008efa82d3000477941678002326a0b2c0011e8d058e0008f4482bf00046ad415780023d4a0aac0011d15053e0008f1c828b000478f413f800239da09ac0011ba504c60008ca4825b0004791412980023d22092c0011ebd048e0008ef482430004733411d8002390a08bc0011d2504460008e888203000471c40fd80023622079c0011c8903be0008e2681d7000471f40e5800238c2071c0011ded03760008f4c81b7000474640d780023cda06ac0011d7d034e0008d4c81a3000479a40cb80023ae2063c0011d89))) (q (ReplayFast.packedGroup 6 0x2e845f2807b05be02ac3da87bd01810036000800d034a17dc00b800d00220444003817f027e10dc00c8121001e02fc2a791bd0436208440c84f5104a449c08b803302ba15c42c284bf0aad003e007800d003204840088111086e005c003817f07e607dc82b8547020d00660068011022210dc00b800702fe493ca4680bf0aae46f48e6881902aa209420d81d2802f0034003817f01b6005c09080110222047c09f4017801a003c0088111027e10dc92780bf045a001c0bf805301d200da008cfbb000200340d2800f801a001c09f81a10802068a006c00d0022005c8f4806b001d00460088017800e0036035800c80271c1c07c843700f1003e000816a801b00347dd800e801b003403280b0801b003493f800e801b0034008c065000206b2006c00f24fe003c03281a9001a0a84009841b0022227406980a902364ddc05d85710ba100460d480170cb2004200bc1a9002e0064008c19d0e02077c00840198836056c40780b902760d7409583d302c1005e05681a90152041404287d1026e0c6c07b802d179a1bc41dd8389006243b4020401380ca003400780450352057c283801701a6227405680130a92196429980f7003204f45738fb715d5006644e8483020a1f442d891eb005a050c21d8bed0172162c2b3401782be4734008401380ca057c28381a9001a02b42a480130a6603dc5f88fb717d5004e03280ad01520a8400780170906041404287d123a616c400991eb158a050c254843b087212c497f80890db21e2404e8fdb030a0aba00bc00d00ca057c2098507001e01140cf847b2282034c20c801710b60364a1540178352206c7d3867d0175004e2418105010a1f442d891eb158a10ec21c92ff21aa1b64854809d01be0eec00c841e8023493c05d400d801e49fc006400f802205a4032800f002202c40b984370a2603e4383803724a203142a385492266038a008c00f00ca00040088129006a0c2c0758115153e493c0b281630a920fbc18580bd07120894116912325ba2b640bd8359060e04ec7d08b0f054a4be2008c00f054200040088013037a10dc000830b032e070c01b807f016d004e05284370a260c64428881d07aa03e4383833f24a22a7c08e81b71b0d00460328001035a003c21b851300ca0ffc0d4801102be0d0c069889d0055004619f827b033d003e0b8801f2656144c000800d001e04b40a780e1020229bc1d5884d045a4b747bf905a801f144c000812d153e493c0a280cb0712152c112822d063614d45a1400d80ca000a000c001001a0044007805700ce0482007c01322e60004008819318f6004c014800d082a18a4024817f027e0e3421b85c3017e003c23b847114d20554081801705c900a60008011001a0482008c01322e601ac0084017810a039c13082cd05ad0046006817300263eec008800d01f205a2008c0130052005c1f785e1001a1b8c20a816702d2144c21b801101ca48bc2448139026e00bc01b80c4805f021408180af21da028c9e482d321aa060414e4029802e0fbc2f0800d000210547dd80e10052054c0b480e5086e0042014cfbb002e0fbc2f0800d082a01241c6812302d210dc8f34017801a0702009c00d0002068a006c01300ca00bc00b8013009a0034000819303e200a411c818311264f3c04180388053000409f8013004a013400682390b3218a42ab83bb29e615cc98b8827105a206c3cb80290c0204442a394eb029900be009800100fa04fa00bc01300020722009c013002e00bc01e804f0a2608dc8f4913901d20cfc08180f303c61c1c0b6404f84c60a84000819300fd00f6017801304c60a8457b81b900fd00be009804f26a6004c0278239005e00040d08017086e02a413182a1067e067c02d8001034200bc07c80ad0a2618a406983bb29e64c5c2b9806d00be209c5d5884f013600f41958b7e809f00bc00081a10a26005c0d4801301f21c1c8f79250805702b404a83d48027022c00b80010026018c21b8081086e47a49f180f9005600dc052402b81f247a420a8049031603542f0802b009e0c2c077408187da02fc8f4817f0bc21c1c01d40638026005c0e280bd23d2503c0b240138116005c006802f01f202ec2898437013e06a401383ed036606ac054826305420e34024839b067e454c2188819103e208c0cf815f08ea11cc3d688251f52018c073803d01a61c1401584bf16f2111c2bc85770cde0204009817b02a245e486a824105aa02347b7409fa37a025640f8fa90631023608c87fe8117005c000808b23d23eec04680950a2603e404f80a5867e0c2c079409f9b0e1c1c9284095817e06c40bf408d82ca06c405e408b8c52003401780bb011a073c0568027086e0e6c40c8825262e034c018833f033e05442b48513175a06a4117803102a2061c05d8027086e02b41cd881f1f52153428980a904c60a8407c82b7224249440ce815f0df6197c073861f0322033417d407f83e2044a00bc2630542005c0018131046e07c4a168094802303b408a801127ad01b62b98a98802f01b400084150092000c09f91e90a264cac2f080f901164f8c00b802b009e01fa045d1e92656032c0a2854b029201fe185810080db071400f4001801600040a391e9001a01669a980088077153c8de82252871000602a805900762c9c1c6814700020124036815f00ae06a427d84370bc21c1c552406d8802) (q (ReplayFast.packedGroup 5 0xe0008003012200042488005000e01cc00480690436002c00780988007000424880050bee001c039800900160264289806911160bf410f80f90006202c83588551112137a004c001002201dc09a807d000204d40068091002201dc00483f1228e208c3d580f526110046000800d012247a4039822500123eec047800f802604d2006c001031e28fc03f40098002026400680910012547403b40098002003c006809100120262007c0010b3201f409a400d80020264008800100e20054039800123d201dc0078007031e04d41f8801700861974049801910461eaca6a80fd0546069c00683ad083900661f89146802f00040c7835a802b000409a80cf263201da008c001013200040c78011011e00542938005012e001c039800109de04d200ac001031e0044064837d02f2042403b800f00e6033c09a40118a5201ba007c001000e0012006c263054250ec8738f6c800b003400280a1011e04d421b83ed147e47a403985e10e0e00ec0d78090801b01dc09a80050802003409a8005011e01dc51f818f001e0214117888503063f441818089279e0a7a007c0110121003603b80fd026a0014047800f0132033c0068072801f03c423b80250861003604780fd01e204d40028a3f031e08bc02c8075012215640494005809601a404780a1026a10dc00580990a2645cc039831920aa2022001c3670e0e0cd2000c00100060014006800b23d206b40968059016e003c0948011886e03ec1118486801f002c02c80b723d206b409683f10192065c1ad810b246e0494021865d0376451c2a686cb01ba03fc4104005800a002c0064005800a4c6400640058006003400081bd025a00140d64003800e000c02a800c800700340058003001a098c15084010262095c007818d03fa195c023400f801a1004995924f0196089c12b81310192098c1508599001e152c1c483ff00220eec87c8b652812284402e8ae08023008c11385f7019200c48758f6d0022075c00d817b033201843ea80e90f524d02007d32b0b320024065854b071203240859237003a00b43658bc5007e2d2c1dd828508b1000e00680a91482002c0078003015a07f432b8050800706a41ff8035001a002c0018a41015216641ea8009103202ec41280270bee095c00a80d307760e1425f90f902be15c420d81e4802b17dc00583ef006243ac7b681d7002205ec112946a8023095c859906902a2008414286f702ea10ba007c00d001606a452080a9000603241ad810b00de057c91b8087058a06740b78451001e02b49f181fd0cae034c7b690d7239a005486a81330175003e064800b04c6051c2cc85490d9600240168389144a) (ReplayFast.packedGroup 0 0x4800b034600040018fbb011d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38116 : (runProg 6 (evenMask 217) (s38116,get4 s38116 0) p38116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h30 h36 h44 h56 h66 h68 h71 h74 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1037,Z4728,Z1037,Z1037⟩,⟨Z1958,Z5862,Z1958,Z1958⟩,⟨Z2771,(R Z7162 u71 71),Z2771,Z2771⟩⟩,⟨⟨(R Z429 u10 10),Z3809,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1236,Z5127,Z1236,Z1236⟩,⟨(R u101 Z2310 101),Z6332,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2939 121),(R Z7451 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z701,Z4192,Z701,Z701⟩,⟨(R Z1473 u21 21),Z5361,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2439,Z6932,Z2439,Z2439⟩,⟨(R u30 Z3173 30),Z7674,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u65 Z859 65),Z4472,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1654 u94 94),(R Z5616 u36 36),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2621,(R Z7054 u71 71),Z2621,Z2621⟩,Z3307⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3639,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1111,(R Z5038 u56 56),Z1111,Z1111⟩,⟨(R (R Z2032 u36 36) u56 56),(R Z6069 u104 104),(R (R Z2032 u36 36) u56 56),(R (R Z2032 u36 36) u56 56)⟩,⟨Z2802,Z7303,Z2802,Z2802⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3859,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5156 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2353,(R Z6536 u98 98),Z2353,Z2353⟩,⟨(R u121 Z2973 121),Z7482,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z739,Z4268,Z739,Z739⟩,⟨(R u30 Z1513 30),(R Z5413 u56 56),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2455,Z6954,Z2455,Z2455⟩,⟨Z3211,(R (R Z7745 u98 98) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z911,Z4536,Z911,Z911⟩,⟨Z1737,Z5740,Z1737,Z1737⟩,⟨Z2662,(R Z7077 u71 71),Z2662,Z2662⟩,Z3372⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3691,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1148,Z5074,Z1148,Z1148⟩,⟨(R u44 Z2171 44),(R Z6121 u71 71),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2850,(R Z7372 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z4052,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u91 Z1383 91),Z5178,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,(R Z6620 u104 104),Z2382,Z2382⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7533,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4336,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1560 27),Z5481,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),(R Z6995 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3263,Z7789,Z3263,Z3263⟩⟩,⟨⟨(R u27 Z954 27),Z4600,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1876 37),(R Z5774 u36 36),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2685,(R Z7109 u71 71),Z2685,Z2685⟩,Z3441⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3755,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1199 u71 71),Z5093,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 Z2230 44),(R Z6160 u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2903,Z7409,Z2903,Z2903⟩⟩,⟨⟨(R Z666 u69 69),Z4128,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1401 27),(R Z5271 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2417,(R (R Z6893 u71 71) u104 104),Z2417,Z2417⟩,⟨(R u57 Z3110 57),(R Z7648 u98 98),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z809,(R Z4408 u56 56),Z809,Z809⟩,⟨(R u91 Z1598 91),Z5534,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2580,(R Z7014 u104 104),Z2580,Z2580⟩,⟨Z3291,Z7835,Z3291,Z3291⟩⟩,⟨⟨(R Z1012 u4 4),Z4664,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5819 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u37 Z2703 37),(R (R Z7137 u71 71) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1073 85),Z4965,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1962 37),(R Z5871 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2777 u56 56),(R Z7166 u71 71),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3814,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1245,Z5132,Z1245,Z1245⟩,⟨(R u101 Z2317 101),Z6341,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2944 121),(R Z7462 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4216 u36 36),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u30 Z1501 30),(R Z5379 u36 36),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2443,(R Z6938 u104 104),Z2443,Z2443⟩,⟨Z3186,Z7680,Z3186,Z3186⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4488,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1658 u94 94),(R Z5659 u56 56),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2630,(R (R Z7060 u71 71) u104 104),Z2630,Z2630⟩,Z3311⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨(R u30 Z1115 30),Z5055,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u121 Z2096 121),Z6080,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2806,Z7314,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z518 27),Z3864,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1331 u10 10),(R Z5161 u56 56),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2366,(R Z6552 u98 98),Z2366,Z2366⟩,⟨(R u121 Z2977 121),Z7503,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z747,Z4284,Z747,Z747⟩,⟨(R u30 Z1517 30),Z5432,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2477,Z6958,Z2477,Z2477⟩,⟨Z3239,(R Z7756 u98 98),Z3239,Z3239⟩⟩,⟨⟨Z920,Z4552,Z920,Z920⟩,⟨(R Z1788 u36 36),Z5750,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7081 u71 71),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3378⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3697,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1169 u21 21),Z5081,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2207,(R (R Z6132 u71 71) u98 98),Z2207,Z2207⟩,⟨Z2856,(R Z7376 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u74 (R u68 Z602 68) 74),Z4068,(R u74 (R u68 Z602 68) 74),(R u74 (R u68 Z602 68) 74)⟩,⟨(R u91 Z1388 91),Z5182,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2390,(R Z6626 u104 104),Z2390,Z2390⟩,⟨(R u44 Z3066 44),(R Z7543 u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u8 Z779 8),Z4352,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1570 27),(R Z5495 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2553,(R Z6999 u98 98),Z2553,Z2553⟩,⟨Z3268,(R Z7806 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u91 Z971 91),Z4616,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),(R (R Z5779 u36 36) u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2689,(R Z7114 u71 71),Z2689,Z2689⟩,Z3464⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3775,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1206,Z5099,Z1206,Z1206⟩,⟨(R u44 Z2239 44),(R Z6166 u71 71),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z2910 u104 104),Z7428,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z671,Z4144,Z671,Z671⟩,⟨(R u91 Z1421 91),(R Z5294 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2426,(R Z6898 u71 71),Z2426,Z2426⟩,⟨(R u121 Z3136 121),(R Z7652 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z816,Z4424,Z816,Z816⟩,⟨(R u30 Z1621 30),(R Z5555 u56 56),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R Z2590 u98 98),Z7024,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3295,Z7842,Z3295,Z3295⟩⟩,⟨⟨(R u68 Z1018 68),(R Z4680 u56 56),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1908 37),Z5836,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R Z2722 u21 21),(R Z7143 u71 71),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5014 u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1972 37),Z6040,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2788,(R Z7170 u71 71),Z2788,Z2788⟩⟩,⟨⟨(R u74 Z491 74),Z3824,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1252 u72 72),(R Z5148 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2329,(R Z6372 u104 104),Z2329,Z2329⟩,⟨(R u57 Z2948 57),(R Z7466 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z721 u94 94),Z4232,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1505 30),Z5390,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u44 Z2447 44),Z6943,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3196,(R (R Z7733 u98 98) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z898,Z4504,Z898,Z898⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5695,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2642,(R Z7066 u71 71),Z2642,Z2642⟩,Z3315⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3661,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u85 Z1127 85),Z5065,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2112,Z6092,Z2112,Z2112⟩,⟨(R Z2830 u56 56),(R Z7335 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3880,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1364 27),Z5165,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2372,(R Z6572 u104 104),Z2372,Z2372⟩,⟨(R u121 Z2981 121),Z7508,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z754,(R Z4300 u56 56),Z754,Z754⟩,⟨(R u30 Z1521 30),Z5461,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R Z2485 u104 104),Z6976,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3246,(R Z7763 u98 98),Z3246,Z3246⟩⟩,⟨⟨(R Z930 u66 66),(R Z4568 u36 36),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1813,(R Z5761 u36 36),Z1813,Z1813⟩,⟨Z2677,(R (R Z7087 u71 71) u104 104),Z2677,Z2677⟩,Z3385⟩⟩,⟨⟨⟨Z272,Z3745,Z272,Z272⟩,⟨(R Z1174 u21 21),Z5085,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2219 u108 108),(R (R Z6139 u71 71) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2887,Z7399,Z2887,Z2887⟩⟩,⟨⟨Z618,Z4092,Z618,Z618⟩,⟨(R u91 Z1392 91),(R Z5188 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2404,Z6692,Z2404,Z2404⟩,⟨Z3089,Z7554,Z3089,Z3089⟩⟩,⟨⟨(R u8 Z791 8),Z4364,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1584 91),(R Z5503 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2562,Z7004,Z2562,Z2562⟩,⟨Z3276,(R Z7810 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R u91 Z980 91),Z4632,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1891 101),(R (R Z5785 u36 36) u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2693,(R (R Z7128 u71 71) u98 98),Z2693,Z2693⟩,Z3491⟩⟩,⟨⟨⟨(R u8 Z367 8),Z3784,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u8 Z1215 8),Z5106,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z2278 37),Z6285,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2930 121),Z7432,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z680,Z4160,Z680,Z680⟩,⟨(R u91 Z1425 91),(R Z5308 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,Z6918,Z2431,Z2431⟩,⟨(R u121 Z3143 121),Z7658,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4440,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1640,(R Z5581 u56 56),Z1640,Z1640⟩,⟨Z2594,Z7028,Z2594,Z2594⟩,Z3299⟩,⟨⟨(R u68 Z1027 68),(R Z4696 u56 56),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1912 37),(R Z5847 u56 56),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7148 u71 71) u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z5022,Z1107,Z1107⟩,⟨(R u101 Z1996 101),Z6054,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2794,Z7295,Z2794,Z2794⟩⟩,⟨⟨(R u74 Z501 74),Z3839,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5152 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2348,(R Z6462 u104 104),Z2348,Z2348⟩,⟨(R u57 Z2952 57),Z7476,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z732,Z4248,Z732,Z732⟩,⟨(R u30 Z1509 30),(R Z5404 u56 56),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2451,(R Z6949 u98 98),Z2451,Z2451⟩,⟨(R Z3207 u94 94),(R Z7739 u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z906,Z4520,Z906,Z906⟩,⟨(R Z1733 u36 36),(R Z5716 u36 36),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2647,(R (R Z7072 u71 71) u98 98),Z2647,Z2647⟩,Z3327⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3668,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1134,Z5070,Z1134,Z1134⟩,⟨(R u74 Z2150 74),(R Z6110 u71 71),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2839,(R (R Z7354 u98 98) u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z557 91),Z3887,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),(R Z5174 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2378,(R Z6610 u104 104),Z2378,Z2378⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7523 u98 98) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z766,Z4320,Z766,Z766⟩,⟨Z1553,(R Z5468 u36 36),Z1553,Z1553⟩,⟨(R u57 Z2493 57),Z6980,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3258,(R Z7773 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z935 u66 66),(R Z4584 u36 36),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u68 Z1854 68),(R Z5768 u36 36),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2681,(R Z7092 u71 71),Z2681,Z2681⟩,Z3410⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3750,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1181,Z5089,Z1181,Z1181⟩,⟨(R u44 Z2224 44),(R Z6152 u71 71),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2894,Z7405,Z2894,Z2894⟩⟩,⟨⟨Z643,Z4112,Z643,Z643⟩,⟨(R u27 Z1397 27),Z5216,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2412,(R Z6887 u71 71),Z2412,Z2412⟩,⟨(R Z3102 u108 108),(R Z7643 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u8 Z797 8),(R Z4384 u36 36),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1591 91),Z5507,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2568,(R Z7010 u104 104),Z2568,Z2568⟩,⟨(R Z3285 u56 56),(R Z7814 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z990,Z4648,Z990,Z990⟩,⟨(R u101 Z1896 101),Z5793,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2697,(R (R Z7133 u71 71) u98 98),Z2697,Z2697⟩,Z3509⟩⟩,⟨⟨⟨(R u8 (R Z374 u4 4) 8),Z3792,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1229,Z5112,Z1229,Z1229⟩,⟨(R u37 Z2290 37),(R Z6310 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2934 121),(R Z7447 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u30 Z687 30),(R Z4176 u56 56),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1429 91),(R Z5323 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,Z6926,Z2435,Z2435⟩,⟨Z3155,(R Z7664 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R Z829 u72 72),(R Z4456 u56 56),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1650,Z5587,Z1650,Z1650⟩,⟨Z2613,Z7032,Z2613,Z2613⟩,Z3303⟩,⟨⟨(R u68 Z1032 68),(R Z4712 u56 56),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1939 101),(R Z5857 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7158 u71 71),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1069 85),Z4732,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1959 37),(R Z5863 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2774 u56 56),(R Z7163 u71 71),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3810,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1238,(R Z5128 u36 36),Z1238,Z1238⟩,⟨(R u101 Z2311 101),Z6336,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2940 121),(R Z7453 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4200,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u85 Z1487 85),(R Z5376 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u44 Z2440 44),Z6934,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u30 Z3174 30),Z7675,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4476 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1655 u94 94),(R Z5634 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2623,(R Z7056 u71 71),Z2623,Z2623⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1112 30),Z5039,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u57 Z2067 57),(R Z6070 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2803,Z7304,Z2803,Z2803⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3860,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5158,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2354,(R (R Z6538 u98 98) u104 104),Z2354,Z2354⟩,⟨(R u121 Z2974 121),Z7483,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z740,Z4272,Z740,Z740⟩,⟨(R u30 Z1514 30),(R Z5414 u56 56),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2464,Z6955,Z2464,Z2464⟩,⟨Z3219,(R (R Z7746 u98 98) u104 104),Z3219,Z3219⟩⟩,⟨⟨Z914,(R Z4540 u56 56),Z914,Z914⟩,⟨Z1765,(R Z5747 u56 56),Z1765,Z1765⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7078 u71 71),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3692,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1155,Z5076,Z1155,Z1155⟩,⟨(R u44 Z2172 44),(R Z6122 u71 71),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2853,(R Z7373 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u74 Z592 74),Z4056,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1384 91),(R Z5179 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2385,(R Z6621 u104 104),Z2385,Z2385⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7540 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4340,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1564 27),Z5488,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),(R Z6996 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3264,(R Z7803 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z964 91),Z4604,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1879 37),(R (R Z5775 u36 36) u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2686,(R (R Z7110 u71 71) u104 104),Z2686,Z2686⟩,Z3443⟩⟩,⟨⟨⟨Z326,Z3756,Z326,Z326⟩,⟨Z1201,Z5095,Z1201,Z1201⟩,⟨(R u44 Z2233 44),(R Z6161 u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z2906 u104 104),(R Z7424 u98 98),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z668 u69 69),Z4132,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1402 27),(R Z5272 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2418,(R Z6895 u71 71),Z2418,Z2418⟩,⟨(R u57 Z3112 57),(R Z7649 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z810,Z4412,Z810,Z810⟩,⟨Z1606,(R Z5538 u56 56),Z1606,Z1606⟩,⟨Z2582,(R Z7015 u104 104),Z2582,Z2582⟩,⟨Z3292,Z7836,Z3292,Z3292⟩⟩,⟨⟨(R Z1013 u4 4),Z4668,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z1905,Z5820,Z1905,Z1905⟩,⟨(R u37 Z2708 37),(R Z7139 u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3603,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4975 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1969 37),(R Z6030 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2778,(R Z7167 u71 71),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1248 u72 72),(R Z5134 u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2320 101),Z6342,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2945 121),(R Z7463 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4220,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u30 Z1502 30),Z5382,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2444,Z6940,Z2444,Z2444⟩,⟨Z3187,Z7682,Z3187,Z3187⟩⟩,⟨⟨Z883,Z4492,Z883,Z883⟩,⟨Z1659,(R Z5671 u36 36),Z1659,Z1659⟩,⟨Z2632,(R Z7062 u71 71),Z2632,Z2632⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1122 85),Z5057,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2102 121),Z6084,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2817,Z7315,Z2817,Z2817⟩⟩,⟨⟨(R u27 Z522 27),Z3866,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u74 Z1347 74),Z5162,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2367,(R Z6556 u98 98),Z2367,Z2367⟩,⟨(R u121 Z2978 121),(R Z7504 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z749,Z4288,Z749,Z749⟩,⟨(R u30 Z1518 30),Z5443,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6972 u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3240,(R Z7759 u98 98),Z3240,Z3240⟩⟩,⟨⟨Z922,(R Z4556 u36 36),Z922,Z922⟩,⟨Z1797,(R Z5756 u36 36),Z1797,Z1797⟩,⟨Z2674,(R Z7083 u71 71),Z2674,Z2674⟩,Z3380⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3727,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1170 u21 21),Z5082,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2211,(R Z6136 u71 71),Z2211,Z2211⟩,⟨Z2857,Z7383,Z2857,Z2857⟩⟩,⟨⟨(R u74 Z603 74),Z4080,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1389 91),(R Z5183 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2392,(R Z6628 u104 104),Z2392,Z2392⟩,⟨(R u44 Z3069 44),(R Z7544 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u8 Z785 8),(R Z4355 u56 56),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1571 27),Z5496,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2554,(R Z7000 u98 98),Z2554,Z2554⟩,⟨Z3270,(R Z7807 u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u91 Z973 91),Z4620,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1888 37),(R Z5780 u36 36),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2690,(R Z7115 u71 71),Z2690,Z2690⟩,Z3465⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3776,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u8 Z1207 8),Z5100,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2242 44),(R Z6168 u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z2911 u104 104),Z7429,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u30 Z674 30),Z4148,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1422 91),Z5295,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,(R Z6899 u71 71),Z2427,Z2427⟩,⟨(R u121 Z3137 121),Z7654,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z819,Z4428,Z819,Z819⟩,⟨(R u30 Z1622 30),(R Z5568 u56 56),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R Z2591 u98 98),Z7025,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3296,Z7843,Z3296,Z3296⟩⟩,⟨⟨(R u68 Z1021 68),Z4684,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1909 37),(R Z5839 u56 56),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u101 Z2729 101),(R Z7144 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5018 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1973 37),Z6042,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2790,(R Z7171 u71 71),Z2790,Z2790⟩⟩,⟨⟨(R u74 Z495 74),Z3830,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1253 u72 72),(R Z5149 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2339,Z6393,Z2339,Z2339⟩,⟨(R u57 Z2949 57),(R Z7467 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z724,Z4236,Z724,Z724⟩,⟨(R u30 Z1506 30),Z5394,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u44 Z2448 44),Z6944,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3198,(R Z7735 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z901,Z4508,Z901,Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5698 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2644,(R Z7067 u71 71),Z2644,Z2644⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1128 85),Z5066,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2117,Z6093,Z2117,Z2117⟩,⟨(R Z2831 u56 56),Z7337,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3881,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1371 27),Z5170,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2374,Z6593,Z2374,Z2374⟩,⟨(R u121 Z2982 121),Z7509,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z757,Z4304,Z757,Z757⟩,⟨(R u30 Z1522 30),Z5462,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6977,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3247,(R Z7765 u98 98),Z3247,Z3247⟩⟩,⟨⟨(R Z932 u66 66),(R Z4572 u36 36),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1814,(R Z5763 u36 36),Z1814,Z1814⟩,⟨Z2678,(R Z7089 u71 71),Z2678,Z2678⟩,Z3390⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3746,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1175 85),Z5086,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2220 u108 108),(R (R Z6140 u71 71) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2889,(R Z7401 u98 98),Z2889,Z2889⟩⟩,⟨⟨Z621,Z4096,Z621,Z621⟩,⟨(R u91 Z1393 91),(R Z5189 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,Z6701,Z2406,Z2406⟩,⟨(R Z3099 u108 108),Z7555,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u8 Z792 8),Z4368,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1585 91),(R Z5504 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2563,Z7005,Z2563,Z2563⟩,⟨Z3277,(R Z7811 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z982 91),(R Z4636 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1892 101),(R Z5787 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2694,(R (R (R Z7129 u71 71) u98 98) u104 104),Z2694,Z2694⟩,Z3493⟩⟩,⟨⟨⟨(R u8 Z368 8),Z3786,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u8 Z1218 8),Z5108,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z2281 37),Z6294,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2931 121),Z7433,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u30 Z681 30),Z4164,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1426 91),(R Z5309 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,Z6920,Z2432,Z2432⟩,⟨(R u121 Z3144 121),(R Z7661 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z826,Z4444,Z826,Z826⟩,⟨Z1641,(R Z5582 u56 56),Z1641,Z1641⟩,⟨Z2600,Z7029,Z2600,Z2600⟩,Z3300⟩,⟨⟨Z1028,Z4700,Z1028,Z1028⟩,⟨(R u37 Z1913 37),(R Z5848 u56 56),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u101 Z2738 101),(R (R Z7149 u71 71) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z5026,Z1108,Z1108⟩,⟨(R u101 Z1998 101),Z6056,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2797,(R Z7297 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z504 74),Z3841,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5153 u36 36) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2350,(R Z6464 u104 104),Z2350,Z2350⟩,⟨(R u57 Z2953 57),Z7477,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z733,Z4256,Z733,Z733⟩,⟨(R u30 Z1510 30),(R Z5408 u56 56),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u44 Z2452 44),Z6950,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3208 u94 94),(R (R Z7742 u98 98) u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z908,Z4524,Z908,Z908⟩,⟨(R Z1734 u36 36),(R Z5728 u56 56),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2649,(R Z7073 u71 71),Z2649,Z2649⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3670,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1137,Z5071,Z1137,Z1137⟩,⟨(R u74 Z2162 74),(R Z6112 u71 71),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2840,(R Z7356 u98 98),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z558 91),Z3888,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),Z5175,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2379,(R Z6614 u104 104),Z2379,Z2379⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7526 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z771 u71 71),Z4324,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1554 27),(R (R Z5469 u36 36) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2516 121),Z6981,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3259,(R Z7774 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z936,(R Z4588 u36 36),Z936,Z936⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z5770 u36 36) u56 56),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2682,(R Z7093 u71 71),Z2682,Z2682⟩,Z3432⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3752,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1183,Z5090,Z1183,Z1183⟩,⟨(R u44 Z2226 44),(R Z6154 u71 71),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2896,Z7406,Z2896,Z2896⟩⟩,⟨⟨Z647,Z4116,Z647,Z647⟩,⟨(R u27 Z1398 27),(R Z5231 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2413,(R Z6889 u71 71),Z2413,Z2413⟩,⟨(R Z3103 u108 108),(R (R Z7644 u98 98) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z804,Z4392,Z804,Z804⟩,⟨(R u91 Z1592 91),Z5508,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2571,(R Z7011 u104 104),Z2571,Z2571⟩,⟨(R Z3288 u56 56),(R Z7815 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z1000,Z4652,Z1000,Z1000⟩,⟨(R u101 Z1898 101),Z5799,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2698,(R (R Z7134 u71 71) u98 98),Z2698,Z2698⟩,Z3510⟩⟩,⟨⟨⟨(R u8 (R Z379 u4 4) 8),Z3794,(R u8 (R Z379 u4 4) 8),(R u8 (R Z379 u4 4) 8)⟩,⟨Z1231,Z5113,Z1231,Z1231⟩,⟨(R u37 Z2291 37),(R Z6318 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2935 121),(R Z7448 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4180,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1430 91),Z5350,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2436 44),Z6927,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3158,(R Z7665 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z830,Z4460,Z830,Z830⟩,⟨Z1651,(R Z5594 u56 56),Z1651,Z1651⟩,⟨Z2616,Z7033,Z2616,Z2616⟩,Z3304⟩,⟨⟨Z1033,(R Z4716 u56 56),Z1033,Z1033⟩,⟨(R u101 Z1940 101),(R Z5858 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7159 u71 71),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1070 85),(R Z4917 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1960 37),(R Z5869 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2775 u56 56),(R Z7164 u71 71),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3811,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1240,Z5129,Z1240,Z1240⟩,⟨(R u101 Z2313 101),Z6338,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2941 121),Z7455,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4204,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u85 Z1493 85),(R Z5377 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 Z2441 44),(R Z6936 u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u30 Z3177 30),Z7677,(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨(R u65 Z866 65),Z4480,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1656 u94 94),(R Z5648 u56 56),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2626,(R (R Z7058 u71 71) u98 98),Z2626,Z2626⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1113 30),Z5044,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2086,(R Z6071 u104 104),Z2086,Z2086⟩,⟨Z2804,Z7308,Z2804,Z2804⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3861,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1307,Z5159,Z1307,Z1307⟩,⟨Z2355,(R (R Z6540 u98 98) u104 104),Z2355,Z2355⟩,⟨(R u121 Z2975 121),Z7488,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z742,(R Z4276 u36 36),Z742,Z742⟩,⟨(R u30 Z1515 30),(R Z5427 u56 56),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2465,Z6956,Z2465,Z2465⟩,⟨Z3233,(R (R Z7747 u98 98) u104 104),Z3233,Z3233⟩⟩,⟨⟨Z916,Z4544,Z916,Z916⟩,⟨(R Z1786 u36 36),(R Z5748 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z7079 u71 71),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3375⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3694,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1157,(R Z5078 u36 36),Z1157,Z1157⟩,⟨(R u44 Z2175 44),(R Z6124 u71 71),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2854,(R Z7374 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u74 (R u68 Z593 68) 74),Z4060,(R u74 (R u68 Z593 68) 74),(R u74 (R u68 Z593 68) 74)⟩,⟨(R u91 Z1385 91),Z5180,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,(R Z6622 u104 104),Z2388,Z2388⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7541 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4344,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1565 27),(R Z5490 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2537,(R Z6997 u98 98),Z2537,Z2537⟩,⟨Z3265,(R Z7804 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u91 Z967 91),(R Z4608 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1880 37),(R Z5776 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2687,(R Z7112 u71 71),Z2687,Z2687⟩,Z3449⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3757,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1202,Z5096,Z1202,Z1202⟩,⟨(R u44 Z2235 44),(R Z6162 u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z2908 u104 104),Z7425,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z669 u69 69),Z4136,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1403 27),Z5278,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2420,(R Z6896 u71 71),Z2420,Z2420⟩,⟨(R u57 Z3118 57),(R Z7650 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z813,Z4416,Z813,Z813⟩,⟨(R u30 Z1610 30),(R Z5545 u36 36),(R u30 Z1610 30),(R u30 Z1610 30)⟩,⟨Z2585,Z7022,Z2585,Z2585⟩,⟨Z3293,Z7837,Z3293,Z3293⟩⟩,⟨⟨(R Z1014 u4 4),Z4672,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1906 37),Z5825,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u37 Z2712 37),(R Z7140 u71 71),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3604,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5010,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1970 37),(R Z6032 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2779 u56 56),(R Z7168 u71 71),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u74 Z486 74),Z3818,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1250 u72 72),Z5135,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2322 101),Z6353,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2946,(R Z7464 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z712,Z4224,Z712,Z712⟩,⟨(R u30 Z1503 30),Z5383,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2445,Z6941,Z2445,Z2445⟩,⟨Z3192,Z7685,Z3192,Z3192⟩⟩,⟨⟨Z894,Z4496,Z894,Z894⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5689 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2639,(R Z7064 u71 71),Z2639,Z2639⟩,Z3313⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3649,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u85 Z1124 85),(R Z5063 u36 36),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2106 121),Z6086,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2824,(R Z7333 u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z531 27),Z3868,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u74 Z1353 74),Z5163,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2368,(R Z6561 u98 98),Z2368,Z2368⟩,⟨(R u121 Z2979 121),Z7506,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z751,Z4292,Z751,Z751⟩,⟨(R u30 Z1519 30),Z5451,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6973,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3241,(R Z7761 u98 98),Z3241,Z3241⟩⟩,⟨⟨Z924,(R Z4560 u36 36),Z924,Z924⟩,⟨Z1798,(R Z5758 u36 36),Z1798,Z1798⟩,⟨Z2675,(R (R Z7085 u71 71) u98 98),Z2675,Z2675⟩,Z3382⟩⟩,⟨⟨⟨Z247,Z3742,Z247,Z247⟩,⟨(R Z1172 u21 21),Z5083,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2214,(R (R Z6137 u71 71) u104 104),Z2214,Z2214⟩,⟨Z2858,Z7384,Z2858,Z2858⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),(R Z4084 u36 36),(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u91 Z1390 91),Z5184,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,Z6660,Z2401,Z2401⟩,⟨(R u44 Z3072 44),(R Z7545 u104 104),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u8 Z786 8),(R Z4356 u56 56),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1572 27),Z5497,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2557,(R Z7001 u104 104),Z2557,Z2557⟩,⟨Z3271,(R Z7808 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u91 Z977 91),Z4624,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1889 101),(R (R Z5783 u36 36) u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2691,(R Z7116 u71 71),Z2691,Z2691⟩,Z3488⟩⟩,⟨⟨⟨(R u8 Z362 8),Z3780,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u8 Z1209 8),Z5103,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6272,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2916 57),Z7430,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z675,(R Z4152 u36 36),Z675,Z675⟩,⟨(R u91 Z1423 91),Z5296,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,(R Z6900 u71 71),Z2429,Z2429⟩,⟨(R u121 Z3138 121),Z7655,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z822,(R Z4432 u36 36),Z822,Z822⟩,⟨Z1626,(R Z5573 u56 56),Z1626,Z1626⟩,⟨(R Z2592 u98 98),Z7026,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3297⟩,⟨⟨(R u68 Z1025 68),Z4688,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u37 Z1910 37),Z5840,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u101 Z2732 101),(R (R Z7146 u71 71) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z5020 u36 36),Z1095,Z1095⟩,⟨(R u37 Z1974 37),Z6044,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2791,(R Z7172 u71 71),Z2791,Z2791⟩⟩,⟨⟨(R u74 Z497 74),Z3833,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5150 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2341,(R Z6454 u98 98),Z2341,Z2341⟩,⟨(R u57 Z2950 57),Z7474,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z726,(R Z4240 u56 56),Z726,Z726⟩,⟨(R u30 Z1507 30),(R Z5399 u56 56),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2449,Z6945,Z2449,Z2449⟩,⟨Z3201,(R Z7736 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z904,Z4512,Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5700,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2645,(R Z7068 u71 71),Z2645,Z2645⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1131 85),Z5067,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 Z2119 44),Z6098,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2834,Z7340,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z554 91),Z3882,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),Z5171,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2376,(R Z6606 u104 104),Z2376,Z2376⟩,⟨Z2998,Z7511,Z2998,Z2998⟩⟩,⟨⟨Z760,Z4308,Z760,Z760⟩,⟨(R u30 Z1524 30),Z5463,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6978,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3251,(R Z7770 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R Z933 u66 66),(R (R Z4576 u36 36) u56 56),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1815,(R (R Z5764 u36 36) u56 56),Z1815,Z1815⟩,⟨Z2679,(R Z7090 u71 71),Z2679,Z2679⟩,Z3394⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3747,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1176 85),Z5087,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2221 u108 108),(R Z6146 u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2890,Z7402,Z2890,Z2890⟩⟩,⟨⟨Z640,Z4104,Z640,Z640⟩,⟨Z1394,Z5190,Z1394,Z1394⟩,⟨Z2407,(R Z6885 u71 71),Z2407,Z2407⟩,⟨Z3100,Z7559,Z3100,Z3100⟩⟩,⟨⟨(R u8 Z794 8),Z4372,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1586 91),(R Z5505 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2564,Z7006,Z2564,Z2564⟩,⟨Z3280,(R Z7812 u104 104),Z3280,Z3280⟩⟩,⟨⟨Z985,Z4640,Z985,Z985⟩,⟨(R u101 Z1894 101),(R Z5788 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2695,(R (R Z7131 u71 71) u98 98),Z2695,Z2695⟩,Z3495⟩⟩,⟨⟨⟨(R u8 Z369 8),Z3787,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1223 u56 56),Z5109,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u37 Z2284 37),Z6302,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2932 121),(R Z7444 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u30 Z685 30),Z4168,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1427 91),Z5321,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,(R Z6922 u98 98),Z2433,Z2433⟩,⟨(R u121 Z3149 121),(R Z7662 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4448,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1642,(R Z5583 u56 56),Z1642,Z1642⟩,⟨Z2601,Z7030,Z2601,Z2601⟩,Z3301⟩,⟨⟨(R u68 Z1029 68),Z4704,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 Z1914 37),(R Z5849 u56 56),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u101 Z2740 101),(R (R Z7150 u71 71) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1109 30),Z5029,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z6064 u98 98),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2800,(R Z7299 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3854,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5154 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2351,Z6472,Z2351,Z2351⟩,⟨(R u57 Z2955 57),Z7478,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z735,Z4260,Z735,Z735⟩,⟨(R u30 Z1511 30),Z5410,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u44 Z2453 44),(R Z6951 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3209 u94 94),(R (R Z7743 u98 98) u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z909,Z4528,Z909,Z909⟩,⟨(R Z1735 u36 36),Z5730,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2651,(R (R Z7074 u71 71) u104 104),Z2651,Z2651⟩,Z3339⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3689,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1140,Z5072,Z1140,Z1140⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6114 u71 71),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2841,(R Z7362 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z560,Z3891,Z560,Z560⟩,⟨(R u91 Z1381 91),Z5176,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2380,(R Z6616 u104 104),Z2380,Z2380⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7529 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z772 u71 71),Z4328,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1558 27),(R Z5471 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2519 121),(R Z6992 u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3260,(R Z7775 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u27 Z941 27),Z4592,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1873 37),(R Z5771 u36 36),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2683,(R Z7094 u71 71),Z2683,Z2683⟩,Z3434⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3753,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u85 Z1187 85),Z5091,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2227 44),(R Z6156 u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2898,Z7407,Z2898,Z2898⟩⟩,⟨⟨Z660,Z4120,Z660,Z660⟩,⟨(R u27 Z1399 27),Z5233,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2414,(R (R Z6891 u71 71) u98 98),Z2414,Z2414⟩,⟨Z3105,(R Z7646 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z806,Z4396,Z806,Z806⟩,⟨(R u91 Z1596 91),(R Z5517 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2574,(R Z7012 u104 104),Z2574,Z2574⟩,⟨(R Z3289 u56 56),(R Z7816 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z1002,Z4656,Z1002,Z1002⟩,⟨(R u101 Z1899 101),(R Z5812 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2699,(R (R Z7135 u71 71) u98 98),Z2699,Z2699⟩,Z3512⟩⟩,⟨⟨⟨Z406,Z3795,Z406,Z406⟩,⟨Z1232,Z5115,Z1232,Z1232⟩,⟨(R u101 Z2304 101),(R Z6320 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2936 121),(R Z7449 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4184,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1447,Z5357,Z1447,Z1447⟩,⟨Z2437,Z6928,Z2437,Z2437⟩,⟨(R u30 Z3167 30),(R Z7666 u104 104),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u1 Z833 1),Z4464,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1652,(R Z5604 u56 56),Z1652,Z1652⟩,⟨Z2618,Z7036,Z2618,Z2618⟩,Z3305⟩,⟨⟨(R u68 Z1034 68),(R Z4720 u56 56),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1941 101),(R Z5859 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2753,(R Z7160 u71 71),Z2753,Z2753⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3599,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1072 85),Z4919,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1961 37),(R Z5870 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2776 u56 56),(R Z7165 u71 71),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3813,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1242,Z5131,Z1242,Z1242⟩,⟨(R u101 Z2316 101),Z6340,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2942 121),Z7458,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z706,Z4212,Z706,Z706⟩,⟨(R Z1496 u94 94),(R (R Z5378 u36 36) u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u44 Z2442 44),Z6937,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u30 Z3178 30),Z7679,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4484,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1657,(R Z5649 u56 56),Z1657,Z1657⟩,⟨Z2627,(R Z7059 u71 71),Z2627,Z2627⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5052 u56 56),Z1114,Z1114⟩,⟨(R u121 Z2093 121),(R Z6072 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2805,(R Z7312 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z512,Z3862,Z512,Z512⟩,⟨(R u30 Z1318 30),Z5160,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2356,(R Z6548 u98 98),Z2356,Z2356⟩,⟨(R u121 Z2976 121),(R Z7502 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z744,Z4280,Z744,Z744⟩,⟨(R u30 Z1516 30),Z5431,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2471,Z6957,Z2471,Z2471⟩,⟨Z3234,(R Z7754 u98 98),Z3234,Z3234⟩⟩,⟨⟨Z918,Z4548,Z918,Z918⟩,⟨(R Z1787 u36 36),(R Z5749 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z7080 u71 71),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3376⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3696,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1158,Z5079,Z1158,Z1158⟩,⟨(R u44 Z2179 44),(R (R Z6130 u71 71) u98 98),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2855,(R Z7375 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u68 Z596 68),Z4064,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1387 91),Z5181,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,(R Z6624 u104 104),Z2389,Z2389⟩,⟨Z3052,(R Z7542 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z777,Z4348,Z777,Z777⟩,⟨(R u27 Z1566 27),Z5494,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,(R Z6998 u98 98),Z2541,Z2541⟩,⟨Z3267,(R Z7805 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u91 Z970 91),Z4612,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1881 37),(R Z5777 u36 36),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2688,(R Z7113 u71 71),Z2688,Z2688⟩,Z3460⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3763,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u8 Z1204 8),(R Z5098 u56 56),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2236 44),(R Z6164 u71 71),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z2909 u104 104),(R Z7426 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z670 u69 69),Z4140,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1404 27),Z5292,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2424,(R Z6897 u71 71),Z2424,Z2424⟩,⟨(R u121 Z3132 121),(R Z7651 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z815,Z4420,Z815,Z815⟩,⟨(R u30 Z1620 30),(R (R Z5547 u36 36) u56 56),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2588 u98 98),Z7023,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3294,Z7841,Z3294,Z3294⟩⟩,⟨⟨(R Z1015 u4 4),Z4676,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1907 37),Z5826,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u37 Z2714 37),(R Z7142 u71 71),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5013 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1971 37),Z6038,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2781,(R Z7169 u71 71),Z2781,Z2781⟩⟩,⟨⟨(R u74 Z488 74),Z3823,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1251 u72 72),(R Z5144 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2325,(R Z6370 u104 104),Z2325,Z2325⟩,⟨(R u57 Z2947 57),(R Z7465 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4228,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u30 Z1504 30),Z5387,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u44 Z2446 44),Z6942,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3195,Z7686,Z3195,Z3195⟩⟩,⟨⟨Z896,(R Z4500 u56 56),Z896,Z896⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5693,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2641,(R Z7065 u71 71),Z2641,Z2641⟩,Z3314⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3651,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u85 Z1125 85),Z5064,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2109 121),Z6088,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2829 u56 56),Z7334,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3875,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1355 u94 94),Z5164,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2371,(R Z6564 u98 98),Z2371,Z2371⟩,⟨(R u121 Z2980 121),Z7507,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z753,Z4296,Z753,Z753⟩,⟨(R u30 Z1520 30),(R Z5460 u56 56),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2484 u108 108),(R Z6974 u104 104),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3245,(R Z7762 u98 98),Z3245,Z3245⟩⟩,⟨⟨Z927,(R Z4564 u36 36),Z927,Z927⟩,⟨Z1799,(R Z5760 u36 36),Z1799,Z1799⟩,⟨Z2676,(R Z7086 u71 71),Z2676,Z2676⟩,Z3384⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3743,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1173,(R Z5084 u56 56),Z1173,Z1173⟩,⟨(R Z2217 u108 108),(R (R Z6138 u71 71) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2886,Z7385,Z2886,Z2886⟩⟩,⟨⟨(R u68 Z608 68),Z4088,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1391 91),(R Z5187 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2403,Z6665,Z2403,Z2403⟩,⟨Z3074,Z7552,Z3074,Z3074⟩⟩,⟨⟨(R u8 Z788 8),Z4360,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1580 91),(R Z5499 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,Z7003,Z2560,Z2560⟩,⟨Z3274,(R Z7809 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u91 Z979 91),Z4628,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1890 101),(R (R Z5784 u36 36) u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2692,(R Z7117 u71 71),Z2692,Z2692⟩,Z3489⟩⟩,⟨⟨⟨(R u8 Z363 8),Z3783,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1213 8),(R Z5105 u36 36),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2276,Z6280,Z2276,Z2276⟩,⟨(R u57 Z2929 57),Z7431,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u30 Z679 30),Z4156,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1424 91),Z5301,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,Z6917,Z2430,Z2430⟩,⟨(R u121 Z3142 121),Z7657,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4436,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1631,Z5575,Z1631,Z1631⟩,⟨(R Z2593 u98 98),Z7027,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3298⟩,⟨⟨Z1026,Z4692,Z1026,Z1026⟩,⟨(R u37 Z1911 37),Z5841,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u101 Z2734 101),(R (R Z7147 u71 71) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1106 30),Z5021,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u101 Z1995 101),Z6048,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2792,Z7293,Z2792,Z2792⟩⟩,⟨⟨(R u74 Z498 74),Z3835,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5151 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,(R Z6456 u98 98),Z2345,Z2345⟩,⟨(R u57 Z2951 57),Z7475,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z728,Z4244,Z728,Z728⟩,⟨(R u30 Z1508 30),Z5400,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2450,Z6947,Z2450,Z2450⟩,⟨(R Z3206 u94 94),(R Z7737 u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z905,(R Z4516 u36 36),Z905,Z905⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5703 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2646,(R Z7070 u71 71),Z2646,Z2646⟩,Z3326⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3666,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1133,(R Z5069 u56 56),Z1133,Z1133⟩,⟨(R u44 Z2128 44),Z6100,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2837,(R Z7353 u98 98),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z555 91),Z3883,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z5172,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2377,(R Z6608 u104 104),Z2377,Z2377⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7522 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z763,Z4312,Z763,Z763⟩,⟨(R u30 Z1526 30),(R Z5467 u36 36),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u57 Z2490 57),Z6979,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3257,(R Z7771 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R Z934 u66 66),(R Z4580 u36 36),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1817,(R Z5765 u36 36),Z1817,Z1817⟩,⟨Z2680,(R Z7091 u71 71),Z2680,Z2680⟩,Z3397⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3749,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1178 85),Z5088,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2222,(R Z6148 u71 71),Z2222,Z2222⟩,⟨Z2892,(R Z7403 u104 104),Z2892,Z2892⟩⟩,⟨⟨Z642,(R Z4108 u56 56),Z642,Z642⟩,⟨(R u27 Z1396 27),Z5191,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2409,(R Z6886 u71 71),Z2409,Z2409⟩,⟨(R Z3101 u108 108),Z7561,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u8 Z795 8),Z4380,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1590 91),Z5506,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2567,Z7008,Z2567,Z2567⟩,⟨Z3283,(R Z7813 u104 104),Z3283,Z3283⟩⟩,⟨⟨Z989,Z4644,Z989,Z989⟩,⟨(R u101 Z1895 101),Z5789,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2696,(R (R Z7132 u71 71) u98 98),Z2696,Z2696⟩,Z3508⟩⟩,⟨⟨⟨(R u8 Z373 8),Z3789,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1228,(R Z5111 u56 56),Z1228,Z1228⟩,⟨(R u37 Z2285 37),Z6304,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2933 121),(R (R Z7445 u98 98) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z686,Z4172,Z686,Z686⟩,⟨(R u91 Z1428 91),Z5322,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,(R Z6924 u104 104),Z2434,Z2434⟩,⟨(R u121 Z3150 121),(R Z7663 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4452,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1649,Z5585,Z1649,Z1649⟩,⟨Z2606,Z7031,Z2606,Z2606⟩,Z3302⟩,⟨⟨(R u68 Z1031 68),Z4708,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1915 37),(R Z5853 u56 56),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7151 u71 71) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3637,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1110 30),Z5033,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u8 Z2020 8),Z6068,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2801,Z7301,Z2801,Z2801⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3858,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5155 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2352,Z6485,Z2352,Z2352⟩,⟨(R u57 Z2956 57),Z7481,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z737,Z4264,Z737,Z737⟩,⟨(R u30 Z1512 30),(R Z5412 u56 56),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u44 Z2454 44),Z6953,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3210 u94 94),(R (R Z7744 u98 98) u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z910,Z4532,Z910,Z910⟩,⟨(R Z1736 u36 36),(R Z5734 u56 56),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2656,(R Z7076 u71 71),Z2656,Z2656⟩,Z3341⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3690,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R Z1147 u94 94),Z5073,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2170,(R Z6116 u71 71),Z2170,Z2170⟩,⟨Z2845,(R Z7371 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z565,Z3922,Z565,Z565⟩,⟨(R u91 Z1382 91),Z5177,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2381,(R Z6618 u104 104),Z2381,Z2381⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7531 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z773,(R Z4332 u36 36),Z773,Z773⟩,⟨(R u27 Z1559 27),Z5480,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2523 121),(R (R Z6993 u98 98) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3262,Z7785,Z3262,Z3262⟩⟩,⟨⟨(R u27 Z945 27),Z4596,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1875 37),(R Z5773 u36 36),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2684,(R (R Z7108 u71 71) u98 98),Z2684,Z2684⟩,Z3437⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3754,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u85 Z1189 85),(R Z5092 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2229 44),(R Z6158 u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2900,Z7408,Z2900,Z2900⟩⟩,⟨⟨(R Z665 u69 69),Z4124,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1400 27),Z5251,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2415,(R Z6892 u71 71),Z2415,Z2415⟩,⟨(R u57 Z3106 57),(R Z7647 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z807,Z4404,Z807,Z807⟩,⟨(R u91 Z1597 91),(R Z5528 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2578,(R Z7013 u104 104),Z2578,Z2578⟩,⟨(R Z3290 u56 56),(R Z7817 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z1011,(R Z4660 u56 56),Z1011,Z1011⟩,⟨(R u101 Z1901 101),Z5815,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2700,(R (R Z7136 u71 71) u98 98),Z2700,Z2700⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3799,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1234,Z5116,Z1234,Z1234⟩,⟨(R u101 Z2307 101),Z6328,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2937 121),(R Z7450 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z699,Z4188,Z699,Z699⟩,⟨(R u30 Z1457 30),(R Z5359 u56 56),(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2438,Z6929,Z2438,Z2438⟩,⟨Z3172,Z7673,Z3172,Z3172⟩⟩,⟨⟨(R u1 Z840 1),Z4468,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1653 u94 94),(R Z5612 u36 36),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2620,(R Z7053 u71 71),Z2620,Z2620⟩,Z3306⟩,⟨⟨(R u68 Z1035 68),Z4724,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5861,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2758,(R Z7161 u71 71),Z2758,Z2758⟩,Z3579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38116 ok38116)
