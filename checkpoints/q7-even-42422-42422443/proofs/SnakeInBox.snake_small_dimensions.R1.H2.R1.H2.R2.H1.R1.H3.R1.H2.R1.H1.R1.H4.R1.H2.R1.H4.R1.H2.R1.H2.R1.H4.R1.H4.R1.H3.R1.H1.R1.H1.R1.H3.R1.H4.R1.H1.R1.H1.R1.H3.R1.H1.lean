import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s35781 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 1062937480238170144) (lf 57349)) (node (lf 1008894837821505688) (lf 1144046259834699888) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1564735) (lf 8412526037910170271784) (lf 1564735) (lf 1564735)) (node (lf 132506789404901) (lf 1466428) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 106507) (lf 3522875) (lf 130857453863016) (lf 106507)) (node (lf 128104984289447) (lf 138550008840236) (lf 128104984289447) (lf 128104984289447)) (node (lf 12175328519692063621130) (lf 7084387489496965791790) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203773452463) (lf 8559919828922833928200) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893319) (lf 3391869) (lf 10268893319) (lf 10268893319)) (node (lf 131403519221903) (lf 7084252369413516525592) (lf 131403519221903) (lf 131403519221903)) (node (lf 991329) (lf 9372026971011221946454) (lf 991329) (lf 991329)) (node (lf 8121131061) (lf 9395732492) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569869) (lf 878307491996762156) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515671) (lf 6862999529118679597084) (lf 1515671) (lf 1515671)) (node (lf 141302345490593) (lf 1153057303689166860) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023726687) (lf 7305631310497920057364) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597573) (lf 3260687) (lf 140748495257636) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 86871887822876) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325151) (lf 8486529186987256873000) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 974940) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593097067773902854) (lf 3293515) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449731087) (lf 9371810779537410097204) (lf 7449731087) (lf 7449731087)) (node (lf 70926084153393) (lf 96766150443016) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 88520954929289) (lf 13087522846) (lf 88520954929289) (lf 88520954929289)) (node (lf 62125695672361) (lf 8855301930079440338968) (lf 62125695672361) (lf 62125695672361)) (node (lf 16846119067) (lf 9150666050922397696102) (lf 16846119067) (lf 16846119067)) (node (lf 991351) (lf 1062926485121892364) (lf 991351) (lf 991351))) (node (node (lf 34636831121423) (lf 963877534721294388) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639541) (lf 8265096193911231774748) (lf 8120639541) (lf 8120639541)) (node (lf 13134604257418583777316) (lf 12013699092) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 70927023841401) (lf 130851816718356) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10000343173) (lf 3211553) (lf 1062946276331192368) (lf 10000343173)) (node (lf 125906229436549) (lf 92369580261406) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115288670369) (lf 9297969755648862617644) (lf 106115288670369) (lf 106115288670369)) (node (lf 13429734148749317144620) (lf 108863664390214) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14161191059) (lf 3391845) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 117661971955796) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241820693) (lf 8265096213702441074752) (lf 6241820693) (lf 6241820693)) (node (lf 17248952557) (lf 8707863076682223829000) (lf 17248952557) (lf 17248952557))) (node (node (lf 85232590957988797898440714) (lf 16107724912) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 132504104607917) (lf 7895918118056491204636) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825364418591) (lf 98415418245128) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153058410315186360) (lf 84671925010446) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 105014032031887) (lf 1116999922857476160) (lf 105014032031887) (lf 105014032031887)) (node (lf 11584834534455804051482) (lf 9150620974244193681436) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 108203214755541699262988326) (lf 10737836064) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926621089889) (lf 10335256602) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11208351879) (lf 3309873) (lf 13288308806) (lf 11208351879)) (node (lf 11745419399) (lf 123156577386536) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768159698950) (lf 9150593961442522431532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298240007367613317292) (lf 1062971569863491678) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108525670547) (lf 3408241) (lf 117108525670547) (lf 117108525670547)) (node (lf 130304007577765) (lf 138553498501216) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510272597) (lf 8265105231896812109908) (lf 6510272597) (lf 6510272597)) (node (lf 2007219) (lf 693631314603229196) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521691) (lf 1116999920441557020) (lf 51129505521691) (lf 51129505521691)) (node (lf 33538661720085) (lf 6641602571436743295004) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008928926708973726) (lf 135799081762828) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926889492573) (lf 129751902421006) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10625756950164884652056) (lf 1144031966183538774) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860077) (lf 9150539910550412492830) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642343) (lf 16577232932) (lf 66528037642343) (lf 66528037642343)) (node (lf 141304358772929) (lf 738678303845810208) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 548869) (lf 3178761) (lf 792723700545093668) (lf 548869)) (node (lf 1335331) (lf 85772107743256) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 7822257249148155150376) (lf 8523341883) (lf 8523341883)) (node (lf 136904835915945) (lf 135802974158908) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1206980094170578948) (lf 3326269) (lf 140753461313646) (lf 1206980094170578948)) (node (lf 128104984289445) (lf 105564793733166) (lf 128104984289445) (lf 128104984289445)) (node (lf 1794243) (lf 9298023799943902789678) (lf 1794243) (lf 1794243)) (node (lf 1144046262788341934) (lf 666607515668217864) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10671546503) (lf 3359103) (lf 10671546503) (lf 10671546503)) (node (lf 16040583343) (lf 8855139800492854706200) (lf 16040583343) (lf 16040583343)) (node (lf 12691900407449786155032) (lf 9298240000213807661152) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 7852564533) (lf 1071933684510588940) (lf 7852564533) (lf 7852564533))) (node (node (lf 86322065875085) (lf 1135014320024813612) (lf 86322065875085) (lf 86322065875085)) (node (lf 1466519) (lf 7822257242551085383708) (lf 1466519) (lf 1466519)) (node (lf 15504023779) (lf 9529876494) (lf 15504023779) (lf 15504023779)) (node (lf 141304358985967) (lf 90169885884436) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1335443) (lf 3178773) (lf 9445795905419894161444) (lf 1335443)) (node (lf 95119098552483) (lf 98966515908636) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738221944865) (lf 8855473075661373751336) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906726115) (lf 14899142750) (lf 15906726115) (lf 15906726115))) (node (node (lf 96217938911367) (lf 3195229) (lf 96217938911367) (lf 96217938911367)) (node (lf 15772016813) (lf 131953878499386) (lf 15772016813) (lf 15772016813)) (node (lf 1966284) (lf 9298167918430513791028) (lf 1966284) (lf 1966284)) (node (lf 141303419363565) (lf 74772965195784) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 101715631349897) (lf 13087703092) (lf 101715631349897) (lf 101715631349897)) (node (lf 11216124826914795126824) (lf 8412670144302153367576) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 68725987057693) (lf 9372081028500401651824) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089207) (lf 9445732841830971326476) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550798358) (lf 1144021519816441908) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526453) (lf 9371900838335818137628) (lf 12953526453) (lf 12953526453)) (node (lf 130307766132901) (lf 1071955127537877012) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023808625) (lf 1062930883168403476) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 14898937916) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 117658348077086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869299194036617376) (lf 8412580083304722071596) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 132507057873069) (lf 1071965574978715718) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 29139004497941) (lf 3178861) (lf 29139004497941) (lf 29139004497941)) (node (lf 59926672416781) (lf 136353669906516) (lf 59926672416781) (lf 59926672416781)) (node (lf 134154714497172) (lf 9371900858127027437632) (lf 134154714497172) (lf 134154714497172)) (node (lf 141303419314353) (lf 78074720927756) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 120409073885339) (lf 17047249022) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080961229026328744) (lf 9371657643955939688476) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 105785658228184424395685918) (lf 1062947927477813256) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8523833403) (lf 8707583856803861233678) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592719) (lf 1008922877850550356) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325083) (lf 9298275991627431346204) (lf 12819325083) (lf 12819325083)) (node (lf 131407143526599) (lf 98417028857888) (lf 131407143526599) (lf 131407143526599)) (node (lf 116061638510497148659695712) (lf 10335518746) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 130855172161606) (lf 7305658333200028598407)) (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (node (lf 126457193447558) (lf 9150611975841031946284) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826572574767) (lf 1112518865902731368) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108257235077) (lf 3424627) (lf 117108257235077) (lf 117108257235077)) (node (lf 1433647) (lf 136354743648356) (lf 1433647) (lf 1433647)) (node (lf 794711) (lf 9150593983432754987092) (lf 794711) (lf 794711)) (node (lf 2023603) (lf 720652910220017676) (lf 2023603) (lf 2023603))) (node (node (lf 33537051025421) (lf 878304193193394216) (lf 33537051025421) (lf 33537051025421)) (node (lf 101716973625493) (lf 8264916049926136627228) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843297) (lf 1112497969007476748) (lf 1843297) (lf 1843297)) (node (lf 68726792364093) (lf 1044913185855602702) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756967207516209176) (lf 1135030264486920288) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311925) (lf 6641602578033813061672) (lf 68723839311925) (lf 68723839311925)) (node (lf 66527500754985) (lf 1153019921904435236) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304224686305) (lf 87967104729120) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 155659) (lf 3195149) (lf 1062939679261163556) (lf 155659)) (node (lf 15235063971) (lf 105563317338136) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 8855301938875533361192) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803241) (lf 135805256138812) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 95118293049477) (lf 3440961) (lf 1062977062656868444) (lf 95118293049477)) (node (lf 101716705222793) (lf 131953073193006) (lf 101716705222793) (lf 101716705222793)) (node (lf 1941709) (lf 8855446057362144362542) (lf 1941709) (lf 1941709)) (node (lf 70926084202605) (lf 8781316786604770230280) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1677910025) (lf 3473791) (lf 1677910025) (lf 1677910025)) (node (lf 8781505959783715618958) (lf 7895918115857467949080) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8255152219) (lf 8855473108646722584676) (lf 8255152219) (lf 8255152219)) (node (lf 16712114389) (lf 127552744914956) (lf 16712114389) (lf 16712114389))) (node (node (lf 87971467575444) (lf 954870335063883822) (lf 87971467575444) (lf 87971467575444)) (node (lf 1368215) (lf 9150422815860589019164) (lf 1368215) (lf 1368215)) (node (lf 8634112179769926238370) (lf 135799216242702) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140204578824415) (lf 9932603412) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1089541) (lf 3326229) (lf 11811913776) (lf 1089541)) (node (lf 125906229436579) (lf 117658213859356) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862469153) (lf 9150666016837537234984) (lf 70922862469153) (lf 70922862469153)) (node (lf 1958123) (lf 15570231400) (lf 1958123) (lf 1958123))) (node (node (lf 11678236815) (lf 3342685) (lf 11678236815) (lf 11678236815)) (node (lf 15772115119) (lf 116561118134336) (lf 15772115119) (lf 15772115119)) (node (lf 14698586323) (lf 9371810782835944980538) (lf 14698586323) (lf 14698586323)) (node (lf 16175194345) (lf 127552476479496) (lf 16175194345) (lf 16175194345))) (node (node (lf 828746454143238280) (lf 14227767363) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97318524526761) (lf 8265105198911463276568) (lf 97318524526761) (lf 97318524526761)) (node (lf 12839492374438441861148) (lf 806234502379896840) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658034793) (lf 9445804899425009385484) (lf 8658034793) (lf 8658034793))) (node (node (lf 122606352326811) (lf 1135014320964337722) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526441) (lf 9150593952646429409308) (lf 12953526441) (lf 12953526441)) (node (lf 9003074085041039229092) (lf 10335739930) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023743041) (lf 87971265249306) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 17180917820) (lf 1543626759)) (node (lf 6912548903) (lf 138549069316126) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933327044768) (lf 8265096202707324796972) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104396091565) (lf 127555362160732) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980732527781374738436) (lf 3342701) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 59927477723149) (lf 131955757547606) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376054855) (lf 9298167925027583557696) (lf 6376054855) (lf 6376054855)) (node (lf 1007733) (lf 666609714691473420) (lf 1007733) (lf 1007733))) (node (node (lf 981871590655615122) (lf 954870333587488792) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 434227) (lf 7084306414808068325404) (lf 434227) (lf 434227)) (node (lf 140202833862871) (lf 1112467182681440268) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980598971) (lf 8560081961807954444302) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140077751713934) (lf 1135023667417153620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026805) (lf 8264898036627138740254) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076843046387410583718) (lf 1062947929088426016) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304359002353) (lf 130852219371546) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 92919001325703) (lf 3408183) (lf 15838576732) (lf 92919001325703)) (node (lf 31338833158153) (lf 105564659515436) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047012361) (lf 9298239971626505338924) (lf 7047012361) (lf 7047012361)) (node (lf 110621361578709332299202606) (lf 1071986465699643500) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 6641530511650192507012) (lf 3408249) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (node (lf 712729) (lf 8855464092651374805076) (lf 712729) (lf 712729)) (node (lf 1859795) (lf 90169349013516) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477269) (lf 1008913530189774888) (lf 33537319477269) (lf 33537319477269)) (node (lf 1098979476296319124) (lf 9150359765465805717532) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8657838175) (lf 1112511163147206668) (lf 8657838175) (lf 8657838175)) (node (lf 141304224719085) (lf 8781713106670514438158) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 106113677910169) (lf 1117018065000661092) (lf 106113677910169) (lf 106113677910169)) (node (lf 33538661785629) (lf 9371720700947792756776) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129454227497) (lf 11812134960) (lf 62129454227497) (lf 62129454227497)) (node (lf 141303956250817) (lf 108862389141536) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 122056797306916) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 131951596797976) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 8412670153098246389800) (lf 12819325087) (lf 12819325087)) (node (lf 1117020816129425576) (lf 13288529990) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 112161730035853) (lf 3260743) (lf 1153052355081388124) (lf 112161730035853)) (node (lf 6789194545579406164104) (lf 105565196386356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449731143) (lf 7084387492795500675124) (lf 7449731143) (lf 7449731143)) (node (lf 70926084202545) (lf 87970057289736) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 2214797321) (lf 3309953) (lf 2214797321) (lf 2214797321)) (node (lf 35737416622121) (lf 8264916047727113371672) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070931) (lf 9150666049822886068324) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 891789698207891468) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 1135014320159031342) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 8855301932278463594524) (lf 1515577) (lf 1515577)) (node (lf 64328745918501) (lf 1112518859862933518) (lf 64328745918501) (lf 64328745918501)) (node (lf 9445881521099733975230) (lf 9932865556) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409392645) (lf 3277083) (lf 130853695766576) (lf 1409392645)) (node (lf 125906229469349) (lf 131951865233436) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228420168508112928) (lf 6862999537914772619308) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 68727060930661) (lf 15973376110) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1812111379) (lf 3293535) (lf 1812111379) (lf 1812111379)) (node (lf 128655344107682) (lf 131954281152576) (lf 128655344107682) (lf 128655344107682)) (node (lf 8043744303020015894674) (lf 9150539925943575281722) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194289) (lf 891787499184635912) (lf 16175194289) (lf 16175194289))) (node (node (lf 32437673631771) (lf 15033983072) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030849705) (lf 9150611964845915668504) (lf 132503030849705) (lf 132503030849705)) (node (lf 69825498701911) (lf 12013600776) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315284712) (lf 666610816350584846) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606352326799) (lf 1008913531800387648) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711622825) (lf 8855464061865049227292) (lf 16711622825) (lf 16711622825)) (node (lf 1099008067021611172) (lf 1112516661644951578) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926889590849) (lf 90170288537626) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10134560903) (lf 3522857) (lf 127550328897596) (lf 10134560903)) (node (lf 11342766215) (lf 98967321215016) (lf 11342766215) (lf 11342766215)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167084) (lf 129750358917212) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86321931657363) (lf 3285391) (lf 86321931657363) (lf 86321931657363)) (node (lf 11611185293) (lf 125359358771296) (lf 11611185293) (lf 11611185293)) (node (lf 1108007568553951382) (lf 9298239982621621616704) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023669) (lf 5903651734897633214476) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 1135014318682636312) (lf 1286173) (lf 1286173)) (node (lf 1532083) (lf 8855193845887406506012) (lf 1532083) (lf 1532083)) (node (lf 122610245099679) (lf 1112477078286237708) (lf 122610245099679) (lf 122610245099679)) (node (lf 16846250171) (lf 108861181181966) (lf 16846250171) (lf 16846250171))) (node (node (lf 35736342732825) (lf 1080981565829988363) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064504365) (lf 8264916051025648255006) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454243941) (lf 98417297031204) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304358969569) (lf 1044919782925369370) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 92368171745412) (lf 3522871) (lf 129757271130206) (lf 92368171745412)) (node (lf 89464347826474012186542088) (lf 125355869110316) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 647179) (lf 6862999539014284247086) (lf 647179) (lf 647179)) (node (lf 132507192058031) (lf 5903588682303826657288) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957683957892) (lf 3539321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524477583) (lf 138555109113976) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510256153) (lf 9372026969911710318676) (lf 6510256153) (lf 6510256153)) (node (lf 2007157) (lf 96766418878476) (lf 2007157) (lf 2007157))) (node (node (lf 51131384602653) (lf 1116999921246863400) (lf 51131384602653) (lf 51131384602653)) (node (lf 93696104730989123072213014) (lf 7822203199355556839452) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010313249) (lf 1112518859728715788) (lf 70925010313249) (lf 70925010313249)) (node (lf 140754468946156) (lf 84672327663636) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 123705863938201) (lf 1117019164512288870) (lf 123705863938201) (lf 123705863938201)) (node (lf 95507501207548606221221916) (lf 9150368779262130241576) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8121098345) (lf 1062947930162167856) (lf 8121098345) (lf 8121098345)) (node (lf 9482770506747171700928) (lf 129753110380576) (lf 9482770506747171700928) (lf 9482770506747171700928)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 1071944679627128864) (lf 90117)) (node (lf 1008911880453079196) (lf 1135043458626453624) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592315) (lf 8855247895680004816936) (lf 4362592315) (lf 4362592315)) (node (lf 128108608659625) (lf 974908) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 122891) (lf 3178813) (lf 140753058660456) (lf 122891)) (node (lf 128104447402121) (lf 139649520484396) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679555) (lf 9150422825756193669166) (lf 1679555) (lf 1679555)) (node (lf 1144046262788374758) (lf 9445363544462503018504) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14429659287) (lf 3416479) (lf 14429659287) (lf 14429659287)) (node (lf 11745419407) (lf 7822122132363240767512) (lf 11745419407) (lf 11745419407)) (node (lf 794649) (lf 8855464099248444571744) (lf 794649) (lf 794649)) (node (lf 8389566565) (lf 891789696731414540) (lf 8389566565) (lf 8389566565))) (node (node (lf 85837127663781805736280084) (lf 1035935128222482476) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2023609) (lf 7084360458003596869660) (lf 2023609) (lf 2023609)) (node (lf 17248821409) (lf 806234502782550030) (lf 17248821409) (lf 17248821409)) (node (lf 115457138711704186634747966) (lf 720657310414012436) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1204359) (lf 3293455) (lf 1062939679261425700) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 92369446043676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 8855464068462118993960) (lf 1581121) (lf 1581121)) (node (lf 7315742819) (lf 2023516) (lf 7315742819) (lf 7315742819))) (node (node (lf 9961593105863866925062) (lf 3342667) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8560118009301034107016) (lf 105565599039546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16175079629) (lf 8412670159695316156468) (lf 16175079629) (lf 16175079629)) (node (lf 111225898279995991999184944) (lf 792708307382304776) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 88520954912905) (lf 13087604776) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446957) (lf 9150449835259330035736) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126021967331868826) (lf 9372026979807314968678) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1040503) (lf 1071933684510851084) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165839) (lf 1080971125033140276) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543145) (lf 8855392004271011168284) (lf 4362543145) (lf 4362543145)) (node (lf 130307766132963) (lf 16577101844) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841393) (lf 140747421515796) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074084997) (lf 3277089) (lf 1071953475720151088) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 95668115193886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695665) (lf 7084387488397454164012) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788193594314407980) (lf 1044943977214443590) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10403111059) (lf 3539301) (lf 10403111059) (lf 10403111059)) (node (lf 59926672416805) (lf 123159530176596) (lf 59926672416805) (lf 59926672416805)) (node (lf 16376307922) (lf 8855392024062220468288) (lf 16376307922) (lf 16376307922)) (node (lf 141303419347121) (lf 8781650052977196253192) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 87421711769747) (lf 16643981379) (lf 87421711769747) (lf 87421711769747)) (node (lf 132504104607913) (lf 8264852999531353325596) (lf 132504104607913) (lf 132504104607913)) (node (lf 105785658228184424664186958) (lf 999897532694511624) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2056315) (lf 693632414114856974) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 1135014321366990912) (lf 122606218076303) (lf 122606218076303)) (node (lf 11585104751533025091634) (lf 9150666010240467468316) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 131407277777095) (lf 12013797408) (lf 131407277777095) (lf 131407277777095)) (node (lf 70926621089857) (lf 84668569845786) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 122059079008326) (lf 13355835527)) (node (lf 15503581351) (lf 125355600674856) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044231) (lf 9298167914032467279916) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 1112518865231642718) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 3457393) (lf 86321931657349) (lf 86321931657349)) (node (lf 130304007577741) (lf 139653010145376) (lf 130304007577741) (lf 130304007577741)) (node (lf 712789) (lf 8412679184486756958292) (lf 712789) (lf 712789)) (node (lf 2056439) (lf 8191048000041778364428) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 1135014318951071772) (lf 15944730714125) (lf 15944730714125)) (node (lf 93091568025198314593337380) (lf 6862963500321660567580) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1144037465621479582) (lf 12013633548) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926889492541) (lf 130851414065166) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 87046201075363972919820312) (lf 1080987063388209219) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723570860061) (lf 9298113863140357341214) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584161895) (lf 98417297293348) (lf 7584161895) (lf 7584161895)) (node (lf 141304224751857) (lf 90170691190816) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 155655) (lf 3227913) (lf 8707655926492527198244) (lf 155655)) (node (lf 2617548835) (lf 92369177608216) (lf 2617548835) (lf 2617548835)) (node (lf 8523341871) (lf 9297996775047603634216) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803301) (lf 12013240380) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1206988890263601156) (lf 3350935) (lf 1071965570348056646) (lf 1206988890263601156)) (node (lf 101716168319113) (lf 116559910174766) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 8265096203806836424750) (lf 1925315) (lf 1925315)) (node (lf 1144045712696983726) (lf 81372987424776) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429708439) (lf 3383707) (lf 14429708439) (lf 14429708439)) (node (lf 16040452239) (lf 9150287705672744402968) (lf 16040452239) (lf 16040452239)) (node (lf 1794139) (lf 9372026976508780085344) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 108861046964236) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521223348365) (lf 1144021519279570988) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564839) (lf 8264979100320919928860) (lf 1564839) (lf 1564839)) (node (lf 15772459235) (lf 12013649934) (lf 15772459235) (lf 15772459235)) (node (lf 141304358887647) (lf 738671708923527188) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597587) (lf 3195157) (lf 11811651632) (lf 1597587)) (node (lf 99517145063587) (lf 102265050841116) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567473) (lf 9150620980841263448104) (lf 70922862567473) (lf 70922862567473)) (node (lf 16846266603) (lf 16577708126) (lf 16846266603) (lf 16846266603))) (node (node (lf 95668115988614) (lf 3244381) (lf 95668115988614) (lf 95668115988614)) (node (lf 12550774947) (lf 136351925076026) (lf 12550774947) (lf 12550774947)) (node (lf 16107962572) (lf 9298185932829023305780) (lf 16107962572) (lf 16107962572)) (node (lf 16175194349) (lf 108860778528776) (lf 16175194349) (lf 16175194349))) (node (node (lf 6789122479188201341064) (lf 13087752250) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11216124835161333678124) (lf 8855392002071987912728) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 68725718556701) (lf 806221308240166920) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023655) (lf 9445777877827245113356) (lf 2023655) (lf 2023655))) (node (node (lf 88521357615255) (lf 878307492936286266) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622761) (lf 8265105201110486532124) (lf 12416622761) (lf 12416622761)) (node (lf 134705812644005) (lf 135800021286938) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023808609) (lf 1071938082557362196) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1105927) (lf 3227941) (lf 15570108476) (lf 1105927)) (node (lf 8412526040113556504708) (lf 123155906297886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231119024) (lf 8855301941074556616748) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 139104127639781) (lf 1153030368271532102) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46732801155093) (lf 3195245) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538124849165) (lf 138552693194836) (lf 33538124849165) (lf 33538124849165)) (node (lf 134154714497172) (lf 8855401031261475225664) (lf 134154714497172) (lf 134154714497172)) (node (lf 16175145137) (lf 639588119074684940) (lf 16175145137) (lf 16175145137))) (node (node (lf 102815008776339) (lf 878294296514854936) (lf 102815008776339) (lf 102815008776339)) (node (lf 1080969475564880044) (lf 6346436651858344083484) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123710025195735) (lf 1071955126732570632) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114833147) (lf 90169483231246) (lf 17114833147) (lf 17114833147))) (node (node (lf 7010483411371519295630) (lf 1080980466318344259) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16845889723) (lf 9372062967922403770396) (lf 16845889723) (lf 16845889723)) (node (lf 131407143297191) (lf 135800424202272) (lf 131407143297191) (lf 131407143297191)) (node (lf 116061638510497148122693696) (lf 122056126218266) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1122313) (lf 3473717) (lf 140750776959046) (lf 1122313)) (node (lf 22542605918217) (lf 138549740404776) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 9371972904725949218860) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438291503) (lf 1071984266676387944) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136316053) (lf 3539315) (lf 117110136316053) (lf 117110136316053)) (node (lf 61026184060943) (lf 138553766936676) (lf 61026184060943) (lf 61026184060943)) (node (lf 8120967255) (lf 9298167936022699835476) (lf 8120967255) (lf 8120967255)) (node (lf 2056419) (lf 87970325725196) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069837) (lf 878307491728326696) (lf 51129237069837) (lf 51129237069837)) (node (lf 134702322458773) (lf 8412490002516081475612) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338141) (lf 98415686680588) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792889672658419772) (lf 1062927584633520142) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521357631641) (lf 1144037463741677664) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221912093) (lf 8264916056523206393896) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274537) (lf 98418102337584) (lf 7047274537) (lf 7047274537)) (node (lf 141304224686273) (lf 1044923081459990560) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 1071946878650122276) (lf 286739)) (node (lf 1368227) (lf 116558433779736) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 9150449844055423057960) (lf 12953575583) (lf 12953575583)) (node (lf 1117024664621465828) (lf 130853897093180) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 94568470126724) (lf 3522881) (lf 1071984262045827164) (lf 94568470126724)) (node (lf 128105521225897) (lf 136351119769646) (lf 128105521225897) (lf 128105521225897)) (node (lf 1679501) (lf 9150620984139798331438) (lf 1679501) (lf 1679501)) (node (lf 62129856946225) (lf 84671522357256) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 18143619751945) (lf 3539327) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450033) (lf 9150296712871999160344) (lf 1450033) (lf 1450033)) (node (lf 6241869851) (lf 9150621013826612281444) (lf 6241869851) (lf 6241869851)) (node (lf 16712114357) (lf 129751768203276) (lf 16712114357) (lf 16712114357))) (node (node (lf 87971467575436) (lf 1026927929101942830) (lf 87971467575436) (lf 87971467575436)) (node (lf 2023591) (lf 7822284264148849655836) (lf 2023591) (lf 2023591)) (node (lf 1876069) (lf 1044933529370951694) (lf 1876069) (lf 1876069)) (node (lf 140203773386943) (lf 81370034962452) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 872488965) (lf 3162395) (lf 122057602613296) (lf 872488965)) (node (lf 99517413531813) (lf 123155772080156) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241712) (lf 9298275998224501112872) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925347) (lf 16577790056) (lf 1925347) (lf 1925347))) (node (node (lf 95668115988614) (lf 3162463) (lf 95668115988614) (lf 95668115988614)) (node (lf 102266259734690) (lf 117660629778496) (lf 102266259734690) (lf 102266259734690)) (node (lf 14698602707) (lf 8265096210403906191418) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074417) (lf 129751499767816) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 828750302635278472) (lf 14228676692) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783085) (lf 8855401009271242670104) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839492372788973043740) (lf 98415417982984) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 113643749955258445950943288) (lf 5682263785514463297550) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521357582479) (lf 1144021520219095098) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526425) (lf 9298167905236374257692) (lf 12953526425) (lf 12953526425)) (node (lf 1062977070778040484) (lf 16577151002) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70927023611969) (lf 720660608948895770) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2617368583) (lf 3375401) (lf 108857825738812) (lf 2617368583)) (node (lf 6912598055) (lf 139648580960286) (lf 6912598055) (lf 6912598055)) (node (lf 1153027619828400288) (lf 9150539918246993887276) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 139104127590605) (lf 135805256138844) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840616371656237074) (lf 3162479) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11879686309) (lf 136353804124246) (lf 11879686309) (lf 11879686309)) (node (lf 122609976631495) (lf 9298185939426093072448) (lf 122609976631495) (lf 122609976631495)) (node (lf 958563) (lf 81373255860236) (lf 958563) (lf 958563))) (node (node (lf 981886983952629915) (lf 1035935126880305176) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 483379) (lf 7822176177757792567324) (lf 483379) (lf 483379)) (node (lf 123710025162911) (lf 806229005090111500) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816747) (lf 9529950222) (lf 17114816747) (lf 17114816747))) (node (node (lf 1318945) (lf 1144030866671910996) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 9297915704756752678942) (lf 35738222026797) (lf 35738222026797)) (node (lf 9076870068535266164902) (lf 1112518861070893088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304359002337) (lf 140747824168986) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 92919001325701) (lf 3424567) (lf 15972810844) (lf 92919001325701)) (node (lf 57727112224777) (lf 116559775957036) (lf 57727112224777) (lf 57727112224777)) (node (lf 860169) (lf 9372026947921477763116) (lf 860169) (lf 860169)) (node (lf 132507192090855) (lf 1112519965682810988) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7822122132367603810436) (lf 3424633) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819243183) (lf 136355548954736) (lf 12819243183) (lf 12819243183)) (node (lf 8120885273) (lf 9150611997831264501844) (lf 8120885273) (lf 8120885273)) (node (lf 1859763) (lf 738667310877016076) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521685) (lf 1026927928699289640) (lf 51129505521685) (lf 51129505521685)) (node (lf 9002839869819446395028) (lf 9297933718055750565916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510338081) (lf 1044933529236733964) (lf 6510338081) (lf 6510338081)) (node (lf 1153060609606975724) (lf 9445795893325266255886) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 123705863954585) (lf 1135032463510175844) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810925) (lf 6641611585233067819048) (lf 68723570810925) (lf 68723570810925)) (node (lf 8121032805) (lf 16577331248) (lf 8121032805) (lf 8121032805)) (node (lf 141303956119745) (lf 10738171936) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 127554355527716) (lf 1106053)) (node (lf 55528894308389) (lf 136349643374616) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 8412724196293774934056) (lf 17114325179) (lf 17114325179)) (node (lf 1117024664621465768) (lf 16577511494) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 918828892453707908) (lf 3162443) (lf 8781713150650979549278) (lf 918828892453707908)) (node (lf 8560118009301034123428) (lf 116560312827956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302181903) (lf 8265006135112823734324) (lf 5302181903) (lf 5302181903)) (node (lf 70926084186217) (lf 90169080578056) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3825410057) (lf 13087473688) (lf 3825410057) (lf 3825410057)) (node (lf 62125695688745) (lf 9150359763266782461976) (lf 62125695688745) (lf 62125695688745)) (node (lf 16846151899) (lf 9298240002412830916708) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 8707754992490189996044) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022454287) (lf 1144021519413788718) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543157) (lf 9150449837458353291292) (lf 4362543157) (lf 4362543157)) (node (lf 13134604257418583777378) (lf 1071955127135223822) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 9445881518900173848766) (lf 122055723565076) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 140749300564016) (lf 2483134469)) (node (lf 125905424130181) (lf 136349911810076) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691323553) (lf 7084360466799689891884) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129722662957) (lf 16577839214) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 82814444134824463330082835) (lf 3318163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 128655344124066) (lf 136352327729216) (lf 128655344124066) (lf 128655344124066)) (node (lf 1744981) (lf 8486529196882861523002) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 1044909887320719368) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 85231410240267290920763402) (lf 15302418532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 132504104607919) (lf 9150666008041444212760) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332690001951) (lf 9127780360) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445854497302812360888) (lf 8707529813608332689422) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122608365609119) (lf 1026927930309902400) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622809) (lf 9150611967044938924060) (lf 16711622809) (lf 16711622809)) (node (lf 1892455) (lf 1062947928685772826) (lf 1892455) (lf 1892455)) (node (lf 70926889525345) (lf 96767358402586) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11208302727) (lf 3178801) (lf 129749620588604) (lf 11208302727)) (node (lf 15503532199) (lf 102265856147496) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 8855401020266358947884) (lf 1859779) (lf 1859779)) (node (lf 8855504637150434525356) (lf 135805524607068) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516071190675) (lf 3309935) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 126458870415456) (lf 15906218149) (lf 15906218149)) (node (lf 1108003719927611542) (lf 9298276011418640646208) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056437) (lf 6493947545257412608012) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236565) (lf 1008913529384468508) (lf 18143888236565) (lf 18143888236565)) (node (lf 1466531) (lf 9150341751067296202780) (lf 1466531) (lf 1466531)) (node (lf 140202699612319) (lf 806234502648332300) (lf 140202699612319) (lf 140202699612319)) (node (lf 16846119099) (lf 9530212366) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293661) (lf 1117010368419266646) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504349) (lf 9150359766565317345310) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500755045) (lf 11006271524) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304358969537) (lf 1062934181703286810) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 756688309476966532) (lf 3359035) (lf 130856782774366) (lf 756688309476966532)) (node (lf 97318121824421) (lf 126455380754476) (lf 97318121824421) (lf 97318121824421)) (node (lf 745539) (lf 7084360467899201519662) (lf 745539) (lf 745539)) (node (lf 140203907735727) (lf 630578718649188360) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131403519221927) (lf 139654620758136) (lf 131403519221927) (lf 131403519221927)) (node (lf 991317) (lf 9372062998708729348180) (lf 991317) (lf 991317)) (node (lf 8389599349) (lf 792710506405560332) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537050976269) (lf 1135014319756378152) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515699) (lf 8264925057125391384604) (lf 1515699) (lf 1515699)) (node (lf 8657838113) (lf 1071955127001006092) (lf 8657838113) (lf 8657838113)) (node (lf 139105000128748) (lf 693635712649740308) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 123708011454621) (lf 1135033563021803622) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899919622172) (lf 9297942731852075089960) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 66528037642281) (lf 1071955129416925232) (lf 66528037642281) (lf 66528037642281)) (node (lf 9482770506746634698944) (lf 130852622024736) (lf 9482770506746634698944) (lf 9482770506746634698944)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 792723698397610020) (lf 155653)) (node (lf 1008911880453079192) (lf 1144050657881211000) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523358271) (lf 9297969753449839362088) (lf 8523358271) (lf 8523358271)) (node (lf 136905372803303) (lf 2023484) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 221195) (lf 3277117) (lf 130857722298476) (lf 221195)) (node (lf 101716705222821) (lf 98967723868206) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794253) (lf 9297996778346138517550) (lf 1794253) (lf 1794253)) (node (lf 1080995317913796782) (lf 78074452492296) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10671546515) (lf 3441021) (lf 10671546515) (lf 10671546515)) (node (lf 16040452263) (lf 7895909108658213191704) (lf 16040452263) (lf 16040452263)) (node (lf 8120967193) (lf 9298185957018279116896) (lf 8120967193) (lf 8120967193)) (node (lf 8389566549) (lf 76971988451340) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521223397525) (lf 1080971124496269356) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564851) (lf 8412526031313100505116) (lf 1564851) (lf 1564851)) (node (lf 140752589668512) (lf 98415820636174) (lf 140752589668512) (lf 140752589668512)) (node (lf 115457138711704186634616894) (lf 8707583860102396117012) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1335431) (lf 3326223) (lf 1071946878650384420) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 94568469331996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356162593) (lf 9150611973642008690728) (lf 35738356162593) (lf 35738356162593)) (node (lf 8255283307) (lf 14898937907) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593105864873598986) (lf 3227993) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11745468579) (lf 116560715481146) (lf 11745468579) (lf 11745468579)) (node (lf 16107962572) (lf 9298113875234985246772) (lf 16107962572) (lf 16107962572)) (node (lf 13577380161132323209264) (lf 9127297032) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 101715631349909) (lf 13087637548) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446953) (lf 7896161310237346398232) (lf 62126769446953) (lf 62126769446953)) (node (lf 68725987057749) (lf 9298276037806919712880) (lf 68725987057749) (lf 68725987057749)) (node (lf 974951) (lf 8707863078881247084556) (lf 974951) (lf 974951))) (node (node (lf 52228882915351) (lf 1116999922052169780) (lf 52228882915351) (lf 52228882915351)) (node (lf 8120705081) (lf 9150539909450900865052) (lf 8120705081) (lf 8120705081)) (node (lf 130307497681061) (lf 891811142442729492) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023841377) (lf 8560181044298291658772) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10000375941) (lf 3293473) (lf 13288128572) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 105563719991326) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197695649) (lf 9150422824656682041388) (lf 141300197695649) (lf 141300197695649)) (node (lf 13429788191944845590572) (lf 1112516664597741638) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538393350157) (lf 125358553464916) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295908500) (lf 9150539929242110165056) (lf 14295908500) (lf 14295908500)) (node (lf 16175177905) (lf 9445732839631948070920) (lf 16175177905) (lf 16175177905))) (node (node (lf 102815008792731) (lf 16644595832) (lf 102815008792731) (lf 102815008792731)) (node (lf 864788446912544936) (lf 9150296715071022415900) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105784551419033653416149022) (lf 1044933528968298504) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523849851) (lf 87970459942926) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592731) (lf 1144021520621748288) (lf 122608365592731) (lf 122608365592731)) (node (lf 94905178124558541550665754) (lf 9298239962830412316700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407277777063) (lf 10738393120) (lf 131407277777063) (lf 131407277777063)) (node (lf 70926620958785) (lf 1044919782925107226) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 127556637229126) (lf 13355901063)) (node (lf 15503515783) (lf 126455112319016) (lf 15503515783) (lf 15503515783)) (node (lf 126458200121538) (lf 9371954890327439704108) (lf 126458200121538) (lf 126458200121538)) (node (lf 69826572574823) (lf 1071978769118249054) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (node (lf 130303739076749) (lf 126459138850916) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120885333) (lf 9150548947436481200212) (lf 8120885333) (lf 8120885333)) (node (lf 2023651) (lf 8707556834106585333772) (lf 2023651) (lf 2023651))) (node (node (lf 33537051025429) (lf 878296496611885096) (lf 33537051025429) (lf 33537051025429)) (node (lf 93091568025198314593337364) (lf 7084324429206577840156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1144037465621446814) (lf 16577036300) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889361469) (lf 140747018862606) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625756967207516225564) (lf 1080987068958376032) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221977645) (lf 9371909846634584522782) (lf 35738221977645) (lf 35738221977645)) (node (lf 62129454243881) (lf 1062947929356861476) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304224751841) (lf 96767761055776) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 286727) (lf 3293449) (lf 11006345252) (lf 286727)) (node (lf 11208532131) (lf 94568200896536) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 8412580081105698816040) (lf 8523341855) (lf 8523341855)) (node (lf 132506789388457) (lf 16576643132) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1206988891270258698) (lf 3375425) (lf 1044957166320730204) (lf 1206988891270258698)) (node (lf 128105521160357) (lf 123156980039726) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925339) (lf 8412670156396781273134) (lf 1925339) (lf 1925339)) (node (lf 1974385) (lf 666607517815701512) (lf 1974385) (lf 1974385))) (node (node (lf 14429642887) (lf 3408255) (lf 14429642887) (lf 14429642887)) (node (lf 131403384938639) (lf 9371648634557661675544) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376104027) (lf 9298276029010826690656) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 9395994636) (lf 16980582645) (lf 16980582645))) (node (node (lf 720662262378037388) (lf 878300895061114926) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564823) (lf 8412553052910864777244) (lf 1564823) (lf 1564823)) (node (lf 15772475619) (lf 9530433550) (lf 15772475619) (lf 15772475619)) (node (lf 141304358887615) (lf 96766955749396) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597603) (lf 3227925) (lf 1062946276330930224) (lf 1597603)) (node (lf 125905424130211) (lf 105563585773596) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862567457) (lf 9298194933431208296488) (lf 70922862567457) (lf 70922862567457)) (node (lf 1941739) (lf 15570108467) (lf 1941739) (lf 1941739))) (node (node (lf 10604372102) (lf 3277149) (lf 10604372102) (lf 10604372102)) (node (lf 15772115117) (lf 138550948364346) (lf 15772115117) (lf 15772115117)) (node (lf 1966304) (lf 9150449853951027707962) (lf 1966304) (lf 1966304)) (node (lf 132507192107185) (lf 9127559176) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 720660063086346376) (lf 12885450816) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11216124835161333678120) (lf 9150539907251877609496) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12839492374438441861204) (lf 1112466082901360648) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023639) (lf 8781713105571002810380) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615247) (lf 954870335869190202) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416622745) (lf 9371909845535072895004) (lf 12416622745) (lf 12416622745)) (node (lf 134706081079461) (lf 10335182874) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808577) (lf 8781713109969049321492) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 15838576700) (lf 1006706695)) (node (lf 8412526040113757855876) (lf 131951999451166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027620231119008) (lf 9150449846254446313516) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139104396091621) (lf 122057803939932) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801187861) (lf 3260781) (lf 46732801187861) (lf 46732801187861)) (node (lf 59927477723173) (lf 139652204838996) (lf 59927477723173) (lf 59927477723173)) (node (lf 16376307860) (lf 8855446067257749012544) (lf 16376307860) (lf 16376307860)) (node (lf 17248952497) (lf 5682263784414951669772) (lf 17248952497) (lf 17248952497))) (node (node (lf 120409073901723) (lf 878297595049787416) (lf 120409073901723) (lf 120409073901723)) (node (lf 1080969475564880040) (lf 6641584557038233780252) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 140202833862875) (lf 1153019920025387016) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980599019) (lf 738668410388643854) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843104918) (lf 1080980471888609364) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16845856923) (lf 9372080982320913285148) (lf 16845856923) (lf 16845856923)) (node (lf 9076870068535266394310) (lf 1044933530578911264) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 116061638501487749844697152) (lf 127553684439066) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 2751668233) (lf 3522869) (lf 14898937948) (lf 2751668233)) (node (lf 26940786647049) (lf 139649252048936) (lf 26940786647049) (lf 26940786647049)) (node (lf 860231) (lf 9150620983040286703660) (lf 860231) (lf 860231)) (node (lf 110620845065368920025317422) (lf 1112519965414375528) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626117) (lf 3252619) (lf 99516339626117) (lf 99516339626117)) (node (lf 61026049777679) (lf 131956831289446) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510272537) (lf 9371954912317672259668) (lf 6510272537) (lf 6510272537)) (node (lf 2056403) (lf 720652912367501324) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569883) (lf 954870334661230632) (lf 51131384569883) (lf 51131384569883)) (node (lf 828761849185206420) (lf 8486276978811053899804) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 70925010329693) (lf 135799082024972) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658288700) (lf 1152999578523107342) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 106113677910173) (lf 1035953271707844708) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311917) (lf 8412490009113151242280) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642341) (lf 11811577904) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304224555201) (lf 1062937480237908000) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 108862657576996) (lf 548883)) (node (lf 1859747) (lf 117657945423896) (lf 1859747) (lf 1859747)) (node (lf 17114341567) (lf 9298023796645367906344) (lf 17114341567) (lf 17114341567)) (node (lf 9150666052579048063144) (lf 13288128563) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112160656171140) (lf 3547567) (lf 1071986461069115484) (lf 112160656171140)) (node (lf 128104984289417) (lf 138550143057966) (lf 128104984289417) (lf 128104984289417)) (node (lf 15906480269) (lf 9298194936729743179822) (lf 15906480269) (lf 15906480269)) (node (lf 70926084202601) (lf 693629115579973640) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 2214797333) (lf 3211649) (lf 2214797333) (lf 2214797333)) (node (lf 26941189365801) (lf 7822176175558769311768) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376087579) (lf 9298194966416557129828) (lf 6376087579) (lf 6376087579)) (node (lf 16980549861) (lf 130851279847436) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321998758028) (lf 1080971124630487086) (lf 86321998758028) (lf 86321998758028)) (node (lf 2023575) (lf 7896071240443822080028) (lf 2023575) (lf 2023575)) (node (lf 59930162520101) (lf 1112516660839645198) (lf 59930162520101) (lf 59930162520101)) (node (lf 9445881521099734106334) (lf 1071938082557100052) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409359877) (lf 3195163) (lf 127555160834096) (lf 1409359877)) (node (lf 95119098552453) (lf 125354795368476) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268288241696) (lf 9372080988917983051816) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2056427) (lf 15839158380) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 3211615) (lf 1204243) (lf 1204243)) (node (lf 128654538801314) (lf 123158187999296) (lf 128654538801314) (lf 128654538801314)) (node (lf 14430134419) (lf 8412670162993851039802) (lf 14430134419) (lf 14430134419)) (node (lf 17248952559) (lf 130851011411976) (lf 17248952559) (lf 17248952559))) (node (node (lf 828750302635262088) (lf 14362894422) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132503030849709) (lf 9150548914451132366872) (lf 132503030849709) (lf 132503030849709)) (node (lf 12839492374438441811996) (lf 135798813327368) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 136905641238713) (lf 5903624714399380570126) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122606352326807) (lf 954870336271843392) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711688377) (lf 9371954881531346681884) (lf 16711688377) (lf 16711688377)) (node (lf 1099005867797004452) (lf 135800021549082) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926889590897) (lf 8707583863400931000346) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4764852231) (lf 3424553) (lf 1044943972181000252) (lf 4764852231)) (node (lf 11342766243) (lf 94569274638376) (lf 11342766243) (lf 11342766243)) (node (lf 581699) (lf 9298113870836938735660) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 129749620588595) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840616371454885892) (lf 3211631) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686285) (lf 138552827412566) (lf 11879686285) (lf 11879686285)) (node (lf 122609976533143) (lf 9371981922920320254016) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007715) (lf 666609716838957068) (lf 1007715) (lf 1007715))) (node (node (lf 981886983818403986) (lf 1080971123154092056) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 417811) (lf 8264898035527627112476) (lf 417811) (lf 417811)) (node (lf 140202833862815) (lf 1112473779751305228) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816731) (lf 78071500079118) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749213) (lf 1008923977362178134) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026781) (lf 7822194193255813709854) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870067985174806694) (lf 1153019921635999776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304359002305) (lf 891797394789285914) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 756688309476966532) (lf 3473719) (lf 17180917852) (lf 756688309476966532)) (node (lf 57727649128457) (lf 117659287601196) (lf 57727649128457) (lf 57727649128457)) (node (lf 745551) (lf 9298276000423524368428) (lf 745551) (lf 745551)) (node (lf 140203907735787) (lf 1153051258992459884) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230220957885309074) (lf 3449251) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702671) (lf 138554572243056) (lf 11879702671) (lf 11879702671)) (node (lf 794709) (lf 9298185950421209350228) (lf 794709) (lf 794709)) (node (lf 1728691) (lf 8707601870102859120652) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477261) (lf 1035935127954047016) (lf 33537319477261) (lf 33537319477261)) (node (lf 1098977826827436180) (lf 9371720694350722990108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8657838173) (lf 1112516660705427468) (lf 8657838173) (lf 8657838173)) (node (lf 1153060609606975724) (lf 5903651739295679725588) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 123708011454623) (lf 1144039662764933220) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570810909) (lf 7084333443002902364200) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500738601) (lf 891811144321777712) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303419248833) (lf 122056528871456) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 129753378816036) (lf 1204357)) (node (lf 55528894341157) (lf 138548666662936) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 9298167911833444024360) (lf 12819226783) (lf 12819226783)) (node (lf 1117024664621449384) (lf 753715) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1171471) (lf 3195211) (lf 9445795942803289505896) (lf 1171471)) (node (lf 8560081976655523119240) (lf 126455917625396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7449862223) (lf 9150449850652492824628) (lf 7449862223) (lf 7449862223)) (node (lf 62129722695729) (lf 738665111853760520) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88520954929301) (lf 10469531676) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446959) (lf 7822230218754297856024) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967070875) (lf 9298276031209849946212) (lf 14967070875) (lf 14967070875)) (node (lf 16443547829) (lf 9445624755439914237964) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165851) (lf 878307492533633076) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825639465) (lf 9298023790048298139676) (lf 3825639465) (lf 3825639465)) (node (lf 107598678076773038304280612) (lf 1153019920428040206) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9408965512754617893054) (lf 127553281785876) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 999895880608481328) (lf 2483200005)) (node (lf 99517413499013) (lf 138548935098396) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744817) (lf 7822230229749414133804) (lf 141300197744817) (lf 141300197744817)) (node (lf 68726792429613) (lf 17181335680) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 138551351017536) (lf 1417261) (lf 1417261)) (node (lf 6241820755) (lf 9298185936127558189114) (lf 6241820755) (lf 6241820755)) (node (lf 16175177961) (lf 1071931485487595528) (lf 16175177961) (lf 16175177961))) (node (node (lf 85232590831888008332066826) (lf 15436636262) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106114751766697) (lf 9298239960631389061144) (lf 106114751766697) (lf 106114751766697)) (node (lf 69825498701855) (lf 16577003528) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315284664) (lf 8781316789903305113614) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87421577519247) (lf 1035935129564659776) (lf 87421577519247) (lf 87421577519247)) (node (lf 9150449853405299277976) (lf 9298185919634883772444) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 61029942616135) (lf 98417028595744) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889525313) (lf 792718202986954778) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 130849266434108) (lf 13355786375)) (node (lf 11745419427) (lf 105564391079976) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 9298240007368015970476) (lf 130853897093212) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117108257235091) (lf 3342703) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218125) (lf 131956428636256) (lf 15906218125) (lf 15906218125)) (node (lf 1108007568553853078) (lf 9372062987713613070400) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007267) (lf 693631312455745548) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236557) (lf 1026927927893983260) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466515) (lf 9297915703657241051164) (lf 1466515) (lf 1466515)) (node (lf 140202699579551) (lf 1112485874379390988) (lf 140202699579551) (lf 140202699579551)) (node (lf 9372081034554964132026) (lf 122055320911886) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293657) (lf 1135024766928781398) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860085) (lf 9371720695450234617886) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274597) (lf 12013830180) (lf 7047274597) (lf 7047274597)) (node (lf 141304358904033) (lf 1071941381092245530) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 92369178402950) (lf 3391803) (lf 140752387571806) (lf 92369178402950)) (node (lf 92919941079177) (lf 131952938975276) (lf 92919941079177) (lf 92919941079177)) (node (lf 876611) (lf 9150395804158429397038) (lf 876611) (lf 876611)) (node (lf 131407411994799) (lf 76974940848136) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893331) (lf 3219847) (lf 10268893331) (lf 10268893331)) (node (lf 105015240155279) (lf 139654889193596) (lf 105015240155279) (lf 105015240155279)) (node (lf 696345) (lf 9150593984532266614870) (lf 696345) (lf 696345)) (node (lf 8121131109) (lf 8707655913298387664908) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237020685) (lf 1144021519011135528) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564857) (lf 9150368772665060474908) (lf 1564857) (lf 1564857)) (node (lf 17248821471) (lf 1112519959240359948) (lf 17248821471) (lf 17248821471)) (node (lf 140754468897004) (lf 720657308266528788) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 123708011454617) (lf 1117024662070427760) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714816837451367415836) (lf 6862999535715749363752) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7584161833) (lf 1112519961656279088) (lf 7584161833) (lf 7584161833)) (node (lf 9482770504547611443392) (lf 140748226822176) (lf 9482770504547611443392) (lf 9482770504547611443392)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 96768029491236) (lf 286725)) (node (lf 1008911880453062808) (lf 1144052856904466556) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341791) (lf 7084387486198430908456) (lf 4228341791) (lf 4228341791)) (node (lf 132506789404841) (lf 108863664209980) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 3309885) (lf 140753327095916) (lf 1155085)) (node (lf 97318121808009) (lf 102266258800686) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925325) (lf 8486367060699206123566) (lf 1925325) (lf 1925325)) (node (lf 1144046262788374702) (lf 5903624711100845686792) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14429642899) (lf 3539325) (lf 14429642899) (lf 14429642899)) (node (lf 12819226767) (lf 8264843990133075312664) (lf 12819226767) (lf 12819226767)) (node (lf 991257) (lf 9150666047623862812768) (lf 991257) (lf 991257)) (node (lf 8389566517) (lf 1062926485121630220) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521223397517) (lf 1116999921515298860) (lf 88521223397517) (lf 88521223397517)) (node (lf 1466535) (lf 7084387479601361141788) (lf 1466535) (lf 1466535)) (node (lf 6913040483) (lf 135799215980558) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711701987074490430) (lf 8781370836397368541204) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1597575) (lf 3522835) (lf 8781713118765142343716) (lf 1597575)) (node (lf 88255274414894044227608580) (lf 95667980976156) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738222010401) (lf 9298185926231953539112) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040960235) (lf 14899634270) (lf 16040960235) (lf 16040960235))) (node (node (lf 81605370723245044522893318) (lf 3178845) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12550791341) (lf 123157785346106) (lf 12550791341) (lf 12550791341)) (node (lf 1835212) (lf 8265105214304626065460) (lf 1835212) (lf 1835212)) (node (lf 132507192107241) (lf 891787497708158984) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715094446217) (lf 13087653934) (lf 101715094446217) (lf 101715094446217)) (node (lf 11215908654132681343016) (lf 8265096191712208519192) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53332555767837) (lf 9372063014101892137072) (lf 53332555767837) (lf 53332555767837)) (node (lf 2040055) (lf 8781650055176219508748) (lf 2040055) (lf 2040055))) (node (node (lf 52228882915343) (lf 1135014320561684532) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639529) (lf 9298113862040845713436) (lf 8120639529) (lf 8120639529)) (node (lf 134706081112293) (lf 1062947928283119636) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841345) (lf 1044916484390486036) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074117765) (lf 3326241) (lf 753724) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 116558836432926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197630113) (lf 8265006130714777223212) (lf 141300197630113) (lf 141300197630113)) (node (lf 13429788193594314358828) (lf 1062958375723958342) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (node (lf 59927477755949) (lf 131955623329876) (lf 59927477755949) (lf 59927477755949)) (node (lf 134154714497172) (lf 9298113881832055013440) (lf 134154714497172) (lf 134154714497172)) (node (lf 17248952553) (lf 8781713103371979554824) (lf 17248952553) (lf 17248952553))) (node (node (lf 120407194837147) (lf 16913031292) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855301943827497320616) (lf 9297870667660967264284) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 105785658228184424664121374) (lf 1112516660436992008) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389615675) (lf 8560009904213916385294) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 963886881576763476) (lf 122606218043535) (lf 122606218043535)) (node (lf 11585104751532957909018) (lf 9372026939125384740892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108608413863) (lf 16577200160) (lf 128108608413863) (lf 128108608413863)) (node (lf 70926084087873) (lf 108861986488346) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 129755660517446) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 131952670539816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117661100425350) (lf 8486529189186280128556) (lf 117661100425350) (lf 117661100425350)) (node (lf 62129856897071) (lf 1062977067421630568) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516071190661) (lf 3391859) (lf 99516071190661) (lf 99516071190661)) (node (lf 1062946280693858444) (lf 131956697071716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167513) (lf 8412724220483030745172) (lf 5839167513) (lf 5839167513)) (node (lf 2023635) (lf 8781343810401557757964) (lf 2023635) (lf 2023635))) (node (node (lf 51129237069845) (lf 878300894658461736) (lf 51129237069845) (lf 51129237069845)) (node (lf 93091568007182266614972436) (lf 7822194192156302082076) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1144036915530088606) (lf 891811141905858572) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 68727329366109) (lf 891790797719519246) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10625756967207516225560) (lf 1117015865977405536) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221977629) (lf 8412724190796216795166) (lf 35738221977629) (lf 35738221977629)) (node (lf 8121032807) (lf 1071955128611618852) (lf 8121032807) (lf 8121032807)) (node (lf 141304224751809) (lf 10737909792) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 90166127984676) (lf 548871)) (node (lf 1351843) (lf 95667712540696) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 8486367057400671240232) (lf 12953575611) (lf 12953575611)) (node (lf 136904835899561) (lf 127555362160700) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9887652997285959254020) (lf 3408193) (lf 1071978764487606364) (lf 9887652997285959254020)) (node (lf 128104447385737) (lf 126455514972206) (lf 128104447385737) (lf 128104447385737)) (node (lf 128657491853506) (lf 9150539919346505515054) (lf 128657491853506) (lf 128657491853506)) (node (lf 62129856946281) (lf 8559955857719852957704) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 3441023) (lf 1253401) (lf 1253401)) (node (lf 131404458745999) (lf 7822131139562495524888) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241869907) (lf 9372081019704308629600) (lf 6241869907) (lf 6241869907)) (node (lf 16712114405) (lf 122055186694156) (lf 16712114405) (lf 16712114405))) (node (node (lf 720662262378037388) (lf 878307492130979886) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 2023615) (lf 8855274910680699322396) (lf 2023615) (lf 2023615)) (node (lf 15504007331) (lf 891811142040076302) (lf 15504007331) (lf 15504007331)) (node (lf 141304358756543) (lf 792714904452071444) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 873787397950718084) (lf 3277077) (lf 108863462883376) (lf 873787397950718084)) (node (lf 99517413499043) (lf 116558702215196) (lf 99517413499043) (lf 99517413499043)) (node (lf 35737953509409) (lf 9371981909726180720680) (lf 35737953509409) (lf 35737953509409)) (node (lf 16846282987) (lf 15570722920) (lf 16846282987) (lf 16846282987))) (node (node (lf 11678113926) (lf 3293533) (lf 11678113926) (lf 11678113926)) (node (lf 12550791331) (lf 139650460008506) (lf 12550791331) (lf 12550791331)) (node (lf 14430150867) (lf 9298023806540972556346) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 122054918258696) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 828750302635278484) (lf 13087801408) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11216124835161333661736) (lf 9298113859841822457880) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12839366271999406669852) (lf 806222407751811080) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2039929) (lf 9445795892225754628108) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282395) (lf 1116999922454822970) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622837) (lf 8855446047466539712540) (lf 16711622837) (lf 16711622837)) (node (lf 1099008067021611234) (lf 12013748250) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023743073) (lf 720660606801412122) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 15972810812) (lf 4764803079)) (node (lf 3154452519) (lf 136350046027806) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231053472) (lf 7896161321232462676012) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 132507057823917) (lf 135804584968284) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83417800140907063963435012) (lf 3309933) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 59926403915789) (lf 123159664394326) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 9150593972437638709312) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014896) (lf 5903624713299868942348) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 837756402579759250) (lf 878307490654584856) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1080969475564863656) (lf 6862945485923151052828) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123710025195679) (lf 806222408020246540) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980599003) (lf 96766553096206) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843072142) (lf 1117009268907638868) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126004372998078618) (lf 7822176178857304195102) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076870068535266394278) (lf 1112516662047604768) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304359002361) (lf 129752707727386) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9740061028098481635332) (lf 3359031) (lf 15570108508) (lf 9740061028098481635332)) (node (lf 57727649128485) (lf 98967589650476) (lf 57727649128485) (lf 57727649128485)) (node (lf 581641) (lf 9150666019036560490540) (lf 581641) (lf 581641)) (node (lf 110621361578709332567638062) (lf 1153049059969204328) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 117110136348821) (lf 3375481) (lf 117110136348821) (lf 117110136348821)) (node (lf 61027123585039) (lf 136354877866086) (lf 61027123585039) (lf 61027123585039)) (node (lf 991319) (lf 8486529211176512684116) (lf 991319) (lf 991319)) (node (lf 2056371) (lf 738667308729532428) (lf 2056371) (lf 2056371))) (node (node (lf 18143888187405) (lf 963877533915988008) (lf 18143888187405) (lf 18143888187405)) (node (lf 1098979476296319140) (lf 8855211860285916020764) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690051105) (lf 999897532962947084) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224768237) (lf 9445777878926756741134) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123705863954589) (lf 1080989267981631588) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311901) (lf 8486276985408123666472) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584161893) (lf 12013928496) (lf 7584161893) (lf 7584161893)) (node (lf 141303956250849) (lf 1071944679626866720) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 548899) (lf 3293453) (lf 11006607396) (lf 548899)) (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 9371810772940340330536) (lf 12819325103) (lf 12819325103)) (node (lf 1080992019110461608) (lf 13289021510) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112161729912964) (lf 3162439) (lf 1153051255569743964) (lf 112161729912964)) (node (lf 128105521160329) (lf 102266661453876) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989319) (lf 9298276001523035996206) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 6493974564656153624584) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677893641) (lf 3277185) (lf 1677893641) (lf 1677893641)) (node (lf 62125695688749) (lf 7822194189957278826520) (lf 62125695688749) (lf 62125695688749)) (node (lf 8255135771) (lf 9371981942711529554020) (lf 8255135771) (lf 8255135771)) (node (lf 16980549845) (lf 140746884644876) (lf 16980549845) (lf 16980549845))) (node (node (lf 87971467526284) (lf 1116999921649516590) (lf 87971467526284) (lf 87971467526284)) (node (lf 9076653869361316282518) (lf 8265006121918684200988) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 59930430971941) (lf 1062947927880466446) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881521099734106302) (lf 108861583835156) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 129754184122416) (lf 2483101701)) (node (lf 125905692598437) (lf 126454307012636) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288176160) (lf 8412499018511429255212) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1941613) (lf 16577822828) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3277151) (lf 1543675923) (lf 1543675923)) (node (lf 128655344124076) (lf 126456722931776) (lf 128655344124076) (lf 128655344124076)) (node (lf 14698569875) (lf 8486457139288823463994) (lf 14698569875) (lf 14698569875)) (node (lf 141303419363505) (lf 140746616209416) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 9150593950447406153752) (lf 106114751783081) (lf 106114751783081)) (node (lf 1826911) (lf 9127223304) (lf 1826911) (lf 1826911)) (node (lf 141303956185273) (lf 81373390077966) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 105014166282383) (lf 963877535526600768) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416524441) (lf 8486529180390187106332) (lf 12416524441) (lf 12416524441)) (node (lf 1099008066820260004) (lf 999897533902471194) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889590881) (lf 738675005310926874) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 9597689991) (lf 3457321) (lf 122052099670076) (lf 9597689991)) (node (lf 11745435815) (lf 95668786282536) (lf 11745435815) (lf 11745435815)) (node (lf 1630403) (lf 9371900847131911159852) (lf 1630403) (lf 1630403)) (node (lf 9298240007368016167116) (lf 129754385449052) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 83418980840616371656237060) (lf 3260783) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 15906250925) (lf 139652339056726) (lf 15906250925) (lf 15906250925)) (node (lf 1108007568553951430) (lf 9150666030031676768320) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 111830139851395718072385586) (lf 8781316788803793485836) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952621714) (lf 1116999920173121560) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1482931) (lf 8486258964412544385052) (lf 1482931) (lf 1482931)) (node (lf 140202699612375) (lf 806232303625043980) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114816699) (lf 1071934784022216718) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342749209) (lf 1035945575126450262) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311931) (lf 7895981169550786134046) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908841) (lf 806241101328810020) (lf 1908841) (lf 1908841)) (node (lf 141304358969585) (lf 999883785980575770) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 83572078723204) (lf 3506487) (lf 127558247841886) (lf 83572078723204)) (node (lf 89464347826477860678582308) (lf 123156845821996) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 876623) (lf 9372062976718496792620) (lf 876623) (lf 876623)) (node (lf 140203907735783) (lf 1153052358504087662) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230218758660702340) (lf 3473785) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040468655) (lf 139654083887216) (lf 16040468655) (lf 16040468655)) (node (lf 8120967253) (lf 9150666041026793046100) (lf 8120967253) (lf 8120967253)) (node (lf 9224480056518695862450) (lf 792710504258076684) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521677) (lf 1080971124227833896) (lf 51129505521677) (lf 51129505521677)) (node (lf 516153) (lf 6862972507520915324956) (lf 516153) (lf 516153)) (node (lf 6510321697) (lf 1062947927746248716) (lf 6510321697) (lf 6510321697)) (node (lf 140754468946164) (lf 693635710502256660) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 106113677893785) (lf 1080990367493259366) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570745373) (lf 8412499016312405999656) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258153) (lf 1044933531652653104) (lf 7047258153) (lf 7047258153)) (node (lf 9482770506747171700960) (lf 127554087092256) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 130852890460196) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 139648178307096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 9371954888128416448552) (lf 17114325167) (lf 17114325167)) (node (lf 1925227) (lf 1466460) (lf 1925227) (lf 1925227))) (node (node (lf 9961448981879698046982) (lf 3260747) (lf 9445804952201567518828) (lf 9961448981879698046982)) (node (lf 8560118005452542083208) (lf 131953475846196) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6375989263) (lf 9298023803242437673012) (lf 6375989263) (lf 6375989263)) (node (lf 70926084186161) (lf 8781388844198808289288) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 84122774184073) (lf 13087506460) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737416605737) (lf 7822257240352062128152) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569883) (lf 9372063007504822370404) (lf 14698569883) (lf 14698569883)) (node (lf 16443416757) (lf 999876089399181324) (lf 16443416757) (lf 16443416757))) (node (node (lf 18144022421519) (lf 954870335466537012) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825639449) (lf 7896161312436369653788) (lf 3825639449) (lf 3825639449)) (node (lf 13134568226422340206628) (lf 135799618633748) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 2105473) (lf 129752305074196) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9463472261) (lf 3178785) (lf 1044931877553274928) (lf 9463472261)) (node (lf 125906229502117) (lf 139648446742556) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744801) (lf 8264952087519248678956) (lf 141300197744801) (lf 141300197744801)) (node (lf 13429788193594314408036) (lf 17181892736) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 33538393350181) (lf 139650862661696) (lf 33538393350181) (lf 33538393350181)) (node (lf 7852499029) (lf 9298194943326812946490) (lf 7852499029) (lf 7852499029)) (node (lf 132507057856689) (lf 1152996279988224008) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 85232590957989897477251082) (lf 16107044931) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 132503030833321) (lf 7822131141761518780444) (lf 132503030833321) (lf 132503030833321)) (node (lf 69825364451359) (lf 891811141637423112) (lf 69825364451359) (lf 69825364451359)) (node (lf 1121531563521933496) (lf 693632411967373326) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606218076311) (lf 1080971125838446656) (lf 122606218076311) (lf 122606218076311)) (node (lf 1531963) (lf 8855473069064303984668) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798886) (lf 135800423940128) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926889394241) (lf 8191147086930162090010) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 1071984262045827132) (lf 10134610055)) (node (lf 15503515811) (lf 117659019165736) (lf 15503515811) (lf 15503515811)) (node (lf 6912925767) (lf 8412724198492798189612) (lf 6912925767) (lf 6912925767)) (node (lf 9298226494919463764140) (lf 135805658841180) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626131) (lf 3375473) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318390243469) (lf 136354475212896) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798001593970114710) (lf 9372081002112122585152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 84671790792716) (lf 2007251) (lf 2007251))) (node (node (lf 33537319477275) (lf 1080971123422527516) (lf 33537319477275) (lf 33537319477275)) (node (lf 1482805) (lf 6420241642551826022428) (lf 1482805) (lf 1482805)) (node (lf 1144037465621479638) (lf 98415686418444) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2072701) (lf 127552879132686) (lf 2072701) (lf 2072701))) (node (node (lf 10625612834976808796184) (lf 1144031961552699403) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 33539064438813) (lf 7896161313535881281566) (lf 33539064438813) (lf 33539064438813)) (node (lf 57731273498665) (lf 11006828580) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304358904001) (lf 8781650062872800903194) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 92369178402948) (lf 3440955) (lf 129757942218856) (lf 92369178402948)) (node (lf 97318121824393) (lf 136350985551916) (lf 97318121824393) (lf 97318121824393)) (node (lf 876635) (lf 9297969756748374245422) (lf 876635) (lf 876635)) (node (lf 140203773485231) (lf 8190984947447971807240) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671562903) (lf 3375485) (lf 10671562903) (lf 10671562903)) (node (lf 131404458762415) (lf 6346382606463792283672) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120868889) (lf 9150666042126304673878) (lf 8120868889) (lf 8120868889)) (node (lf 8121131093) (lf 9445525676248111906828) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384569877) (lf 878297596391964716) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515687) (lf 9297942725255005323292) (lf 1515687) (lf 1515687)) (node (lf 15101321377) (lf 1153019920293822476) (lf 15101321377) (lf 15101321377)) (node (lf 2089087) (lf 87970862596116) (lf 2089087) (lf 2089087))) (node (node (lf 864779649745649816) (lf 1135039060579942512) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 95509714830349899516968988) (lf 7084360464600666636328) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8121032745) (lf 491571) (lf 8121032745) (lf 8121032745)) (node (lf 9482761497348356702400) (lf 999887084515459104) (lf 9482761497348356702400) (lf 9482761497348356702400)))))))
set_option maxRecDepth 524288 in
private def p35781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4145807ea47b1b74375877aa4771ad425652398d6a48de3c58686a46b1c343bd5233892648260239208a463116c37b522f807e0252916c20f056548ae1078242a41f1ad49075191830e464404a522998160f44602522787661122912c56d0a61464624281509037160c40d447988f211d48c852238b0612aa910c57f094d487e17484230655487601291f6a43704941cb86f509b5486624682baa42f006c04a52158ad2129a909c2d9226147ee023820f23f5484628e8156a41f15f4255520d80ae02ba442c8d91109482e16382c51e3520664458818a4130b6404d47898d5e1e24343484391b2210a903c85d0655477631882bb23ba0ada902c8fd1151480e3188686a4030c2c05851ff803602b28fec631091d47ee16c8242a3f305e429851f78c620aea8fac057015947ce05f91f18a3a05428f7c033011547b623b91cca3d71cb43948566a3d31cb4394855ea3cf083c01751e5870e1bcc2e751e3851601ea8f0c301015d477e0ae91b10172463a41cc8d91071477610782e6a3b71adc34351d9841e0aea8ebc1b90ac547563c58562a3a7017423451d184de44328e7c4870d5e170c34151cda37e022a8e5c76905a2060432190c30119472632191c7919e22ba8e2c43f088a0e5a8e1c48323830d741ad802ea37f430c321510b806609d488551bd8b8611a28ddc30b015d218645d8860a373125404d51b7a16611a28dac2972367049c03d51b1810200e40b78088a35f01e403b83b7025d46b60d981b7072d46ae01c808f21861902467c8bb119d19d633a848ea353041c26c486f8e52106c43747998e521e628d3c7450e461e8c3348782a34b0d5c07283ad06e1206e35a84aa9013206c47d8808a3470e041be81d09147228c2404909882a112a405c8ed10151d06393874091cb239448451a191fa232a876c72721d945368a68364a33f0eec87643c586a604e41e2519d86a60f128cdc38106fa072a8ccc88d1217242c4845197a29a10ca8cac515034e04f28c9c1fb089d464605c813ca31f04f48c6d0c7101d462e25784da9127224c44a890690d323d4434518981960d9243dc90b10f5461e0b58f78a30b181c8c1c25b0ba146067cd8f79034e3cda8bfc5a30ded45f60658f9ca2f7457c1b251798e4e183c39d51498e4e45228bbc72707721c34308873aa2eb18448a851738dda1dda8b8c41f0d0945be1d884150686112a86bc27710a70de486b8852a2db05fc770486d8d5a16c2402c80510d90d961a88364a2d71ca43a58794a2d30d5c1d4871906e1239648588ee9007200c43e83c290af239442b51678ca21de28b2c89111e723d447951638e2a1dda1bac35706e945861ab83a906e1457e43388f0a2bb059c76c515b83c24566408915791fa21027bbcf7702d63e4a8aac7190eed454e2c485ae918f239446351518e4e1c4c1d7873aa29f16242e8514d911e219e481886690df1d5c3cc4807900e21bc1bc485591ea2152462c90b1189452e13186790ba54526386873a91c723944714f7582ee3dd28a3c6ef072d4516394841f0f321e6c37782fb072d3e0e0b5815d1f05450e1ac87290eae1bda1b7c35706dd0dce1ab8372a2831d1c1e1c353078544fe3a58796a27b18b489dc20f05692c6e58d84f7162d20be08181308efb2364417436d86ae0db23bcc77d0db61de25a8cb5117fe0f6c60351158e4e1c3c88945b98e2e1dea2d9c7272229114e395825f0b1e173a09ac5b30dba16e2096c135070204b2227c45306fa113a692c37d07160a7a66bccd71a4a1e9c6935139836244de05f8150a26b1c6c2d75133876e0a82898c047218144be0c5912d808a0252895c3b303e204ca221c443087a0e5a894c2e5092a011c04b51278716112a234c45708d1449639383b90e81448e34d8d18a237446c1c6879a899b0ec41db8204898b131436f84cca2431b6c37684c2a23f0b7c04b511d820604ca88dc72909b21bb43ca42a384b6174a14ec29d06fe0a8a889c3b90e7d2cb68898b2d166a138459b511981d6132288bc3bb0e8144561dd873ea2272c9459884e5164d2c9627584f71649444613185890b9d443e38787388abb042c2ae842109b21bb43cc510d80760b04885c08b22130ca4883c81111fa2172882c0ad015e01e403b810b083a0edc859510385ee1a12880c815115b236445650ff8c5a123a87ec627091d43ee16e865aa1f31b14255484f9176213a87bc6ab0c4e196a87ac2eb014543ce28e848ea17f00ec85f808aa1e31ac4254408b8102022a877c6bd0cb543b6386873c8147020c05150eb85aa4302874c2f5015d439e012801f21cb0a5403c50e387720a62870c07900ee437e1db829aa1bb0ecc22850db9206239a44bc8fb112d43663498640a1af242c43750d5850e01e2869c055014543461478078a19f124435584a8a16f10843a590b6a19b203c865c8fb103543260908396a18f23ec41950c5906a23f440e50c3919e22ec40b50c18926025a85fc223217b204c425c8ed109542ee24384a6a1731494382876ca16f1ca42aa87d30f3142d606c80e3005d42ce395825b072d42c620d8757079d42be1d981f7025d42b639486812157098c2ea50a9a15234842f88c2aa15317642ef8c30a14f096c2e74ce389ee14142758b2919c6429608184d885030a4c1408396a1470e6c1e88432a143161c2df4235891608a61148235005d) (ReplayFast.packedGroup 6 0x144c09f49139102244a98bc17d0072023a98ac643262711fc29851ab830a46aa988c01f0569475628e91d4a61f04847c1530d8b760d8a974c04925d14c2e02e8078a60f431c289930702794c2628688768283431c2898141260f0054439530580860a1c03a52d388764b4a981c03301114936091924ca6030a041a652ff8c62170c34252fd8a2a1e2297dc2f506994be602680a0a5ef0b248f75291823a04941cb5259809a028a90dc0632375477e449876ca36b018c05951ab817e03ca8cac4d106c517162e28266a31f0bac869511b834e23a488cc00b0141441631082eb0cdd428e03191bca14301f47c1c27f05220e5a592c06301592466026880f2196028a48bc05d08ae4b82481c05722092406371929091fb02148ef48fb8206486a47ac15b24b123b604091aa8f1300e48c7462f8c5e1e22475c041236923a6042919491cf058c7c148d98e3e446244dc72922351e1e2828b248e671c9485045c18e4a17022dfc7250b7d0f1e1a983c687830d4c1e047218e421cca3c2c7230f091e0e391878688c31c8c3c1436388aa118209dc085027505060428140827f021409f413d810a04f2052c08301490d461a8836286cf0d441b3409f8106027a053c083014d028604180a0912b100c851408981020222046c0810119023e040808e8177225405d4881912a220242cc89510b120ee44a883a911723d444d482791ea209a444c88b1111214644588509063222c41848259116209243bc8fd10ed212647e884891a7240c47348c19206240245dc903118121f6481887c916722ec48c48879176221a452c8d9122d228647688a490e723ec439401991f6006244fc8fb11a5227647d88b28daf23ac36b489b91d21b5a240c89f090121de44e848090eb22842404873913612021bcc87706f121c643a8378904f21cc1bc480190e20de205dc827017500664008018a1a7126c04190d2a33f1c9c8cf51a78816469a8c1c72b230546163959184a35312d48d4513f8e5244fa8bcc3b922f1452e395914aa29f1cac8a7516f8fbe45ba2aec7290ab9445e3939116a21f1c9c88751138e4e444a888c72b22210a8e39582a288cb115c23247958e521e523cec7290f391e5e39487968973116425c473f8e4e1cfa39dc7270e751ce639387388f371ca43cd40c586ba031239ec7270e790dc61ab83708ba31cac2e850ab8e5642aa2eac72b0ba9173639585cca14f1cac85345cf8e56173a2e9c72b0ba511ae22b846a88cf115c233459188b61642852c72d2149135e39684d689bf1cb426f44d98e5a136226ec72d09b9479637491e4a2ef1f8c8bb513d85b644f288ac60f22294bd617a81ad01614bce03190e8a5e319bc2a388d791ae22de46c88b6a31f02040b180b9231e023a977c02905560552976c05d21ab010c86a52eb85a644ea974c397024a0da407852e785a6091a8b0c2430e3a4582972c7811a4d4b8e3988af2a5c3010c8f352df80ba4b7609192db808201da17cc2f9072d236e45d88daa5b30b4c17a820f056644ec31a83cf01614b5e3c0866ea5ab0bcc96652d388824b32968c75105714b3602c92cca59f10ec17f834ca59b016c1cb407f852a01f603e801b00fd4b2e3b48530a1b704642bb81e8849b0de436b90db10e10916126801f04890c36030830d015d4b262588522a58f06f41cb52c583262892961c297072d21e61bc889510f148d63fd92350ff920d647e8834a48718cc92151578a6207a4454d15711514b0630e861b0b121752958c1ad24013fa628e81c325613ba67d78ee91dba05847824faf9f5e05740bb8fc29f5f3fa40b58fae902323f440852bf9c1638341cb52bd88622ae295dc49309514ae63b08abc9e87411c3b090509e7310c48284f339e7205b40bf8f329e733ce40b28f42a1630d6485852b78896081295ac4f90a654ace1d88206a56305447ebc02301593b8e7eb8f1f02da3b8a7ebc16903023f5a957c7550f314ab63b48642a557160c25652a9806609d40459107065d4a9e6198c1d0f5630d2952c575098233aa951c2a9091d4a86883832aa53f0c1c1cb529d8afe12b294dc05724994a66396805f09b94a5e2278a2c879f0d6420c83ce9db33b640ba815f02f23b8276cd297030205b476c52979dda05a47d952958eca2af2949c42915714a46375862f0ba21a2a947c49309554a362bc8530a5170d641e7528986164a1e31882b49edb1d8c3b48f6c89b71cb426d52859086077a941c275065d4a06214832aa4ff18d437b527d85b249ee10782b8a4f318c415b48639116218a93bc20304020ecc2255275895e1bda8d9c28b236549ce39b839691cf239c36b5271808a062405f80f8a4a300941235207861618c492848bf8fea2dba41ec8bf10792e562798b949107431c44148cb919623f4903526f8b261902936c493094d49ae07f91aea4d304640f05267822a00d406851f3838647ca90fc7fb243e1a1a415c8fd105549961c68448a25703fc8955263902a210c0f45261822a034292fc6b1094920b6476882ca4bb083c124525b88b618cc2475259822611e40ef8833906623ec41f5257804a0aca92ac30b2405211e4458846a3171cb48c5525388520792928c2bb004a02ca927d1c5072e1cdc3ff524d808201ea925c2e714e149260d891f0a48f15d467552458a3a054a921c215057547562c091d4a4831e4c2b1523f8086)) (q (ReplayFast.packedGroup 6 0x4fb638093eca94f20144834bbf8bd22efa2fec87b11fd178e2f185f90bfa30aaa52c48d29471cac3948682a943007c15c549f82d20232a4ec06508d1526e02480f0a93337dc6fac46d1be9525e26c810d08d152562cb8ddca9270caca0790d2965b4e3c86288e889db2cb43c384e7a92613b42738ce8a927339427c8cfc8f0f13fc3c384f319c152466cb90d31c8d500e02480f501e60d5ca01548fa91e52442fe85ef18495246a478c310bee3462a47c5f90bfe17cc611548da0ce11c4759548b8982520a8edc78b23b5522616486930c85521e0cc8560a90b446409e548382fa20a4a40d1010a5d51fe02e8466a8fb124c04a547b8656217442d88112196022c000809ea8f309841889477883a107c2b1547587920f343cb4109821203fc03b50df80ee01e412b90dea8e713442b58ce0a8e300fc17145478f02151aa37c01d012946fe8df808ea8db14740d88560a8d74b3403c53458a264d12a34c2dd28cf18b415c546589824ce29c3c78117694d960918041087611049c392cd017a4d92a31c1ad015951860d691f4a8bf1254896545d902e208c0458001014120a601c817d011111e6089815b0172034441490cb218e11e2171c49505c5198612182470c16454232cc659090e1982a2dc6790e9f098c2e7425d805e470412e83968e9b1d343a7848ea8b30eec099545788161182a2ac01b004a092a187c30f28a706dc058545180ba46f2a27c7fd0ff61c3488954158076165ca0a544d8c624baaa25c40f2515512603180aea88f1d14230513f9fe61d847fc47d18fa2107c33d913ea88b1c643a8928b06fa105c89e836ea8871e9c2028434a8831b6c36f855109b20e343cc46758cea1e5aa1fc6270cb950f63a58798a8771af4a1cc491094948962869224a86f00ec167808aa5eb000404452d9a5ea4b6216fc2df013550d6210879ca8671d7c32e543190e62324321511f808e447a435c85710d54fa69f49136a85f123432d542d80be110aa15c72122ca10caa14c033284f05dc044448189025096456852ca273061489c54238e4e1852a10c1b90159507e99c850d27c95076223834ea837066c050485190a22342a0cd1a10c81505e01994158c82430c04554138a2621daa08c039011507560ea832aa81f432c42d540d8b8e0e5aa05d0cb27ed502628e81cea80f189c3435405904a228a9fac71d27e94e063189380a80702f41cb54018ea24a2a9b5c49526d54ff616a93fca7ff071c05653fd85ea025c0578487004a0ad29fdc00b00dd4fe62c486f6a7c3146c9f04875919e21d29fbc055093602829fac23f06dd4f7608c93dca7e715142678466a7e30bac052490380ba11a44818466a1eb128487a53ef8ec215e429a53ed87421c8220dc75708361e5a9f5c42306994fa620c815485c70b8c04b53e7834615bc9dc48319062228a126c51104994f964568480a7c74d649d6882511614f8631a848e88f3013423c5369906a4da2935d26b00ed4f7e0cd92f8a7bb01349dd53db89a215129ecc10b09b9436631090d8a78f015c87452c385064b0a999c513278e15bc8639332a7af127443942f9815a0be405753d5875a0dc29e9c83111614dde1079376a53f0c0c94f53d189ce078217cc41d05f14f3e25a84daa6b315bc9ac53cd817e05529e5c50d279508c6118802ea79712742a253c986fa07329e3c19d0a2a04f29e2c423068d4f0e02f8061072d4b1e0e092c69067144c0cd813d1066078241cc513033620e409e53c1824e4b329dfc025049149862609260a77b13d427e81e0a777068c2b993b9a75a4ede0f093b5908620829d9c067072d4eb624f93aca76304b45044479833611e405053af817203429d6c1a301414eae02a849b033605749d4c0a1219a0222973c20f25cd43ce31390f2a74f0eb409953a58c6243ca9d1c2b50572095c9d0c41706214e7e2b6852ca73b1254172804701354e6e3be8814a73320b441b53978582022a2c8c2150b2103ee38980faa72b069c3c4539387620a6a9c8c2f105694e3e24f81a701494e36078871f01e54e2e0dc91f4a7130eac1b746298c5618a437b52e58e624b929c3c0f101e61c7c1b75385842a16d29c1c243048e16b41b8538186160aea9bfc87711694df637884d8a6f7127c92c537985ae196a404d32d101201ba07dc3af0e7903d607d801d01e94dde16d8246a6eb18b416b82b4a6e7147c37b537182c64d029b7c2db0cb54db624a803f26d70b7404b5369916a15129b3d0cd21a54d967c18074a6c72074408808c8aaf12cc2ab84d8a6c31ffc3fe874b0f394d7e20d87570f3945fe2d3917e918f16242e74871918e21c29aec0ad00be0e5a9adc4af09b14cb6250932ca6b3143429750c98252432299cc50d26714d5e40c8088a6ab15d43988ce8a6a71afc2d4865aa6a30ba489e534f882e4a2a9a6c7170eed473e3c591cea697011c16f8092a693017403b53478f16157a9a2c0b902ce04f29a1c75b079d04160828109005d20e641c882101414d0605c813ca67f1d8434f8646a67b1bc42db533b8b86119299cc56b0a5d4cde02e802ea66b1d8434f8642a667229c2975331a59a01d2997c2d501254cb602690f4a657170c30b5329830a44da993c295264b048c03e53238dda136a447c2f3072d21f621a887d111d4c8602b92dca63f1a2c2b285bb099e0d8a98ec2f501614c6e106802ea633) (q (ReplayFast.packedGroup 6 0x65c0f680b0aa27062c7898a7b206e413416291ef101e432c346932d210a1ac435a907f210e10ac9545283a162159258ac063005d207e42e881114f640dc0c58f130066544c045432d831244b20c5d5631ff2062c7e78b151ec2013453d903709260cb480e804711ea421499682eb1046207c41088611016210caa8809b02b206248388f9f209a00d4089842900de07a413a85792a910cb6ab18ff9162a3d840268a7b206e1a341368037065a421435a86b1210e41fc21895532506217c405811900dd554e15f904c865b00dc53d903704da558c7fc8b151ec20134346932d05d6208c40f882110c2202c421832d00de10c40ee811303ae421caa98f9f008a5562ab1c18b1f9e29ec81b8b151ec21a340c3849328fa026402382bd203a09b447a90852ac34cb4175955e91eb1ac4a90418b94f640dc58a8f61209a062c7cf88f51ff205942499563297e5582ab1c0b9103a20d44749561a44241e247ac165033610a408988f4831729ec81b8b151ec241c40c5932d210a1ad4aae8ff9089e4a52a5fc49f297d062e8388045209a2c547b095611ff2062ca3e55619042210c411886114f640dc346819b085254542bc90870d6a1b1c842907f05d609d4196555fa81e0ca247ac8f503be4ed497c555d892644baaacca7b206e2c547b084930d6a026c84282eb2aa11a2e245868aa96710a486d4b15892652cc58a551d8856547258acb151ff241c424984a72ab215a453d903700c65124592846908ce0ba40cc8679099e154c8429079093a14342a288b9117a218442395512aa60262aadc063164a119c0cc84cf0a892c568388a7b206e40741368493094e44bc7cf84c5022e1304237847320ce41fc0318b2508d207cc3038b14aab311bc83355578bb629a2aaac3ad06d9554e0ac92532099554653d90370d1a0af4940904caa9f18c4345554d822a0782aa5c0432365240ea248b25083a0ba40318a7b206e1a3471a84691206098c018803f0082010c7898f9f203a552c03e82692219552e53d903705821a3471a8e3721923fe40b7808f102e2184194832b04de10c4aa4d07f0d8e421a337c66f0145551e1e482b2aa8b043c0f45295a09a421c3bc842d2529550e24382b8aa831344567553f86025122a9ec781210d4c4616a9310aa7701440cf80a0aa7302fc994851f2a6f4e3426180f294f729ec75986cb2a41494600d92508cdf208c46d866eaa5f0094229846894f729eca97807ca4b7010c97345d38b9a174c375924324b60e2c28e928aaa6b00fc87555338b7616f48e99066aa5f1b2c3668a7b2a5d54c62c485ccaa5f421c83f911708da1cc4833805d00f2010c53481350bee2ba2a96d08720fe048c0948f9f0e8213140be85750e62130467481f9174954ae45e8825014154a683f952388da419a8bac513033604fa54ec2cb209929ee19f83390d961b3435c907f210a548c83382a30b7a29ec2388eb3050e407409a8ae5043a2a748ba85f315dd549e9068f60aa4b00fc8605523aa423acc02e8469214e114c2c682b4aa4311cc83f551fa2120232a8ec76507f5546e2898788aa3320744088828aa2f066c0f28841107e20d486580a5013e11d4005813c8357030c0d58150aa2b05e49295513858a4132a88c0bd023e03daa87c16b02795436880808caa170a1c1a755098b5a169437b52f1815a02bc0cc82e925e1541e0f78b24a85f1214a1755058ed218848df45c184a2161c2e05503894a154499d55018d7a4ff624884a8a4f70b6c93d531185ea4c4404b801b015d4c4617a848726224ff288fc493223d53fe2898161027953f60bc856f0a1a4b2aa7dc05724d647d29f9c50d113a432c2b793ad0346012c9f954f98592022aa6dc43129b553de056820500be01848e254f5895e53ce08584d8a9e301dc2338103235d53be2989357a6ae22c2a76c4910afa1b0425254eb8e2e131aa74c1b91649539e0bb9481a9020232a72c493245d538e59b81cea76701949d954e18386055a660ccc109f613d46674cc19982140466254df82d2446a630cc6109fe3142a6ed25d05cd536e2bd81e8a9b321ac1b34b93972613f458054d780c6119aa6ac3b30899534e08184daa9a30e341be8132917722ec47854cf8432086c1ff54cd947628bc2728a30a99728ec27b8a32a993012407b94c7805209229dfd3bf00e9531608a8a12a9871b8436c91ad23e953065048a29019628baa5fc1a725f152ce02382d9012d3bf6165808e9933155462ac4210f3503a67a58f610b2e3d7a06ec0e901ba00ba1f8c20d0912010c02d802e87d70fac1f883df193130e661c8c4316c20f445b24c4398720f541ed8c3a98732d8c61c83e718852ef6a598bbc987b3bd477e470b8e1631543838c3c8e171c2c3828c40a97b42c4343500581d64012a5dc46f20c952e608080fd005d52de966802ea96b0c141848396a9670b2477a52e189124b82a58c5971e21446e86390cb093e446aa57d033034e3d3aa56c3611e6d40b6354943e9d1f09bc1368e8ea02311b4785500b820e00ba802c71f06e53c1e16882cf20093bd677a902d0596402a77ac2c5058240425ded4ab1e0e2e3615f8ef494eb29dc53a84eb14fd2cde20e841923ed2cd63a294470eda23044864b31966e2e34598850116692e36283850319f92cde27484ef09e22cda5c2cbbd170a0f745c654ab859252a616182c71ddd) (ReplayFast.packedGroup 6 0x5844194141810a0502983c085260d4636192942a988705ac8c644358f7210d21f5c3eb18854e5628a9394a82b0b3ca0a533382c24cca882c693220923ee39688faa39702048e5515f8742457aab1c493244545d60b09174a9771604ab148938f6a224aa4fc473297511e601a8478a6a70b44a4f4f0785923c1a3c3c10f0f0d0d56170935281770d5405d55b585b656d2ac6c4132b1954460209510aaf30e84abc5559880a55622e0c5df0b8151662498098a4f7040ca2c51d583624752319c62d24f516463198590a00b0eb480255d58e324692ae9c103231546a639691a8a2f31c3c8bc55d195f62afc3dc8afcab9f15fc87c55cd88620caaae5c6930cd95726a97802eab8f0a3c03e55c58a1a151287fc457092243faae1c56d0a8d570638e85aea357010409191aaa2e345c4341556f808655baab5c07f0d960a54ab584acab7f162430190a6ab7b1b0432e530f8fca467a850d0a100ee4c3c03c50a180b6016486490a0ab77002c420882b01a156e62b984d1092e1512adbc4910d8a12a2982c123260956d6021828f041e56ce2d48246ab63065c51255af8baa185aad6c3bb0e792cb61758b2ca9e300fc02e94f0a1f3124487c55ab81b600baad4c04d2759569e2868530ab4b1244170862d26a548c622c9230a75f056c9d755a38e221ce2ad0c6310d66440aacfc6b90951567622a850d092e21ca89cc51d2271566e31682b4a687127c9f9414d829a4d0aa95c1a3093e15bc286952aab331b2c256559783e601da9ebc50d27ad5656310868f0c81564e160808eab23147c85253b983464ee2ac7c901251556360f894d4922710243a483c3122611828afd57922be4fb28ffd1ff28f9562e05f814ea637115c033931aab1305f40bd8ea8ab0f040c097467f8cfe123aa26c2f728991db63a3876cab0b1c0c3a386390ed53ba676c8ee88e3f1c7c07593d4ab071bf42fa9581874e1c82a99c4092a6555fe08581d0aafb21ec8a0542b874617ec38087c32855224e37d85fb0e410d963838364886b0e9437d83d70e8e10d4449876aaaf7184489255798e020d42abbc3a92aeb1c641b755738fce0ed4876557181ca0632ab7c287048d55b63868738aad707f41a75567883e1e6aaacc7a70f0b1d143c2554982c2545a337c4a10cdd42f685e8224aa1f107ca1e518d8a26543c8c6808caa7b0eac38e823906e554ce3a4853d0f09549e3899526a52b4a5409e552d875e0dc2a93c3af0e7d54761d7871306dd4b864428814a52b11d4050526b85d20d3242ac85504ed24e622b845929a5242649c802e8fb70ed43ed890895b706b47eb91908213107403b8079021249ac0938257072d29ee1959107011d062e53d92e11ff2062c227929520e1240e020812e83171ad4842818b1d6629ec81b890305d20baca9349038d6a42140c58eb30d8e41fca998a7b120641e42be951d151a2b6ca2d911122961b7456c95590b665522a8ed2e11ff215dc8384903a5c23fe42b9818b1d661b1ca8e8f61120654a2a8ed51d0d6a42140c58eb30d8e41fca9992e11ff21a340d180a51046208446d88b70cda11fc2a284cf2a5a51fc833552d8d6a42140c58eb30d8e41fca99868d2a3a4b847fc81a3014a208c46d866d08fe54f2a3cc485094d4b86a3c86b50d62062c75992e120f215fc253907109263c4ca96956700f955a619791070119559e843907f224a1cc42ba8adea8f3062c75992e120f24e2c7b0857f14f640dc84282eb28f2129c83884850aea421c363952900ba11a4ab195650a06140427a8a0f15262a2c38885b2aacb098c18855638f1e06ec2b1547983163acc970907927163d8453d9037210a0bac2bf8a8d094e41c424294792ac6048c7cf84c509822b0aab1ca1700ee13f402084c51585556603e805d08d201dc12d8043026a0a6c56c83b92a9317cc56f551d83163acc24f84972a394b8629b90710ad6552424e8497210a4b84833554983163acc838850d0ad614dc53d90370d1a552402e890308ce11a47b084cf0b764b8484282eb11ae1e0484386c70b062a34a2d82630de20c441c684d891af19c446b8542a5c338dc0c58eb300ba119c8d4846908ae29ec35886b50b9619cc83f90870e62554456f84a3091e12cc97084d9214a0e0414d807caaa3445c892807caa9341c4286856b0a6e29ec81b906709a255247b080552a7a43d484286b108da41faa9ec4d1104222dc2a1846d20fe1ac4363953d210954aea958544917b209445e554983163acc02b80ad28c206cc7e784dd159e07bca728a3102d63c4aa8ecf611206419a3e5c42b0eca1f2a9edc50d27b5544e0bb808ca91b13047cf539786520e8c19548f5a09a0b14789481f80764e5a2d5c42b2099062e40f8a7b206e062c78980810d1a38d471b9071209a0b140c091ef102e203c40a8887219622b4a898f9f11ea42149968f61291a41fc363908708561d94a8e832f06560ffc91283bf04d209b4174835f20f2490c80e820f0092092415d85ab0c3e122c24686350dee0304017806320ce115424c88730a2653847e7548d8d1a29ec81b818b1e26413416291ef101e432c47a9085265a3d84035948caa27544c7b0818b1e2629ec81b904d058a01ac34695490d8e41fca46d48d22160ba4a2455498d1a29ec81b818b1e2641c482682c52a263d840638181103e421c3bc842b0eca0cac51e8abd05d2)))) (q (q (ReplayFast.packedGroup 6 0xb3c310868f11d9451e393872b0db21b94b5646e38dc6451ab5dc3b3025d50262be90f882ab50240aa5161850e010c107916124b506d636684472d7606d41a782f304f5491e3b29246aa8f1cc4679427b850a09ec1cb511985e6551a82dc19b223253fa7f6cfed02ea06048004fed9fda05dc82d5705883a080ab81c39106fe04bab80c25d04c20e5a88dc16b22355bfe968934eadfb1c343bb56fb817e06140aa56f985ae1972a06c041281a03e41ae8396adeb1b14b7a56f78eca4892b7ac49126f15bce2b4943aade30cfc19c82b4adbf528cb6f4fdb82ba3f6a7dad00102d63ed2b77c11f26615bb63b786f6add71b9c26156e985d209a41a34547894214540d38546adcf068c9fb54b785a60a1c02196d524b6083c12196150e3a16bc372845b0dd6162c9a782b5017e0bcca5b53c1808201e49e0807cadcb0eec09756e381f61cf43878248adc30b4c1798348adbf0e5c17d834d2dbb105434356d394fe13dc53b42fb85f65b4ab6dc57d09595b6639587270c355b5e1ca8383025d5b561ab835b0485440e3189102ada70bfc1cb56d182ee05bc74656cf82ea05dc75456cd81f60912b31c3572cc55b2e17b91f6ad931e2c901c2f724055b1e8ac8088ad8b1e848af56c38ec610b41ff47f98db21b8c39487f8ad830c048fb92550eae0f3ab5fc35906b60aea889d361289e444c36d879cad7b0a24364834ead77111c366834aa5d3061497456b98ec658c2b5bc2f525d55ad60f984ac9a3b0bd4af14d059a0a34743e28cd2ad67170c99d949d0d0645c426c86ed0f315ac63b09630ad5f154434156ad8b6e1862b55c025003e01dab54c71d27a95a9e4568532ad4b017423556a38f0219ba92dc28724b5351e6a38d45072d5a8631086910c7d5a7e3948688ad3b1a443b08af4ad3705f429a5699890a12a2b4bc69115e94ba605f92e8ad2b1a44a15569385a60ae2b48c6910c425a3a0dac57f03695a3e3b1817b237d5a361b493b2ac631a44b18568b8e4e1ca43fe5689840e03fc10141b5836a12ac102848502061582b40c6cd255559fe36485c32d025274b3f8280ad0f1b2495556818d925a02b42d5e502ad50ae0c0942aad0759f438a861cad03170c8de861b293a019c39b83972cff0bfc3c68688acfb187430d85890b6d59ee92c82e905a60d1aad0c5c32b41027e1748199013d59e60bb928d8ec24a32b3bc041021159d682b806308ae01048e0810980ae483408491f4a4ff0aec921927ea40f42c490353d189c24f42b39c15d03c159c60bb95a78ade569ab37c05721a158d605e9634acdb05f43b091beacd7125caf85669886207a2108c45b042200baae6c69f2b99599e4728460a2134424a7c56658c6a0ad2b31c3a9072d596e1ac835b23ed434602190d095b7596c56d5661822e059c06840c18182130ab2fd1c70c8d59760cc8b24acb7006ca315659815a008c07883a903fd595e1b480f4a8630b1c04285132861595639687290ac9594e16387690c8d594618595e2ac9f4b0c864807cac9b1da40b68530ac9742c48ee564985ce0ad28f1c0430252478ab23c25705355916208844aac8718849eb48038ed2587a400c80310015906310849910e558fe310849910ed58f63fa844eac2f0454b0b563b858e50c63b49430ac7310543cd56378b9611aab1ac0bf039944768d480f901e60eb488e5633877e0feab18c6210c854c56163876902f24c529e6c18927991fe63bd87f8aa9f1ca4395830b2a9d56e628695b8a937049ca4d562f87d2457a061c0c3005d58b61ab835b049158ae00294fea6670014999562986ae0d6c37086f32c4f16bc124540d8082047c05e80f2a3670e2c0e6427d851609f41cb41c7838e46cca06562581fe0e5aa4dc36929354a061639280ac4700bc05e929eabaf0674b10540dabae0732475c8eb281a11a20e3c04300ae071cb1151b38086015c8d992c6ac2b010c1459614ac4746cc1cb562182be494a956c2c725593f5e0e18fd702ad4d060ad9340ac37144cb0d561f83d222a429a54318c421a4ca18488991122342b0ec01301a9586e0b0852eac33229ca7e520183864802b0bc17103d158561b48242ac27067428a8544ac23583c19751c9a9fa1da48e4560fa3422172af8c0852be1578628e95e0883310640e6560da352245ab05c41308915826218832eac0f05e42b794fd1152494a44fc89f11913ece0ba81e49eeb15e421681e491cf015c02191c08483239c120816f02fa3eca120c8e71eea3dea118c24104613ebe1ab835b04953b660438ed91f5d2b965728ae70bc22ba2b02c1972bc2064ab01d101011d4ffe02f93feac03144c0b58530abff1214246865c85f3018417c55fd85fa02c282bc72b0e5a018c2354f9382b205d40b78faf20ae47cc7c94f7d830205f47be4fef9fde060480155fb895e130aafcd0a50dea4322afbc44720a14a6e091929aa6f318b49bc55f58e5611aaaf9c17726b157c628a8872abdf18b417a82b6abdb0d741ac8154abd718b432b55e9838602b2970c08f25c20fe2af3c20f269d57962909372a69f0ae49a782b4abc706e405855e1817e055aaefc71d06dd577636d86eb0b694d768d6935cabb71cb40858396a8471caca11413b82c604ea96bc49d25ad348e2de86950f02348aaecc7150b69575e08f929aaa7303fc0975505830a54e2a15c2d12a0920e60b088389067) (ReplayFast.packedGroup 6 0x2f6e62b84fb18ed2f563d487b118992cd66258c710f4e31ca385c4850e16107420b81528e171214af681ab2fca4b7c26291d304c61cac2488397219201f41d883b905220eac10383110b06128c33186810ef21c2c5ed8bd518962dbc6388c7307de10143d38b3497b72c5c2838c5297ab13ec6268c7716e231d41f787bd080a2cd62958b3487975f9496f84c523a6121c1e5956b04c6121c17b952f0b9e1bac9a743cba3a6098c395805d2eda0f2c2088311219246f49c9807c8797474cbb682630e5601745ea934f05720f2c18890c9237a01f40ff8207053615fc8d14bd5a3a6098c395805d003e5aac86f80792192182420e8bdb09f62f52bf2d1d304c61cac02e8467271647d4bd081b309b21bc437a90c900fa4b0c18585ceafc7000400697e1011e205c467884f0c82088c23f8f890f123ee2bf0cf0b00aa3b22befd717011e205c40788cf2196431c3208477014e3cdc7ad93451e81341609a8f112faa062c7868d051e2d5f76164951eafb7165ca8f90069a0b1d8468257d9826a3c44bea97d32faf062ca54d4a91df15f560c585971de15f4e63385e718d1557eaaf80a2afa30cc417397cf8922129ab23c3392c8d5f360209504aa9b15ccaa653e782e64f9a862c1a7268a43149fb5721905205f4b90537da9ae018c23484a9164a02bc085937d28b55f2e286948aacb302b4058801b04c24a44b2c935c8cfb19f4131858ca7c757cc0bb93e31162000440c9426a45f061c9175605ac0a4912be4c51d2f8f115c24757c5a19643d2be1c2a701615f06310869325595efe3499280af7b1adc90157bb8386158abdcc097003e4d3a9fcc5190a3612343c586a9205a196c341877127f15ede1649513102e205446788ad266a11fcb3c57b5964a129cbd9c55329ad5ec635584aaabdf4a2caf757af889e29c2bd6c033011d163e12f858f0ba15eae0cd93f6a627023440b8815119e22b49898644ac47083cb1157a98fe2182c39d57a78bf64fb2b17c7b92c5d561e0fe83b32b0d21ae1a8886b04f15bae30287390e821b741bf85ce9b57182c8874c4198820b14160900c988340ac16590069873131405f949b170e2e0c8908043259a30e4075811f072e09f41068249005e1c6c9184c39898a02fc5c38b8322424e3491891e6970f1b64b754b838dea1b842614b8182d636aa1f5c4c1208d0f6661c83eb07b22e041e98b8287b30f941ec8b8696970afc1b08b4b18820fbc61d410181fe04040564ed19e0a3b440b38edcaf4b1e8455e57a38ec24732bd0c0af083a02b2bcfc74907855e762a6848eaf37010c12383ab04fa4b340615799a91a41c2bcac16b011159a62bc9668896b12d408380c485bf011c16f4ad3a0f2419c268979508de3acc091807d142a0a5c27e850715822b4cbcbc7110e795e5683384dd021a4b74bc9c46f1d65295e5338a5d063a295abc8c06308d15e3e41a813caf1b0d641ae81ad030a053abc5c6e10dea0d5c1ae84c301f15e0628e835906ba5e02bc4c36115355e1e1ad83570092092258ac35b06ba115c58a577b85d20bacbbd578584de0ca2bc1c5e10bf62992bc0c1b102ad5dfe31696beacb70ba4b2d577d86b60d649c0577b86b60d648fb8e70aef30234705c1751c155dde1ad835d2eeb01cc038802eaee7046450b4e0b82ee382a5cec35906ae2e745c15771857a519e1ad835928cd37260c08dc887cf0f9c5fe576f85b25db293ec097090e49f2bb6c387070a0d6c1ac82b3057218c41884aa386b20d5c54cca9915460f7455e576b9a9609b46f35469a81e4a02908c35b06b251a2730c47f0a6536ee1ac835d1b7648447305337807e4cdab65c35b06b25b2abb4d7651bdd5d9e1709712a817502c4074daf86b20d740cc819b034636bc9088e26aecb0d6c1ac82d728cd5d8e1699712aec30ba48fb5713850e5c4abafc46f1acd4cde1ad835d08ae4cdabaec45706b60d7402093369faf14747eb575b87360f448a68894973b2e741ee8b86aeb303cc1d680f8aeaf5b0c778575585a23a92b96c1792e595d4e34791caab93115c05f95c8aea31ffc3fd87370f1e0e5ab5cc2d12d715d3e06291e68b1b16342e7574d82e63c32ba5d1010a6954c61df960485470a8ca988453048d5d2605f8192ae8f05747e453eb84d24faaba2c1c301615d0e45288ccad6f121cb5b57418a3a070c2b0573f877e055ab9ec3bf07f95cee78b87811e1d226644c88b70a855ce60e195e0ae6f144c0b0928cae6b5ac483e573383864c72b50c7612d415cc61d38276ae5f05fcb96c7690a695cae2608a12ae5311bc74c572788ba527c2368eb0ae4b214432053698a2a4da49b8572382fa4c5cb90d10128c957be16b95ee9dfb00ec77e571f83324bf2b8ed307114d546e2cb8bec96d73c447ce906f2a363f325b0cf9d08da3e5a5a5cb611696086c5b557078b2e5c1a62fc03d02e25c725f5cc3f17d6086c62f571d86c2033ab8dc10309b95b0e1668f0091132224b61571985a20b3c8065717a17a3b4c01e8ef0a17b00ec01c8f889aab05ec1b090bd011d354e6aa8d53072d5c5617a9374abb3116c241848b0cba576432d571380865b52b88c19702a12fb66338bed0bd231a2b87c1631f853f6e0bb8fdaae1b05747ee51739ce239cc1cb4f7b8dbe45ca7bbcf7702d206047bd570b9ba2374c1cb4f9382ee3e4ab84c0ff039904ee05c813aae0f)) (q (ReplayFast.packedGroup 6 0x58a40e88129066a55bc121871d0b5e1b9496a468189ea138c27d8cfc8b670abc0e881230926121414790d10d9659bc3588c6f00b60c161888411083a105c58b8202855f0744094822909221214157870b060a1b1c35886810e7a16cc85596ac8b671bc437585b28d031b7c36d85b3a9a62f542af4305892204d4114914b0e160abc0e881290242048c346849305d2062c1828bdb0b660cd46398b610982405c340906e8b6716cc260901720de474481845b39f3a3e248e88f8c860b13148a584910926121459a84db0dbe1bb437a85b3060a1b3417397d918ae31442808c52860b2f542b1841d2bb60bc418286ce97ab19ec20f8796966b12142af83d90fae445a385c2af03a2048c26281210452124424984dd03161c2c8a5813516c22d2c26083d9222e1f8c5ea90772032165c59a4bd5898215ac5ea8ce7189f52c47784b4ba0c229d6236906e8e1707440918493189e2f6c62786b10d961b1c0e8812309265c5c248818b055e31bc114848505d2315c53a91f50e1605640a88b4b1eb63e647e4939520d92d2e26091868e17023c40b880f102a236c86588ad169613043858f9b1f463e347d084a10f0244125a5d06121a63d6a53ac4910d96315c62782af0d621b1c0c581d10d1a29d43058b4a94eb08a40e8812109221b2c62b84dd09260b9c53a4b4b83e207ac09184932e2e124407d919f05ce2d2c1f58f90969731dc80f8fa1169640e263bd42b0c4241d4b478f98989f1b1c358956709221b2c0e881210452137409184c50926313c78a973b159931ce3659681222d313e1738c4d189e31421ecc3d909d214046724c6f803a008c03c4c4f89d2313a626cf071de92f562b5972319ce18f46754b6b804a007c03c4b35983217ac6774b3182fa5c1a340c2cf2a350abe0e88129024608a42488493090a120c174826900e2095c19c80732eee591c36386b1055e0c44208841d083e080c2b181590d1a062cb8b868116623c547878ec91e163c5c76984990c4215ac286808308aa1d84260848096631a3462b808f102a22b4a8f903328ca3e32385cf5d28ca3cda340d0311e1a547c266c2c10592408a1eccce109de33a2157c1290242048c241946123ea5e84a61935d03d607c41b986e7018a00bc15282af07b238120e8c22900fa095c19c83cb03a218443588311271647d40d984dd166107461e5807d06725aac11484850d021ad433d84cd25ba0104011805700b21c2c91f8bd50abe2cd48d581d1256d2cd65c38b8304f91c2e24296470e160eac2af918b01ed133603e86810d6a55ec114914b07960ce4134868d0922124c1748b3517aa0e0414583b1099a137426d820703324e2c0d886df0dda05643b98c6f189a062c5b597e12fb65f8a637c2bd2fb2315e783818a989b3414346818b16d65f6cbef4bdb9e1a13047694bd58e5a01f4b23804300ee01649668b398dea136a59ac07d0d021ad4abd8b308e170f2c24984872c8e0e041d884cd040e07440a297d105711a0611483cb00fa0ce412b8311271647d402b81b309ba01dc021964707722cc21e5c411083a0812114c05d23a6119c13197e5079612b433c82290672181c188868108221c2a114d1d3079612b433c8229057a5f94131805d08ce121c03c807d003e1a04ab583111647105c15c46818cf2098c395848528b6479437890c928ee42921e5c2292fca474c131872b00ba119c96f84910b0615fc25183cb00ee010c34081fb0822315a340d1d300ba119c2c1857f0d02124c24892df0e56098c11484a3079601dc021807d2fca13143858c4d026a55445918b35167217e427d85f319e12ce62628b3918dd2c8e09a84c517aa2f6c63787b1164531be59d84fd19ed2f6e2628d1f1a4e33ec31d979897ab2f543d687c309f633e25eacc6f0f5213ec6614b39898a17bc67984fd16712cd680d8f2b059e4272385c41d082e2f6c0ff43cb857a04a40fc95872bf2429420f84170dbe1bb439e877306e20f64828836daba20db466b870b18e50db63d487b10f46336a114d1d300ba119c248848306da4344021923f00ee01e48e18121236e104420e841f082e0f2c2c181f90afe128caa891a9214a08a401786df0dda08ac3b983d9150641445ea8b3487971214256856328b61bc4852436d86da124c24883cb00fa0cc41734c5783ea315a385c7c30f5a1c2a591ccc509fa2c8a639c7a90f423362637c4fb19911c2e3dc8d2887970db4bf291d304c61cac02e84670922124c1e5870b0afe57e417982e68e17098c2568679066a0c4420897048797124424981f9095a0cd4173436d80ba474c243836d0796107420b8bdb03f21c2ca50807897b7017496f8493090a01dc00e8b1782ae06521e5c36d2fca474c13183cb03de07ac256807d067219e418843cb86da5f9496f84c500ba119c8e98491079601f4385858303f615fc2518c4d026a554458b8bdb0d031a0444d4c4d84c60a542e18310962f2c5c6268c6f18d21ec42f79082962f13ec2838b1698e30e2437a84d88e1712b426686072c8d0f2e8e982630e56017423392df09264324afc978103290db6bf291d304c61cac02e846725be121c38583cb03320db462b90c906b20d6c15c4c5780ba01f40ff833707620c448de829a98970cdc1d8964486db1314248837d0822107c20b836d040607fc1ec85830afe128c85290510ef21b7c39e8b3517aa) (q (ReplayFast.packedGroup 6 0x42aaa16d49f1d6124468d4802f08c6043426e48e391c624429f9c5f70436406a9f8c57d251d45060c4920898cb15fc0dc93ff016212ac632914109b54fa6343868304c6174289ac49f02ee44d29eac50d1dfe58629e7c87b08114e56209844aa6d3069c9b4536789822c9a9adc493244145ee24897b0a2cb18b4af351418dda14645ea856298cb15842b2851b17a917f62fe919c98b30eacaba443986ae0eac1cb4437880e45021bbc43906ee10da5eec70122f64fb25ecc43322ca4fb25ebcbd718b22f642a08c6497af4d6c5eb853917b94d6e29d853d18b93bde82694ab189a3bda995c26d261b09d480d52f58d624caa978c4552cd51e1e0f6960a886b100c21a44e78f0e139a882c4a122094b561da97a8a56f124cacf5285817e4fa2204c4092f3d37260ba8dc8a4c3083cb4951e78e2257ea449c3a71125041e08393cea387127497851b7a76646da46bc49d11ad461e3a9848e99333264ab380b099233244ab38d0aa303061ca3e514b8aee52028a2d1d3092600fc2548607261544d69f9952b101e4bd286fc0bf031214740cc8150a13b4334a145023890a1582808c49f0106432c439800f27593cc6186830f26b93cbe2be904891d701744754f2b8c421274ae54eff88aa590277ac16b0942066c983880f284e000400288389b3f07141e495e09a5344e47e04d1f82e64982682c05d21a133fe8f0830d285933f6b7f865e99f7188443a90d899f31bc42d84cef8586088a670c76119c13396579912514cd33862ba8ae099b70b64a924cd78c425222664c69705d64742662c2eb26cd330e350960899830b3c34886212f4531ce8dd863106160094013848f016205348fb4c5b89424fc2628d28510412f96232949d26b52cee1008203076604c2599c6c725552c5e7978eff0d263cc2569c357075646b253ac32514a908a68fa80572b2d033658b8583019a314425182290922124c5698a7508da420c83f869105ee420253ac5832aa215fc59984c518b629d45f284d11f352cce59984ef1675316e2c195510afe33dc62d846d09de41bc788817d17c92b4e2c195510afe2b4c06384c517be29d46398c7788da3c4253ac4c114e931ce62d846d02fa41ba5efcbdf20fe421c350903698b72e8c67b81f90a0e2caa569d55115a62f7c5f284d120ee41f47cd873116752f7e5ef90350d3640ea5f2d551166611b47ce4bdf8d3e1a748414b33a5ba016426e81231676141c5994ad3aaa241fc84390371f3e1cc43508b3a819b2c5c2bf85830ad208a42488493019a3c4c83890792f962b4c7cf40cd98a22c5c251857f0b0608a42488493090a31dc786906d20ea13440668f9917ca048c818807d05921a7c1478c5a819b314458b857f18ee41b426884931e1a128c1148485018e13145ef80cd0e1601fc9e382952ad607e40f98f5b18de0af4568c151272a3f22066c48504522c5c2518c7709263c34628857f20da134406384c517be160c83a82e905921a7c56880c72e36137426b807d07021b7c134828f06e631cc0668a9e97bf160c83a857f17be40c434f8ac697bf41b403f93c7052a07e40f9971b1eb631bc0a88bdf034e3f2263bcc51162e128c2bf85830ad208a4249848718ee1304660817d198641f43b085351162206498b82bd059255ac8194cc3ae460af416482d12ad640aa660cf171e1e1d84286849709a214b44538897113a57142a181990efe5cec8fa8f152fc24c343414c7798a22c5c251857f0b0608a42488493090a2f9463b8f171e1e3b4c77c869f09a2048c03e828f1de20b0c62d4be5a64e01fc9e382951f3636846d18fa3024204a40fc81f32e3631bc268914505f605447d091810f022f9263bcc51162e15fc11484910926121463b8f8d1bde37cc819812325ba134403e805700b601641478297072e1374783841d26521a041738bd698ef2c5c2bf858305d231dc83e8f9b0d3e048c03e8269051e443480c4c7798a22c5c251857f0b0608a417484d118ee3e8c34f8cc100fa5c6c5684cc184d20a3c8868f8898ef0b2458b84a30afe160c11484910926048c96e807d00b20a3c14b8c5b0d3e1a4c71e8e3f296a422262dd2dd00b213741738c5a98a32c5c251857f0b0608a4248849305d23c2c830906720d6418c6288c772e463e5c091932700fa40bc134828f0d3e443480a4c77857a0b24ab5902e98a341ac830955120ca1cc434d8b3b098a3e5c2608cf69677048c96e8b3b00b213c426e8cfe962f074425646e783023bf22d9c73119ed0f6601d808a866b1a7467843058d1e16f431084990cd90abe89a871b0de2130a0e8c3050672074403882690b660abc0218123098a048434682290922124c24282e9066a104420e841f0406158c0ac84dd0dce00a458b83d9222a549c12582bd18a240cc7c690312e463be2639d51f1e193146a8f8b35a0223c4258bc68d03162f6cbee870b9f1a130481846e78906479a340d4af1f750cd60e88483060a5ddc19c825700e20abc02181210246432437383350d6a0c44a30974e866b074409183050672120cbbb825721921314393872d07b237cc0948e3f066a10acb228cc0866b0fac6cf4305845216cc157804303a2048c26281290242124424984852c522dac637807900ae016c19a83050d6a554434092cd0db21b949ea96268d03107492084dd0d020f6219ac2af008601e45b585b30922) (ReplayFast.packedGroup 6 0x1c9c39694cc8b23394c6ba8e6912b6384216fc3ad081e02ac224820f05a652d41b583f105be0d5c918953d259a44aa1f8c3ad234a039438e812ba4b604aa16fc2df075a103c0558449041e0b4c17894b52cca1644a2542df875a103c055844929aa083c08796630dc61b64a258371234a44dc16980e709121214246851d227654f416f833b05ea0cdc02592e70b2608f41f885690fda57fc47d8b411ab235b46b08d511af2068c3b48b4696832d046e593b91b212d065a093b91ba6256c6df4b419b32361c4adc2d10ed22dca47dc23d209235c47278e630d530b443b4931287e30b7c11e87290e5a2d04715423d847a35646b681791ac108f611e8e0d02ea372a11ec177030236fa055c40f041e07f40f881f7047a039c06d836b11f61aa45a483f101562d044ad9663246635c24add0490e3e07f40f881f70b22512c3a892331e3e256cad5852692b7256c5d9953d0ed2098489e8f248d53103cb2a90532636598a055c8fb0e3e07f40f8823d06d6048c06d80e703ee0eb4207820f16920fc405596630dc6512c89b9191091a35b46b88d610ad62eac59286a92b7e44f49af8d788d53358420782a717ae0fdc5d692771aba0c4416394a30d5235e25d6c44705ee36043bb8d7d0f02343a5d5cd2d08de35a2055cb4911f61c7c0fe81f1047a048c06d80e703ee103c107931b0b22512c3ac8751246602acb32826105e254f493b8bad261a2eaa5d6cf19175a3c7a055d23305b60a9c0558bab1d963c6478f8ee1034e13445244bab97563b949af8edc975705b473d846f1e0516461c9836b06ae44dc244875b0a3e3a9ca9e86f7047e09942c848fb8e3e07f40f8823d0246036c07381f7041e021c47d8d351d2a4c6c8298fd5030205a4771913709123a9c5d5953ca0a744e482993232895414e89c92829fab08f409188fb1a6a0efc211835f1faa4b840198eae9fab1c7c0fe81f103ee08f447d8d351d2a083c15e8ea7226e512cb328261123e54f2753c489091a54f4130913a9d2b103cb31872d0e4e59547278181299934d647d81fd03e208f41b5812303ee103c107853716920fc45a081811a6a388cb314d35968205a40c0836b01b6039c98d8d3504c256fc5d58bd707ee2b84528853d15f92eae1b58357047e2eaa69ad53d091244dc7ea8bad89a224d25d5c39304ca2eac3ad91371d2a11bc7ea4baba89644dc2c8937287e3103c1ab872910de42c43ab87df250e598c91882a7055a0fc4a9e4b49847a07dc0f8840f0e5a55bcb314b4196822d245d5854117692d2629e853b17592d065a18b410a722d2247dc1fd03e208f409180db01ce07dc20795bb209223ec69a8ea92cc615ac98d956f2a823a9a47dc23d01b6039cade88fb08de414a47dc1fd03e208f4add90490ad623eaaddd139289642c43ad856291f71c7c0fe823d01ce036cade836b03ee083c47d95bb04c228cc561852b0a4e56fe3a8913d0ef5382603080ac91f707c40fe840f2cc623ec70496552a824122adec40f26363814b3155bb81b6039c48444e181b6039c38f953d121224cc49c84e1126956ae2928a2ea8d705fc5d3535f8ed2149e51e8acb0a4e2b821f8c02304ca054428e868526bd02ae03080aa847b0eb41b886d906ae103c1f8823d046651ac09843f1881e0eb41b886db0db2512c38e820f06ae0fc4015979b026123d647a82c705923c021f8c1f103ee0eb41b8840f0db2598c36d944b02a20fc4098556f81ce036c98d84df0dda12cc89b944aa96b0eb41b8812b0e3a55ba943c40f07520d5c394935f2cc6084ca5a9286846308c4aef553d81ce56aa263c259098d1d3e01a84c12cc111ae3a7846aa90f048cbe653bb80ba119c26a8d9f11d54ad628992b52c0149e62ba87612c0148963b09224a00b068c9dd95bb2a9928de04190cb10e60284285948694631b048264a298c5a0b6c319820f0cb619742d685a52dfe1d4491886f70a3e123a449c739221e1c3432b486da85205dc9314783807e025a2fcc1a318b508b617b927881d708cc62c40dd9476037451a86fd0be61c8206eca3b01d628a49f685f91126247c38d84ef0a0e17fc2f38a311412288c51b84af2ba608b423180dd099517e651d80eb14524fb42fc85ff144517e651d80eb14524fb42fc88930bae1c6c28385e7141228dc1db825b2b7e1624436829a81d728ec075878311cb28ec449c4fb145d131e12a802e81d71c7451d82391446224c39086ff145e03ac2778a31095e131a449c5ff147517e651d8a390bf2288c44997a70bf628f451487210dfe23945174783a00a1e0a472c0eb11ca0eb43c148e58e320dc22fcca3b11ca28a42fc93ec91cb54f42fc87210dfe28bc075c0eb0f07141c504440b8cd21ea4205872111ca1e0a93ec2d924f948ee2be923aab2f1d4c3ca42278d76089a986c4912b794a6612b8310a0131e3c20e85628c532c9494c80ac856f18b415b4227844e18a43b885a70cb1089e32d865d0b4e168cb764221806e01ba003c227000e0882751c75b269d3a767519009261a3a72751cea3207e09b475d4ea384de09cc75150eb8b2e41ba7f5c04521d53f867f585971fc15206a408ff6ab0f1bc43758522aa371b349f854c3ad4e2332a57c7f30b095286a27834ca91317946124c23a912528461185db185152862fa85e91a2152262fd85e10bda3082a40cff928ef165c7f150ab8cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec5538adf15c6158c28d915515c20f8c5774ad7890a158a529c1592b16294c566d55d15ad294e29d90a50dbe1bb43bb8a53154e2b0c5258ae1027214ac1f18fc294a7291c29e8afb09ee2b32523ca470a8313dc527453b8a8214ec529853914912b5e77190488a7714ec29e8ad6866f04ac055871f075a1124b3181f103ee1b641b7837101ce562c19b48fb825602ac38f83ad08221124b3181f103ee1b641b880e70822598c36c83712b160dbc19bd27d066e23ea5e0c41104c2598a1fbc3ad01b60fda5dbc3e116d12eb63d58bcc97032ec45d987a117692d5e0339636959f2e245c884f71715256e36684aa8be348b4aef4337866e16445c08e0c8b2306040b48db4866f0e4c1c78d6d1aa605b46b0422d8be208b47bb817d2e1d08b62f88ed0839705a40c08fd882570eb40e580ab02560d0419d922d06dd072e09586d90b22039c1a080e501260dac06d833b01560eb41ab8337175a598c0e586cb0459072eac581f105f2072a116c12b0b220dac11680ab01ca039c1a0833b01262d5c19bca25056e0cda2c8c33b068202ac9169554887705f47c8433783165c64bab415596ce2e241f08ba6825712b40aa871d0256555407380e50e261c6436c80ab06ae0cdc30e833d050219640498415087a2eb44ad43378256555407280e7265e04ac116901b03fa15a4211810f20de412c7888ff70302498c77e43339f064f02095c1550e3a0eb41b584ad03fa04aa0aac3ad06de02ac31983ad06de05541b8844701f62b3c05591a503e2562c9a5843b01b6039c1168779176e0ccc19b8bc12cc6394c6dc8d7502d616425e0c20d04c2091c10885ae976f0eb41b780ab177d2b3e144861d0c3608fc5db454195c62b3c2a08a4a977f0b4c9164bb797de0d225acc7270e521fda4adc77912b62d645adcb5b1e8641325adc7650ec641c25accbc517921ea45e6495b8ef2414483a908712b63c5a0aac15516b1118e231875c96b30eb45ac94d52dc20dba5acd4d5082202ac1d6836f067a48b20aac3ad06de0554143813282ab10f41d6837101b646941b7822d0156043c5ac872d0e565b647298dcf02664f1c9a596a502aa36546ba8e450aee36e49d5800510652d661d68357087a0dc49e093a696af3f34837816d209508b62eb95270459178e5db85e30bce17fc614440b8b96189c5d5868686870d0c2058b570bc22d62205c5fb177d0d0e5ad8bc30bca2f020e5c413039508b611680ab0686102a5ebc5e70bfe2d5a3aec4b90eba1bda5d5c729082a598a576c0db042254f422b85d086872eac1a1833b17de2f5c2fd85e915d92f5ebc18a6697570d0c5d5833b17de2fb45eb4bef88221cac131966297db2eac19d83430bae0eb41ab8bb70e560bec8884bb78bc634842f58c30839705540e54bad882610ecac58ee8975702ac116840b881648b2572cb5b0bd62f022e9c1fd0265102e1a1822d047e0d04a474343845a0a1c9d3822d04720d0c20583ad06ae10ec8598ae4881708b4055840b066e0cf411582b287e3164c2e983f0968f0eb409745f18be22d1c766816d1da92d1e0b2916c8be305ec7bb440b8bee17cc53443f786e21b7c06243df82f63e62116c3ad06de1b7436c955501ca55dca8e95df0bae02ac1ab85f12cc6110c20a840b057a2d1c1ef822d0b9d0f7e1fb8bab19762edc6898d151a2e0f7c577c7a120a10fde1fb905115de177caab4aef95de17d461687a1185d2db65b685dd0bee17cc6154b6d96da2eae2f385eb18492db661085ff1a252d1e1d6836f0dba5474aef85d706862d1c5a4cae50bba17bc2f98d20881710541d6836f0dba5474aef85d708160d0c19e8b472fa617742f98c6c968f480c853440baaaa039406d8413029e10541d6836f0dba039cabb951d2bbe175c20585cf24060d04116440b8876175c5eb834101262fb42058b470d8a41342cb8fe11dde05747db4b4796e2176c5b645f1875a555406d80e72a3a577c05585f1098e2d045eb83410676495caaa83ad2bbe547405585f1042654f2205cb470bb617d42054b4798ea2dc41f18c4487ef2d1c1f083f7169e17d45c84b47968e0f7c5ae85f517912d1e65f85df181505560aa814e9683097c5a345f1805a122c2f88337057517c601680270be2099c19d8bd68be3098c245802d0575174e2fa85ed12ed0fc64bc89fd0be227c2055c3ad081e02acaaa836f2a3a039436c86db2cc6512c1098bab1692175c5d682f107e2009c2418489091644dc15a958d03e20cf45a08267039e476c2e943f18426036c073953d098e09941f84bd7984642a468c94891a252eb6aaa83ad01ca11240fe81f128f244da5a4c40f015655541d6836f0db2598c36d82131756512c07280db01ce55dcaef8b490892112c0f88123232244dc2448485091a54f413082b505ce195c35d942c97570eb41ab8457276654f25a4c40f075a02ac1b786d92cc61b6ca2595552a3a577c1ab8b49227204cc13f93c09693598c10982f101ca036c0738357169207c49b2913709121234a9e84c7056a09941a0861528592d2607283ad06ae04cc96693c72a7a073c2449136968f0994a9e4b4180c202ba371c52b0a522b0a205cb5717de0fdc61643f187e217ac2ff8aee87e329a42f38a6485bf0e9c20540ab875a103c0558449041e0b4c16f86e305e2599216fc40f01560b7c1d6871f08920fc49a5823d11f7) (ReplayFast.packedGroup 6 0x11240fe8ae117da024a0a7cfbd2b16053c0a98bcd003a121404a40938e3e2b2c1d6812b00520e2c22481fd0e3e2b0c03883ad025600a41c5844b0f3e11240fb81f101561c7c294809317c232e4203813907c61d1c8ce8fc31102562c48383710df204ca049c0710a520eb409580290716112c3cf844903e207f41c980ab0e3e0d5c37d809302aa17d42f485fb045e0f8c815826f04ea403c75492cd0086048c1b886df0e3a338c67887df148d08be38f83ad135a32d465b871d16820dc2115c53d081a1e120aac79f0a521becac088f111822a94099c3e30ed9024e5e78c09080e04e41f187470bfa1db2038c071025600a41d6838b089207dc0fe871f045e28ca038c3ad025600a41c5844b08921fc4955402982aa175ca9381551842024c16f83f700520cdc1c78bab025602ac38f83ad078e01c40998483090a121c2eb835717762b9438e8231229e162423140718bae0eb414d913300e601c411c822b068617cc4b0802e86872574017413382aa308404982df00522eec1d6871d06e24fd4095834318620f1c0aa85d71842024c16f802915ca454c463902d089e048c099434382aa308404982df005223ec1d6840b0e3a0d0caef440ba91e05521e3c8fb0052308404982df02aa1c641d6957522d204ac1e383430816039c2eb822b226601c45768b48881723ec0148c2101260b7c0aa8719075a55d41e3948f0687175c11c8343229e16242e7840b22a50f1e095916902aa308404982df00521fac22783c70c9a1de21e3c5d7075a048c1508bba82ab0eb40aa8719078e1f9c39e44b995ae12aa21fc66928ad0f1e0958155087e0f1c610809305be00a438f8a3309ee28ba21fc1fd08031fb422743c78052308404982df176200a4610809305be1c7c117c3c7145d055629280ab175623ec19b8c210126055420083f7025604cc21f822f02460b9c22786c10fed10fe610809305be1c7c2008029066e0eb421f812e845f1c7c1c7822f0422017425c41339842024c16f871f00520cdc1d68133087f10fc5a144b986d608bc38f838f06ae18e415d927f091a12e231cc41329a65c6c2f8c4b30ac5149620083ad0e261cf43f884ac8803308404982df005204ac0fe844f0fe61c7c472431780d604ca0aacc2101260b7c01488fb175604ac05585f10b262154200831702aa07f4618844f0cb21e7c2928b73178a18ec31c45258a4a18f431cd22d187914965ba8b6f0cd2469c31c88e30d45055638f8155171628f42928a3f09ee22fc5b84a3f8c7a0adc8204a3d89ee22fc5e44317815623ec0148c2101260b7c0958bab0be22154200871f02aa28fc16382c5062e2b3c6188b8b167e149451e4b3f856e3c82567cbc507c22e3a51fc0291842024c16f8a2490ab1c7c45f8a3f16e62d9c5ba8b6316e21d1c3d09051279e23fc85c958510a928fe15b922d1ded17c6610809305be00a447d80ab0be122fe916951c8be30eb42f88a3490ab22fc5b4440196ee2dfc1f08b5e85bf07dcab841a5874e093c13c409380520cdc209840111f62eac055871f075a069438c95d52aea085c9ce87790ef61e7c3f687e70fd61d0c0498a3f159e0b7c59f8b7917522e945d18b532a66093c1d3831b0bf621544874a3f976a2dec5d08bb1175e2d5437f86692cce28fa049c3ad2aea011caea80eb012528fe2fd958085bf0694aea83ad2aea4e743bc87eb0fce1fb419b8029082623ec5d583ad2aea5754023809327ea03ac51d86ff144e28fc6178a39144628d42f682de834b00a4095871f034a113c0fe81f7168728bc07d94ca878f13dc51d43538f6e1e945e541a5984200a419b8413071e0d5c8e28c2b034a1c7c59f84fb09ea2d143f98b42834b30841ab8337071e471461588fb0e3e00a40d28b7909f613d45be87f316f506965d5802918420d5c19b838f238a30ac5a38c6d015610045c480e70e3e024c0d282332a3a23920d2c35318561e7c1d682d906de547437c8a3d144628fc51d8747049e1c8c1d3958111de21ec4858807078e06943c24b898e3e2e24073809305b2547427d8b90976708ac11982b297172e2c5db8bb295cb2f5c5724c6d8bae0eb46108357066e0e3c8e28c2b005204aca938c6d2bbe0a6c5dd4c6d8bae2d1ca938c2106ae0cdc1c791c518560eb40148c6d27ea08cc5ddca230bfe17dc5dd4c6d984230ac0738092968f0d5c19b838f238a2d1a615c0e50321308619b841301560eb4610848d02a607dc072812e95d72bac2f98af8984323ec0558c2b01ca3082622c5d70ba22db2618c1fd2c7930be5198a210a7a28fa615c8fb01560cdc209958b18434764aaa4029866e104c47d80ab02b200a4ac581532aaa12348ec475d892a195a014c02903fa30a2014c0ab066e104c0ac8c212b1600a4614421186d6036c07383572a7a0844244848b12721d72614cc2918463fcc0af8fc89853411c7e081611fcd308e0bc816d1f6130860148b46948f0564aaa924515ae0fdc116809b045e00bc24485628053056419b841311f602ac5238c21029e054c014921898435554116804724f91b8e0ac86e30a4d2f368158f8f02f63bea577c1691df5294e815818102da3b6a523c0ab17560cdc209843f01f60564ac5871f14a6159449c8ad715de291c5e68c210e9a4552610cacb17db13dc57c4bcd979a0f8c55284f715552f3629490511f861edc09c8aaa95df)) (q (ReplayFast.packedGroup 6 0xaea2fac38706f60a648e982691bde17c671c8d8b0a4a385a2c4c60723c9150632887a1138514f6021962c87cf0154be243e39bb209b469943db86b20d5c1ea8b510fe20f6c1f383dd07c62d321f3c35906ae2ff41fa8b4e87ab0d641ab853d07aa0f9a29ec35906ae2d341e88b4e8a4b015424d82eb2abd0f6e3cf838506f60d641ab87df0fd61fd42248c35181630146198c1d07b64fb45ae88ef03da242ca998bd2899b30546138c2d0fe2176c619423786b20d5c914835906ae0f5c1f48bfc806300c4908823700621ac437986e1070e0dec1ad8359099a399c35c86b505421cec29285b123ee19e45b644cdad961332292c35723f5133611b86b10d6a1494266452b8ec62e7465783db193d149e21584311b791496292903b0dde1b841c2837b06b20d5c22587751bd61d8c16f8aa28a4b0dec370873b070e0a84377838506ae112c3ba845f04ea29a452c8a5d14d60fa43dc9050899b1ac4717445f9a9a0964699423788be08da231c9272abe012c8e0445f8de61ac41c38031266e174437086ab0d6a16bc66d831306f60e1c14d86e10e761bbc1c2844b0eea0be422f826f099a09646ec42f986260dec1c2844b1cde09647074237ad9637ba018c6b106b60d6435c8031046e52648e9867923ed08de01886b50d561ae4bbe86b10d1a0e1c1bd823705f209a414d846304d20d6c1ac91f705d2547c6e48e0b1b79118e1ad835906ba35fc6a78d5708620cbc42d91f7122e432c17490d31acd0be634686b12efa1ae435586b5006208dc231835b06ae149402182490b26149c1ad835906ba47dc48b82e905f23754725905128d2434a17cc2f91c0e36f4869940f2b99149e1ad83591b3a47dc17482f91b09149635886ab0d6a0dec370873b0de616c4292901b16da19cc33c96be8a4b1a34358977d0d561ad4018846306f61ae41c2823708a20d6c1ac852507b2205c43085271cde3734bb095cc8a4f0d6c1ac976123a1149637086f30b6235fc6b997d51aae09bc2188c0c846f118c11b8269078e13342928d7304de356a292c3d9102e233c29243d987b23772292ce2f04de525499f8de2899b39bc1378de8846f118c26682370a4a205ca088da08a4b0d6c1ac88612ec20ca211bcd731afe0dec370873b0dde0e1c3b98d6b0ec229ac540829b046e2baa266c6ef0dc20e141bd835706ba010409180f102b21dcc22584cd1afe09646af44cd86b60d64bb0951e88c735dc7338d971cea5dec8e88de5066e37441e382690652217442d881121965044a4892df1b4d0f1e0219628866f5dec218947b0332066c0d18dba80631ad435586b92efa1ac43468463006235dc73383c71b2e5dec885403186f60e1c1508031066e3534b2d82f91a650cde1ad8359066e364c2668d4e866f0d6c1ac85251ae64bdc40b880f119e432c19b86408a4b01341ad835904ea5d84aaf832908ee506442e44e1ac1e0ca2018cd8b1a720d6c1ac80311ae64bdc40b880f119e432c270833788ee5d8492c4031809a0d6c1ac8275006211dc19b44e18c8600c473787631c1d00c62c9859709c258b4bc380311b42358c71e968f1c0113861ad83591ab61336bb0910a88c71ae46f7445f94d229942ed8a628817179c4f8440799a632ac1e88cbc878f1aac6a443c5a6560e1c1c2837b0712351c1378d3086e31d8c2158c148687011cb164337aec2557a17cc7630856232c32342df95420f44556425d9b3a361412cc42b15450956578845f15a908be3d08a6c81b7036c7864211882a1e62106c1551dd65d3476941838482060c7708ed502b63bb20c1c18322ba3b3a0c1c17302c23b320aac1551f3205bc7f9415582ee3df20a9cfdb1f6901c601c8070829f0b3c80b41398926026a099c4cd1e420b0c779412b86764dd2073c39305f1036eba38ff2815715d42b58f288127120c245865e80e305f4414939b01ad00a6055812b075a00a41c5844903fa01c412b809317665552049c25504b21382038c3ad025600a41c5844903ee07c40fe844b01561c7c1ab8071012655d48b487d5041a039c06d958b026640ac09c814f0a76054c49c8067005d053e7df816d207904e6815958b15ae44b45298aef029d04ce1c5844903e207dc106844b0fd61f9c3ea81fd072604cc09c802f2766054c0aa85650be2136a0aad58b1599054e29b971b0a7504e64a089270636248a099c38b07260984484825d126613dc4a2409380e20eb40958029071611240fb81f103fa112c055871f01261c4ca8e87db0fe20dc4ac5813302a60554371813882ab08341c98261042104e60aa83e31f8604e45218a41063629320aaca5b15520c6c5434153875a04ac014838b089208340fe871f072602ac81583e304222f0413286890dc62abc5548a870cd2410a099c3ad025600a41c58449015607c40fb81fd0e3e01c455681330a4e054a099c3ad025600a41c580930e260dc4a8e820d08961fc40998a6a82a7053c09c8a508267036c07380290726251c57a802f06362f0454a4093812604cc0558aab075a04ac014838b089207f405584f7154d04ce04983ad025600a41c5844903fa01c4225879f03e2054c295870507c61d1c099890511fe241c479887b107605541b8871d030608bc27b8bd12b062f9a117c12b075a00a41c5844903e2293a0c1c407078905560e980c7030604e42a08a4a82a70eb409580290716) (q (ReplayFast.packedGroup 6 0xcde63894d701020e1c1c2837b0dd20d5c3b0833719ae232446688d1115a206498b83430a5a14c477f84bb02b234fca068da48687144c2868d4328c236da19bcd4b1cca015c96e97231b5109561c386f30baa31c497b8817119e0cdcb58876104aa392219bc46f1c8109661d38069046e00c41c286ef0f2e1b8412c84a7090a475c3b98e5d1cca1d842b68ae084b30ba403483850dde00c43cb8def0d1a188412c88d525ae129c24291d71c4d09663108811234247bc99a84a7019a350211bc031070a1bbc3cb80911bde01a43468d7b1afe188411b82e904b20cdc1a18d6f25ae23548d093351ad50d0e0dc8ad7094d0cde310857f1ade35ac96b889f2d61096604883851bde0dec2288d571afe10c437786e11ad61dcc95c4237812201a49068d2b28925d7a0d2c66b156d024601880691bde06949098091218201147008def070e0dec14c8ddd046e09b469c423786ae2fa41b08da08123484c048818b006237bc03481a51c021bcc37085b7070e0dec14c86ef070a0d641ab8237078a1b1c3ba844b04b210ac295425987b2353211bc38506f60d641ab83d516a2112c36383db0fd64794a4a84cd170a0fd46004091806201a46f7837b2426124c37783850dea0e240488b15066e009c12c80b10552123c11b844908962b6c2c187df0a46136c2b24237878e0e1c01880691bde06941bd8299046e2a8c1f18a5c846f0f1c1c3803100d237bc0d2837b05320d0c2158237078a1b1c22f83d984da37a21e3c6ef0dc21dea1a1c03100d237bc0d284930dde1bd46998e0708e2383c36390510a4e2b6c632852284b300c40348def24260cdc1c386f301222c542ea81a506f60a6424986ef0dc20e14054878706861b1c3cb8775078e096411b90510a4e07bc253425986b20d5c18c825907c50f1e1e38aa307c50f1e1ac835717ea301c6078bff182e305433583dd1c250d0e1e28a5d078a0d641ab8a5b14b234e41e88e0708e2383a19bc091070e06941bd8299015a47043c383370d8e0f144914337866e38f469c8e01085609b44b543378dc21bbc3ba8de51bb237a421587631385069624986f30dc20dec8fa80570f0600fca72878723820b642db893b034a062c12ed4951c5d069637786e1070a1b1c03b87970eea07ac2928e3d0a4e27044e187a1138901a66f78069006209740d283d923a60e1c1c2831108da5dfc72340698d1a00c4034825d034a0f648e98477066e0e1c1c28311078e12841a1803f151e17ac23143438c6e175c37986e10b5e385c29e85bd06850f1e31b85d7070e0e14188835b06b216ac2f882bb0c3e0f1a2f8c03f2c5116ae31b85d70de61b842d88de704de165c5fb43c78bae35eca0a83c71bcd11de12e83d923a606942368d8e87b309740d280310d1a362c69c8275009a08d471c4371a3de430c86c433785d638e212ecd8b00620e1c37985d523ca1af436386010b7601a41c283110d1a0dec1ad838906b2097499b805d0a7a119c1a18e751aee0cdcb8582bb090e4884638434380621a3471c82eb0942188433688d510220f646b1425d9a7200c48f286c70d7a01a434683431c710696018868d070e0e141bd8389034a09743638e6b1b26351c17584a1265a0134aaf881d078a20448f7976f1ae50d0e02682eb046a11dc195826d068509760d2806900621a34370837b04ba366c6c98d2f0d7a365c31083711a9e00cc0458817119e19042c9873d0c310dc66978d971b3a1bbc370838506f65dbc6c1844b0eea3614136837084bb0e143778031034a01a41c383110d1a1b841bd835b07120d6412e82eb2efe0aec8b98e770c3e17c42fa8d7b2ede17f212ec1a5070e0e1401883110b56351435e825c8b5701a41c3838500620c4434686070d7a11dc195832904da38e41a1d32d103a208c40891a111b647bc1a18de91bca5ac46f143438b56188488286391afe49bc1a146398f4e58c22d5c5ab1ce9181e018977f0d9d17f6bb5844b0eea384c3b18c148beb352c01991cd0ec6384a2f8c42b1c2509766a48d4d0dde1b841c2837b1a66112c3ba825c8b1300c471c4477809a0e141c3837b0712217442d91a121964cb405191731cee11dc99a8e5c834b01a40d28e2f0d7a1b1c37986e12d5a1496370837b0e790e9e85d96be834b01ac0348031008614f4b6a864f034a58a212cca8507a22a1a0d2c217070e0e1418886ef0dc20dec1ac83570d8e182c2258775034a09645fa8c7b1902321c644839d0e0e149212cc35906ae0e9c1d1858918fe321464b8c9507a21c0412c458987460d641ab85891926320c63e825107ae1c1c435458986b20d5c3dc962f20a20f5c63c43a797e62fe4b178bfa834b069418c82371c260bac6c241a5870a1bbc3cb835906ae069466e8ca119be32c466a8c17074e1bec292c3dd04b3094443541a584b22af4127835906ae069464e8cad073a1c1c1ee886a834b1bec0d287a110b223e4ac0425986b20d5c5ff8c07182630541ee96c480d31a34018826900d20dec1c382a10b12474c12c85f11be909666fb8e6b1b261494721406980621bbc370838506f61b1c35e80691bf639dc225877504b2384a12ec42b0ec63222034cdef0d1a00c42c486c70d7a01a4234804b04d208d41c286ef0dc20dec225877504b908d617584a12abd01a634680310b1217d41478387070a0c441c4806906b60d641ae976d046a) (ReplayFast.packedGroup 6 0x33320e8c1d10959003e865862110e6003c87a48779f8e11b47e6486b8e5a1cac232485b88de3f1a42cd4f9219a43d20b1c16302fa3f2242ac49121dd20ee1c0837d039d194e07f84212165192e3258653091d1fce207841123ed1fae1d483b104911f7e245802d081e104415d43a187422f723edc71709851dbe3b7877124611f562de89bc8f0f14343b0939e8ab31564a79424f849e0c6cb98473384a619ac3994277849e0c6413b478588560afc19544818a1a127424047758c4e124435588928b1318842c4476d8592436446488d12196206487a800129f11d3e161902a8e7f40ac2fec2c304da17f238fd6ff0cb91c4e0c4945e8e0b18b424a848e8deb52fc0d3851501725e3c40e46f38a32123a377c2c51fcd1ba63168633227a12542d484172802197a371c69704ea5582370d7a103991a8e24890f68cb3019c2e584688c771aac34346398b862f92303c50d267e1d842b68601a84a23322fec6932ac117d62e195030d0517c624990f08b6352e409745ab859e47ba2c4c68f282914f63b494ee8a57288c51c8325145914a602496228a4f07c4a9c44cd876a1cea23bc3b50fe65e5a0edc1db0a52477ca214463883a58921a8c70707d20d4222fc7132a590dce38983af06e50436086900a805352e401442798e12086ca6c8278880f565c8b5865c87eb0a5498542838506016c02c964e850701dc03c828321910f6ebb48e351bde1bbc37086f506ae0f6c6b18feb223e36846ee8e0106c2387c265877b0ed2130465243db80620f6c70f8e010302097469c80332ed238d4168808f102a22b43b48def00621bbc1c285370a1a5bdc2988e3d0ad2111c91a96cb0f390f8e2378e1687b74a7471343d98ebe53ba1eac36116390f1e05c8832878b188425088a284bb37bcbb18def04ba5d9471a425d878a198c01886f30dc218dc2db83c704ba38bc8f2868f23a634442de8e16878f1bcc37085b71bde0f14331803106f60e2414a967d078e12b403e85250b06240a1e3c0310de60e1c14a930b2b5d0f166f796cb1c710e9e3b0931286b715fc255434386b20d7428e94e08683035427e80ce866f1e2c91a4305902620b4159c0b90e9d08de4f18876834b17844a040918d224732034c1f5015900c60348def00620af4a338091006206941618ddc834b024401895531bc9024601882bd28ce00c404882c90315024604881a500620af41ad83570566183411b824a856700c415e835b06ae090c11bc0471ac506960348031057a0e1c1bd82a10565024610b809100620af402196d5051e069473382c9046e35ca048c031057a519c04885d700d200c415e86f30dc20e1c1bd83051bf20b3c6eb82b30542010c2d78fae860b02442eb806900620af41c3837b06b60d6416482c1060a3792048c5d700d200c415e838706f60d6c1ac8091034a08dc6ad8305aeda0ae4159848b11ce0a8211bc03100d20af41c3837b2a4a0a841598ddc834b5dc4018409180620af4a33818b00d200c41618dee80d300c436586c5034a01a411b86e10de6085c2d8837b0d9a1cec35c91e5057a0d6c1ac8090846f35cc1678e6680d31b2c3628031057a0d6c1ac8069046e3792034c6c50d9600c415e835b06b201a411bc23705671bcc37083570b5e0912034c069034b1b2c1bd86e10d9a1cec35c91e50d8a00c415e86f3070e549488f829f0b6206945b6901a834b06943658031059a383c3658031057a447c36286e10de616c41c3837b2a4a0a7c366873b0d7247945b641a58d961b1437086f3223e16c401882bd070e0deca92829f0d9a1cec35c91e516da399a034c06900610246159833916d901a603482cf05a23762034cd5b059a357a018c58900d200c437986ef0dc20e141bd80910d961b1436691e50f2e1cec0d297130b62062c71e825d18ce31ac634866b0f5a30dc19d8c48834b01a43628e3500d21b8436686c50dde1dd403486cb034a024436286e10de616c4366803123ca474c19f837b0e760e1c1828c451c1d0c1603486c50d961b8437981a50b620cfc1a0803123ca0dec366873b16da0d641ab8e6f0ec6097420342f985d2095648c91ee846f0ce415941a585a601a2048c0690d8a062c0d285890c4201a4366868d1a72358c71e80330121069603486cb00d200c437986e1070e0dec8f28e2f0d8a1b3488f85af0e760a7c5b64091a39a1d8c700406986f601a436086bd0dc21cec01891e51bde0e1c1ac863328ce0a6c327865116da0be2034c18b00d200c40d286c723ca5e4404881a5046e370c0d286c70b0637bc03481d1070e0e141bd838905420954721846f1a8d09561c486f509b61b841bd873f08da34fc13a8a5f14c213ac53442379ac6095401886c723ca01a4bc8823684ab095401886c700d2544c40b91e506b60d64bc890bb05760ba471c8e2f11b60c1470b42559bde1b1c03480310d1a15a42be87ef09464df4bbc8817101e205446788ad046e4c5471c8621209202049eb95f309f6250a11bce5108da39020d2cdef00d200c4346823704aa38f41bd838508a21bbc3cb86f3070e370c2188abf2ef2205c43095cd05d24834b5f94490c3e17540d285f484b315bcae2425584aa38f20e8d20d03a2129a12ac069046e0e1437780310f2e37bc37086f504b215a4251857f0ee631c4a6b8255066e39747268d411c821e04268920d28c231744f085232545)))) (q (q (ReplayFast.packedGroup 6 0x17fe32689c908b6115c4f685cd0ba219dc1bf838b13ea112c3d689ba8bef102c32f86610bee17fc4f84661891600b422b85d708b60b8c1f8840b0cbe19842e686790c9e0ad2330c5ff13f1197e20583f105c6175c4e4893d08b6115c2e6845b08ae460c33b897912f61e844be440b8bae116c22b840b0ba20dfc3a045e592f61e9c4be440b85c624f21f8c5d70916120c44989c91282175c171845b08ae17944f28b1b167e17b48c183f1081626ea2f6c9f90bda27b22f2c5d7025627244a086a10d2a40e42ee82e308b6115c19d837f0762174455b89f88bbb122c22d845714950cee095844a85c7272419d85dd0bca17ac2dd812b0916197c35085e105c627048b883b10895197e4e4833b0bba179439889fc8bd72b3452989fc8bcb175c5a485e9076a26fc2f2896a8bbb0cec2eb848b0906224c19d840b0bb617644fe440b884604ac4e4840b0bb917a61dc8b488bbb175c22c89fd13ca27c43508b1b0caa37bc6f98aee88171cc44e4435187360d421f0cc4b22de1a2a19dc33b07c2177420543e1aaf61f5419dc64f0676175c19f85eb07c116f60658f8887c32724398897886771aac19d438598823c0477c82bf1de10cee8bc864f0b7604ac5a2833b0cbd0d564f1898e86770b8c01082c521821982171c457207216f4817412b805a0e145a3833b070a0b8c326864f08ae0d5422d86ad0b9a272419f812b168217a482583e1168626ac4c087b9131126ae22d8459135626c44e183e50f5a269c5a68a069357116c22c83f307da1e844ce89ab138a2d3638e914296872d344c345e99686197c2f48b4c96832d044bd4b4d94060fb44e04ae595ca248a330c4571e1616f478a412b805a04aa32fc457208a16f4827433b870a0b8c326864f08ae0d5422d86ad0b9a00b419d9374867f116c0168021067d0cee4e4845b005a008419c833b13f60cfe330870f0b690b8e1c2845706aa116c35685cd091600b4171865f13da0cfc15a833916990cfe19f8b4d8bee25d2171d04b169a00841718f1105ae4b9c80d82cb12492d360168b4786724dd232fc48b09062d1c16b865e968f0e14245802d0ca20ad419c87d58bba17ac4b9438586260d543568b4708ae116c2e689c906f60e141ed8a3f1c02385c7178e39089a10b43ea4b47890627241aa86ad05ae5764514845708b6173470d8e331c7616f434a89f694a717a44bb46ad86aa122c24184570d5a2d1c5298b3f2df12d26245848322921cec3878656968f120c3569378967f1d2c8b149fb967e27ea5a2c9870bce260a5a1c987130617a44b24b4192d61ee44bc4b3f93f21ee44de4aa383324ea24ffc48b0906116432d8b3f0e9645fa4f2c96313fe27f43dc89be92c325844f389e90f6a27924b0c96113fe1f0450149618f761edc4fe495f92c2257a35fcb1b14021eb44fe435593920d54bb28aa286ab008417186bf0916120c1aa87270e5235946f08e0505960b5c59fc98b130a1ea44c34b1b96361ec43e18a0495471afc16b8aa2963727143d489c092c7258c4e187b51381258e3e187bd140525864b187b50f7a25840fd89c092c7258c50181fb0f86270a58ad6030a612bc60b58fc09547122c241802d08b22a8a577d5d90e965422576c1a32751246e9e281e88a0b11b484144eb88b2115c4a2850509d6246ca69893495cb17a44a24acfa2fe195a4e4c9c90d1a2a92566c5e10bca25e255bc5fb12e92abe20a87970eae0aea4e4c9c920762504557845b08ae1b2c35c85cd127a420c2de9088955f115c835425b84b61752556c93d0cca25224e4c9c91ffa0c4c227892f085241421f0c3e107a60f5c4c443e193020f844e14aab92520f444954aa38cb61974968917e954303ec07b49c988ae41ac4e4846f1d6d272622c845715422a9c2bf84d71556272426284c31e3a3ca455180ef0e2e13440fd89a113ba41441f489b69557116422b8aa70afe135c550906b1e2e41d483e955d09a23e8c26089c69393557426249519392273c22c84570a0a13ac4a894d3138d2aa638a85ae95432a8455381f90042009c03b4aa78906129a550caa120a12a9624184a89547008422c802b024654da550c91f030241d2532c013001a431c8658a64952b017402c84da951f05ec77e48bf85ee22fa543c5a91e2118ee313863a950b124417086c50cb9030607a80c101e129d624886c1244529960cd929494bf1364be484da82c7058c7bb4a5391e2453c34144cd8fce1332528d051058a40ea527ca7514f9292e1c585d122e1291e1c5878d0b9d290e34982c9046a0bac000910891470edc4514a3f87b6370a51ec4230d1a0c9452b4a398ea21dea27ccb1b09f2141462949e393321ee44cb49e18516010c03e8b6b075a090a061c059018526b628e97ba896312c4261495d882610440584377a29a0dda4a1d57d11dd24e63f4916692330edca5c977502610cf61d8833d0895241e0fb9226920b0ec419e8448920717b410e915e90cb1c3c96a439f90ca0e7a33ad1870ce902ce9e180b2873f0e7c1b248ff876a1cf2432d57d10c923ee1d4844a84c71cac131839691f3466cb0548f18d06098c34348e5af7a114a471c03b0596022a465c58f0ba2116c01746d3a0e243ac80b45a1885205d4ab4459f8b3e1b4c2d048c78a2605b4166965f0a6122fe8fb90b12b1d228e12b8462913f46f499d801b223922066838d090f72) (ReplayFast.packedGroup 6 0x102a171c12b067e198415a82690caa086431b89c908b600b401084570c2a0b8c2ea94070822591447d83990fd60fc41b389f513de1ea44f8436788b2086c384859f202e230c4028367018e1304a7583ea87e3268c4d287a913510fae4e789cd0f52274a171c2b504d2195419f83550256116c010802b08ae10543a590ad11f6112c17183b3269a03dc1f8831b13de268c4aa83eb13990fc6010802b01ee264c4c6894d13220fae10d85bc87c300b401095b2867f0cfc4974355825608641aa433f843204ac19f8355aa0240d219fc35507c20ad41f589c9085604ac07d82690042009c1718079067d0fae4e484f3128d0f8610c865f13910d5610c812b13920d5432f903486ab0ad409589c906aa0f841ab871907d648c43a5875107e20c7c81583d3135e1eb44d943f188462c6c1f889870ca227f21f8c7ad0c1e262a1f5cdf3085638121f0c2b504d20b8c09589c907c20cfc81584311fce0fc409184c51f220fac49943f18042009c03d43e1856a09a41718355025627242cd842b200e40c422c857507c21f6c01084590056115c07b80f929a607e44f3895109ca27521f0d031098a0f847c64355856a09a409589c900421164015870d01f6467c17184c301ee0d5421590311f1a401c1f0c4c106c2267a1aac2690042009c03d833fa0563a94136900c85c700b401085a904910ad61aa82b50e1a0cfc0108459005643b407d919f0772252c4b385f7098625a44b680f707a2032e0658f90856b0d5415a82e308b6115c1f083f10fa242b430945418fb627321f8c9c905c60cfc1f083f116361af424584830cb6183c4fe43e1867e0d541f889c90c9a1afc1aa865505c6169c245845b005a11648a182b8867f0fc4171896b07c20cfc4e0845908ae141c4a794d30bfd0f861f8896b06aa272432889bf07c2150458d43e187e20d544b58651137e0ad44e4841f287a0f844e08541877243b21f0c4590f8226e42a889b709ca1f6c4da4355856a0fc417189c907c20d542f489e50d4e17944e085411386559c3db89b90aa217fe27789b68bcb27241f882e307c217a44b183550bca183c50287a71405179609582b507c2095c171835513920fc42f489e50d4e0a9c4b182e9004e107cab383110c660b742f294210b3517968068f01221a40aa1f0c2b507e20b8c4e4896b12f62d042f287bd0f7e25dc4b886a717aa559c36d85512b5a25bc278894a856b0fc417183e112d62724245802d056a0aec2ff86510bee25dc3e189788bff27244bd85e50f7a42c44bb86a728e90f86171848b005a0aec1f085e90bef1d44b7e43e1891600b415d82b507e20b8c4e4845b08b217fc4e08541216221bc8a194750d4e0f844df87170f8226d44dc85510bed15064e08b1b138a15044df45ff85c60fc42ff848b005a0ad44e486091636183c50289fd0f4e1944501460f8f721eb4503865114011826245802d057644f409589c908b61164858914328ea1a9c1f08c590e2e18244fe84fb1399182624487c30f8e0c744d289e72056401c85b859b06c24ca47c645ff891600b415d89c9131e17fc4cd90b128ea1a9c4ca86850f8618244cb45ff8f621eb44ca8611132d17a624584830c22183c32b45dd8b3640ac2188fe68b3710ac2168fe487e304ac245802d12460ec420543e18916120c35386850c06195a1aac48b090619743068092867f122c24186110c1e196a19dc09707090b8e4e4833b067e0b8c1f08423076a0ec41aa83f112f50f864e489e50bd225dc4b587bd12f50b8e19f833b05c6086409590351392122c010802b209610ac1aa869921021a0c3a59155269a166c4b5899d136a0edc1f0894e8b37008401583b10766259c4b6894b07c303dc8be435592ee0ec44df433f843204ac81a89c906aa0cfc328864d209617742158980867f0d541f080930b3645e419f459b9392086419d894716820eac279899d13020fcc82544f38f7225121f0c35506760e641c082e3043204ac81a86371392115c32783e107720eac1db89fb0bfe280c4e189f3134e2564380842b0b0e166c461880523122744279918b13b917fe4e482190bfe1d9483745ff8432412a1f0c33b07320b8c10c812b206a18dc4e48975168225ac4bd897322a20eec21585870e06259c4a5859b2b46230c4b6880523110d5619d83b112450cee1718219025640d44e48355209610ac19d86510c9a17744b2898113060f84625916f210225fc335898a8bbb0864825812b206a00b401082bf2036092c319875122a90cee4e48219025640d4825842b22920cec4df89c10d322c6c3e090810e9626e42ee8799269a15444da85f789ca26da205d6450816112a1aac9c906aa2d244f2833b8fbe0cea2e8c027015d0d5649186ab043204ac81a89c906aa17fc2fb85d10cbf10ac82545ff825608648408355206a2724b23829d241a55ec7af82eb1332266c3d089968bef312c89e45d1939227144e187a10e8227021aac12b0ba20864840903506aa122c0168aae8ba32f54b2387570c650d56013835505d602bc7af435593921d041aa440b881e0aea1f8c7b512f10b8e2dd8219025640d44e485d1209610ac32f42198256175c17183f1081617dc328864d043217cc2ff421988b600b4010845713f227c44c385cd230619e44bc8247132e086418a90068ba3116c22b85d10cc30dfc893465f88b6115c4de918312d5)) (q (ReplayFast.packedGroup 6 0x24c55387e9004203aa0d2caa701261f4c4a4824f004e16ec0ed8aa701261f4c3f4879f080a069411983650e9225044948aad0bc20c820d2c24f004e024c55387e90f3e096c4948253121e23cc0d293ec84a7076c202824f074a009c2dd8aa701261f4c3f4879f12822ab449585e108c24fb45ec86d511de0f9446289250b7e0a9c129425b83b6101412780270b762a9c04987e50fd21e7c49483a508b60f4444a8bd91122175c26f88690e2a16d410b9578849f2a9c04987e51289009e55380930fca25140138093154e1fa44a0402786de009c49e872b062a096c0ed8aa701261f4c3cf845b08b225244948923080a4fb48c688f707ca2aac42b892506b21d4415386f7124e1c542f3824e84b70c5420481db154e024c3e987e90f3e122c12d86030d0e0cc4494893b124a0f94481433183b60a9c1988aab205510260ed8aa701261f4c3f4879f00421674119825b06ca252449486630806135a075c59d01d608ca18acaa701261f4c0ed872b0e32116c22c83570dee1d4418a87430f3e115c20488ef1216252421f84612156249a204c0930e561c6422d845906ae1bdc0ed83a50f3e1c8437f91211265009e55380930fa61fa4013436f954e024c3e987e90bae009e013893c856b0ad449d436592562504153831d124d0c562028403136508ce4928323128108ae1638ff883b7008449740ef8dfa176c390402d87060e3c224402b88b21502013c45b08ae17642e64021812600b40108027005601a43f687e70811024e034860d0c162a94049802d0042009c015879f1246251c307892704661fbc3eb87f1062a24244a4892f12760c7c1d18703124a17fc115890d1182219c3a281db01de247a115c22b09065562077d0b912660dbc06380ef06ca24a2119c0931246182c29c8aa5128e183c4938233125e0c7c49282a7128a1bec27545ff87ae17fa119c2331549183e0168021004e00ac18c892f0fea1fc420444838906248229cc60d154a116c22b85d70a7224f435a85cc8c1b2a9436080688c172a94305845b08ae01a436386c10d6a173449e90350a73024c4918aa50bbe2b9418a893a890714dc29c848312690ad611f82b48bff0a9c49545ed83fa43722f3c9231252086c49d45d989160084013802b08ae23c446586828b3b248c4a08325125d0f0e201887d07850ad622d82b489d701a43cf84eb125d161e8268c4d171a30f2049c0931549137e26f89fd09be27dc2ed89ee89bf17b42ec85e113e1135e3a48321acce4fb212dc45b08ae096a049c9470126116c22b918508b201a4553857d09ae01a43f784df0b0e251403487f500d21e7c27784fb136e275c4e385e7064213144d080c707d20e822c3c021004e115c03b895312ae179ca1644df8a0e13c44ed448388b2115c08584de85c7105c31940938c22024c03482338fea00b4010802700561022049c60b0906008403486bb04660b8c04b809285c708cc03486bb0f3e1844013892f05c602bc15389470bae17fc27543c38e8e100c1eb83c289d7251449583a50e42100c1eb894285c724bc11980690d5e1aec3cf860d0c22175c22d8457230a182c0168021004e00ac4a3893d128a24ec2ff83a50e4223bc462887b05c6249c39989490fba1026275890885c7095c1718311082e252449583d7081108ce30885d70b0e08cc49789471252085cb1789448b0f085c30686110bae116c22b918500d21e7c4a3893d128a24ec49789250df60e9431e85870e4222ec2ce460b80d2120c304c6cd095117fe22d86f90e061bec2db89f084f30e7413c45fb9e021da4786459b807a166a084c1d1021117de0e98f928bd30744a7d45e582ba29922eac3b70ca5174e22c86f28ba30b643744277874609da127c5fb049d08a61d985d283a308a40e8448980721222115c7a50455149e1dd882e87ef0ecc29340fd81fa0fda2acd2df2ce9133638684cc867312cc2ac42e386720b8a2dec01f26d5071e94d81c68b5f5a2cba8459f890a4fe22cdc2cb1aa913ce01c966c89975b6496044c385a64582244c2d12d21113639387f888174c84b3b43f188aa58fa1f5c1791ee90f8635895028733069c7d8436f88b21c44265425384a6249a1b3c40f11f50d562a981cc867f0ea4207844c8643116446c431588b61c3c30585ae85c7107c33d929880d327240348b5b128e01a43bc42b58e3a16da10cc70d0e961dca095c4112db9024e4928c572fad01a686782e306aa0864840806901263d7c175892681271744034c2e3067e0d5415a8269043204ac010802700d218ccb22932b076601d4758406986420cfc095848b005a009c15380692dfe518c2274069854e0c8419f812b1392122c24180270cba024c432844f00d2518c858831486430cfc208812b0cc20c4218ac315064227ac3d089e886431eac3db8a06862b280c50287a513cd01a6013806885c71af419f848b09060b8c32b85a711fe122c24182e30cae169c2d4833f02560c8418a433b871e112a18ac9c912c2113c1b781fd06290c8619f812b07660ea418ac9c912c2122424180210056113c8c981f502a203c404a822d12bd0b8e15a826902562724241802105c60f841b3831507060dec19d89fe862b0cfc1aa82b502560c8418a436785c60ad41aa836706430c844924367867e0ed41aa82b502560c564c283152c8a2652171c33f0256122c01682e3076a) (q (ReplayFast.packedGroup 6 0x2c621ccc3991eba3fd40cd8fca87330e647a2819d1e811ed63dc87b50f7a1f0c57c47b595761ed455e4925a2a244941224435886a29a2491cdab01ad24863ad95e68da32ae43688af483ff112c0ff491f80860a2c1d680748f831f0448f87c30f622bea48fcaf30f5a2bda3dccaf515e61ee455c4435886a29aa48cc0ef2d7512d625a802e92232c045ca8b9a910322044888d0d0f863342488c7bd0f761ed4667443594b610d452e40d7aba2035cbd28aba921b08049ca8206845f29ac1178a68884310841b2435397020d4c5d68bc88ffb1cb4afa47c195722aec3d48abe8e2f01243e042df95320b7c1eb83e9152d072e0e58fc502d641621f9c78b0b021ff21f6c7172bf50f9648683ed19520f9466843ed87e60fb464d490d987e318c1f48c469217125416e97b8921301140c491b8920711cc80d48ff884250f21f5c76507d610b40cc973f07f523f60bf96f687b3142c1ec48f7809a08fa370c6e1015923be1b084c1022a01c222dc03b0982116a12cc815115a210c407889d02ee068c24f82592be520fe420883f106a432ca4248e7834605e49299343107d239600593a890fb21f41cb48d9808220ba3a4c749064d234e2bb8115078d232e2148fb2918f4f44ae24259a7a2096215bc2e9056d230e16588c2918b4b3441748c3858240aa460c29b26611e3617f878d087a528245dc1811dfa440499c488b830205ac79f459b897e12f4445445b86c22a3c2cd845b102522560b688e891271eb45e34891861649548dd90b124392236021812323560614a8281af187121f602096ee8e1f125416e85c5030e02622e2c4950e1d048614a90e700fe4b3cb6c81210252432417d85c48733068c1cc487b82d64ad2086c10d09b921a696193c0837706ec9204867886215e40f2486580764eaa42bc19910a7125c268856b2b8920e60bb914a87ff0d7c1ff4523abba561c29186df0b6920be05f802e900b4e649a24703809203dcba487028ff3064c07c47f58bfe1dda3f9c4b701891fc62628bdb145d1e0e24a87828fdf3a240c08e8c8fd30b44164902a8fcf05ac74947df8406228c103434b8406081c451834a8167195405947dda0de060482547dba2723f323ebc17702de3ea23eac28726491f460bb817520b91f1e0c0817d02d641246948f908f8302fc107802e8f33083c082476f8a26593200ec01d298d1bfe31586fe8ed712fc25e88d28eaf0d840bd80d28e9f481c92a43c387ae0f0a3a6d1a1240a1da4956817f1cc11d2e97e8f9c8e9309a4192954500f51d1e0c096f68e8b18c491b466580aa432c44b80a30cca4fda12dc05b0621094e129825a8e87130451747338016347a19bc5eb066d1c8630686310b7d1c7e74d85971d650ade1df82b68d931b24a0e471985ba18b42de8cfc8e1f0b7431685bd0e3d1c260c392488e0f0b0caa947058a16123a381d65728051c060d592e88dff146c24746fd96b641d2034c51100d11bee0bc94b28df30e2c26546f38852585a374c67f207610b481546d586fe1952368c7a715ed1afe08381568d773d2c9e390068d6f3d849e390368d5f1434a0296e684ef0e8c42982768d5b1da48fc46a7a94a47a2350d18f05d651a2345c5930d13125431690fa8cff10a479c4677857e0d843b283fe8ceb0214a09466b85fe1fcc1a6466583320ba498f46618bfe148a061d2851f61008601080c28c970084325465f804219d232dc0211231041601081048cab0084b804029804200a2086c021021916c601085b08ca7008438244c78042131a328c0212a7908c601082308c9f008487e464d8042244231ec02121e51856010979c8a53008429446118042239a307c0210cfd183601091fc8c1700849d24603804247022ffc0210e9917ae01093e0891f008424745e7804242d2017c021005d171696685c48bc30c6451345db8d6e5b2223ec01708fa5c9411145d987d214c22e6c51922fd16fe75182b88b3b165c2044211860202c48f08025166e18c415d805f0d660a0490196c1069a1d5c0e18cff04211506455882d01a514e6316871e89d71cacb4f44df822e3dfa26bc1811fcd122e3b087c8890706049654461830a562a22dc82d2c39116635b88e50d11115e0d3849f02d64ea221fc71b24e910ce28988fc88131da44634405885a057c5cb41cf804202fc0228151250a073c977810481af1e9c3d68af881a7035c00280d287a7015424d8839000a4eaa132c4cf28fd097e010825f04ca00ba1b7c021083e5c021b2c021255e461c3cc433b82ba4d8cbd5433180b6099a034c3e900d10c86347904a862b1a7495442b584a6401c12dc2c72019094e166874e849f09a4521423f82ee2bb20edc4d103b508e6bc99066846741842378eac83b70154a9541a5834a42448208697212906960d2903f0d1e410a0d2c6930d3a424a077c38124c903ae34e869320bd024e1c1833a80d31c1c1a894a70ed500ae8cd9538804f4b0c30e402180d22a9c01080930916116c22c879f0fd21f943e981db004e16ec341824f074a06941ab871901d608cc4a08949155a1014015843304721dbc37b87430ea21184495890f07a623cc49280ef056908e61c18dfd1cda55d414496bd047e1852119c5bb08b6175c2f584df047216d2015c88d1216224447981db080a093c1d2802701262a9c3f4879f0e421b4437f84610cca00aa075c1a503b6) (ReplayFast.packedGroup 6 0x106c35f400d84de1a5c161800d000208d2006c26f05d61a5c161800c85e3083c1699615068a0bcc178887c868b083c169834492e303bc85740a79fe625c47868a571eb6484c80b80a714ca40c475685fd20e1299635e870e814f4d6c249922f228a2ccc836906100aa40c47e4907505d615c40534a5792e228f47864a5388de4182525c6cb29ca0a5449d84ac947b1b2c95d4a27ae523fc2503c05b00b25b942654a059cfa27de2378f0a93e30bac31096a292e325c47f945e780ee54bc2f34971a0de27dc3318f0d2aba124c917935b096a27c45028f691f4e3f64846897120b12816331955d096a280e2369060940311b47b349ff88e63a624fecf11109311cc73e47b98ae21ee2006c23506520034424885c93f71a5497244b5892600fc02e922f096927e683789f788e63ab24fac6cd2ac527ce74c84731fed27c6830953508da40fa4f7cd25222527b6262870b158527ae8188f990de6411a4f4d52f11b11b0e0ba9046887b1b0ca0e42678426099a1a3c43d05e60d1a1a5c447283a5a2c1a549e783364ea24f2c6e52141264681589912075099e2e382f104cd278e2628ce693c3411c4a7d22520a12126424894e93bb1304b9749db82fe406c7e6803d13af0d8428980b901a9275636c86e50b6e508a4e9d06900aa3d8a4e8cf4b295a3d4a487c2870086496c16996a92455166e2cd890e8e43083c16c8720939f05649428ee8939b066cb394005833600122a0c4c106c204542a0483f907e5452397c72f0a1127264cd8ea48fdf44e43f74953a196254a4e3c06d1411271628e848e8cfb19f424749c38232045c7c349778b8625da4a8c951270527067f382bf1fc5089e2598226937f0c4c995829d14cd26f63e390469377170ca4b933a88c306b4230818507925962391c2dd0e451c962dd88d68e4718b4012806705724e84acd4719892a1c62338c7230e4a19c2474c1c316491ace3599300917f2cdc45f4345acca2efca258344906f0bf4a2945cd8c5a123a1b7c72906dd0d0624a86ff0d1217343294165817200f41b0816511d220dc41683409373066c9db93de806b00dc01a8f88936f4b9cae0922a936b0e448d949b3859e0b448094835902220d4b159426936320fc0f049af8c5a5be23adc2cb00091d663ac875a92af04644ab49ab85a2266a4a4c2d1129126a6b0d93d3275d15060b985412e59269e28e8652934b143480849a3a89a3d2a37ac1670de9268680a858920c91d6e3ad848e933f1a4cbe082eb11a2218c94046a18d261a82207c40f082657824cec51d2c09266e8e5847f1291266629984f50a61265e3b48817102a233c4568e612559265602889649327010c13e807493231d8c3b29040931f0b14164904c81fb03f400e46018ed21804956498d8b2e2b124c5c17f1e01262616480510115261e905904d05923c0a079d38d096203ca2e0c2c706c209bc2cb85c08f731ee49c74051902e01444074985858a4a84046417b858a00e40bd8a7a9307445c07d9125221e4efa4c0c7310b2e34624bfc597267d25f63bc8d0892f705f43b0931709e6205423f96a692f315d4279847f2915146628c84da800b05ac621800511c912d6233952f0969009e1cb8737004d250e3b484550a2621cc453894292ef18c434143ef85d61a4c162881d104646844308cd707de0caa1e2c455078925d60cc896e8ccb126c33249738c6252f48ee443b8076564a1efc43b07be411a21dc181087505a64b9904702d23f224b9c18115e11cee39d937692e302e40b28b2c92df502c046496d859e5c8a009c2cf0026310a4b5c68f2855014643088db219601424b4c30b2c9649524b3d0571c352596164941092c73d648228fc712c3537c407935292bf15cc24f851502be20fcb104959ae423e7a1e2c3c5231d254e4a9800e840306141004957822e3e124aac2090c9923de01988f692a7441429f8c5a92a30dfc188494f84de165c677494d822a2862380d2850e01252e9ec8628900b201415949498302543424149478dbe33e24a2c1a32c0d14b6286856b0ed214b245ec2b327a6519241cc50d107120ee41d95388e9b1d3440e4871917a5712009c013217d214683b8597203119b60cd96208b83594c428800680a30b24349862105d612843b68a4321ea44148c78c5b272e19b412885c100a21034438494391021dba06ac0d5126b4f4c2994933aa5e1932412cc5b078b20941e2488189ea14ca36dc79f1a1658e48b586db11011e56acb87950eab1d54247491595ee559c54848e3a40a24523c2c8e3220e1e123a8c75122c524963b289329243413c2a3c8e322021d1a053c4a1034e151c45e80a68f7322f42a344f989f21ee23bbc7770e1a1f02449cbc311262e6218cca57063228f449a431995720c64548479b8c5a0b6c32e473ba27a0b8e17192988db71e6c3ca837d0db61cea3f7d5890fdd094e18982528e43182c3904211aa9e08423e8c7d11fdd12de1ac84b68b7f443c492448d891a248221fc72d087d107624685be81cf0e1c07341c7883a071a4a0cb59249d003e041800e8b430b142d0437787360dda1eec79f16b50e7e1ee839e878b020c1e240e78722039a49ed4e918c924ee0fc807c926b0c6c544445f803a037c22f4933830253ba497c86f0f8124ae021807913c24b3237bc4312a2d12de3ad84b70ded24a61d48244924f127c9b447b998c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14342508f0b09a2150c45c88b30f963c02245d47f0916474a46bc0170b32235a496c9492055235e3c38ef92062401c599903b2066151c81547878f0e24b43c388d7127626f4664881f101e432c8c789efa0ee4194b9092df1f3926f649d901b20322a44598493ba0de332480b48d79e1a0bac7788f111e1e1a5c286856b08fa3c4c59a947f23a6133c2dd8a7511ae230e3c08f168f0f1c9477c9035200e40c4819846d205e4b7c7c688c32e45166600b857f0f0e166449d89bd05d612844f7803b05820954a1d8af093df3a6c019943b155d26f67788e7d0bfa50ec789493b85d615fc25380cd151a13d42818a8b141e048c2624787802e16643c3892d93fa2994424c2c105d6128466482551d611e1e3c3884925be2aac40f8cc907cf203c1f39064909315fc85e8849098a24b440f8cc9101e38c47ce90cb155a05f4260918f092218b451790652f920652496ccc920dd212685e97cf155d1e1e59b857f2f9e13145ed82eb1de204d478994b1191a03349104599802e16621adc6c106b51c965778ea08b3315fc77c97cf200e40c494e868d031600eca15902a8917133c392447d8d2e09bc25080830586165c67d800908f9005e424848b137a27bca80801686ef3abc10fc46f20c501fe2378f96802f1b2c03f893b018e2b4458d856b0f0e005cacc8583209a151c84340178a1a00ec18984a10106188416785ab1982252412a8817101e57dc174884f27ae0d3400b892d04d242fc10f859906ed1e1e2b584a11d660b3cacc85830f0e3ada58dc4a120f23abc31082cf04aa0ba458d904895a3407480c850d0ad62524806493b80fe131485e8b4912765c847cf95991982160c7d1493b9d5e3e6c0be84c1022e28bc50981f92b3101fe36593272ad62ccc14a807f18de42f42569699057a24ec0f9856902a2058c0478817102a233c4568a9d0a1a5c8c2988f9f0ec23e8a54ed73520f127be4de848b20da405ca809071059e27bc75685ab102e233cacc90470b065ae483a49ef8d964c9c14a807f18de3e642569699127607cc56849bd891623b6365929c891723b44de8b432b6e2a74245907f20ee2296286856b0d2b2524825448b968e15ac5a889ef0916062c8438eb30d2a1cc41398ce4891715ac31082cf0b2e1a3caca9417119a3adc45287310f02122a4f7c1350942198c2c184470d9a2d144f782bd069a0ba412a8eb30e3e1a3c6814b518ad64b7cb40846d20ce41ac2cb868f0e621e043b096a12e861f225a3d0790c420b3c2cb868f282e3abc96f846d20c52a7680d9019203a15ac34789ab201926f647695cf168e2a7401d95cf227226f483f8fcd059e05ac0478817119e5ac45a7d681210526f6ae7929d007614dc346818b28560b3c2cb959511a220644de808e953b406c236901525be2992476c8ed2b6e2a725a6c17d28c92d2680c8b31ae423e2254ecb43217a04d4b408b4f16622d345a48b31098a1a543988981291a3e7c67b84732aa22a724c0c7611302165cab68d1a969b1a345a64b4fa04240747c4848920192d267ce907f12da41da5a1cb472d021244362866320de41b45a19074968f405c838858920dd23b6b4088ed25392cc6598908691db23b42bf95cf217a13143468b4716922d360c58621059e50ac2798f909693062c598d08316623e8a5a3d01b2042062c7c485750e621d842608ceb2ada33a2476d5cf2d0241d480b90710d22188487582cf1f320f7c4764b458b06111c4f7941c953b13045a29723059e2a725a2cec11d8a0b3c348897a96871cc434a87812dea0b5c88784071a4d2d06167897a8f0f1e043c396b09397272c59fc47320dd272e75d846d1d7121264e595b71e1a3bc459f88491e262d0425086212d023c44acc85691e1e3c5c34887810ec21e1cb6186428f0f143446488cd113a22b42a184e30f0d2d062bf959913f92cfe9938b37a5be2cd24e5d5b71e1a2cdc78886cb2b325a0494e8f130ad213145ed80830c423c3c78b86910ec2272c2404b2d88aa2cb211ad46d046a158a59bc8490bae2f6c26296812aa2175c09a8f13189e551c78b4b2d8ec2120258dc5ab102a22b4409880b102e221c46782cf007606043b48b190c8a4faca6748758c4200dc25080830b2e1a3c139864508fa21d258cc04d00de13f42818534873b1da43b78513110102de08b808900e2203c40990cb101620b492c806f01a20bb4177839d016e435a447c62d05ae566c9c8888e960311bc8174afb80762bc67508d371a7626247594aef88e640d2576caed1d612a4696f8a9095db11b47554a97952e40d2572d1512b4603d2333c66706c52b3601c8ab79fca3fe46e28dc113112abe6ef8ddb200e262480e4aad9c5a262483f4aab9522406a553c46d1fe12a96168808e901300dc026826d10112a6621482eb1532057a0b2d02b1f76401c7c6816520652a66281951682bf10a40cd815f18a2316a54bc46d205d2a462369014951f068c2fc93b52a992a262398e8494cb406c2398e9a926751fc49991d294af1b2c144804325da439c87295c7095a016c2be84cb2dc61cd4ad649fb8a3a17324f8ce7f1d02198c20385bf13f63a0a487cef91e263c3c4f88f1690fb549c88a922a8dcb083c91595c1048d1afe4db86e50b164984975841712551046487807c86930c4c12e828700860b4c10789b724560d3c1a486e5075200a42089330846b) (ReplayFast.packedGroup 6 0x11b478884899666439487386cb247e016cb7184ca849f41c437281d3013a005c053824f008602dc33187e920da20f41478b332b8e43445b5923f0246012c02d96e309961a342448dff1c0640ac4ca8f908913188424482eb0eae0f14869866f07de14fc4b744899f1a122481d483d83a6005c4b0888d107a2a5a127c0430f0a093c985496192c2145443b4961813a2a5c1e289628dcb41c482381d3002e1b940e9809d014e26f44b08fc88dcb0c4c1ed828700860b4c107956b0dca44644f249bd816e41b2240c46d20ed03562b5850d098205fc01e83610902005406a490b8dfe1fbe316890a8b53130415993d30a6902de9ad80b68b175f043b494c283630bac3108693220a190c9cb832b28864664aac41abaaba15fc0d8851d030e06ac59d41a98b5218b49b740c38c42572a05bc57f018650ec0e9858b016e0bac0d484a10fde260c4dbc8f504a9260e75986210d26254e8e58ea48fdf074c2c580b703523ab49968033103a2044a7c90708187074c2c580b705d6030c0d484a10fde254c2398255058a412a4a9c4911d6211b43168633041e44f416d85eb1d565f24591928a8fdf074c2c580b7035224c47598d3b1a6e3ab41648051011a1fbc3f34931806611cc0dace31155902de1ed857f03a6030c2c581a9036a50ec0e980c30352162c1ed81b50bae15fc10b89312b323a8481b8033016e44e47dd816b2f2a2054456839d205502de019804d1bda37c42508f8d0e1605f405b49318afe566481849158942020c3108915209641944a18fcc922b11b480a90450b823e5a0d4c1d326b606a246bc06b137d073e0c481ce89175d9424548c380763302447d765111d21ce4e7820c88c35e3423048278086260a2e0c69d0b811e3e24b93da88b705f422d45278856149a133d11715c9019e03382668f0f0c4c5de47018d562242108d77d0421039e1bf80e68cef1244a1f464f8922193a31ec4910c790fae0bc83ea838f18440e3452782fe19da280c1850e01003e250800e836b1e1c39295cf0a0244e40da8eb120fe3f340199795102a22b493c8b4e836b11cc16995cf0afe34f475981b50b7e3adc2ba87610e621de46864501ab9e15fc25084c50f1e3ac47ce907f009a130408b862110522b0c4988a130a02203c51b852715911e3e23982d3098a15fc69e8e8b036a13042df93551d6d1e1e392878f1c4641bc16981b50b7e41d43988a7f05a2411a0d4c58b0282010c0d482eb0afe1e1c1478b33247e129c5b596e3019a2a4c2808a8c8f7315fc021805d261651fc8e991e3094e4a74a3c84d509221b3ca5d91e521651e1e41380430f7221cc89c88b92a5212443c348b98c421a4c8e5887ba08a11b482548738afe131441e952906b621cc7cb906b098215d4561487388da463ca8c8f9c907b18dc3ab846d1c623e7401c8aac904f010c5a587b98afe4c2c13484a7253a290c248818a8eaf386470a89951f2d06a60a081a90eae198c2bf8a571666571c81d81230aea27b23abc66314ae40c20d4ca3f028215fc021866303522a5c02e875686b712441ad41a98cc64bb40d4478fab9e41c23c2d2ed2061162e0a08f0d0b161e143c7857f287639f4789932d103a4684be08f008f1f27f43c2c2eb008615fc3c2828f1666571c5b5923f094e5b8c09180cd17b613146458501191d1e163318b350f0a47948e9478785b617ac8b2458b8b1627f44768ef8836b0b4c0da458b947e05042c587859a0a017402186630afe4bb43abd47f23a64c2c8f19221253a51e426a90b3092252ec367458b8282198c59a8a571df106a614395cf0afe010c169820f0692496c4db86cd0dd6162c0d4934e8b571fa48f7459989da041c07b44378d9a4d821bcc50d0ad625221a5d72120ed0a0e0c28202846b160c366834a81a3130408b80d0835306c428e823481a31da40bf8533114e22ac439882d002a03420a0c2832a02005c06181af1fe63fd42b5850d1ff204464a48fe68187005c14181af01863f8c08894ed1fca3ff417586990f0a3f9a088c313147e371c24540c39fc600ec0618ab6804f15f436384b90f1e009a061cfe31fe6030c7fc8537094218841678dc51b823a6402685ab04aa205c4078813102a0bb417788cf110e432c405882d115a4be40cc8599022208847f381810ed20e743228fb10237086cb9e95e08223046c0888379104e20f443f81a902d60e7443d84370281166674c8f7f0982045c3ab8fe681870c4c51f86cb052a5a6425691470afa3fe401d82cf0c423ff4348876109e646fc7bf815902d6030c9e0448b89225bd431685eb0ba645fa141c01713e6005c0d78fe3050656dc7fb8cc91fc90a0ea408ff31fee00ec3318ff9059e5654468881908da4c5c0478ff11efe05ac02e80412b923ec20d7ceeb002f005c2cc878711ae122c45c82eb094206bc141803b058209545788eaf28763a942c185471d6d0a0e2508e9b188209520d7c2eb09422ccc0d782c1103e205c40788cf11b6432c87a804b25ba0a0cb9089532a023e7a141d501153906be80c8de11bba4084b9087b91f123ee40209487035e0a0a45cd01700760bac70e8e21131241c435e906d0cc62ccc83a86990f022452245c7871de2122c78684a11cfa3c3c99688090bfa14342b5882109e23c4c45b943b0a86160c461448b9e1a2ccc05582eb1e1e3c5c28686990f02122c3c086991e1a)) (q (ReplayFast.packedGroup 6 0xbcca8e834d295e11dc20787f885f3115404186ae812303547f580911cfa3fac77881410aee56dc0208feb1e22198c7898c771e1601748e98453105e3b7c78085970d1e102210ec76f03365c7206ac0d5223e087473e42618d96439450395c6843b0a1c20840d5802e024406a812d098a3a6474581af8982531206ad5352b6e050476985771de23c4c05bc5411e0102ae0b986210d221d849f788af1156233c41696b10c7e087406940919e1a54d4756401784c2074c04e81af010e005c04884a10cc64d44055803324b22074408808904620f7a055c0b70156074c04e81af010e098400b80d50122198cb9082311d1502de04881d3013a06bc043801704c2101a055c1d3035e021c00b8091016e198c75780ab2a021202130c09103a606bc0438261002d0b8e9ab933884c35a0412d42318092124431682db0c6644f4107873b082e0b8c2d285ad0622090c1c9837f04c208c425b848e835f06bc04882db0c5a44a417c8473150e215478842f9835e024489481af1cfa027404882f9080f198c15ac2db056906be04881d3035e0fbe248862d05ba16f438780992b360ae435e818716464a2caee871885f302441f7806b05f2447cad289fc87df024405b84910d8a0be488f82e12b4a0c84b4089f086430b84143843d04b50be604886c503a61c3c0d7425b8d8a124431996f50ea21e6a06ac1d3013a029c04380170122124406a86bd1c46387c514422996023a8206ac9f903a602740538087002e024405b8663137a0354114862d05b618cc89e820f2746105c12d924c856b18b4a338633227a083c9d1841706220e4c49542298cc6027405b809103a6029c0438017137a035402180f38c5a0b6c319913d041e4e8c20b895081ab198c055849100860b843629767050e122421e82a32a16101c261930525a6386c7198d231c7d02ae0218d051265024605b81d3013a02ac04880870926557405380d51d6641e47cf81170dea3f3c8c08187008e026480e880905aa40da06ac0910156035451e809d03a6021c053955d016e03cc114850d242618842508083006a08dc0688320846f3e242fe8f8c845341248198f9b0d264cb4260874c81e718847578ea51d423a2c286856b0d2603ca06ac0910156035404e81d3010e029caae80b704520be42869213056a08dc190c73f20190be683b904920660b1c37142298c423abc7588ea51d423a2c286856b0d2e03ce260860081ab0244055911f026a447c04e81d3010e029caae80b701060354079850d0452061ca2c82bd13ea08dc806904b20a21d8443a4237806a188425080830ed203447c488751f3908a604180b72aba02740e98087014e447c06a84731f9a1bd47ce40f3898a40648248f9b10a2130408b83611652555465140d58c423abc7528e8b1d361da406a4091815612840488f131d6603cc81b82eb136d03ce0e980911e2602ac7598033031602dc83c8017094241c4286856b01e60a2417c904d124a421a079c1d3012202dc83c8f1301563acc83897211f3e00cc02684571f9e02fc0c28017009238d471b818b0cc641fc23690672636140424280f30956047409282290b061d0484387790f2a0db2048c0ab016e024411b8321096a00cc1e2850d0ad625242d5902b1bfe380c02843c59c5238944c49032864308dc04880ab09421fa4190825505d640c2190c7e9094234ec69b8ea51d422bc402882eb000202341f780a2846f0244190862103a6027405580b70942020c0538f0f1cfa3be4286856b009a4cb4349890f103a160c363823681230c840e98017015602dc25082890d960f1404885bf00660be43bc866f0a1a15ac4a4969d20a119be824969520f916fe05b8eaf2d0e162a048c3c503a6005c19082890d96188405584a11d5a00cc17c904720ea1bf4168809085f3111c364834d057a0be21e2c1d3013a0c8436580a71e021da4b408f170ef25a5a190c0ab078a0c844fe84b512621c9229fc4731e2112d64c18ea0864312d41e281d3002e02dc29f850d0ad60c843bc89492096414416987610e6216fc57c458b9d6e3a943a391c72d710c8628685830d9a2b744a483208a7f188483b9753209112d605589fc878b02ac4fc424fae4e0596a4f8eaa815702dc0e9809d0156021c249955d014e48bc0b283c5228a093a1e2c1650156124c917809d03a6021c053955d016e198c25a824fa0f23e7c7e790c520cd059605594e502b2124c917809d03a6021c053955d016e1284041862102ca2ccc8a28a4b049e14342b586e5078a41147cb84f38982162a1e2c50d0c42128404184552b3a58ec45389e0849f020c8318fcb128641220b2c09d03a602ac04380a729ca0564249922f2aba02dc33184b52a6a484c48a8164815702dc0e98017049e02ac78990792e423e7c09192df2b8e54a2055c53f049e074c00b8043016e020c33186210cde0a3c5998d052b8e43445b5923f0246016cb7184cb0d1a02ac279850d0ad61b941e287568dcb1884817870b165a40ea279d03320fa3e6c16484f2815718847878f0b17b63c5c0558b2c8cdf074c00b8043016e198c499824f0a7e2cd445c8a968a7f074c00b8663091214fc1a4c18b0691122614392ed0086122229fc24f0a7e18840e9801725da02dc041848110f652dc2b5850d05a2120cb9188a72b3a3e5a240c48120c514fe0e98017050e4bb402186631e16) (q (ReplayFast.packedGroup 6 0x1aa410d83fc80cf147436596d90232019c1a4842303d2436c2b4857b0ac241d426a844286931b2c1a64347af921294156856912350cfe019971901162054456906d203238a48248e2502ee09362bb827112921aa4126972c854700d4048801900a611bc23989cb1f4a4154477901a84c315dc244420b84aa0b3c4814103a4b2427492c8255103a0b3c40891b11f15014e03580530031033e861959480a7024400b866300a6040c2bb831304ba082c021828705a648ac92d820f25da0a8c43e80cf20fe18b43628633150a0d3ca22833f075200a401087ed2812223c50b84dd170e139a081c053002e198c189825d0206082eada840704c1040e02182d325da0a8c83780cf85a6496c021887d050e0d2436285e280a7005c331863706260974143804305a6496c20382610d7d00660818035012200640298ead02ee3ac43658e9b0076509c40a88ad1d6612444d7875f2b4e3abc69e848a80a700d40488087002e1284331805302ee15dc067803b284e2054421820b0d960a5403e8c6f2db25a64087827f03c207a4262819908465c441a7818f05ae5234517420b841600ec2bb817720fe12444d783d905e31244b7a864b135d082e362907e819f15dc0bb808720361b2c14a969900fa31bcb6c810f04fe42f421e819b11ca20ca05dc6c5135d014e01a8091010e005c331901720de1b2c14a807d18de5b64b4c827f2b6e043c01d84a11caa39647f68fa90112033c40790cb02a5006608180350122005c25080830c420bc41a381770aee3bd474d803b286e0b3c461880f102a34ec69b8eb72196269442188ad2a763abc2be84b7018e3a943b489492e5a4c4c23d85110a1e12fc2ca86d7017613f40f081e90342109c43c820b00a6006225bc577098a04b4745811526cd0d1e0818ead05e3188431b80350122021c00b84a10cc60bc40bb85771dea0d1c365829513aa5a6403e8c6f021e09fc26290bd284e205442181e103325c440c787431ef109fe36584ad052a0c4c12e827e887b15dc0bb8087217a509c40a884303c20664b888fb8868f00d404886210cc6128400b82f1203650dc461880f134a420c83b82f38d9a5b6a178c31304ba18dc0439017286e203c40a90cb108641bc365829513aa12b4b4c807d18de15a408789cd02a609fe02093c105e64c2c37c4153810e3f24b88819907ee49ac052413b9f9a4eac83240cf82de128440790cb2a7620544218813105a431c01d819b0172506c9a080a503be04ec62f80cf00a6145c177839b1001040eadb85d7006a024400b84a10cc6040c1a3804105e20174a9792db105e043c13f90711f9e054c2bb819b0a2626c213fc6210b12405c77a8fb8820700d42eb80170cc604d41a382f100ba51fc8e9827f2e06040c2e791af025e1b7437580730776523c0c586cd0b121dcc81090170ec22baa13fc5d70cc600d404882f12a5e474c03e827f214e163437886dd09925bc421e8f9f035e41c221ec5890d1e25347c443479d36162475942f1aa46175c01a846d1341024601a8087002e050421e8ff7012256947fc4091802e10f401a82f11fee1b2c04381410512371c0358091062628fc250862105a6083c25b8fe70d220b447fe8255068e0ba45df9665144e102494544b780924b9c7f3859305a2505a178c091006a021c0a0801705e1101e1438407296d0bc61898a3f1b8e0bc474c443d806a021c0a08017087a4bb44ff443d802e2a9a048c035010e005c048806b025a3dfc08b84c51fe60554208c4c1032e2c0a1eac06b144d02460488035010e050400b86631d3209847fb4091806a021c0a080171d324bb45534035806a024436292ba8157147c2909509285d024604880ab1e1a128408c857709123b7c01a853f1aca12446b1806b0c5a5bd42d185a72bca5f1c50240d18aee046402684c102e6587c29a8423114e22ac865880b01465ba411040ab806a024400b809d014e12dc88f8feb098a01ac09684951efe045c2608f7f1fc61b14b7a89af0e2a0dd41ea8fe6806b0244035801701563fac096803512ae41c4a4684c5142500d600b809100d602ac7f5812d223e00d408c80d1098a284c2608f8905aa28341668f9081a3024401a8119002e01ac0558feb025a447c80b82d5141a0b3482340358c42005c04880ab0942020c04e80a7006a005c7f340359fd61314035812d223e00d43b48f7f022e13040688b2f0a1a1de436693f11fe902ae78980ab1e1a02442508d63096e04642bb84891aca3b7c20882890d96130c2048f0d0aee046400b806b025a2f6c10684c516562c9c9ee86910879130e4fb8090896f005c77540ab9e260244786814100d6281425081190aee122476f8d651ac6104436580ab002e3c040bc93dd1e1e14746cf84b70afa12f40cc856109aa0a04033839708861cdcb4185ae897b4edc97c44b78bf63c0478b87790d2210b459e94d519b112260b089b888ef109c126c4bf097a165412640ab81223c340a08577023201ac00b812d1e263bc45ed820d1da6131405593dd164e10f678b857d1e1d104629f809088130124169820f245620bc88c968c880f1b2cb6c82f084c34bb4143804304c1035679790508123024488f80d51cfa358c6b282f1850e0124169820f05e24464b0a88c48123035400b86631fd602443658e7d1ac63594020829521ca0fd4256805b09960bce9e08c6f0082) (ReplayFast.packedGroup 6 0x29c051815f1e264074664907e82bf52ac0288ef1001a3c42051c01900a6009c05384a102be38d47898e37203a207c40780a32196431c83c918f20b6419c9dd8fce82bf52ac4cf8f0100a31a4c17584a12a26205c40788db219619c4061918f00a216ec8e98e14814f39f457d8e9a804f014c00c8027014e02ae9b68ea0814f0064818802700a6006425085771d4240dca72862102b206247dd821d2055009e00c903100323be401380190cc60274118849100321284803803b284e203c31690cb218e416c7dd80a3138a40ca051c8151086203c44e81770aee068c46393e2804f006481880191df20064053801900a615dc051804902ee37bc04180bf1d4237cc81b820f122e20bc01087e9205640bc02d86a913564f544b785930d221a3c81981992076009c81a40a38032028c053d0371f76188477a40a38aee00640298def1d4237cc81b90070c421624a1b9035101e028c4d2805520664eec81740a3a00e50dc40788972196230c81d8589206a00ec6f981771bde128411f93a9078a066428e93bb0afa40bc05185612056133c33389aa80a7006400b809d00a6057c0538fe51dd6371c6e1932d103a20ac11b82271efe11cc08b82b31fee20247d886bd0ca63f8c16c80aa844f08dc00c8663013a08c411b801702be00647f2932d104621840298eeb09260bac6e18dc700d6198c04e8fe3138209b43718327144e3fdc2ee82dd0e46194c7fe822708cd08de00b815f00323f94996881d2342014c04e80a71ff25f047f3415f823200642398277046e4cb4410884304f60b4c17282cb02be41bcb7989ea82bf2424823815f1f910b2e13d827705a60b9411b932d1042210c08c804d00d6005c250857709121bec16589091f810b4e11b932d1042210c08c8809202e1bec806427b846e4cb4411886104f60bac151d0712f7e411a13dc27b046e4cb44108843023209dc249804d00d6005c250857709121bec15182cb825a13142bb8f9102e64f9c260966901aa2c9a151d1411f8109ee11b81191012407480b899f201908de13b8473003240d411b943b0ad21af400c8df31bde046402684a1206212247dd87131f1a4f9c1a09032846f006413b90372426046400c84a1200e40c42bb84891f7640ac0bc854127ba12f411b90df206509de029806b00323c3477c89fd2a020986789824d933e3c02068c18b0951014e0298019002e00cc2398ab72a023fda029c4730032014c0689429101e432ca80932d20690346a80906e80a711cc00c805301a20244498903481a30344019804d10b241c4843820b8862019a068c019002e40c481d85dd00cd024636396da80a700cc02684a100a6216483888f720f1014e81888f7206500d60b791b103462054421954c8033006402980d12b6e3aca00cc019006a014c06886210d1e254c75640198122014c00c80d11d62569475940918c42082c02980d11d5a0344029803501223bd4749420b80320b4c3108017006a024402980d104165b44262812d010e065cbaa8aff09fa2d9a105c0492d9e082ca16828925ce164c75282d1011a205c46786450ed23ab2105c20f009220bc169911910d6019408182891a8a09ea081c04905a65b5420440d188e603440488119006a00cc0268019042e12847168e3120de05dc2bb942900ce12f440788130342067c865880b24b201bc176827681a300d400c828900660134048801709421b2c06881031f92036c4f34103806a1284048801905121b2c0688e23020641b470f81190066005c237906108120554044880f102a432c421925905d22efc9758487068d040e01a809109420cfa068d42900ce203c21190cb2cf5019e08c857710d9006606880670032082ca90862d05ae124436296f50cba14e438a938481b7021c0bb80da81a31284048801900ce00d41308017067e0344126848b0205098608c8e2304c236ca126c09d20923f2c836901907321d6a081c11920e209847e740d1806a005c76c809100320464019804d09425c649d4808904aa066c0d0819f102a0bb47dc8fc91b5a36c47e088ad0aee21b44a486a908ee5cb2033c103002e019c0488019006a12840aa82a304164f74a90862d05ae124436297c91f3641e4836901901a218b42489432820700640488035002e019c0aa86cb098a014c0968119010e065c5848b030206093428e82f12f31093603380350032005c0aa86cb00a604b40488119010e065c584810327ba0b2c83c4103806a005c0aa8053025a024400c8119098a021c0cb8b030942198c081866909ea13ec2718b0d160e2c2c58287d90aa2226a033c091003200d425080670416548431682d709221b14b7a865d2bba458c19f847329da41da105c0910032046401a8033009a1284b8c820b01160bb4177880f1026205423990cb101622b48378e2d1c62406c82587dd2a7609340374067806a006436580910942019c19f82cb0a3a0bc219fc8f70d864f72165d6f50b46169cbb286cb1c5657941784067867e00d400c8091023200cc02680170942407471a9071209a3fb4a1488f708de0b2c9d48813102a41e483382550332202c42182e900de09a4033433f806a006405f8091023200cc02684a12e32022c12a8817101e204c40a846f05d20bb417788872196202c42195a925f254ec03781991b5e09a419f95e123e20efc0ac8067202a418482285770ed2)))) (q (q (ReplayFast.packedGroup 6 0x434c28e83bf05d23a943b483eb07f63adc211857d0f1618bc91a414182ee15dc002804d023200cc237942900ce385480a8e1910262054405884300de07841d1826b0342067c40388df208a26ac21686a4823746f4025801b2676170c08c803300de07841348daf0c3659fc041d27b23ce2a8200cc00500323ad4237906880a742042398eb48033001400c94371d3e50a48124019800a1f4483980051366205445688431026202c40b8887101e15dc9a1801909fa4ef40cc901f1d6a413c83d8037009a01bc3b4811b0d510066b96904e802f05dc2bb8115236213040388815108622b40f481e113ba4fbc29a839b06a206848cb400f833620d442089cc801b05dc863803b033645d42f281e52eb60892002c005001a005c7f9400d801a014c9b68017003200140298fe51ff2003c00694e5002e06440ac94f10926001425080830c423fc422a8f7f0982507c7f397c1119a22b44ee8ff50ad242ec4e24053800a014c00b8e98801b001404e8141001e006400b8663041e057c31682db227a2c8c9d1976d001a0c441c9837f043a027433180170032014c002800f0282057c89e800d044e0b6c2628e791d0e1bbc2608a72844f44f410782db0c5a2c8c188837f07265db49d18e97043b010c998415f802e001400780191efe2b34775400f801e01149b5815e83ab5394022914500ba179a0afc00f02be001402980170942020c74c94e50312484c7d885131ff23f9c7f1963b08fa11547fb91451fe106c602e89e8801f001404e81410032198c1188017000a057c0d88fb11dd6144c377816b011a203c0078ff88363005c002815f0282083c024882f00963bac25080830dde43d440e88231022468443088db011a022c0c08fed001206c4310930882bf005c00280191fc902aeacd8b232ac9014628e80512799029e2be844e814702fc6cf831107221b52028c2ad091d001600b8053000a014405380ab02be045417580190cc6027410e94f12a02028c5a5415fa6da3a2a055c0a700a2014c00c80aa814f029c1758051000a014c00c80170cc602740af811503aa0874a789525057a028c8388b4b20c21a4c0489493086241d210ec1150cc6028c75641d5822a0bac028800500a6006400b8663013a05eca72815901462a3c836417b9d5a0004757415f814e0bac028800500a6005c2508e8b1f3e3e64a7895250c421a4c5b08f97057a524c17c84311f3602447d140a7803240dc00c8051000a014c75095251f1a40c42bb902b0a820b64803405182be029c7868051000a005c1068f99151e41b47cc82eb29da41d4218869902f6411a0afc0a7003240c2053c051092215dc053815f022a000411383c71e1e27ec76f415f814e014424880051da607547cd862d091e14747bc819b18b620d440e40a78aee0144248800500323be47c6948b0a161732028c15f000a01447868f991c4238744ca907080a3057c00280530032029c10e822700a23c4a113c0391052203c40990cb105a1ccc87a405180a2093210ecf9f00a23b4a0afc0191df240c400c80051f1a05bc01c903701122054456857713ba40aa051c4c1098a2a2c0068a12800313040b9811527ce000408a9004804f04548ac9668801b5c0c188838d06fa04ba002c017004e003400287130146411c7e48c291531028e00680050e26009c1758053002e15dc614936d1d4a3a4c2149516800b003400c8663013a08c40138005014624ec78640a3aa020032002c00d0032198c04e8231004e00342bb849105d6198c051804102be001463b8f0b23a651fc31684530c9a5f24a768226800b15dc006802702ee075410e8005155633241f3843a800b05dc02082eb0cc60174a97882f29da00147dc86f72041001625082c1199200147e6421da0ee332480c415f8146009c006857709220bac04e815f046e5f8478590f5104222dc31682511e1e53b42478f170a3a0872128c1a32b7108de00c8027001a15dc051815f02ee075411b84910c5a123c28e8251101e0e14a8942518942432c863918f20b63f1a0eac1770aee068c2fc93e303aa208442193d0846f40648318cc50875057e175947f10d6133c0af8d6303aa3c3ca7693bb044f3c5c10ecedf086255220eac4a1034621c42fc415fa8fe133ca1d805d00820bac89a815f209206d62a590fe82bf05dc21482c5130a544c40b881510c2210c3a440a3804e00340298e7d1d365404424400d804e014c25080a3001a3acca72815903123f3c82690710336144c2bb883e801b028c029815f001a336c756400d82be028c0138053202e3ab4006906f228a411c350906082bf028c01380530aee267c0af8cdb1d49057e4cf869305d63a94a7281891f8240340cd85132a920034412867f20961b1c49f40a3804e014c00c8017014641c40af80491e1a0bac250869305921db452181d50b2609a406185bb0bbe41bc30b86190d8e03ec92e415fa0e23c3417584a10d2652ac3b68a4303aa030c0af85df203600ec0da415f82be3c320eac8d511ba236c408886328ba0754046415f8bae290c134876d0b2652ac17580c709420b9c0af80c30b76094430b861904f21b1ca8e867f089e30ea0afc2eb11ba218c15140a3804e098400c8053004e028c05380490aee014410782eb11ea4134a898429101e55248658fcf21ea012c417405185920142053c4b51cf9028e01380530032) (ReplayFast.packedGroup 6 0x483c81d844f0ec21c843bc86e9200e04d42cb8cd28277471c9f740b787c225da006c00f001a3be2007c00d001e02dca9a8f0c816f003c00680b72a6a3c4a05bc00f04ba003405b411b8d36341cab68d08816f54d405b40db9f123e7400b8fa2816f00146b28f150d7202dc020805b166a4bb48e9947f00ba4c2c04485c925b60a44b6d811f05f646dc3268a4708b102de0028f15289a3b4c2bb80b71de1022677881351e22005c78b405b80b60502041c197174100ae34d85b2801f0034002800f20e64adc786400f801e3fac26292b7005501ee2608f9a805704b40028fa100f65caa00bc69b1301003e0068d631cfa003c78793dd02f23c02007c00f000a3c5435c8d65140a27f499d91bd0b8659fc26a80230036567c24391710502020c30d400f9cfa046409684c517b6284a006c00d206e00340448017005609740079071029e0f4c833402b81b6005e044819b02ba04dc0068087000a027400b825d210a04ec0154089801a022408d825d001e41c483f9523029f41fc71b86b925da51fc2548135095a133c243913520f213542a8857d0d0e554417f8f83291d046e04480db801a54847594089801a001400b825d210a41c47e78177289a5144833805509360a5463786cb2d32021c80e814100762a8cb884017801a003c11c86cb001a170c99d91bd1c6e41c475984cf0046012c2bb8177285204640198813102a202c450884300de046c134948d0e5e186a007c0052109003600b8089001a097406d800f206215dc289892c801f5134007413b80b6063c0a9400f8d72066c0ae8087013a00ac007813b202e2194830413b8aee0f4c289801392924112007c19b00ba12b42b4800f021e045403e92db1f323e241348f9d0b2e004a007c19b02ba003c0a781028057050414a807d031e00ac51040db801a097404480171f7651347dc9437059e00ec35c808701b63f242bb82591f96057c0d08141026a04ec2cb8ad9262615f43b08fd283433f247bc818f033f13143a1415f859e51442568fcd0afa165c1d38fd2801b022400b819f001a3a840af857720610036044944d0112005c0cf819b03c256840d0800d08663ab20f0c1e11d560f4c75641e18066057c9d5857720c100360cd815d03423a6c7568eb100760b3ca1b85770a2620d4a77871f102e203c420800c8343057c2bb8b3e833f3eec749846f1f8e11ccad08fcc82df1ad42c2415f82ba046401996c7139900363b08767109e0032044c017000a3f440cd80891f4210cc8394089800a022475a9073000a15dc1e9800f20d2043c02e92da8113057400281190066022440a8843139a15dc8394153850e2884015807c80330014761908f1fbe04642bb800e802f057c00b81e10032067c0af90bd002e04dc043903102aa3e640448035101e41b4865851d02a604d436981971469054e35c9451052a31bc03e90610936054a00bc01902be005c0bb85770032057c85e9427102a096442188ad02de3e343859033022a14d49f781e90ebe40ec21186b50f1615f43fd416f8032067c0af90bd284e096426281770aee021c0b784c1032e28ba0b7c6b91f123e6c167851d02de04d47ce859715b22b9c2be869b1f4505be0439451052a3e5c63789752e21057e00c80051f4205bc8d88035102a41ec45690731f4215dc26093ef098a057c561419f803206840cf801703c351348184017842e005ca268f8c834300640cf81a120623ab459f95a114a506860cf812d098a07847c681a11d15078608a821c834342f4a1388151086204c40584c502ee15dc026811908de01bc0f0847304d236bc10e8da303423e7210ec177010e10420d0cf891f2e0b3c97a967f0b260e9c7d1419f825a00147d0807b02de46c401a881520f622b426290730aee130459393ef02bf15f48444103a2b6023203dc9c3022a3a4200cc0190206057c0cf9031033e37cc020825d017e15dc0bb902b0fd22524a8984750a16143440b880f102a40cc44390cb10860fac81d857d0f164d1c2b1810b033207140f080a104fa043c025807a833f0974203405b8d720a1c86895c721e2016c02c8127090e5b7a0afc103003209740af9031200e3c1c2bb8177033e40d42cb86a92055067e0bb8577286e20544568843101e227440b88871bda37c405f80050bae5144817825120661474815894913561aa41f5972d0a221a942ca876b11c1057e0af8141026a1ae4901877f202e41bc369943715ce203c34d889d20ea176c83685730346127c2a4846d099e51fc830415f82821ae4b8c863129461ae402082f72206480c0af858f004247dc1e4833282bf544c407804128fe4c2c02e9343095a09a441785510412214485f901882831ae414a90e7228e19ac9e04103803209740028103080e40e2081c019000a40e4839901f1c76021c2bb817704fe42042cb86a9209d006600c8ea1206205dc03393dd08e640cc81a80910dd1006600c944d000a3ad408184732101040e14480051c7611bc0819068803300644fc80190aee05dc0a08eb10e3e1aa4752414182ee15dc05f8005009a0464019942927ba205c409881508e641dc443880b108638b480d8e310a3a01bc0f082cf04e209ac0d0819f100e237c82589ab07d61a9200cc0192b4208cc2eb86b9017e05dc0a08e9b1d5600ec1679437093601544b78817101e205411f8199110e432c4218eaf2bc2)) (q (ReplayFast.packedGroup 6 0xed43fb83ed062649c4381878705ce13e2010c00d006a008404f923b0256124c30585eb01c9076e237906a82e311cc84140e58ef2124c33f811900d644b45088abd01ca534494582df209a41443b0869f15721ac40bd412b801a027c1898021247619fc0958ab50af615dc83a412b8ef22af40af860b09462ae42378bdf07ba003c8354021813e0034189802109260944010812b013e00340b8867f0ef208fa0b8c493043904ae24984a7013e041c00683130926483c227867f0be2182caa888771576066c2778a450aa62aca083c49324da474ca3f84a90a9619ccbe34021813e00d4006831303b605c401081072476113a083c2590cfe089433f8569140a263cb67808d102a210c0f484fd0a0e13c45588abb23ce2aca010c171090e121404f8035001a0c4c0208021089e03bc35a878b0afa4d1c91b812b0d06041c8c58bef244e03da010c171013e003412c867f02be003404f8171006a096433f83131b3e00843c3924a80430104107802104ba2aec39388270a4a21a212ec4ef09f62acc8c58ab084b3121435a878b0afa4d1c56b923502164c8a0b8c09f001a0c4c0b88251a41e113a0b8c09f001a087433f8170849b445cad180f6843b1ad42be833683b70c4c0ed878705ce48ec33f97ae83b70c4c0ed821d1d4a10a491d8779089e08fe55e83dd1d6d089655a857b0aee3afa10ec4850626474ca3f805d2eba1cac2e584d52a960e5c4398d9f032648ec33f929683b70c4c907867f089e05c6305815f83263ba4516409f813e057c83c800d02e2124c01a821d21e201ac189829d026a4cac4288a6282bf00d404f811900d600342b981a32b524f744108159108611bc0f3842908e641140af904a82e300340b890490852027c83680671e1d05c604f800d023215cc0d195a9103a2084408884303ce10a482692f71e01027e11f809f02e2089483c800d03b641c2112c171209a0034838857711ce41e20b8c00d06260b9c3c38225209210a47878175011a205c40a8887108641b42bb876902e22524a8a83fb0a160664a9842258ae6068c12680a5044a411a126cf0d128a3c02112c175011a4564465409f806a089404f423f8926053a04fc09f1d660034113907120f2076e0ed8987014a3c6a04fc035013e0896249821d85b2083c904860d0312107204fc00d013e089410e823f2a260964757423f9cfe251473d422586261fa41638e7a843b3ab404fc0350092003404e821d0aee089c47a809f047e0564107802129c60894a898817102a096444388ad20921ab421487690a1654c41fd423f843a089c04f8035013a08fa04fc00d013e089211fc20f00920084a719137090a053a11bd51304b2412210ec23702b200d4006822711ea0874786808d041e203c46c90cb00964eb48364237806a0124bc580350092003404e8227043a02fc501949b20de1ac414796d9041e236401094e3259a0f24ac54227ac1a51fa0b8c31308521da40bc8b6516e610045b4400f8d62003a04fc17705925edc0468631101e09648658171013e066c1e98c43044e41aa04fcfc71fa6015404f417182ee05c41e99062844f002c04f42259e1e076c785414f829e129a007c5c309524cec00784ac843b3c341648fc9067641820b8c09d073225bc7e341458ede22a433640b7949a29041928a44806b05c405b8493006a3e642bb81451d16046410e8f97093612243058f78843b11cc3188f9d0d6217d20b8c0b7001a00d47cd85730346051474581192b52208442181e708523e420a2c5f129e22d8205bc0b7006a00347cf8ed3059213141068f99011a15dcbdb880f1f461ad42be878b02e23e5c0a2812d2ee63a2a0a2c2c9094a514456b8f9d03321a7408184fd043902de01a800d1f3e3b4c7cd82c9041a3e6412c808c814b0964a894035828a15dc08a83c7016e124c05280350c163f3a0a2c0a520e102de0528035001a41c42bb8115078e13040b98005098a3c4c7e78829102a210cb3486f3028a421a052c035022a13140528493044a04b4b958ead14a63ab4239906f0d6202da112c493098a00d400683130be253c4907844f1696130433f8ab0814b131401a8115001a0834052812d14262f6c26089651d5a2054239884320de536c0489074814b08342628035022a0034052857709820f1c112818f1dbe2e84bdb857d1fa5089608a857709820784002860b043a1a7c82881458a3a15f43c58ba10ac633b40a289131965087656184a3158d029608a8f0d0072259440b880f102a2184865884329b641d42be878b014a41840b8c6310cc902963c5857d0d6a0b24a2884a520de12e4243869d033248e490f82e90ebe47b40524035806a41c40009078806b003401a817082f711cc82c417182f604540b8906d0aee05cc113417180024f740b89046806b003401a8115098a53942f894f1043a284c2608b4a843b1314b8d822520da130410e4225822a00041129060806b003408a820d006a41b42bb8227898207848244035800200d47864225813a068c2688a491076285210ec313209210a44b88ab083c310a440141a1890e027e35a857d0f1648e404f84b882df001478a415f8c72227a0a9cb13161e139458841418d7251fc43584a9261612b426a8551090e0a4417d8686801f121cb57400d801e40c40078005001a124c81c814124da053e0b784a8828317c481a90370926) (q (ReplayFast.packedGroup 6 0x13044f1415380023c3435c8d6302422cd478992ed2d0202220a7c14f13761b7c99e414f8cb2170c35892f521c6184a0a2c11f1669048635c812082731b7c376858302571dec4a0411f8d624a72088c57f28f206ea06ac6b9001e12a4b4084872d6500368e7925e80030014000800d1ff5014e93c8fb0801b0004318800d01aa1244306805302223fda06ac001001a18c40298ff701aa124c3068111944e041e35885c308ca1a0ca4e855681ab00040298ff70d623fe40068e991dd603547f292f7101e432c51392ff001e0ba49bd8ff481ab0004006805301aa3fda029c00113fe00360008631001a1aac24895b71fca4db477580531fee50eca2895b51fe23f8c24d8055103e203c865889721a60ba431d86850c2a16ec8ca8ff480a700040068dc30922175c08395b70c1a1aac7f98aa70a16370c6e3947f0cb2129425985690a964294a4584d91efe0e041c680411181003600086311ff2014c7f2811f1fee003435894511dd63fc424d805502223f8c40f8817101e22cc865889721a60ba434286870b761dfc1b184ef09a213a47fa87451ffa44fc34f87c88223000408f8ff728a23fc402a849b00a63f940068eeb0dde1ac47f98ff90c62044440b880f110e432c44b90d305d247643428fe7077e16ec0c0876907f60d8c18e84e91335047e00080531fca3fcc7fc869d023e124ca72860d02b2484c7f3850b28ee1da4b2988cd115a266208fc00100a63f947758ff91fe61bbc088869d1fce06044cd84f5132d044626b808c80a7000435c82f72406014c7fb90e7095a0a54335807d069a1f84a6a4053800254d47758ff9289a3f8c35c8ff30bae04d402985db1fea15ac2868110820f18c435594a314510356ad08a26813f124c083814e80a73fdc00b8ffc80a31d8434d863e806b13047bf40198d724a3a006c5f11fed000600c800d000a00d4028800100a61af471d8e390681014e002805280a300349b68001806a00340008019000a56dc13b8fd11e2a40e4839819b106a2104433809e806b006406a800100a23fac00280351fa240e483d895f209d03be0a984fd0a0e2f82072c4910c4e123c35595870a4616149f487d30eb90356000801901aa00140958fa1000a078446984791d79035606a803f26d6003206ac001031a0064000800501aa539409680e502b63e82072c2591f41035600c8001098a060c00282251f41028e330848e8003028c00687130146006400689a70001029e1288fa0814b11bc75a40a3801a12444fd8050813f53b4844405180320034002805102de41cc83d80a52b6e0b1481c4001800a41cc83d80011f41014600c81de8043205442184fd03d10066867800d800a0034010801903be09848428577028a04aa00cc0190926039402281890272014400c80e5008a062409c80a7001a027c2148021000a027410e80d5039e142c0778ec70146426a077c005128a1ab476188b1108e1bea072c021000a3e840108005210a027c0068021000a00b483940d5800a3af4051908e814f003404f842900320084189800529ca06247d08115098a078412889191561027e0028021209d0066010800d0626027c06a80e5131e3ba40c9826103be15dc052842914660064053815e81ab003404f8021000a03940ef842901aa42540338ec681ab0034010809f01ca077c21480050fa2263c046881510860354077857b0aee426475e847304e103be3e8808d102a210c40b888703d23ecc08c8199046e3af206ac005043a07a47d9811903463b0a051c1190ae6068cad493b503cd027e0518021001a05bc4c781df02ea10a404f850302ea023440a8843000a19b47e8409f811a20544218005013d028e010800d06260014051811f0a3a035402080bf1e2a263c3e881b1212a39cc738904d0aee544c2148817102a221c42183eb24a6427c0cc857d2bc215841df8d9f079a0fec1fc875f06be03dc2578a9511b2084c10782ab042a409c1f2843f17d603bc96193928363001478a898f0a3a023440b8815110e210c0ef8429047e06640e281bf03ca25bc2b48577211647a472e88eb036108fe00295e1077e0fec3b4907283bf001482740d583be263c06a90951f5a41342bb951322b21bca06ac20d032e14dc0468817102a221c42180d5047e15dc7d58259822a097211fc429041a1bcc9298fab033208de3b496331339035682e8f950aee5edc08a80d5160d077e7968f231e1200b476b411f80420034002811f131e1f440ef8005043a023440a884324a6068c83d41df800a08dc82e411f9e5a047c79140a38042003400280a30aee043c78a898f0fa2544c40a884303d210a4827411f9e12251479340a3821e00840068313000a027411f8041017e047c0938e5d1e46397c12c905d0fa210a40468815108607a40ef821d0332028caf083c9072e084c263825f066108fe0108005032e083411f8faa84ef09dc0b081771dcd09deb868f2284e30244849426b82ee040a130c00520e5056e0b9815b1fb9097626281e11605096684a82c91e45094626281e1142508fe262822583c228ba10ec5730aee423a0f0c4c120e504ae0028fd081cb00840b7409f83be066c7e840358336068c7ef402d82f215dc08a84c103c100860068313013a00d404f8021089e1e2c2be802d04a223e456b402d8626113c2be878b0d6a00b428e840f268e489c224837f0752) (ReplayFast.packedGroup 6 0x3543b48151029e0592009c0db02720c4c077829d00020034249881b02365574262877914ca0594306801301aa1da40a781870289004e28584c10ad2054c0ac81870a5e053c45790512096233c0094153862651f40a9801b02ad05967d18e8f0ec229aa0abd72708ce05920a9c339096613648528381071a07fa077c1390626000400684931036036c08d955d098a2f7c3bc94e5007e48bc09080ef0afe03543b48151029e3e8c7ce8f790aea16720a7c7690982053a0a8c4c520424a947c440ef898a000440d848110ee129caa881a703f207bcb55810d01dd053e2e089da8273003424990f102710516260946a8273003424980011036557406d92b7026a1de4262870b1322401c81a859719e9046e06d800d0926000440d811b21e21de4189813502720a7474e86d30dfa309a09cc0011696048601f94e5269207e4936411f8b2e412a08dc00d256e40c206dd2130019035682887610aea33ac2608f908113130449a82b280cb00f426089d680bb1304296405582fa1304ba59316805705ac28988812c01005e286894880270b0c4bf400d8002004c2bf800d031612b2006c08900ba01540098001001a1a3435a86b113f200ac35886b50afe3ac406a8eb6801b022402e80550002004c0328017001a036c2d58815115a046c16480010236036c007846f20d61a7c2ba899b2089046e81d85750ec249e47dd91390e165a6c7c640db9d423adc164869f0aea2722006c0010afe47543c5800d01b6013408d85aa81b73a843f38eab059202343188665101d005e032808900ba015400080130afe036c5ef8017005716ac40a88ad0e4a0b24239908312f200aa06dc0650112017402a8001002615fc08f80db15d9047e00091d50afe0134088811b901e432c0d084aa822300ccbca92f71f75036e3c5800123aa1a9c7588ea11a721f9c74982c90d3a02342898817102a218445686310e8a23c4341921f05d20c242e4875f23a20cac1948aa90a663a6c2118269097613041f98e8b2a4e4a44a6440658026022402e805500ca3ab481882c925ee205c43080db20ea1a7c529903125fe0ba4195842b208d036e000857f001a294a032c05d13f1005e75880171d6d017600080130afe48ec08f805517be01740c5908720e215d456e405d80aa02243f48089002600042bf923b023e0154032805d01b618c40888bdf0236203c332867b024244e4b254121902a22b4090802b01aa3e8a090c4c112f6141208dc5370f8e0232088d06520d603562ba87610e62035206dc001023e2d2a02ec0310afe0174a3f91d30ffa196485d811109aa19e486489932d565922032c001253a004a02ac001002615fc35c84ac8057420c7ce92790fb5005e2ba811a8027022400b802b06ee08e4009846f02b63ab428689491d49004e0099060805700040158b3321e2121c35880cd0d0e21bc8ee802b0d62005c044800106260f6c0909681095a15a41bb849f00ca015423784d11d5a1434881813924050196755906120d600cc2868925208900ae00b9529002e02242408b4b0a1a15ac009846d0d29004e2b5850d0025005e044801700ca000200bc001002e41e483f90710a1a15ac239948b1d664b7c7cf4017802e00ac06d847320ee229483740db9d5a3a840ad8eb10d3a26ac752402b802e117400092df28fe054c8d4802b0d1a1ad4aa880db028a0b240a78f9b12f241f20a7d7211f461cc448b81351f12165c5744145a0663e343f4972281b71ad426784c520da41d47cc85710e62249c5648adf1f9213f4251860d2b22286a015d47f2352133c22e815300024b7c25492ab095a5a6424380cd17be55442b4868710de15740ab92e30289005e00086b92d0212b4b4c802b002e3acc83f9071210e4b7c02e90d52aa21cc4262948d026a33dc2f78cf2805700040268473006641dc837908308ae5c847e68f9d017e06140a896fb04ce07d449740178d720004b408313031a00ac7588eb7289a04d400b8e9a8057000435c84ad0ad2567c243831307b65a0443592df00ba51fc8e990d52aa2033426284cf2352172409a868701b621bc2ae944109825a140a2802b029d0636756906f0f0a41d4aa881350da61cc4891412ba0f22564838406593761bb436f933b18e246f403286590b861ac40c6925f090e5acc8b8812a831b1ac42c196b3090e12a208dc7610e62046a0adceaf0ad63ab20a9c00113de41ba0a7d0771f3a249c7e64145a0fa3e8c4938fd28113000404481451e16126c04e97e100023c3c2688a05166a2ccc87886b11e2e121c0668f0d0aea1a14343850d027316ec3bf889906c502260448ef91e26000478681390afe053c35885c324be121c8e786831e2e1e4434f85750ec234243b9870d0e2a184a0a7c57f1e1a27f478892df247613145ed8f172aa24d5209cc0891df20004787813902a651440a741539e2652ac786856b13fa313c09a92df1da62f6c0ad86070b063c5a09cc6591ac6000411389fd0d6246f42e189bb0c625acc032917102710356570956d15bd02260a98a0500023c3435c8f1301aa3c44044857f24763c5c34d85750ec225f2044c00101aa3c440a98e7d1e1a1ae46b28d631e260274787856b289a3bc40448c4f026a09cc2c1881b088e1e3460d8485090e513c0ad8ed3031a3b7c0d38be7234655fc5ab829e831b061489b87df040e1754342415b818e))))) (q (q (q (ReplayFast.packedGroup 6 0x949c042158102023c24b84d10ad614344078815113a5674456878f0a86188c3129339244a14c4206859b288d005e2b7801683bf1e5468041a1859206820e8c0011e89073e0008f5c838f00047ac41a580023d82099c0011e9d03f607e903100023ab49e38f5a81fb3ab409981cf034a336c78681a50426010c8fa820f020a483418180572f42184407e81c723c651849ae8591257d071e02191f5041e0414906830319b6015cbd08611047a083413e81c681fb010c02b820f005e48341748693011a547c40b8269119e01d486c8593049203f448f865128c216c20d2c1a503a2084c9068303202e015c90697a123ea0ba43498f0d1c46387c886881f04d2205c03e88cf10c2432423190d906563fcc2c9843103c241d20e8c213007e015c301920d2a4a4aecbd082a70212074403c86c722ce241436c8e0d27120b7a0d2d06f00021a4c3108663042a0ba40ef81a5001a28020d2c6210d2606940efd20d03bd08563498621202e165c13784e10c81077e0008f4d282a3b2a0d2c03f00ae0c4c906830321c104ce75681cf034a41c4316821303be04ca0bac26f0b4104ce109813320de4db480b9047241a0ba4137832910ba20440ba94611e1a05a421d41759e1a3fcc0ba843a834b540483841338d1a12b4099868d257504ce2b486990626198c10982151e42069472b8e5b212e47d4b378b330332102c09990011f521f5c08a8102842b1a349fe421380023d6a0ffc2a5005d07a608a94da83c31b1c39b861c83ab147c290917f2bd61d7c3b883fb2bca0efc92141cf9d5a073c15e87831e1a075416090170c5a077e31991f50922053424741d580020af4a928ecb058a3d520e7c98f057a549479082c71e0907160c894e4837f146c3a9848e801b075400641bb91c61f2a0d8c6cd095906ae28993e52e6d069e29b87810ada1a6464841a3830e51bc38441a1811a430c66b419b9fee10c4841418d8a1a570a0b7c94f2091059601d80ce82a3060429e40cf859e165c067808e829f5f048e386ac828b2a94880876e8283131458141398aee49a2090c1810739046e3108693239501963b4806481df018ca749449164a561c19c846a81cb5f043b4842901b62334134888507fe47ea06dc6932f8210a4b0840d580820502007c86b2cfe003c35896b30b0a121c92f404d8c621aac90882dd2946167c02640a78be244a4072917a814b1aac0c54051a51a11fc02840a1a952161a04ec26d000d0166a408c26809b1aac35191630ced00161648004805710a43b483fa801b0484a7840058d3e25ea000c02b001a000400280a1009a016405280d52072027480f881f04da11cc4099081101650ec110857f09fa41ec45d904e813b003400280a71f420354015809d0461029e05080a500b200ac0068001000a11ccb909081014e41ea06ac00d000a38e402c80a5014200cc026802b0002573c83d972108ae3e847e880d5203e573c83d96811242422206ac18505c208d412d40a5805600340008005014a0fbc78a40a58056003400291291e29028600680051d6a029406a802b001a0004002809d25be03bc02c80db203e40e44e990690076126c40f880f219602840cc94871fa2144c88d907b06b642242ba8925209d03be00080d525be0034002814e81b7000406a955d02710356006800500b23ad4262802b0922003400280d5010e3e840f0817d2e4228bc83d862d138a065206ac02b001a00149b68f14814b003400280a51d69029e2bf943a814b0004015800d013a0c8415a4059801a0982015c00d00020014015955d1f42016475a8117098a07840539213203e413caaa978880b3003400280012aba3e842498121245e41cc8348fd1218a4d6c83d402b801a000400280590ebe04e405290851d6a41cc06a903925ee205445680ef1f42036c83d913900563f4206dc00d000a15ac06d40efa5ee2054456881310160b24019800d000a05f40f08b190a6611d423f82550636473206ac05900025a043bc40a580b200340008005014a41a4236908116661de2052c005001a41cc842813900b21d7c00092df1f42029481c816f059212b42b48054814b4b7c7d081e1210a41cc05292ed2d021a3480f8b412111029694e80d480b3001400680ef02a204e408d9069014a03bc0a8813903160034002811b20d2059481c8031028a38ec000812308da42ec96e807d2d56420402c828f25860f2cb244145800a003483982c90d1a3e840f0897b21121b1c0a241658d960014006814520d1046e0c5868d001a0004002907302ca05bc96f8eb508e6420436390890aea046a0b7c18b001a001481c82c920e61a3400084c51f420784b90897b20f64224363908108e63ad43dc901f026a26320b2c005001a41cc3668ce12111055e09195c682a707847d5415181de12b20a7d069264e05162369080827300340b7411b9356413a077c001000a00342bf85691e2a41cc842907b01b714344a4904e81ab4b7c9768f151f4241cc842907b12da407a05cc6ab0e1d004e38d84b0801b433c006800126b6036c00684930002206caae801302360354077904d20f23e7c84390371f9e407405c852711062252077c00d0002557408d84c50026124c40d8187209a1de47cf90870eca051206ad2b70019004e006849321e204e4189811b001a124c000881b0ef2557426280db01de0a7400981ab0afe) (ReplayFast.packedGroup 6 0x29d401080bb1d42036c34c8eb70d1a5b6a06dc10d1d66124405d8ea11d4a0b1407e8181010e34f469c811b1d3210a42d089852a260ba440b913d110e18b474d81751d621af40a78eaf0dfe036c4e285d30ebe064c8bf94cf1771053e0868eb302363a6405d8ea101fa3a942148181130a0ba489e8e9b02ea3ac435e84910c5a123c1629513102a22b44218817110e34f469c87470ade3adcaeb81d51d25046e0868eb31d4a03f405d8ea104b629d475b811b1d5e1d1c2b687810375046e53a84911279043607e8ea50176046c75040e581ca02ec7508eb10d2e3adc08684ad0afe4af474c410d9d6e02ec7508eb10d2e198c7578781021a1b6c2b680fc821b3adc757878101763a8475886970cc6096c64c8af681cb03942c18e9901763a84758869725263a92072d6db01763a84758869702b62b7205dc0bb0362096c07292f30219039612d8d1d01c90436755849908aa096c33180e50176041c74980851d6e43e475986211d3206ac07e41079fae106c4d640bb84b603942bf97330175039612d90e901ca18240838eb31d6e1a447578eb70f02096c0318eab004a006c0728663021a134423681df0d963ac2083c0252e2a096a053c0a7094d03ce2b891c2814f1884757849d0cc6096c2b4858319323adc07e87810d2214348e1801b004a018c0868eab08aa13444ef80a681cb12447598eaf01fa124c73e858b2d0203f42498e7d1d323abc04084911d66039475593d51d490396979825a817703f40838e7d1d32096c072857d1d6e02ec75080f32f6e062c25195012f6a2bb205dc57d1d6e3a4c0ae856904b602ec453814f09323aacbd98b24829f096c7498513010a053c75986211dfe4c1cb2e8eaa829f096c0ce84910dfe053a0cec1c92bf9053eaf7825a81773a4c28996792c023acc3af84910175039674981071cfa3a640728eae820f3a4c74c80fd0a2615a40a780451fd63a940838ea0829f3a4c74c81611d1604b426284c1022a06445814107829e4dac75940f381fa3a4c74c815d062615a428980e51d5e15f475b869908625edc759862d0922123c2a580f309e259a48ab88410ebe20443cd843b1d3503ce2278cca81cb05742b4849d033a20d442088b52c264f4499982e2804339f474c80fd02ee3abc25680fd1cfa3a642b48ea508520b14a8980211071036e24885d3159d02e624981c31fae271415880b08157124c63940378f2e072401b40a7a6fe150a04fc69b289a03a409a87791a35026e12e80e92b2a094204cc41f06c9002e24a800b0c56123c2908719001618ac24a848f0a4244a4aee86bd0b890136a1a879d006f107c058400b8c5a125424782dd0b7a0ae43f781490131001e00592b7225204cc026800b0d564db401b80c704b61a2c003404d801602e40e84037806e01340e7406584e63fac099404d8016125437f8627009a123a005c00b04b900de005825d00ca09cc29b81d30e2600dc12d82390c4e125424786ab294611bc0e38a290d12041c291406580ca55740e8406581720a1a01bc09f014d002e0058feb04e60984005911f04f20d84005911f2dea1b1424a89af1fd61c541ba83ef28e2096c10981d10226131409684c11639002e16e952504b618b416e84930016011404d81591212557409981d104c210a403282510d7a174442a865d0a7209e42c9875f041200dc13682bf04462134425888510be0fec15b832680cb175c0328471038d019616e866300c9002e239800a80cb1c8c316952f015611a2005c06502660b7431683ef04a2074442a8593000f09e4136827304c20b8415f800b000d0196331804701e50036109806501ca0b34161800d04da036c130400d801a096a01ec03d04da044c9fd9266859b04cc7f5827304c20194006821301ca096c0898173059a0d8417581cf2a36097c44496b085d753f445388ab002220b462f40e581ca09e488f813281cb0194109827901ca098216ac5790862455a124c00104a10396163817901c901960e880650926061c04c82d500ca557413984930346084c09981cf0a1a09840c4c17f09e504ee239824880cb01940e8955d04e50196909827904c209f4109816700c9005623980fc801b005403580fd29ca198c00681891fd6071c130827d0266115424c9430802b53940ac9525057a124c00a935b094e15f40e8806b01fa09cc12f84c10275005603580fd29ca05642498663001a188400a81c7039e09cc0e89465245e229c978827c802b01ac07e801519b609e200ac2730aee15041304011802a0044b2142e584c21f1c4cb400f801e08862398250827704ecb58421185ea039c97990e9042202c401288be8017044c426884f0efa203462f800b044104f600a847b027900060008a8885c300044e842d98002268a16bc00111150b4e00086ba8597000435b40e9800203a215ac0011e650ab60008f6c855700047b542a380023d2214fc0011b190a460008f3a850f000479a427f80023d5a13ec0011e8109ee0008f5084f300047a5427780023b22139c0011e6d09c60008f3c84c300047a9425f80023d9212ec0011ec5096e0008e8484b300047b8425580023dba128c0011ebd09260008f46847f00047b942398002362a062c0011b11007636f801d06d6031211bc3b509d908d626089a882eb1a5c0ba4139a852205442181388463008c00d80f0844b070cbe19738843b)) (q (ReplayFast.packedGroup 6 0x4ea006c02d000a0744139800d0d8a1b0401c8027005a001c13b8829102a210c0ba846d00310036139815b02ae1ad4016857d000a14dc26084c5028a069412e8577001a020a0abc18b017709cc260815b004e00b429b814504be09442bb811527de1cc4455846d1142071c132850880ab06340d2403982b205dc05d4027805a027c01c817f004e0b2c01395b70265009e016800503a2061c13b817f04e6056c0134039805a027c0ab8273030e09dc01c817f005a00142bc87612f6e04cc36582952d3201f4637811502ba015413e82bd2e220fdc1a7415782ae00b20c3c00702f206920bfc02d000a04b4139802d0a6e13140d78144805b00b4109415b82b205f405dd4e504ed00b60ad8273005a09740e7856b0a1a02ec0ce402d84e600b40bf8260805b073c13981a3035609dc262815b005a124c31b881b04be1d841308779248e2e9c0c381fb03de331c5f1842b256e1a02016c27302b6074408a817326b222ac41680d3035609dc13082e1223e00b409941abae460b2416782d90265068e0e7856b0a1a09cc0ad81a5000e0676a418276831b1d8412f4179801a17c412e417584f607a412a415d8aee08d2013c0271051046e08d825082b7084c2608272829f097cbdb81a4828b074400281ce819b084c059c0b3028a03340e7814f02b65b6c12f40cd84ba033c00b80cd04ee00cc348942b04c1056e0ad903b0d9609520adc6cd0d8e09ea0abc00503a1053e067814f04b904e60bb8138829f1a4c06682770c42472c1304145819e033413b80170a1a00cc086c56b02a20982072c133058209e2067c0cf0349036e2378016819f540412440cd84ba02ee003800d034902ce2398016815702fc05680b12b16006c02f8359082e5d6405940038ed21884a15864300062322004c30b23ba486c18680b1035a25cc85883cf0d622402001c0030012590a053c62b091d022624e818c803356dc2398005014e07440e3800709220014a3f94ed09a6135412f85770c5a43fc52f854b089e09840c9840504f9001600284912441001600c80db02660224002810d01b602ac13b82c92272039429b827304a24c5c260869d05c9001606d8089015609dc00281a48157124c0d1400581ca022489c80db04e61304002809f8122097a044c0db04fa039406d80892aba09dc086809f25ee2054456927904be02ac0488250815701ac000409f81b6096c06d808925be071c091955d003215fc236922121765aac12880cd02ae5922044c0db034a039406d8089013e4d6c13b830525ed027e06d82728113036c13980e501b6022426082511666097c9ad800504ed022606d80e504c21a740b382c70b82096c13c84c119b6265c98b8276803315fc253808901b623b424982772b9e006400b81a504a20c4c072913905ae09f413087d505a600ec067814504b9022606d80e52b9e23b400c849304ee005c0668487062609cc97582d301d2116c13040198afe5664ae7857f01ca036c04f8277092627d4aae8019034609f4044800d015608fc82682910eca02ea044c25904fe09c415682b50111027e06d95cf0066039429b825104c21f1c0d2896b0ed2097435c814504fa475404f825e828b573c06d81a501ca05142ba85db04bd02262898088823711b40e3410d81b60692072c21301b74ffc2bf94e901b659440dc893d090a2b5c2b09323006d036e0dc858101b60e2401894e909562ce481140db83721604a7493ff2bc6036c804841f0a32159206dc58103724ffcb2a8e0929ee578ca10801b0046195494883bb01b6508401280230036196c0dc93ff1c1229d4a7480e52716136c37892ab0d8e251c622942c81cb06e42c0965501ca53a470493ff167253dc8e282030a3252eca1080250036008caf193ff0372382432a92910cb6484c1d68243054e3f5c0ca40e58372160406dd4790ac102ee2ba85a88157001c82682ab02f205fc151955d052102962cb90868043018c59294d72f42042c1aa40179d4a02940108eb504b602ac24984911cfa3acc75680171d3202ec4484017814e005c75740bb80423ad4958825a8157008475a8c7304b502960108eb50d6a3adc35c8ea11d4a10ac05287630d623ac434680a71d5e3ab42b680ab115e233c45996530be61f32055c0a71d5e008475a86b51d6e15b405287470ede23f473e8e931d16124c19640a780423ad412d965100423ad405d86b5014e3ab475b86b91d423acc12d8e992f6e02ac73e40bb814e008475a825b061602ec306849301b65d144b940db86165d1410840bba4aa14742ad874e814f008475a825b0d5618f4327874f0ab64952010c25b004239f424980a7017202ec4858eb2817703f4752825b004239f405380b91d2605b4289808501763a843b497c11192233477f88ad1d5614c4a7485771d31029e0108e7d09263a9407e80bb1d423abc06d8eb30c421a4c16391c9014e3a6206dc0211cfa036c2e280bb1d423a940108e7d22523a6c15f8eaf092603f433186bd0d823ac414e8eb70f2a09bc3b2856d0f022fc461a8939183d036e12d80211cfa44a474d8eaf09263a9405d8ea10cc62b6c74c842901b61af43608eb1053a3adc227879504de1e0460b40db9d4a096c0108e7d22523a6c249832d1d160d8456d80bb1d42540475880e5053a1a5c137895d08920ea4601402181763a84043810d1d66036c34686991d6e) (q (ReplayFast.packedGroup 6 0x14347e440a5800200547e8806506260f6c0738113000a04cc9ae83bb08824f1c00b846f1f8e2c9407481f3086e3f4a04dc00101b6014c081805f00ca0c4c1ed80e702260014099935d0776049422093c7002e145404d8fa108de3e5c59280e903e610dc7d1409b81b6014c081805f00ca000408682f525b202c4b8c971e80cb000418983db01ce044c002813326ba049404d405f8002036c0298103000a017c032809ba0f63e6c9798621000a00547e5906308aa12648368001021a02049e380170a2620c415940658002014c18983db01ce044c099935d08820194365811480cb000406d810d00a6017c00a816306260f6c073811302664d742208087278e005c0ca82070b06031414281352e3228d404d86d307ba027a02fc0010626014c1ed80e70226036c0028103021a04cc9ae93c7002e00cc00a805f017204ecb8c8169011e5a0440a8065115a045c06680cf0e8e0292099c001278e04cc00b413b8002014c3658441022b0a4c97d40cd82de033202fc0012d6e017a032c001278e005c086803320f619bc836405f80a6005402f828900c9017e08a813b06d2017a09dc00102260c4c1ed80e7278e005c9ae813388de259a02fc04908820a141de910f04ce117c126405380a61b34179805f0951014e00080db278e005c05c813300a6076a099c001278e08ca029c001021a4f1c00b8081002a04cca148fb11fe2014c2898211114e3bfc7fd413380024f1c00b8015102a22b4029973710b5014e086801500a5036e00092f301b6419a08dd0c7027a57c208bd07720fe420c912906e822b160c4ad410d80020bd40009311000251240868000822720dc000410382060002086d3c71409036e06d800080bf121c000801505ea43a4058802500be106415d4103802a084206dd3c701b503ce1c093c881d3000431080630f021a4407940e5af22000206ad4d70001033e00093c7002e11c483040cd80024f1c0bd8016818b271c51140b38066023ca1484d6814b00049e3801708e241aa00ac00125e6005204fc56b0a1a027a00ac001018a005436680b3014a039c9e3801708de527c4b38e17050249cc26540c58002005436680b3014a039c9e380172a7e0c0427580c508861acca4f40c580024f1c1f18016802b000400a80b90d964f1c12740bb8af615c47ff40b9a5e60002059c00100be06f4056401580024c7400081ad002a161425640a78922148405340a580020bf40e080b08143060404fc0331629026e841809b014a40a204dc5972041020e00084932f69019600082f50689016e00080430bd100e60028039031d00d60328035000a016c0e24065800200d402d800500ca02b400d819128f9019601a8493094e019402d8001000a005c08c8117004211bc7c04065800a04b42628065142600142a9812d09c62852039ca1914220c945054065a4da00d6002805b031e060c01a87f080b700e402ac0b9000100d602d800100aa00147d88035002e4f1c8fa81991fe63dfc7f285130dde1e2201ac00500aa137c00280551fe6001402a8035000a0904043818f00d604b40a04055810e001402a805b031e01cc032801680e70014043805b031e01540bb819f000247d40cc93c702ee15dc2f480431ef23e347c485130582539c27e810280cb05dc002806b02324ec202dc087007101560438039010e0014120818f1f32045402a8001278e4ec202ad03100023e6408a8005010e063c120805500d617a407e93ff1412010c03990732d76405c511852b145a09bc35886b5033501567cc8115000a021c0c782412761014601a8ff28073000400281971fd100b69ff84da805748040004019800214740e197410ace15f401b4015ae660002007c8e90001003662680a0800f25a4000c00f2a0209442368001001e54041284001802a097410981c70002003c3558491001a4b7cadb947f23a612940e885c90ad2001c0da8226800f003c003827702ee04cc35586270bae1244006827901ca00ec40f826f102e205443088ad1986097c907870529de14bc3af84bb0cae16d436f871d2a22136200ac015038e198c2eb800f0c6e00340678019008224ca013c2c906e1003e10980270002069400782772426003c13b9525057a53940ac8493001a0cb401385d72aba031c07482610ed200ac34e8064805700ac289827c8057191c46688ad0a6215dc0e84027834a0944007817904ed003e01380170066003c0d281d3028a14340864027804e003c006932725be046a007c027034a003c10b802b05b202ca015c239004e101c006400f804e074411c802b002e02cc237800f038d00ae13c803b02ee0b3c0478817109e233c4078239004e0204006802b038e1154016805b04ba590cb58809f039d00b6013827900760b3c0bb808f102e233c427802b038e205445680c5053e0944074809b02ca014410a825f2476073a015c00d008209e411c83f523a651fc98580e9013609a411180d512a9009e01381a5028a0de413040278aee04cc0bb81d3010e06941649513102e20544438843115a0984a7e802b2a2a1dbc0e783bf0332267413e400d8426009c00b802d001a12a424884ad0afa02ec0d24027804e0882006c273001a033435c81330072003406686ab0d6a0154249814f04ed015601c800d002e05cc08980cd0d561ad4306850b04be015416a4039805a003400b8027000a) (ReplayFast.packedGroup 6 0x26c02d8eea81370eec1d780f680b7084400d851d002a016c08a82390426003c05f81b70136096c08380c11756093c07b40c18ffe1b1ca4f409b800a15f4251816504ca1ed404d8ab8803b0074024800d02ae289200ec0f501e2030438d801d03760034512419b9e1a00147758577000a3ba40c98047146615f406d4161822a05820bfc04302fe01e20c7c057015d04f602b804103fe02ba098c0791146005a035c06b026104b6035812c827701ac09e413380d604ea03bc06b0265005e03b801680f301e400b407580ea005a03ec07d002d04a60948016824f049c00b418d8516005a0c3c297002d05fe14780168247048c00b403f807e005a020c041002d010e021801680af015c00b40db83a6036a0bdc663034d000e168800282f3235c0234161800a267205ac0bf016900de01b8794819f1c9c067415b84a6011a075c0eb046905463e7821880ef015c03b407980ae01e203ac05700e9051613a8046822f001413c410990d6386a069c415017b0ec40b1404d809a18d43aa40b5804602f41374037837e00da044c54d0aaa183c058405b80b62712042c1130401017662a95670161016e08a81db056202c2023c18700ba431c02380050336016c0a2806303660714007819902f200d4a7f81e9016a005c09c819d008a07fc860405b808e00140cd805d00b6066408a8179010a0584289808902f6126477f819f0922034c2a7848f0c3e4c1a069c05d008e016c08a8179010a144c044817b1dfe5f3c0cf4089808e00140cd827d033a0a0400b805703bd016e0d28017008e00140cd805d05020674249805502f20214289800b04460702023c05d113a06342b58047028a11bc3c7801703320692023c18d0ad6016c0ce80470a1a01740f48017006602240cf81510469011e02d819d031a143402e90c702fe05f4023817926e206640d288bd002d011e023819b0372056c120405b808e066c02e90c72aba071c0bf8179268a06640d281b30451011e0c6805d0ade016c0ce8109002e11bc0a28089033e034c022804702fe045c2a0823481a70634084801708de05140318217038a06cc02d819d03a64304069963503fd034e084801708de05140e2805b033a43040d9947d054e05640cc81190ade074c0bf8221098a04b4a328b1f115622c4416884701a6078c1e882348213016c0ce818f048600fc08441c1833e3bfc0bd405b80b60a0400b405b80ba22740d281992b7205140f481c102fe016c0cf97192e450a062378139028a09fe0cc81b281df5404077415b80c608a202ec8a700ba0674140818d02b6066c13f8a7504661d1c11a415b914e01740ce8281031a2d340bf827f101e50a400b950103d2056c2368144850301740ce880f031e090c140427f80ba0674407818f048609fc0c68281800a0a0401a427f80ba0674453827e8503066ca1482098412005a13fc19f0a1a15ac241823480bb229c005819f046a09fc0c694fd00ba066caae817e84ff001402a819b02f215dc3b7823484fb124c11140898112002c0ce4089913a431c0d981992a02056c03185370922063c1218139033629d41208233013205e4398934502d605fc044817b04e2193c8bd86ab0eea049419c81f503de244444987b1179507062868491219e48540e0849d02f502aeb448203040e040c092929101ce0184057401589221732003c015000d0006055800084f71184000402180420002026c04d0001041e0838000806f00dc000421d843a0002004c001002a0022114c015045109e64a58000844b089400040ef81de0002088c015022109de90d8000812700540494273802a2432138cf31000109be370800084cf1c040004265802a1ba2130c0150bd9097e00a85dc84bb00541b3425b935a000212cc01514a1095600a838484a3005447d424f802a241a126c95d000109261a18000848700546f74241a8c6000211fc629000108e67048000846b00548154233802a40ea113cad30001088e63980008443005438541018202000210bd7a100010856294800084274ffc0004211abd20002084c10900010826205800083d3156400041dfa37600020edcfd7000107569ae800083a34b1c00041cf8bee00020e6d1b5000107268ff8000838f2b6c00041c5a89200020e1d0a300010706aad8000837b541c00041bb802a53720dcd461000106de8f98000836b0c3c00041b3964a00020d8c01524ed06b67f48000835746b400041a5a3ea00020d1c0150d9d01860308000833f005481b419d802a3be20cdc0151fc9063e00a8df2831b00548194187802a40c20bfc0151f1905ee00a903882f300547dd417586060002054c0a9000105be185800082cb00542274163802a11420aec0150895056e00a903482af0054173414f860e00020a2c015205d050600a829a827b0054150413b802a0a6202bc057000104ce00a829c822f005480340b181620002056c0ad000102be0578000822b070c0004113835a0002086c1b30001040e0db800080c7018c00040e9942201b452e402d800200b44a540e7a53e000206dc015089e19fc0af400d802a0032067c3bb08c50336000806104ae02ba04cc0010842026405840b9872a0e3c0e640a5a512000204dc015162d019600a8fe50dde3baa02fc3df011d0056adb801480a70004a6b979128922c9419c867c802b036c00a80530206017c032809b014a)))) (q (q (ReplayFast.packedGroup 6 0x7ec0ae823f046d008e003803700420224011824d008e00143cf8493038e48240e4809502ba0cf404c819903ea00fc1da815f00b609b416e83dd254d008e00384c500462f6c5178ed313163c32011c021000a001c00e84c5006e008c8368f990ae20f7c3cf824d04a200e41d994c080730014836824d00621e7c0ea82710472017483981f5270d008e00384c5004200140118f9b02fa1d0a011c5752e4614340038037049a00843cf815d1f221d94050854701363e2200ece2b1c463594b918da2800f00dc044879f049a008402380070c6e1a7c011955d04a20574049833d07020ecc13d80a50039008eaae824d0846011c0ac81ed067a06cc058813305d207044fb40078f3e09341288039000a02140f6818503ee02b4058802300360ba407b800722424b2400a818a810b1e7c1268251007202140f881b0810b001407a8231010a448496480af05d2001c0c584910c92123a003d55d008e00143cf84ab092241e4838817b000e421201cc24d03f607d41308231015900de023803700721244074842b0306128c82680470d3e0f7457a419b9e2641e483897231f3d060e0108037000a1e7c0df818281d300e42498037004203a402b80ad0482066c0f781f301f213141168b928337008401b803901d2063c002879f156a060c55e805d0cf61eec55c40e9800a00c43cf80e9156a060c55e872900ba1edc13881f9157503a625180e903e602b405880230036040401887b500aa0eec1b740e9800a00c43cf87b501d2015439383b902db09c402e405581762af201cc037004200143cf809901ae008401b803900aa12a2062c6d114d60c9455e40bb8da21ef43d18abe80ab1c443cf8727000a00c4abd805504e21d04b7586bd01ca062c13c80bb0ec24184839846f01f902ee56a84e3159501561dd873500fa014ca4f40398f3e00dc01080890e7a1ce41dd83b909521e7c07d8dab0d7a1814253807d01ca01540dd80390036090202ac055016202bc0f7921680ab0a9c16f818c807301f405281bb02ae03140248194806f1e7c01b870d0ef212443fa40378f3e008404491670f3e00140da87c0804302243cf816d0072124c0d680370042459c2ff8776804306b401a879f092600dc05d80550426066c06b80192576035c023879f2af6008421880e88337015c0f4819b0159008601083d481771e7c05d41ad89261e7c2c280990177057c0c1403982da02243cf80390b0a02ec12f8ab482bf459ca1c8778817715d405d40398072097c0af4039835a089401c41f987760ee4074419b86da153c0cd41e980621c9c104419b831e128c0cd41e39b5612b20dfc05d10de076a0dad50f11fe02c20c1c183157e2af43d28ab48307060c57e87bf15c5060e3d387b315c105b63cf816482d302e4104818281a707bc05640a582d23c3476f816d1e01028e3bc8f7b092218b4051408981a62a0c0528a710f621e9c3d987ad14fa2a0453b8a7f22ee4c3c04440a5814a1e7c0b080bd0369034e3cf80d302a300dc04c40d3814a1e7c0a880d314e105460df8a7d094629dc24887c50f7e05420dfc491037e29c43e187bd02a329fc0a88a80837f02943cf80d381a605840dac3b30113283452a806d00f900de01b80890f2612ac32f867b0ab602c2052c79f000a0294541805d013206d4248943d07ba2a02052c0050efe029453b81bf0f5e15d453e906d0d621e0483940a5814a29fc3d68a7103fa141c50640a5814a29f4002879f01f655ec6d58a6f048a295453c821b27e640643588781203d02963d187a90f622a0453f957314e10096052802503bd076e10e81de838300cc53d41bf94ee2a0c3d587b30f4a29fc53884cd150106e6023904b0d3a413208fc11f201906de35a8006834f3c4c0c5928e834b0b2418a41a187aa11cc0e18ff6833f11bc084419d9ff606847fc419b8552123a0c6c46f208905d6021879881ff03fc18b4173808201d20b1ca1f14361e8450e4161849a058a0a7c031042e576c05640bd849a02f2099c041024601d2097c0c1076e4aca093c1c7092644bc02b818f007e02b4860810d054a0aa401787f3091d041e018820881f30104091801681930ce411f4051829e040c058403180a22e0c01880c9158e090c254849108de38d470b869304ee38e2028c0c900a22e0c1bd80570c0602b401f8041007231c456080f92a7213c450940f980ae02b4028803103de12b2064c1070192015c02086028193041c0288b8300620dec1c4835706ba032402480f7062e07e425640c9820e2e0c1bd838906ae0d74064831701ee006c02280ad0332387c6b181391b850326083955d1c3e00141bd83870266090c6b18e271bba38042b5854704da29842c18e3c80a32e0c018835700a20324bc580f500365ad405640c997060dec1c48357020e28bc07c806b01923682083ce1f0982368207cc0570c060144120803f045901461bd838906ba0d5c5c180f9025e041c6d080c900a205cc70f40c995360324509410786f60e241ae8357170603e409794c11b4103e607a80f9062e0102030c06102ea02ba078c24d088a0752060c0cd0275026e02181290055016e7c48fb9100a405a016c1270057063403a401987760c5a007c19b001e015c108400f833605840cd851d022a47ac124802b000a00d405f8211001e084c05883c9079a005400d80e7003200b48c586df1472) (ReplayFast.packedGroup 6 0x11c0028075025e298404092f71026202c037804b009e02bc08480e6810341e42b5907080eb160c01886c72d1602aa02fc0210b06004402f8a23166604ba008c423004200c402d8a750b060174036819900ca011c00281592606263c40b880f119e431c03a80111f9e4134838931907ae027a008c021000a29d4211858300ba0194018805b00da06640ac80472606205c467880f218e01d40088fc9208e145409f83d719ae02048394011804229d4211858300ba019402d8159008e4c0c40b88cf010e00447e097c100123f42008c021000a29d4211858300ba0194018805b00da06640ac8047131e4c0c40b88cf101e431c03a8815115a310c00880810242413a040c02100b629d402e84230b06019404381b680eb011c83690791f96412498c97c1077e076c83d406d800a06cc10282030162049408e80d9022e038c1b7853b043d0196089828280bb00842c1805b08460174089820507be0192035c047059241dc3a58fcc80cb008402d8a752606204c405880f00660204002810f00ca07ac0d980ad009601bc0a28b33255641fc83b906f20ca1ad42868eff21010196080805f14460edc035405f80b60084023891d006629d40408005084609a40a2831f0a56023c35a86c70316203c84090772c8641ba02ec0010042016c043822d0066011c2c18a7500620014211898f00be065440b88130406081c51288cf10c2202c081810f00c2002402e80af05d20a9c0678a2b26c228ec34686c703160e9419483c3028a335c840405d80b600cc023804b01521784037405b8042016caae8493038e01742538001000a160c7d1907d20ea3f4c8358279098a059c23784d10982015c0698b9e80bb000401081c7092655740d9819924da160c0de8fa320ea3f4c04a8805007d016e0008021000a3c3478b8f0f14ea160c0d3805b00c6090476f856b00ba077c78a405d836606640e282e90a1a011c24e862100ba24dc33a405d893a22d446a85450186133c2dd846480b73c2c2378001004201747698f0b1e1a3c5c2c180051e1e14346b2842300ae063c091813300b602b413c820704ae089c2b584d1116a056465392050bb23c0202ec00100423c2c78b8583000a3c3c78680c704f213145ed947280b7015c42b80ac80430084023405589221b0425440218002016c02a85691fce3fcc7fe8ffb0afa3fd42868021092601747fc87692f8206244668f7f115a0cb4611853080bb002c010c0011fe601547fe857d1fea14342b480211fce3bac0328949014202cc7fc875f07d2205c24886c1109e57ac3cd8593013a3f8a02dc1a10041015602a805980023ff202ac021095a3f9c36086b50d8e01547f98fe704563fe47fd8ff70ed25f040a288d1103247bc775921300ee04d402c40558d8e1ad4360875f0fc63fcc02a85ff09263bac0c0819c80ab16e491e8aa904563fe47fd8ff72f820514468881923de3bac90980772902309460d84f71831008601080399b8e041a01bc04100ae00b410a4021804200dc043803902ae371c02b80ad0086063c022c031026100e67f38021006e00e40c08087045656c201cc05701fa077c8014037806e00e4249803f012e0254014813d01b2005a01cc0311ab208247674037818e3bac014c493007e02540c8802380ae02b40c78493007e025c04a82a9028e123a010c001092212a43608ffc803f0e2c1be813a80372c840368c10800f01148604001800e000412a80470016056c383901c8003007c00d8007057a00c4030805100021c9c01481d507720912000c79f000e0af4107805d0002035c00d8007057a1e7c010945504ba48b400382bd00360084928879f189500863cf8007057a083c02e801f003644c4056805b03ea07c40f680490fd609ca00fc01b000e0af4000879f0042008c00f805d01ae058405e89288047008400d8007057a00043cf820f00ba091c05e80d68043006c00382bd0f3e008410780fb049500863cf8023003e011c0008007057a1e7c02e802100aa0c8c36840218036001c15e879f2af65b3200dc007057a00043cf820f00ba006c010823b008e248c01b40298e4e0ebc0ea4021800e0af4010922b00361e7c107805d01f600e2010c01b0f3e001c15e820f00ba00048bc80d680371e7c126801b00420ec40ae4021849a1e7c00382bd041e0184018922b075200a40b08075033e075200dc79f000e0af4107805d2262000400d8043009208ec01083b5076608bc036816280bb00940a8841b2a85016e0568001048207d40f6822d06a50086056800100621e7c0b0824103ea07b4010822d03c60d4a01cc0d70003017400382bd00b600e400091311dd500060238431000e0af402d913100721e7c04281650ef218cc00a8001029228b2042c007057a1e7c02d913101b500060ac8633002a029c0a6934d041a08f4000405d800e011c1629047000e0174023803904161bba02ec007057a016c89880390ebe015c0568199008e0194164805d0af205dc4338841240a20d4b3885310a6a142c0428db3042238aa042c03100ae02b4021818f02ea0054073802d2919017607e802520e5016e3cf805b00161de202dc255000d00e6003879f0072001415e877904aa12442ff915522c6515412080a2807300140e380a2806f02ec0624023876a0582010c0050e5205b2003c79f0042001401b824d000e131401181ed03ee)) (q (ReplayFast.packedGroup 6 0x3cac78740198926020c00c8585094d007e2498052802b003c2bb811904fe00b2001c0090d2603942e380d50d8e4bdc01388170b26218400a801f04d20ba40f081cd01fe016c2098002801f00cc0078493167e006636384a8801f11bc830804700123c3403692f7059241bc40b81c310c241cc349801f05d20712005d10700310026004800f0016540429f401b806200da001c003003501be018816880db000c0d24069806203c2000c00120f9019e001806680cb000412c405f8062098a02ec0010465016e01895da80a300c4073404d80060792024c003156900f6000906a8067000483a402f80023e8a016c00303cd00ae0009088804b00047e940218002420a00fc003065500660018326802b000c197401380024082008c0011e2d003e004800f2a022cfa007c00908de0004001800f008e124403386ef1fe23ff48f786c1102e21840088199039a0ba4193814504da3fdc0d48fe280230004001804700ce1bbc8f7880f113a3ff42398ff7038653b4b7980d51ff63fd426793ca801f000453a950102e100260009087031600249558ff88013000c004806720e10026789849301a1001e001807726562972001c003000e10a402340078012015400880070082015c00181d3015a08d400484230026005400c800f016a00bc0c7803100c2083c098807907060502007c1d30a6e003c08a81cf131e4b1200cc041031e015c01881d3027a055c05f802d00c200dc0c98ee9029e1c9c5c394cc802b0104249912d2182484c029813d00c202d406f80e101b215f40b9814107721662009c6c7020e540422640078012004400181d3008e10a40108019005600940099501209a001c780898f14fa1a4c8274013819a01dc060801f22620124107838307560edc1258703055e004c00a402b8032000c0238429005654040018011008e10a400c80090042108c22692bb005600c40ab828d031a018c10a81c480570af4134807724260b6c8268f010372017200cc0010006002402384290042108c18c8051007a017c533801902de0a9c0758a5b209a1244a76804d14da244c34b904a8033017c00181d30012011c214802100a200f421183190022175c00c807303ba07640eb8a610a5602dc2be80a9016a00ac01980ed03fd00ae00080030012011c214802100be108c18c8051007a175c00c8073054e296c0ee8a61084a004406383a100561f9402d40198002000c0e98009008e10a40108011018e040418b8019075a00ac1d0803280bf000c023842904da017c7809047027211bc0cc81b32089017e909900c8043011c34686c70d8228c401092131e02412c4c7814500bb011c97b881710c20ca417481c5293d00ce019804680b70e7c5354051808e0c7c1918a66807b293c023403394b20c9454f402b808e29a41928af28053000471f40118006011c21490470002014400880330006509c40a88ad102620b4405802b00b6074c0148047085200d4095943b0ad204641068f910982522c038803d00d214d202dc0030022002401586c700a2016c02e81c301ca16ec02f8047059200cc045881711b6074c01a8139025a06640e682e900ca3e84b90907a80cb131402386931e5601ec595405f808e000c214904680bb004403f801114a60144008846f006a5c84831405b802204640014051800600a40088ed31e1a074c262812d035d00ae008847300523c448378f9d006a0d2a014c0030022002402384290016484c01086c725750086826804700ee04d4995811f14c5004600181d30052002402a8011001a00842628011006a015c0c782170012000c211802b02de4d84363813500a22b0c56285770da501460ab96d2805700ac0018057015a063c0878569098a00440cc816f00a2055c539405197b609ac07e81528057000c0158051141a076451240518022055a015c00303a6065a010c01100ae02b40c780310006074c1b9802100a2055c015405180220032015c4c5000629bc53982210852032c5064021ae06033a008c0010006074c01a8011026e010c02b80ad031e00c4262820f00c200bc0a1814b004228bc5158221080610bc21483c110fe23cc06e8727019e00ac0e840218006074c106401180ae02b40ba826e80130994001c0010042001402d801120fa41d400180092e423e8a004c0f9000241d4002907d0ad638fc13d8fd302d600cc2378a3305c641ac25d81b303e603d450480fb09fe28ea001c0010042004471f907500b600c4211815900ba3e8c13d825920a2000c40786e72f5a408402b8133013602b406681aa800700048289075000a41f4043804700a2421c00490890d26000a028c0011c7e4144028803100c207541c0800501462274023863709220054133805f20420194036826d05be547421c843480db000483a800520fa015c05680ef0332214c83540658eb24a2a02fc63305b6123202ec00100b6008400882590097000483a80052e4641f2008c05b010e0084008804b01f2015c1208194809700840088057015a09040c7858314ea016c0438031000a108c1038123045a012c04380471466288c04088a305920072025c0210022015c02d80870b06108c1038123025202b4086818f008e00c4002831f003a039a008c0210b06016c211805d00ca004402f804b028a01d40e5404fa0ee15ac837404b8b06081c092810f006229d4036810d0066) (q (ReplayFast.packedGroup 5 0x5dc01c400d8052009400f800f00160004011800d0042371c7fa9723004d003e00281150011002e00280030481001600780090022000400f8015004a008c0028b3301225c2403e826902fe02e408390bd00de011c006800b011d001601280a5003a006c00c801f004a0004006800501f2066a00cc01f0032008c0128001003600740068005005640647dc92fd01f23e22015c01f0032008c0128001003600740068047000a10ec40b8861005603e4035402b802a1a74bc240298002000c07e81df20e5009e0838f7e8043008c00c85770042023200ec009001e000400d801d01e626d4b84814100f90076000801d020e00d200ec0090022006c396838307261ca40a0801d017215f4a3c855e803b000400f8025000a04cc006801c8037009c00d846d0211009e719801b800e000400481750036014401a809b01e5009604380238002008c0128041006900960118011000e0004004857d008a51e48f44023804600947874023800e00040048003007e43041528127004604141374025803e006400380111e1a3c4c023850d004a09e478584d110a622d40b78f1508da0fc43498f110d8e2762012c009000e003c0008011003e359406a80e5021653d426c8045020e017c36f86f100862f6c2db80250d8e061c39b967c804b007c0038f13008e3c44a2d8c4f066900868ac804c803f0154008401380860112008c001000e00240148013002200fc02240138012000400380290042004c00f8059021a026c028401f8032007c0198577009a210440880652a25008600c801f0066017401d82c1011e2054421802100b215dc026402180020174160804b01f200ba00fc003006605dc0b580590482009200cc199001100561748006801f000c10b4009800602b2003c001031d000e02b80018002000c237803c80070004a4f86c72576000400792ab07aa019c4fb8001808e002400a8007038600640008eeb05923fec00180588003001c00c80051666000200cc0d50926020c00c81c50192129c24781bd05525162003c01510d6002431b801f0042484c0308135265601dc0038a6300d25202010c021002a3fdc010800f0012001483b804f1e22143434a4021802a007c435800f0012051403680211dd600142c18f0f0ad6298402483b1018100860a2801f001218dc9098061026a01dc0038a6300d251da00fc0090c6e0084036869d0022124c9098223034605e2000c1c3002a018c004800f0002016412081b30056004408880250332188424e880f02d6046a00ac009002a210440892f7004e007c29f402780120054420881125ee211446d81d3038600640728011038a16ec04882e91e2a) (ReplayFast.packedGroup 1 0xe0024000800300260032001c0010016003402180032dae005a001c003000a1c5c006c00d0052002c000802302aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35781 : (runProg 6 (evenMask 217) (s35781,get4 s35781 0) p35781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h85 h94 h98 h103 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35781 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R Z7476 u110 110),(R u1 Z3 1)⟩,⟨(R Z825 u72 72),Z4720,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1553,Z5346,Z1553,Z1553⟩,⟨Z2674,(R (R (R Z6494 u34 34) u94 94) u98 98),Z2674,Z2674⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3596,(R (R Z7764 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1022,(R (R Z4811 u8 8) u72 72),Z1022,Z1022⟩,⟨(R (R u37 Z1888 37) u38 38),Z5521,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2850,Z6727,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z546 91),Z3874,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1184,Z4910,Z1184,Z1184⟩,⟨(R u44 (R u36 Z2240 36) 44),Z5834,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u57 Z2950 57),(R (R (R Z6982 u34 34) u94 94) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z691,Z4328,Z691,Z691⟩,⟨(R u91 Z1381 91),Z5115,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2471,Z6100,Z2471,Z2471⟩,⟨Z3219,Z7193,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3386,(R (R Z7530 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z905,(R (R Z4751 u8 8) u72 72),Z905,Z905⟩,⟨(R u91 Z1598 91),Z5403,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2703 37),(R (R (R Z6547 u34 34) u98 98) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3668,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1040,(R (R Z4836 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1974 37),Z5607,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2877,(R (R Z6819 u34 34) u98 98),Z2877,Z2877⟩⟩,⟨⟨Z596,(R (R Z3984 u8 8) u72 72),Z596,Z596⟩,⟨Z1214,Z5008,Z1214,Z1214⟩,⟨(R u101 Z2322 101),Z5863,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7024 u110 110),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z732,Z4440,Z732,Z732⟩,⟨(R u27 Z1398 27),Z5158,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2567 u34 34),(R (R Z6194 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3265,(R (R Z7255 u34 34) u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3470,(R Z7675 u110 110),(R u65 Z63 65)⟩,⟨Z929,(R (R Z4768 u8 8) u72 72),Z929,Z929⟩,⟨Z1649,Z5441,Z1649,Z1649⟩,⟨(R Z2776 u38 38),(R Z6578 u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3776,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1107,(R (R Z4868 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u44 Z2130 44),Z5718,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u104 Z2899 104),Z6875,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z643,(R (R Z4036 u8 8) u72 72),Z643,Z643⟩,⟨Z1242,Z5065,Z1242,Z1242⟩,⟨Z2401,(R Z6006 u110 110),Z2401,Z2401⟩,⟨(R Z3103 u108 108),(R (R Z7058 u34 34) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z764,Z4544,Z764,Z764⟩,⟨(R Z1468 u21 21),Z5184,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2618,(R (R Z6309 u34 34) u98 98),Z2618,Z2618⟩,⟨Z3281,(R (R (R Z7343 u34 34) u94 94) u98 98),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,(R (R (R Z7735 u34 34) u98 98) u110 110),(R u65 Z126 65)⟩,⟨(R u91 Z979 91),(R (R Z4792 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1791,Z5491,Z1791,Z1791⟩,⟨Z2805,Z6678,Z2805,Z2805⟩⟩,⟨⟨Z492,Z3827,Z492,Z492⟩,⟨Z1134,(R (R Z4887 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u44 Z2224 44),Z5789,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2934 121),(R Z6926 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z675,Z4180,Z675,Z675⟩,⟨Z1324,Z5089,Z1324,Z1324⟩,⟨(R Z2430 u103 103),(R Z6060 u94 94),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3172,(R (R Z7134 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨(R Z799 u8 8),Z4648,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1509,Z5282,Z1509,Z1509⟩,⟨Z2652,(R (R Z6364 u34 34) u98 98),Z2652,Z2652⟩,⟨Z3300,(R Z7400 u94 94),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3351,(R Z7506 u110 110),(R u1 Z7 1)⟩,⟨Z830,(R (R Z4733 u8 8) u72 72),Z830,Z830⟩,⟨(R u27 Z1566 27),Z5354,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2682,(R Z6500 u94 94),Z2682,Z2682⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3604,(R (R Z7768 u34 34) u98 98),(R (R Z269 u8 8) u38 38)⟩,⟨Z1028,(R (R Z4815 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1898 101),Z5540,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2857 u103 103),(R Z6753 u94 94),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u91 Z555 91),Z3880,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1189 85),Z4917,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2246 44),Z5848,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z2955 57),(R Z6990 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z702,Z4364,Z702,Z702⟩,⟨(R u91 Z1385 91),Z5129,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2516 121),(R (R Z6129 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3239,(R (R Z7205 u34 34) u98 98),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z7565,(R u65 Z31 65)⟩,⟨Z910,(R (R Z4755 u8 8) u72 72),Z910,Z910⟩,⟨Z1620,Z5408,Z1620,Z1620⟩,⟨(R u101 Z2732 101),(R (R Z6551 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z343,Z3743,Z343,Z343⟩,⟨(R u85 Z1072 85),(R (R Z4845 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),Z5636,(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104)⟩,⟨Z2887,(R (R Z6833 u94 94) u110 110),Z2887,Z2887⟩⟩,⟨⟨Z608,(R (R Z4000 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1224 u8 8),Z5023,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2345,Z5871,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7030,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z747,Z4468,Z747,Z747⟩,⟨(R u91 Z1421 91),Z5164,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2580,Z6226,Z2580,Z2580⟩,⟨Z3269,(R Z7280 u110 110),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R (R (R Z7692 u34 34) u94 94) u98 98),(R u65 Z69 65)⟩,⟨Z933,(R (R Z4776 u8 8) u72 72),Z933,Z933⟩,⟨(R Z1653 u94 94),Z5458,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2783,Z6594,Z2783,Z2783⟩⟩,⟨⟨Z471,Z3810,Z471,Z471⟩,⟨Z1111,(R (R Z4873 u8 8) u72 72),Z1111,Z1111⟩,⟨(R (R Z2167 u98 98) u108 108),Z5724,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2903,(R (R Z6891 u34 34) u98 98),Z2903,Z2903⟩⟩,⟨⟨Z654,(R (R Z4048 u8 8) u72 72),Z654,Z654⟩,⟨(R Z1250 u72 72),Z5072,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2407,Z6018,Z2407,Z2407⟩,⟨(R u57 Z3118 57),Z7079,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z770,Z4596,Z770,Z770⟩,⟨(R u85 Z1487 85),Z5190,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2632,(R Z6326 u110 110),Z2632,Z2632⟩,⟨Z3285,(R (R (R Z7356 u34 34) u98 98) u110 110),Z3285,Z3285⟩⟩⟩,⟨⟨⟨Z139,Z3566,(R (R Z7739 u34 34) u98 98),Z139⟩,⟨Z989,(R (R Z4796 u8 8) u72 72),Z989,Z989⟩,⟨(R (R Z1814 u100 100) u103 103),Z5496,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2815,Z6692,Z2815,Z2815⟩⟩,⟨⟨Z500,Z3837,Z500,Z500⟩,⟨Z1148,(R (R Z4891 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u44 (R u36 Z2228 36) 44),Z5799,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2938 121),(R Z6935 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z679,Z4268,Z679,Z679⟩,⟨Z1347,Z5095,Z1347,Z1347⟩,⟨Z2435,Z6068,Z2435,Z2435⟩,⟨Z3178,(R Z7159 u110 110),Z3178,Z3178⟩⟩,⟨⟨(R Z803 u8 8),Z4668,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1513,Z5314,Z1513,Z1513⟩,⟨Z2656,Z6398,Z2656,Z2656⟩,⟨Z3304,(R (R Z7438 u94 94) u110 110),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,(R Z7519 u94 94),(R u1 Z12 1)⟩,⟨(R u65 Z866 65),(R (R Z4740 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z5369,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2691,(R Z6520 u94 94),Z2691,Z2691⟩⟩,⟨⟨Z290,Z3616,(R Z7837 u110 110),Z290⟩,⟨Z1032,(R (R Z4822 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5568,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2861,Z6762,Z2861,Z2861⟩⟩,⟨⟨(R u44 Z574 44),Z3884,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1199,Z4929,Z1199,Z1199⟩,⟨(R u37 Z2284 37),Z5853,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2975 121),(R (R Z6997 u34 34) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4388,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u91 Z1390 91),Z5135,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2537,(R Z6148 u110 110),Z2537,Z2537⟩,⟨Z3251,(R (R (R Z7238 u34 34) u94 94) u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z35,Z3420,(R (R (R Z7646 u34 34) u98 98) u110 110),Z35⟩,⟨Z918,(R (R Z4760 u8 8) u72 72),Z918,Z918⟩,⟨Z1626,Z5412,Z1626,Z1626⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6555 u34 34) u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3749,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1083 85),(R (R Z4850 u8 8) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u121 Z2096 121),Z5662,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u104 Z2891 104),(R (R Z6844 u34 34) u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4015 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1228,Z5029,Z1228,Z1228⟩,⟨(R Z2353 u38 38),Z5974,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u44 Z3069 44),Z7036,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z754,Z4508,Z754,Z754⟩,⟨(R u91 Z1425 91),Z5175,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2589,(R (R Z6255 u34 34) u98 98),Z2589,Z2589⟩,⟨Z3273,(R (R Z7297 u34 34) u98 98),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,(R (R (R Z7696 u34 34) u94 94) u98 98),(R u1 Z99 1)⟩,⟨(R u27 Z945 27),(R (R Z4782 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1657,Z5474,Z1657,Z1657⟩,⟨Z2794,(R Z6658 u110 110),Z2794,Z2794⟩⟩,⟨⟨Z481,Z3817,Z481,Z481⟩,⟨Z1115,(R (R Z4879 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u44 Z2175 44),Z5736,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2915 57),(R Z6906 u94 94),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4088,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5077,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2414,Z6032,Z2414,Z2414⟩,⟨(R u121 Z3138 121),Z7114,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z776,Z4616,Z776,Z776⟩,⟨Z1501,Z5201,Z1501,Z1501⟩,⟨Z2644,Z6338,Z2644,Z2644⟩,⟨Z3292,(R (R Z7360 u34 34) u98 98),Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z175,Z3574,(R (R (R Z7756 u34 34) u98 98) u110 110),Z175⟩,⟨Z1003,(R (R Z4802 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u36 Z1828 36),Z5504,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2831,Z6702,Z2831,Z2831⟩⟩,⟨⟨Z506,Z3859,Z506,Z506⟩,⟨(R u85 Z1175 85),(R (R Z4896 u8 8) u72 72),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 (R u36 Z2232 36) 44),Z5803,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2942 121),(R (R Z6949 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z683,Z4288,Z683,Z683⟩,⟨(R Z1356 u94 94),Z5099,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u44 Z2441 44),Z6084,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3195,Z7170,Z3195,Z3195⟩⟩,⟨⟨Z809,Z4684,Z809,Z809⟩,⟨Z1517,Z5326,Z1517,Z1517⟩,⟨Z2660,(R (R Z6455 u34 34) u98 98),Z2660,Z2660⟩,⟨Z3308,(R (R Z7444 u34 34) u98 98),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R (R Z7526 u34 34) u98 98),(R u1 Z18 1)⟩,⟨Z896,(R (R Z4747 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1591 91),Z5384,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2697 u100 100),(R (R Z6535 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3647,(R Z7842 u110 110),(R (R Z297 u69 69) u72 72)⟩,⟨Z1036,(R (R Z4827 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u37 Z1970 37),Z5587,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2868,(R (R Z6783 u34 34) u98 98),Z2868,Z2868⟩⟩,⟨⟨(R u44 Z583 44),Z3891,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1206,Z4959,Z1206,Z1206⟩,⟨(R u101 Z2313 101),Z5857,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),(R Z7003 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z724,Z4416,Z724,Z724⟩,⟨Z1394,Z5144,Z1394,Z1394⟩,⟨Z2559,Z6160,Z2559,Z2559⟩,⟨Z3260,(R (R (R Z7251 u34 34) u98 98) u110 110),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3446,(R (R Z7650 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z924,(R (R Z4764 u8 8) u72 72),Z924,Z924⟩,⟨Z1632,Z5431,Z1632,Z1632⟩,⟨Z2764,(R (R Z6562 u34 34) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z411 1),Z3755,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4855 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2112,Z5677,Z2112,Z2112⟩,⟨(R u104 Z2895 104),(R Z6850 u110 110),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z621,(R (R Z4024 u8 8) u72 72),Z621,Z621⟩,⟨Z1234,Z5044,Z1234,Z1234⟩,⟨Z2388,(R (R Z5990 u34 34) u98 98),Z2388,Z2388⟩,⟨(R Z3099 u108 108),(R Z7047 u110 110),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z759,Z4528,Z759,Z759⟩,⟨(R u91 Z1429 91),Z5179,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2593 u98 98),Z6280,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3277,(R (R Z7310 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3515,(R (R Z7719 u94 94) u110 110),(R u65 Z116 65)⟩,⟨(R u91 Z970 91),(R (R Z4786 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5481,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2801,(R Z6663 u110 110),Z2801,Z2801⟩⟩,⟨⟨Z486,Z3823,Z486,Z486⟩,⟨(R u85 Z1127 85),(R (R Z4883 u8 8) u72 72),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2219 u108 108),Z5748,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2930 121),Z6917,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z671,Z4116,Z671,Z671⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5084,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2421,Z6044,Z2421,Z2421⟩,⟨(R u121 Z3149 121),(R (R Z7128 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z789,Z4633,Z789,Z789⟩,⟨Z1505,Z5215,Z1505,Z1505⟩,⟨Z2648,(R Z6358 u94 94),Z2648,Z2648⟩,⟨Z3296,(R Z7384 u110 110),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3579,(R (R Z7760 u34 34) u98 98),(R (R Z190 u72 72) u100 100)⟩,⟨Z1013,(R (R Z4807 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u37 Z1881 37),Z5509,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2839,Z6716,Z2839,Z2839⟩⟩,⟨⟨Z510,Z3864,Z510,Z510⟩,⟨Z1180,(R (R Z4901 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u44 Z2236 44),Z5813,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2946,(R (R Z6972 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z687,Z4304,Z687,Z687⟩,⟨(R u27 Z1377 27),Z5106,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2451,Z6092,Z2451,Z2451⟩,⟨(R (R Z3208 u94 94) u110 110),(R (R Z7178 u34 34) u98 98),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨Z816,Z4700,Z816,Z816⟩,⟨Z1521,Z5337,Z1521,Z1521⟩,⟨(R u36 Z2664 36),Z6482,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3312,(R (R Z7450 u34 34) u98 98),Z3312,Z3312⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3331,(R Z7477 u110 110),(R u1 Z4 1)⟩,⟨(R Z827 u72 72),Z4724,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1554 27),Z5348,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2677,(R (R (R Z6495 u34 34) u94 94) u98 98),Z2677,Z2677⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3598,(R (R Z7765 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1025,(R (R Z4812 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1890 101),Z5529,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2853 u103 103),Z6730,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u91 Z548 91),Z3875,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1186 85),Z4912,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z5839,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u57 Z2951 57),(R Z6983 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z694,Z4352,Z694,Z694⟩,⟨(R u91 Z1382 91),Z5116,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u104 Z2481 104),Z6114,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3233,(R Z7196 u110 110),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3388,(R Z7554 u110 110),(R u65 Z25 65)⟩,⟨Z906,(R (R Z4752 u8 8) u72 72),Z906,Z906⟩,⟨Z1606,Z5404,Z1606,Z1606⟩,⟨(R u37 Z2706 37),(R (R (R Z6548 u34 34) u98 98) u110 110),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3670,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1041,(R (R Z4838 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u104 Z2051 104),Z5619,(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨Z2881,(R Z6823 u110 110),Z2881,Z2881⟩⟩,⟨⟨Z602,(R (R Z3988 u8 8) u72 72),Z602,Z602⟩,⟨Z1216,Z5009,Z1216,Z1216⟩,⟨(R Z2325 u110 110),Z5865,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7025 u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z733,Z4456,Z733,Z733⟩,⟨(R u27 Z1399 27),Z5161,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2568,(R (R Z6196 u34 34) u98 98),Z2568,Z2568⟩,⟨Z3266,(R (R Z7256 u34 34) u98 98),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3472,(R Z7676 u110 110),(R u65 Z64 65)⟩,⟨Z930,(R (R Z4770 u8 8) u72 72),Z930,Z930⟩,⟨Z1650,Z5443,Z1650,Z1650⟩,⟨(R Z2777 u38 38),Z6586,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z3783,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1108,(R (R Z4869 u8 8) u72 72),Z1108,Z1108⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z5721,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨Z2900,Z6876,Z2900,Z2900⟩⟩,⟨⟨Z645,(R (R Z4039 u8 8) u72 72),Z645,Z645⟩,⟨Z1245,Z5066,Z1245,Z1245⟩,⟨Z2403,Z6010,Z2403,Z2403⟩,⟨Z3105,(R Z7062 u110 110),Z3105,Z3105⟩⟩,⟨⟨Z765,Z4548,Z765,Z765⟩,⟨(R Z1469 u21 21),Z5187,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2626,(R (R Z6310 u34 34) u98 98),Z2626,Z2626⟩,⟨Z3282,(R (R Z7347 u94 94) u110 110),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,(R (R Z7736 u34 34) u98 98),(R u65 Z127 65)⟩,⟨(R u91 Z980 91),(R (R Z4793 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1811,Z5492,Z1811,Z1811⟩,⟨Z2806,Z6680,Z2806,Z2806⟩⟩,⟨⟨Z496,Z3829,Z496,Z496⟩,⟨Z1137,(R (R Z4888 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u44 (R u36 Z2225 36) 44),Z5790,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2935 121),Z6927,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z676,Z4184,Z676,Z676⟩,⟨Z1329,Z5090,Z1329,Z1329⟩,⟨(R Z2432 u103 103),(R (R Z6062 u34 34) u98 98),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3173,(R (R Z7135 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨Z800,Z4659,Z800,Z800⟩,⟨Z1510,Z5283,Z1510,Z1510⟩,⟨(R u36 Z2653 36),(R Z6378 u110 110),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3301,(R (R Z7401 u34 34) u98 98),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3353,Z7509,(R u1 Z9 1)⟩,⟨(R u1 Z833 1),(R (R Z4735 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1571 27),Z5361,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2684,(R (R Z6510 u94 94) u110 110),Z2684,Z2684⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3613,(R Z7785 u110 110),(R (R Z270 u8 8) u38 38)⟩,⟨Z1029,(R (R Z4817 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1899 101),Z5552,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2858 u103 103),(R (R Z6754 u34 34) u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z557 91),Z3881,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1190 85),Z4918,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2276,Z5849,Z2276,Z2276⟩,⟨(R u57 Z2956 57),(R (R Z6992 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z708,Z4368,Z708,Z708⟩,⟨(R u91 Z1387 91),Z5131,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2519 121),(R (R Z6130 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3245,(R Z7209 u110 110),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,(R (R (R Z7633 u34 34) u94 94) u98 98),(R u65 Z32 65)⟩,⟨Z911,(R (R Z4756 u8 8) u72 72),Z911,Z911⟩,⟨Z1621,Z5409,Z1621,Z1621⟩,⟨(R u101 Z2734 101),(R (R Z6552 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3745,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1073 85),(R (R Z4846 u8 8) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u104 (R (R Z2061 u72 72) u103 103) 104),Z5641,(R u104 (R (R Z2061 u72 72) u103 103) 104),(R u104 (R (R Z2061 u72 72) u103 103) 104)⟩,⟨(R u104 Z2888 104),(R (R Z6839 u34 34) u98 98),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z612,(R (R Z4004 u8 8) u72 72),Z612,Z612⟩,⟨(R Z1225 u8 8),Z5025,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2348,Z5954,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7033,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z751,Z4472,Z751,Z751⟩,⟨(R u91 Z1422 91),Z5165,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2582,(R Z6252 u94 94),Z2582,Z2582⟩,⟨Z3270,(R Z7281 u110 110),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R (R (R Z7693 u34 34) u94 94) u98 98),Z88⟩,⟨Z934,(R (R Z4777 u8 8) u72 72),Z934,Z934⟩,⟨(R Z1654 u94 94),Z5460,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2784,Z6598,Z2784,Z2784⟩⟩,⟨⟨Z475,Z3811,Z475,Z475⟩,⟨Z1112,(R (R Z4874 u8 8) u72 72),Z1112,Z1112⟩,⟨(R (R Z2168 u98 98) u110 110),Z5728,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u104 Z2904 104),(R Z6895 u110 110),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z656,Z4060,Z656,Z656⟩,⟨(R Z1251 u72 72),Z5073,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2409,Z6022,Z2409,Z2409⟩,⟨(R u121 Z3132 121),(R (R Z7085 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z771,Z4607,Z771,Z771⟩,⟨(R u85 Z1488 85),Z5191,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2639,(R Z6328 u110 110),Z2639,Z2639⟩,⟨Z3288,(R (R Z7357 u34 34) u98 98),Z3288,Z3288⟩⟩⟩,⟨⟨⟨Z141,Z3568,(R (R Z7740 u34 34) u98 98),Z141⟩,⟨Z992,(R (R Z4797 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1815 u100 100),Z5498,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2824,Z6694,Z2824,Z2824⟩⟩,⟨⟨Z501,Z3841,Z501,Z501⟩,⟨Z1158,(R (R Z4892 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u44 Z2229 44),Z5800,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2939 121),(R (R Z6936 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z680,Z4272,Z680,Z680⟩,⟨Z1353,Z5096,Z1353,Z1353⟩,⟨(R u44 Z2436 44),(R Z6078 u110 110),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3180,(R Z7160 u110 110),Z3180,Z3180⟩⟩,⟨⟨Z804,Z4672,Z804,Z804⟩,⟨Z1514,Z5320,Z1514,Z1514⟩,⟨(R u36 Z2657 36),(R Z6450 u94 94),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3305,(R Z7440 u94 94),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R Z7520 u94 94),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4742 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1585 91),Z5370,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2694 u100 100),(R Z6526 u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3619,(R Z7838 u110 110),(R (R Z294 u69 69) u72 72)⟩,⟨Z1033,(R (R Z4823 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5578,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2863,(R (R Z6769 u34 34) u98 98),Z2863,Z2863⟩⟩,⟨⟨Z576,Z3886,Z576,Z576⟩,⟨Z1201,Z4934,Z1201,Z1201⟩,⟨(R u37 Z2285 37),Z5854,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2976 121),(R (R Z6998 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4400,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R u91 Z1391 91),Z5139,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2541,Z6154,Z2541,Z2541⟩,⟨Z3257,(R (R Z7242 u94 94) u110 110),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3441,(R (R Z7647 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z920,(R (R Z4761 u8 8) u72 72),Z920,Z920⟩,⟨Z1628,Z5415,Z1628,Z1628⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6556 u34 34) u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3750,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4851 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2102 121),Z5673,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2892,(R (R Z6845 u34 34) u98 98),Z2892,Z2892⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4016 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1229,Z5032,Z1229,Z1229⟩,⟨(R Z2354 u38 38),(R Z5986 u94 94),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3074,Z7037,Z3074,Z3074⟩⟩,⟨⟨Z755,Z4512,Z755,Z755⟩,⟨(R u91 Z1426 91),Z5176,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2590 u98 98),(R (R Z6256 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3274,(R Z7301 u110 110),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3508,(R (R Z7699 u94 94) u110 110),(R u1 Z100 1)⟩,⟨(R u27 Z954 27),(R (R Z4783 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1658 u94 94),Z5478,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2796,(R Z6660 u110 110),Z2796,Z2796⟩⟩,⟨⟨Z482,Z3818,Z482,Z482⟩,⟨(R u85 Z1122 85),(R (R Z4880 u8 8) u72 72),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2207,Z5741,Z2207,Z2207⟩,⟨(R u57 Z2916 57),(R (R Z6907 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4104,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5079,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2415,Z6038,Z2415,Z2415⟩,⟨(R u121 Z3142 121),(R (R (R Z7118 u34 34) u94 94) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z777,Z4620,Z777,Z777⟩,⟨Z1502,Z5206,Z1502,Z1502⟩,⟨Z2645,Z6340,Z2645,Z2645⟩,⟨Z3293,(R (R Z7361 u34 34) u98 98),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z181,Z3575,(R (R (R Z7757 u34 34) u98 98) u110 110),Z181⟩,⟨Z1005,(R (R Z4804 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5505,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2833,Z6704,Z2833,Z2833⟩⟩,⟨⟨Z507,Z3860,Z507,Z507⟩,⟨(R u85 Z1176 85),(R (R Z4898 u8 8) u72 72),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2233 44),Z5804,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2943 121),(R Z6953 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z684,Z4292,Z684,Z684⟩,⟨Z1357,Z5100,Z1357,Z1357⟩,⟨(R u44 Z2442 44),Z6086,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3205 u110 110),Z7171,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z810,Z4688,Z810,Z810⟩,⟨Z1518,Z5327,Z1518,Z1518⟩,⟨(R u36 Z2661 36),(R (R Z6456 u34 34) u98 98),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3309,(R (R (R Z7447 u34 34) u98 98) u110 110),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R (R Z7527 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z898,(R (R Z4748 u8 8) u72 72),Z898,Z898⟩,⟨(R u91 Z1592 91),Z5397,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2698 u100 100),(R (R Z6536 u34 34) u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z298 u69 69),Z3661,Z7846,(R Z298 u69 69)⟩,⟨Z1037,(R (R Z4829 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u37 Z1971 37),Z5601,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2870,(R (R Z6796 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z3976 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1208,Z4963,Z1208,Z1208⟩,⟨(R u101 Z2316 101),Z5858,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),Z7006,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z726,Z4420,Z726,Z726⟩,⟨(R u27 Z1395 27),Z5145,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2562 u34 34),Z6162,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3262,(R (R Z7252 u34 34) u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R (R Z7651 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z925,(R (R Z4765 u8 8) u72 72),Z925,Z925⟩,⟨Z1640,Z5432,Z1640,Z1640⟩,⟨Z2766,(R (R Z6564 u34 34) u98 98),Z2766,Z2766⟩⟩,⟨⟨Z429,Z3756,Z429,Z429⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4856 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2117,Z5693,Z2117,Z2117⟩,⟨Z2896,(R Z6870 u110 110),Z2896,Z2896⟩⟩,⟨⟨Z639,(R (R Z4028 u8 8) u72 72),Z639,Z639⟩,⟨Z1236,Z5051,Z1236,Z1236⟩,⟨Z2389,(R (R Z5991 u34 34) u98 98),Z2389,Z2389⟩,⟨Z3100,Z7050,Z3100,Z3100⟩⟩,⟨⟨Z760,Z4532,Z760,Z760⟩,⟨(R u91 Z1430 91),Z5180,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2594,Z6282,Z2594,Z2594⟩,⟨Z3278,(R (R Z7333 u34 34) u98 98),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,(R (R Z7720 u94 94) u110 110),(R u65 Z117 65)⟩,⟨(R u91 Z971 91),(R (R Z4787 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5484,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2802,(R Z6664 u110 110),Z2802,Z2802⟩⟩,⟨⟨Z488,Z3824,Z488,Z488⟩,⟨(R u85 Z1128 85),(R (R Z4884 u8 8) u72 72),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2220 u108 108),Z5750,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2931 121),Z6920,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z672,Z4164,Z672,Z672⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5085,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2424,Z6046,Z2424,Z2424⟩,⟨(R u121 Z3150 121),(R (R (R Z7131 u34 34) u98 98) u110 110),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z793,Z4640,Z793,Z793⟩,⟨Z1506,Z5219,Z1506,Z1506⟩,⟨Z2649,(R (R Z6361 u34 34) u98 98),Z2649,Z2649⟩,⟨Z3297,(R Z7385 u110 110),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3589,(R (R Z7761 u34 34) u98 98),(R Z191 u100 100)⟩,⟨Z1016,(R (R Z4808 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u37 Z1882 37),Z5510,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2841,(R Z6720 u94 94),Z2841,Z2841⟩⟩,⟨⟨Z511,Z3866,Z511,Z511⟩,⟨Z1181,(R (R Z4902 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u44 (R u36 Z2237 36) 44),Z5815,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u57 Z2947 57),(R Z6976 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z688,Z4308,Z688,Z688⟩,⟨(R u91 Z1378 91),Z5108,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2454 44),Z6094,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7182 u110 110),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z819,Z4704,Z819,Z819⟩,⟨Z1524,Z5338,Z1524,Z1524⟩,⟨Z2665,Z6486,Z2665,Z2665⟩,⟨Z3314,(R (R Z7451 u34 34) u98 98),Z3314,Z3314⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R Z7501 u94 94),(R u1 Z5 1)⟩,⟨(R Z828 u72 72),Z4728,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1560 27),Z5350,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2678,(R (R (R Z6496 u34 34) u94 94) u98 98),Z2678,Z2678⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3602,(R (R Z7766 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1026,(R (R Z4813 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1891 101),Z5530,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2855 u103 103),(R (R Z6738 u34 34) u98 98),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u91 Z550 91),Z3876,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1187 85),Z4913,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2242 44),Z5841,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2952 57),(R (R Z6986 u94 94) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z698,Z4356,Z698,Z698⟩,⟨(R u91 Z1383 91),Z5121,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2484 u108 108) u110 110),(R Z6126 u94 94),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3234,Z7199,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3390,(R Z7555 u110 110),(R u65 Z26 65)⟩,⟨Z908,(R (R Z4753 u8 8) u72 72),Z908,Z908⟩,⟨Z1614,Z5405,Z1614,Z1614⟩,⟨(R u37 Z2708 37),(R (R Z6549 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3727,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1069 85),(R (R Z4840 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u104 (R (R Z2058 u100 100) u103 103) 104),Z5623,(R u104 (R (R Z2058 u100 100) u103 103) 104),(R u104 (R (R Z2058 u100 100) u103 103) 104)⟩,⟨(R Z2884 u40 40),(R (R (R Z6829 u34 34) u94 94) u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z603,(R (R Z3992 u8 8) u72 72),Z603,Z603⟩,⟨Z1219,Z5021,Z1219,Z1219⟩,⟨Z2341,Z5869,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7028,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z737,Z4460,Z737,Z737⟩,⟨(R u27 Z1401 27),Z5162,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2574,Z6198,Z2574,Z2574⟩,⟨Z3267,Z7261,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3473,(R (R (R Z7688 u34 34) u94 94) u98 98),(R u65 Z66 65)⟩,⟨Z931,(R (R Z4773 u8 8) u72 72),Z931,Z931⟩,⟨Z1651,Z5451,Z1651,Z1651⟩,⟨(R Z2778 u38 38),Z6588,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z455,Z3784,Z455,Z455⟩,⟨Z1109,(R (R Z4870 u8 8) u72 72),Z1109,Z1109⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),Z5722,(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨(R u104 Z2901 104),Z6877,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z647,(R (R Z4040 u8 8) u72 72),Z647,Z647⟩,⟨(R Z1248 u72 72),Z5070,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2404,Z6014,Z2404,Z2404⟩,⟨(R u57 Z3106 57),(R (R Z7072 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z766,Z4552,Z766,Z766⟩,⟨Z1470,Z5188,Z1470,Z1470⟩,⟨Z2627,(R (R Z6311 u34 34) u98 98),Z2627,Z2627⟩,⟨Z3283,(R Z7349 u94 94),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,(R (R Z7737 u34 34) u98 98),(R u65 Z129 65)⟩,⟨(R u91 Z982 91),(R (R Z4794 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5493,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2811,Z6682,Z2811,Z2811⟩⟩,⟨⟨Z497,Z3830,Z497,Z497⟩,⟨Z1140,(R (R Z4889 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u44 Z2226 44),Z5793,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2936 121),Z6929,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z677,Z4256,Z677,Z677⟩,⟨Z1330,Z5091,Z1330,Z1330⟩,⟨(R Z2433 u103 103),(R (R Z6064 u34 34) u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3174,(R (R Z7136 u34 34) u98 98),Z3174,Z3174⟩⟩,⟨⟨(R Z801 u8 8),Z4660,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1511,Z5291,Z1511,Z1511⟩,⟨Z2654,Z6390,Z2654,Z2654⟩,⟨Z3302,(R (R Z7424 u34 34) u98 98),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3357,(R (R (R Z7512 u34 34) u94 94) u98 98),(R u1 Z10 1)⟩,⟨(R u65 Z859 65),(R (R Z4736 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),Z5367,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2686,(R (R Z6512 u94 94) u110 110),Z2686,Z2686⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3614,(R Z7833 u110 110),(R (R Z271 u8 8) u38 38)⟩,⟨Z1030,(R (R Z4819 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u101 Z1901 101),Z5553,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2859,(R Z6758 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z558 91),Z3882,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1193,Z4920,Z1193,Z1193⟩,⟨(R u37 Z2278 37),Z5850,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),(R (R (R Z6995 u34 34) u98 98) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z718 u94 94),Z4372,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1388 91),Z5132,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2525 121),(R (R Z6131 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3246,(R (R Z7228 u34 34) u98 98),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3415,(R Z7640 u94 94),(R u65 Z33 65)⟩,⟨Z913,(R (R Z4757 u8 8) u72 72),Z913,Z913⟩,⟨Z1622,Z5410,Z1622,Z1622⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6553 u34 34) u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3746,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1077 85),(R (R Z4847 u8 8) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),Z5660,(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104)⟩,⟨Z2889,(R (R (R Z6842 u34 34) u98 98) u110 110),Z2889,Z2889⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4007 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1226 u8 8),Z5026,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2350 u38 38),Z5956,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7034,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z752,Z4480,Z752,Z752⟩,⟨(R u91 Z1423 91),Z5171,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2585,(R (R Z6253 u34 34) u98 98),Z2585,Z2585⟩,⟨Z3271,Z7290,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R (R (R Z7694 u34 34) u94 94) u98 98),(R u1 Z89 1)⟩,⟨Z935,(R (R Z4780 u8 8) u72 72),Z935,Z935⟩,⟨(R Z1655 u94 94),Z5461,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2790,(R Z6654 u110 110),Z2790,Z2790⟩⟩,⟨⟨Z478,Z3814,Z478,Z478⟩,⟨Z1113,(R (R Z4875 u8 8) u72 72),Z1113,Z1113⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),Z5734,(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u104 Z2905 104),Z6901,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z660,Z4068,Z660,Z660⟩,⟨(R Z1252 u72 72),Z5075,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2411,Z6026,Z2411,Z2411⟩,⟨(R u121 Z3136 121),(R Z7089 u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z773,Z4608,Z773,Z773⟩,⟨(R u85 Z1493 85),Z5192,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2641,Z6334,Z2641,Z2641⟩,⟨Z3290,(R (R Z7358 u34 34) u98 98),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3570,(R (R (R Z7754 u34 34) u98 98) u110 110),(R u36 Z161 36)⟩,⟨Z1001,(R (R Z4798 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5500,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2829,Z6696,Z2829,Z2829⟩⟩,⟨⟨Z502,Z3854,Z502,Z502⟩,⟨Z1167,(R (R Z4894 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u44 Z2230 44),Z5801,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2940 121),(R Z6940 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z681,Z4280,Z681,Z681⟩,⟨(R Z1354 u94 94),Z5097,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2438,(R Z6080 u110 110),Z2438,Z2438⟩,⟨Z3181,(R Z7162 u110 110),Z3181,Z3181⟩⟩,⟨⟨Z806,Z4676,Z806,Z806⟩,⟨Z1515,Z5321,Z1515,Z1515⟩,⟨Z2658,(R (R Z6453 u34 34) u98 98),Z2658,Z2658⟩,⟨Z3306,(R Z7441 u94 94),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R (R Z7522 u34 34) u98 98),(R u1 Z16 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z4743 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1586 91),Z5371,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2695,(R (R Z6533 u34 34) u98 98),Z2695,Z2695⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3620,(R Z7840 u110 110),(R (R Z295 u69 69) u72 72)⟩,⟨Z1034,(R (R Z4824 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u101 Z1941 101),Z5579,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2864,(R Z6773 u110 110),Z2864,Z2864⟩⟩,⟨⟨(R u44 Z578 44),Z3888,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1202,Z4943,Z1202,Z1202⟩,⟨(R u37 Z2291 37),Z5855,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2977 121),(R (R Z6999 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4408,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R u91 Z1392 91),Z5140,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2548,Z6156,Z2548,Z2548⟩,⟨Z3258,(R Z7246 u94 94),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3443,(R (R Z7648 u34 34) u98 98),(R u1 Z37 1)⟩,⟨Z921,(R (R Z4762 u8 8) u72 72),Z921,Z921⟩,⟨Z1629,Z5417,Z1629,Z1629⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6558 u34 34) u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z406,Z3752,Z406,Z406⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4852 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2106 121),Z5674,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u104 Z2893 104),(R (R Z6846 u34 34) u98 98),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4020 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1231,Z5033,Z1231,Z1231⟩,⟨(R Z2355 u38 38),(R Z5988 u94 94),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3093,Z7038,Z3093,Z3093⟩⟩,⟨⟨Z757,Z4520,Z757,Z757⟩,⟨(R u91 Z1427 91),Z5177,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2591 u98 98),(R Z6272 u110 110),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3275,Z7304,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3510,(R Z7701 u94 94),(R u1 Z101 1)⟩,⟨(R u91 Z964 91),(R (R Z4784 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5479,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2797,(R Z6661 u110 110),Z2797,Z2797⟩⟩,⟨⟨Z484,Z3820,Z484,Z484⟩,⟨(R u85 Z1124 85),(R (R Z4881 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2214,Z5746,Z2214,Z2214⟩,⟨(R u57 Z2923 57),(R Z6911 u110 110),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4108,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5081,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2418,Z6040,Z2418,Z2418⟩,⟨(R u121 Z3143 121),(R (R Z7122 u94 94) u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z780,Z4624,Z780,Z780⟩,⟨Z1503,Z5213,Z1503,Z1503⟩,⟨Z2646,Z6346,Z2646,Z2646⟩,⟨Z3294,(R Z7364 u110 110),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3577,(R (R (R Z7758 u34 34) u98 98) u110 110),(R Z188 u72 72)⟩,⟨Z1008,(R (R Z4805 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u37 Z1879 37),Z5506,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2834,Z6706,Z2834,Z2834⟩⟩,⟨⟨Z508,Z3861,Z508,Z508⟩,⟨(R u85 Z1177 85),(R (R Z4899 u8 8) u72 72),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 (R u36 Z2234 36) 44),Z5805,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2944 121),Z6956,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z685,Z4296,Z685,Z685⟩,⟨(R Z1358 u94 94),Z5101,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u44 Z2447 44),Z6088,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R Z3206 u94 94),Z7173,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z813,Z4692,Z813,Z813⟩,⟨Z1519,Z5329,Z1519,Z1519⟩,⟨Z2662,Z6458,Z2662,Z2662⟩,⟨Z3310,(R (R Z7448 u34 34) u98 98),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R (R Z7528 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z901,(R (R Z4749 u8 8) u72 72),Z901,Z901⟩,⟨(R u91 Z1596 91),Z5401,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2699 u100 100),(R (R (R Z6545 u34 34) u98 98) u110 110),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z300,Z3663,Z7850,Z300⟩,⟨Z1038,(R (R Z4833 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u37 Z1972 37),Z5605,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2872,(R Z6800 u110 110),Z2872,Z2872⟩⟩,⟨⟨Z592,(R (R Z3979 u8 8) u72 72),Z592,Z592⟩,⟨Z1210,Z4982,Z1210,Z1210⟩,⟨(R u101 Z2317 101),Z5860,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2981 121),Z7008,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z728,Z4428,Z728,Z728⟩,⟨(R u27 Z1396 27),Z5146,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2563,Z6166,Z2563,Z2563⟩,⟨Z3263,(R (R Z7253 u34 34) u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R Z7673 u110 110),(R u1 Z43 1)⟩,⟨Z926,(R (R Z4766 u8 8) u72 72),Z926,Z926⟩,⟨Z1641,Z5434,Z1641,Z1641⟩,⟨Z2771,(R (R Z6566 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),Z3757,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1095,(R (R Z4857 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u44 Z2118 44),Z5696,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u104 Z2897 104),(R Z6872 u110 110),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z640,(R (R Z4032 u8 8) u72 72),Z640,Z640⟩,⟨Z1238,Z5052,Z1238,Z1238⟩,⟨Z2392,(R (R Z5992 u34 34) u98 98),Z2392,Z2392⟩,⟨(R Z3101 u108 108),Z7051,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z761,Z4536,Z761,Z761⟩,⟨Z1446,Z5181,Z1446,Z1446⟩,⟨Z2600,(R Z6306 u94 94),Z2600,Z2600⟩,⟨Z3279,(R Z7337 u110 110),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,(R (R Z7721 u94 94) u110 110),(R u65 Z118 65)⟩,⟨(R u91 Z973 91),(R (R Z4788 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,Z5487,Z1765,Z1765⟩,⟨Z2803,(R Z6666 u110 110),Z2803,Z2803⟩⟩,⟨⟨Z489,Z3825,Z489,Z489⟩,⟨(R u85 Z1131 85),(R (R Z4885 u8 8) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R Z2221 u108 108),Z5751,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2932 121),(R Z6921 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z673,Z4168,Z673,Z673⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5086,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2427,Z6056,Z2427,Z2427⟩,⟨Z3155,(R (R Z7132 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z796,Z4644,Z796,Z796⟩,⟨Z1507,Z5221,Z1507,Z1507⟩,⟨(R u36 Z2650 36),(R (R Z6362 u34 34) u98 98),(R u36 Z2650 36),(R u36 Z2650 36)⟩,⟨Z3298,(R Z7386 u110 110),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3591,(R (R Z7762 u34 34) u98 98),(R (R Z192 u72 72) u100 100)⟩,⟨Z1018,(R (R Z4809 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u37 Z1883 37),Z5518,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2845,(R (R Z6721 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨(R u91 Z541 91),Z3868,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1182,(R (R Z4903 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u44 (R u36 Z2238 36) 44),Z5820,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 Z2948 57),Z6979,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z689,Z4312,Z689,Z689⟩,⟨(R u91 Z1379 91),Z5112,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u104 Z2469 104),Z6096,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R (R Z3210 u94 94) u110 110),(R Z7191 u94 94),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩,⟨⟨Z822,Z4712,Z822,Z822⟩,⟨Z1525,Z5340,Z1525,Z1525⟩,⟨(R u36 Z2666 36),Z6488,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3315,(R (R Z7452 u34 34) u98 98),Z3315,Z3315⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3341,(R (R Z7502 u34 34) u98 98),(R u1 Z6 1)⟩,⟨(R Z829 u72 72),Z4732,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1565 27),Z5352,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2680,(R Z6498 u94 94),Z2680,Z2680⟩⟩,⟨⟨Z247,Z3603,(R (R Z7767 u34 34) u98 98),Z247⟩,⟨Z1027,(R (R Z4814 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1892 101),Z5537,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2856 u103 103),Z6749,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u91 Z554 91),Z3879,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1188 85),Z4914,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z5847,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u57 Z2953 57),(R Z6989 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z699,Z4360,Z699,Z699⟩,⟨(R u91 Z1384 91),Z5127,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2490 57),(R Z6128 u94 94),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3236,Z7200,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3410,Z7564,(R u65 Z27 65)⟩,⟨Z909,(R (R Z4754 u8 8) u72 72),Z909,Z909⟩,⟨Z1618,Z5406,Z1618,Z1618⟩,⟨(R u101 Z2729 101),(R (R Z6550 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z326,Z3742,Z326,Z326⟩,⟨(R u85 Z1070 85),(R (R Z4842 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),Z5625,(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104)⟩,⟨Z2886,(R Z6830 u94 94),Z2886,Z2886⟩⟩,⟨⟨Z605,(R (R Z3996 u8 8) u72 72),Z605,Z605⟩,⟨(R Z1222 u8 8),Z5022,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2342,Z5870,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7029,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z739,Z4464,Z739,Z739⟩,⟨(R u27 Z1403 27),Z5163,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2578,Z6222,Z2578,Z2578⟩,⟨Z3268,(R Z7279 u110 110),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3475,(R (R (R (R Z7691 u34 34) u94 94) u98 98) u110 110),(R u65 Z67 65)⟩,⟨Z932,(R (R Z4775 u8 8) u72 72),Z932,Z932⟩,⟨Z1652,Z5457,Z1652,Z1652⟩,⟨(R Z2779 u38 38),Z6590,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z459,Z3789,Z459,Z459⟩,⟨Z1110,(R (R Z4872 u8 8) u72 72),Z1110,Z1110⟩,⟨(R (R Z2166 u108 108) u110 110),Z5723,(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u104 Z2902 104),Z6881,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z648,(R (R Z4044 u8 8) u72 72),Z648,Z648⟩,⟨Z1249,Z5071,Z1249,Z1249⟩,⟨Z2406,Z6016,Z2406,Z2406⟩,⟨(R u57 Z3112 57),Z7078,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,Z4592,Z768,Z768⟩,⟨(R Z1473 u21 21),Z5189,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2630,(R (R Z6312 u34 34) u98 98),Z2630,Z2630⟩,⟨Z3284,(R (R Z7353 u34 34) u98 98),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R (R Z7738 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z985,(R (R Z4795 u8 8) u72 72),Z985,Z985⟩,⟨(R (R Z1813 u100 100) u103 103),Z5494,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2813,Z6690,Z2813,Z2813⟩⟩,⟨⟨Z499,Z3835,Z499,Z499⟩,⟨(R Z1147 u94 94),(R (R Z4890 u8 8) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 Z2227 44),Z5796,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2937 121),Z6930,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z678,Z4264,Z678,Z678⟩,⟨Z1331,Z5093,Z1331,Z1331⟩,⟨(R Z2434 u103 103),Z6066,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3175,(R Z7139 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R Z802 u8 8),Z4664,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1512,Z5292,Z1512,Z1512⟩,⟨(R u36 Z2655 36),Z6394,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3303,(R (R (R Z7434 u34 34) u94 94) u98 98),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R (R Z7516 u94 94) u110 110),(R u1 Z11 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z4737 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1580 91),Z5368,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2688,(R Z6518 u94 94),Z2688,Z2688⟩⟩,⟨⟨(R Z272 u38 38),Z3615,(R Z7835 u110 110),(R Z272 u38 38)⟩,⟨Z1031,(R (R Z4821 u8 8) u72 72),Z1031,Z1031⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z5556,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2860,Z6760,Z2860,Z2860⟩⟩,⟨⟨Z565,Z3883,Z565,Z565⟩,⟨Z1194,Z4928,Z1194,Z1194⟩,⟨(R u37 Z2281 37),Z5852,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2974 121),(R (R Z6996 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z719 u110 110),Z4380,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u91 Z1389 91),Z5134,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2529 121),Z6134,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3247,(R Z7232 u110 110),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3417,(R (R Z7643 u34 34) u98 98),(R (R u65 Z34 65) u69 69)⟩,⟨Z914,(R (R Z4759 u8 8) u72 72),Z914,Z914⟩,⟨Z1623,Z5411,Z1623,Z1623⟩,⟨(R u101 Z2740 101),(R (R Z6554 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3747,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1079 85),(R (R Z4848 u8 8) u72 72),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u121 Z2093 121),Z5661,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2890,(R (R Z6843 u34 34) u98 98),Z2890,Z2890⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4008 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1227 u8 8),Z5027,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2351 u38 38),Z5958,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3052,Z7035,Z3052,Z3052⟩⟩,⟨⟨Z753,Z4504,Z753,Z753⟩,⟨(R u91 Z1424 91),Z5174,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2588 u98 98),(R (R Z6254 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3272,(R Z7296 u94 94),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R (R (R Z7695 u34 34) u94 94) u98 98),(R u1 Z92 1)⟩,⟨(R u27 Z941 27),(R (R Z4781 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1656 u94 94),Z5473,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2792,(R Z6656 u110 110),Z2792,Z2792⟩⟩,⟨⟨Z480,Z3816,Z480,Z480⟩,⟨Z1114,(R (R Z4876 u8 8) u72 72),Z1114,Z1114⟩,⟨Z2170,Z5735,Z2170,Z2170⟩,⟨Z2907,Z6902,Z2907,Z2907⟩⟩,⟨⟨(R Z665 u69 69),Z4080,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1253 u72 72),Z5076,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2412,Z6030,Z2412,Z2412⟩,⟨(R u121 Z3137 121),(R (R Z7108 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z775,Z4612,Z775,Z775⟩,⟨(R Z1496 u94 94),Z5199,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2642,Z6336,Z2642,Z2642⟩,⟨Z3291,(R (R Z7359 u34 34) u98 98),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3572,(R (R (R Z7755 u34 34) u98 98) u110 110),(R Z162 u8 8)⟩,⟨Z1002,(R (R Z4800 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5503,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2830,Z6698,Z2830,Z2830⟩⟩,⟨⟨Z504,Z3858,Z504,Z504⟩,⟨Z1168,(R (R Z4895 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u44 (R u36 Z2231 36) 44),Z5802,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2941 121),(R Z6948 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z682,Z4284,Z682,Z682⟩,⟨(R Z1355 u94 94),Z5098,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2439,Z6082,Z2439,Z2439⟩,⟨Z3186,Z7169,Z3186,Z3186⟩⟩,⟨⟨Z807,Z4680,Z807,Z807⟩,⟨Z1516,Z5322,Z1516,Z1516⟩,⟨(R u36 Z2659 36),(R (R Z6454 u34 34) u98 98),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3307,(R Z7442 u94 94),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R (R (R Z7525 u34 34) u98 98) u110 110),(R u1 Z17 1)⟩,⟨Z883,(R (R Z4744 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1590 91),Z5372,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2696 u100 100),(R (R Z6534 u34 34) u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3642,(R Z7841 u110 110),(R (R Z296 u69 69) u72 72)⟩,⟨Z1035,(R (R Z4826 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u37 Z1969 37),Z5584,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2866,Z6781,Z2866,Z2866⟩⟩,⟨⟨(R u44 Z580 44),Z3890,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1205,Z4957,Z1205,Z1205⟩,⟨(R u37 Z2296 37),Z5856,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2978 121),(R (R Z7000 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4412,(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R u91 Z1393 91),Z5141,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2554,Z6158,Z2554,Z2554⟩,⟨Z3259,(R (R Z7248 u34 34) u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,(R (R Z7649 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z922,(R (R Z4763 u8 8) u72 72),Z922,Z922⟩,⟨Z1630,Z5425,Z1630,Z1630⟩,⟨Z2753,(R (R Z6560 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z408 1),Z3754,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4854 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2109 121),Z5675,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2894,(R (R Z6847 u34 34) u98 98),Z2894,Z2894⟩⟩,⟨⟨Z618,(R (R Z4023 u8 8) u72 72),Z618,Z618⟩,⟨Z1232,Z5039,Z1232,Z1232⟩,⟨Z2382,(R (R Z5989 u34 34) u98 98),Z2382,Z2382⟩,⟨Z3096,(R (R Z7043 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨Z758,Z4524,Z758,Z758⟩,⟨(R u91 Z1428 91),Z5178,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2592 u98 98),Z6274,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3276,(R Z7309 u94 94),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,(R (R Z7718 u94 94) u110 110),(R u65 Z115 65)⟩,⟨(R u91 Z967 91),(R (R Z4785 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5480,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2800,(R Z6662 u110 110),Z2800,Z2800⟩⟩,⟨⟨Z485,Z3822,Z485,Z485⟩,⟨(R u85 Z1125 85),(R (R Z4882 u8 8) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2217 u108 108),Z5747,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2929 57),Z6915,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4112,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5083,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2420,Z6042,Z2420,Z2420⟩,⟨(R u121 Z3144 121),(R Z7126 u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z783,Z4632,Z783,Z783⟩,⟨Z1504,Z5214,Z1504,Z1504⟩,⟨Z2647,Z6354,Z2647,Z2647⟩,⟨Z3295,(R Z7383 u110 110),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3578,(R (R Z7759 u34 34) u98 98),(R (R Z189 u72 72) u100 100)⟩,⟨Z1011,(R (R Z4806 u8 8) u72 72),Z1011,Z1011⟩,⟨(R u37 Z1880 37),Z5507,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2837,Z6710,Z2837,Z2837⟩⟩,⟨⟨Z509,Z3862,Z509,Z509⟩,⟨(R u85 Z1178 85),(R (R Z4900 u8 8) u72 72),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2235 44),Z5811,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2945 121),(R Z6971 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z686,Z4300,Z686,Z686⟩,⟨(R u27 Z1363 27),Z5103,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2448 44),Z6090,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7177 u94 94),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨Z815,Z4696,Z815,Z815⟩,⟨Z1520,Z5334,Z1520,Z1520⟩,⟨(R u36 Z2663 36),Z6478,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3311,(R (R Z7449 u34 34) u98 98),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R (R Z7529 u34 34) u98 98),(R u65 Z22 65)⟩,⟨Z904,(R (R Z4750 u8 8) u72 72),Z904,Z904⟩,⟨(R u91 Z1597 91),Z5402,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2700,(R (R (R Z6546 u34 34) u98 98) u110 110),Z2700,Z2700⟩⟩,⟨⟨(R Z321 u8 8),Z3666,Z7852,(R Z321 u8 8)⟩,⟨Z1039,(R (R Z4834 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u37 Z1973 37),Z5606,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2874,Z6804,Z2874,Z2874⟩⟩,⟨⟨Z593,(R (R Z3980 u8 8) u72 72),Z593,Z593⟩,⟨Z1212,Z4993,Z1212,Z1212⟩,⟨(R u101 Z2320 101),Z5861,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2982 121),(R Z7022 u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z729,Z4436,Z729,Z729⟩,⟨(R u27 Z1397 27),Z5157,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2564 u34 34),(R Z6192 u94 94),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3264,(R (R Z7254 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3469,(R Z7674 u110 110),(R u65 Z62 65)⟩,⟨Z927,(R (R Z4767 u8 8) u72 72),Z927,Z927⟩,⟨Z1642,Z5436,Z1642,Z1642⟩,⟨(R Z2774 u38 38),(R (R Z6568 u34 34) u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3763,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1106,(R (R Z4858 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u44 Z2129 44),Z5700,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2898,(R Z6873 u110 110),Z2898,Z2898⟩⟩,⟨⟨Z642,(R (R Z4035 u8 8) u72 72),Z642,Z642⟩,⟨Z1240,Z5064,Z1240,Z1240⟩,⟨Z2398,Z5994,Z2398,Z2398⟩,⟨(R Z3102 u108 108),(R Z7057 u94 94),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z763,Z4540,Z763,Z763⟩,⟨Z1447,Z5183,Z1447,Z1447⟩,⟨Z2616,(R Z6308 u94 94),Z2616,Z2616⟩,⟨Z3280,Z7338,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,(R Z7728 u94 94),(R u65 Z125 65)⟩,⟨(R u91 Z977 91),(R (R Z4791 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u36 Z1773 36),Z5488,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2804,(R Z6668 u110 110),Z2804,Z2804⟩⟩,⟨⟨Z491,Z3826,Z491,Z491⟩,⟨Z1133,(R (R Z4886 u8 8) u72 72),Z1133,Z1133⟩,⟨Z2222,Z5752,Z2222,Z2222⟩,⟨(R u121 Z2933 121),(R (R Z6922 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z674,Z4176,Z674,Z674⟩,⟨Z1307,Z5088,Z1307,Z1307⟩,⟨(R Z2429 u103 103),(R Z6058 u94 94),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3158,(R (R Z7133 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R Z798 u8 8),Z4645,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1508,Z5277,Z1508,Z1508⟩,⟨Z2651,(R (R Z6363 u34 34) u98 98),Z2651,Z2651⟩,⟨Z3299,Z7390,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3593,(R (R Z7763 u34 34) u98 98),(R (R Z193 u72 72) u100 100)⟩,⟨Z1021,(R (R Z4810 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u37 Z1885 37),Z5519,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2847,Z6726,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z544 91),Z3873,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1183,Z4906,Z1183,Z1183⟩,⟨(R u44 Z2239 44),Z5832,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2949 57),Z6981,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z690,Z4316,Z690,Z690⟩,⟨(R u91 Z1380 91),Z5113,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u104 Z2470 104),Z6098,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3211,(R (R Z7192 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z824 u72 72),Z4716,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1526,Z5341,Z1526,Z1526⟩,⟨(R u36 Z2667 36),(R (R (R Z6493 u34 34) u94 94) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3316,(R Z7474 u110 110),Z3316,Z3316⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35781 ok35781)
