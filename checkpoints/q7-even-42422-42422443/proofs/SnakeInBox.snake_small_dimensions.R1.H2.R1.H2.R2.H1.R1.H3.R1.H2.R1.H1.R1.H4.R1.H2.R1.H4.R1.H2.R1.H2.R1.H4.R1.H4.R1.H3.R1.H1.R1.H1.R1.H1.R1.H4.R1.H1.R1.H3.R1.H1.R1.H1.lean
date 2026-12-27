import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s31286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1572928) (lf 57349) (lf 57349)) (node (lf 15906349233) (lf 127558113525811) (lf 15906349233) (lf 15906349233)) (lf 8120885333) (lf 1153058410315284712)) (node (node (lf 927837191354310790) (lf 123155503644696) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 93091568025198314593337364) (lf 120955809267726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 123710025097375) (lf 70927023841393)) (node (node (lf 119859250970779) (lf 7822284274044454305838) (lf 119859250970779) (lf 119859250970779)) (node (lf 68723839311931) (lf 108863462703146) (lf 68723839311931) (lf 68723839311931)) (lf 9076870068535266394278) (lf 3195163)) (node (node (lf 55528894308389) (lf 846761396367941658) (lf 55528894308389) (lf 55528894308389)) (lf 9445602263833815416992) (lf 62129856946225) (lf 3293515))) (node (node (node (lf 2483134469) (lf 95668786282536) (lf 2483134469) (lf 2483134469)) (node (lf 26941189316623) (lf 1153011673688178724) (lf 26941189316623) (lf 26941189316623)) (lf 6376104027) (lf 16846119099)) (node (node (lf 83418980840614172431630340) (lf 105564793733166) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564857) (lf 13288767508) (lf 1564857) (lf 1564857)) (lf 8657838175) (lf 70926084087873)) (node (node (lf 122606352326811) (lf 9372080998813587701818) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 103365904662576) (lf 4362592315) (lf 4362592315)) (lf 7449960491) (lf 3408169)) (node (node (lf 12148056197) (lf 16577232932) (lf 12148056197) (lf 12148056197)) (lf 1794255) (lf 1153054011731804336) (lf 3424615))) (node (node (node (lf 11208302727) (lf 131953475846196) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731410598) (lf 81373255860236) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14698569883) (lf 141304224719069)) (node (node (lf 10268893319) (lf 131954281152576) (lf 10268893319) (lf 10268893319)) (node (lf 3825639465) (lf 13288816666) (lf 3825639465) (lf 3825639465)) (lf 6913040483) (lf 141303956119745)) (node (node (lf 8191210140627843104910) (lf 9298276029010826690656) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 140750105870396) (lf 12819226783) (lf 12819226783)) (lf 15906726117) (lf 3326257)) (node (node (lf 26940786663461) (lf 999895880608145456) (lf 26940786663461) (lf 26940786663461)) (lf 14966972559) (lf 2056371) (lf 3391859))) (node (node (node (lf 2195469) (lf 139652339056726) (lf 2195469) (lf 2195469)) (node (lf 16174686383) (lf 122055186694156) (lf 16174686383) (lf 16174686383)) (lf 1008927827197329612) (lf 115457138711704186634747966)) (node (node (lf 101715094446217) (lf 7084333443002902364200) (lf 101715094446217) (lf 101715094446217)) (node (lf 9150449853405299277976) (lf 122056528871456) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 134706081112293) (lf 3260685)) (node (node (lf 105563922088088) (lf 15570722952) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115691323553) (lf 140752387571806) (lf 106115691323553) (lf 106115691323553)) (lf 140203907735787) (lf 3350935)) (node (node (lf 101716705222793) (lf 16577691740) (lf 101716705222793) (lf 101716705222793)) (lf 121510330785941) (lf 16980549813) (lf 3359103)))) (node (node (node (node (lf 286727) (lf 1867876) (lf 286727) (lf 286727)) (node (lf 15906152589) (lf 693632417067646990) (lf 15906152589) (lf 15906152589)) (lf 991319) (lf 1153058410315186360)) (node (node (lf 5570207763) (lf 8265096191712208519192) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025317) (lf 130851414065166) (lf 134702591025317) (lf 134702591025317)) (lf 140202699579551) (lf 70927023808609)) (node (node (lf 18144022454287) (lf 9150539919346505515054) (lf 18144022454287) (lf 18144022454287)) (node (lf 1423205656265465914) (lf 1622058) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 136904835915945) (lf 3440927)) (node (node (lf 10773348927598900822020) (lf 16577151002) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 126458200178887) (lf 141303419363565) (lf 3227993))) (node (node (node (lf 303109) (lf 123156577386536) (lf 303109) (lf 303109)) (node (lf 34637770743823) (lf 108863463424048) (lf 34637770743823) (lf 34637770743823)) (lf 6376087635) (lf 70926889492573)) (node (node (lf 117108257235091) (lf 102266661453876) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564851) (lf 129752305074196) (lf 1564851) (lf 1564851)) (lf 6510321697) (lf 141304359002337)) (node (node (lf 122606352326799) (lf 9298167925027583557696) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341807) (lf 122057602613296) (lf 4228341807) (lf 4228341807)) (lf 16846266603) (lf 3162411)) (node (node (lf 6912548903) (lf 417834) (lf 6912548903) (lf 6912548903)) (lf 15906611405) (lf 111830139851395718072385586) (lf 3195245))) (node (node (node (lf 13355835527) (lf 131953878499386) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 8117261023746805940236) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 68725987057749) (lf 141304224522429)) (node (node (lf 10671546503) (lf 138552693194836) (lf 10671546503) (lf 10671546503)) (node (lf 8120705081) (lf 15570518042) (lf 8120705081) (lf 8120705081)) (lf 15504007331) (lf 9482770506747171569856)) (node (node (lf 53328528793625) (lf 9372081028500401651824) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 15839314028) (lf 1581121) (lf 1581121)) (lf 16175177933) (lf 3473717)) (node (node (lf 1333096279248805926) (lf 12617932860) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 14698586323) (lf 9224480056518695862450) (lf 3252619))) (node (node (node (lf 25840603750407) (lf 139653010145376) (lf 25840603750407) (lf 25840603750407)) (node (lf 1080969475564880040) (lf 140746884644876) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1135030266232471756) (lf 141304358985919)) (node (node (lf 828750302635278484) (lf 7084360464600666636328) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 94905178124558541550665754) (lf 140748226822176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1099005867797004452) (lf 3211535)) (node (node (lf 1008911880453079192) (lf 9529876494) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557171361) (lf 130857722298476) (lf 106115557171361) (lf 106115557171361)) (lf 140203907735759) (lf 3522881)) (node (node (lf 6789194545579406164104) (lf 1900723) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1098999269653364884) (lf 991351) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 2080894) (lf 1204357) (lf 1204357)) (node (lf 129754184581260) (lf 990869992474640398) (lf 129754184581260) (lf 129754184581260)) (lf 991317) (lf 17114833147)) (node (node (lf 14161191059) (lf 105563719991326) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 8117288049742616723476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9371954918371161194654) (lf 70927023611969)) (node (node (lf 17044242358287) (lf 8265096207105371308084) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953559227) (lf 140750776959018) (lf 12953559227) (lf 12953559227)) (lf 1080992019110461608) (lf 3277089)) (node (node (lf 125905424130211) (lf 10737836064) (lf 125905424130211) (lf 125905424130211)) (lf 1035945575865442438) (lf 141303419363505) (lf 3277149))) (node (node (node (lf 10000375941) (lf 116559910174766) (lf 10000375941) (lf 10000375941)) (node (lf 97318524477583) (lf 120959567724636) (lf 97318524477583) (lf 97318524477583)) (lf 8255135771) (lf 68726792364093)) (node (node (lf 954846693886673028) (lf 136351522422836) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564823) (lf 891800697484607514) (lf 1564823) (lf 1564823)) (lf 123710025212065) (lf 141304358904001)) (node (node (lf 105014032031887) (lf 9372026958916594040896) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 140749300564016) (lf 8523341855) (lf 8523341855)) (lf 1941613) (lf 3309867)) (node (node (lf 15503532199) (lf 120952453488682) (lf 15503532199) (lf 15503532199)) (lf 1695823) (lf 2007251) (lf 3342701))) (node (node (node (lf 83572078723204) (lf 136352327729216) (lf 83572078723204) (lf 83572078723204)) (node (lf 62126769446959) (lf 90169349013516) (lf 62126769446959) (lf 62126769446959)) (lf 1567320846287716436) (lf 9445872513900345131228)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 90170691190816) (lf 12416622745) (lf 12416622745)) (lf 59930162520101) (lf 3162371)) (node (node (lf 1297089471455674392) (lf 9127223338) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 70922862567473) (lf 122060555403356) (lf 70922862567473) (lf 70922862567473)) (lf 1957999) (lf 3473719)) (node (node (lf 97318121824393) (lf 1622067) (lf 97318121824393) (lf 97318121824393)) (lf 14698569875) (lf 8389566517) (lf 3449251))) (node (node (node (lf 1216014783430647814) (lf 139654083887216) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 417811) (lf 87970459942926) (lf 417811) (lf 417811)) (lf 69825498701855) (lf 140203773386943)) (node (node (lf 1270046982769172498) (lf 9150422822457658785832) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 138001528610971) (lf 103365099356196) (lf 138001528610971) (lf 138001528610971)) (lf 1612353544697692198) (lf 3178773)) (node (node (lf 2886000675) (lf 81367283351572) (lf 2886000675) (lf 2886000675)) (lf 141300197695665) (lf 9372026984762366017742) (lf 3227973)) (node (node (lf 1342130966160039970) (lf 16577822828) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 122609976631495) (lf 2089207) (lf 95667712540696)))) (node (node (node (node (lf 1335443) (lf 123155906297886) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 10335879194) (lf 1433647) (lf 1433647)) (lf 8120967193) (lf 17114816747)) (node (node (lf 1220629) (lf 123156577386536) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 1062930883167993876) (lf 516147) (lf 516147)) (lf 1843297) (lf 70926889525313)) (node (node (lf 86441664369572614550765582) (lf 9371954894725486215220) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953559221) (lf 15838576682) (lf 12953559221) (lf 12953559221)) (lf 1925227) (lf 3227941)) (node (node (lf 12148088997) (lf 990879885126164512) (lf 12148088997) (lf 12148088997)) (lf 181426532859982) (lf 141303419314353) (lf 3211615))) (node (node (node (lf 1543626759) (lf 139649654702126) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221903) (lf 15838806124) (lf 131403519221903) (lf 131403519221903)) (lf 14832853147) (lf 141304224768237)) (node (node (lf 954862087250813060) (lf 131953878499386) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2023575) (lf 10335109146) (lf 2023575) (lf 2023575)) (lf 123709958095008) (lf 141304224686305)) (node (node (lf 122608365592719) (lf 9150593984532266614870) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 122058407919676) (lf 17114341567) (lf 17114341567)) (lf 1639378441600868458) (lf 3178801)) (node (node (lf 15503581351) (lf 12013928496) (lf 15503581351) (lf 15503581351)) (lf 14966972615) (lf 2023635) (lf 3309935))) (node (node (node (lf 92369178402948) (lf 131955623329876) (lf 92369178402948) (lf 92369178402948)) (node (lf 1369155862660497448) (lf 103363488743436) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 139103322218709) (lf 9335178535360133824700)) (node (node (lf 84122774184073) (lf 139654083887216) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 103364830920736) (lf 16711688377) (lf 16711688377)) (lf 7852564517) (lf 3383707)) (node (node (lf 106113677910169) (lf 1466504) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241696) (lf 140752253354076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 110621361578709332567638062) (lf 3522875)) (node (node (lf 128104984289445) (lf 15570878515) (lf 128104984289445) (lf 128104984289445)) (lf 761941) (lf 16712114389) (lf 3391869))) (node (node (node (lf 95668115988614) (lf 95667712540696) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466515) (lf 96766553096206) (lf 1466515) (lf 1466515)) (lf 105785658228184424664121374) (lf 9445881518900173848766)) (node (node (lf 10404369013426501148690) (lf 9150449844055423057960) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1126003273486450842) (lf 15570599972) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 131407277777063) (lf 3293461)) (node (node (lf 1017911383462019235) (lf 9933086740) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 9445602264933595545776) (lf 9372026984762097385646) (lf 3162443)) (node (node (lf 12685025445) (lf 16577839214) (lf 12685025445) (lf 12685025445)) (lf 1108003719927611542) (lf 13872528070710259515448) (lf 1376296))))) (node (node (node (node (node (lf 155653) (lf 1736788) (lf 155653) (lf 155653)) (node (lf 15906250893) (lf 1071977664975962163) (lf 15906250893) (lf 15906250893)) (lf 5839167513) (lf 9445854497302812360888)) (node (node (lf 1204243) (lf 131951596797976) (lf 1204243) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 122055320911886) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 140202833862815) (lf 70927023841377)) (node (node (lf 119859250946194) (lf 8855301942174068244526) (lf 119859250946194) (lf 119859250946194)) (node (lf 68723570860085) (lf 11811553322) (lf 68723570860085) (lf 68723570860085)) (lf 9076870067985174806694) (lf 3277083)) (node (node (lf 10773132748219717271556) (lf 10335182874) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 827477) (lf 70926084202545) (lf 3342667))) (node (node (node (lf 106501) (lf 98967321215016) (lf 106501) (lf 106501)) (node (lf 34637904994319) (lf 1114154) (lf 34637904994319) (lf 34637904994319)) (lf 6241869907) (lf 2072701)) (node (node (lf 10182981059645083369476) (lf 116559910174766) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515687) (lf 120956211920916) (lf 1515687) (lf 1515687)) (lf 6510338081) (lf 116061638510497148122693696)) (node (node (lf 88521357582479) (lf 9298113881832055013440) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592303) (lf 13288996912) (lf 4362592303) (lf 4362592303)) (lf 8255266859) (lf 3424553)) (node (node (lf 15369412773) (lf 96760446189610) (lf 15369412773) (lf 15369412773)) (lf 1925327) (lf 1153054011597586608) (lf 3457383))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 13355786375) (lf 13355786375)) (node (lf 1071953480082833550) (lf 8117234002149041668108) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16846119067) (lf 141304224719037)) (node (node (lf 14429659287) (lf 138551351017536) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 1062958374046236698) (lf 3825639449) (lf 3825639449)) (lf 7181492323) (lf 141303419248833)) (node (node (lf 8191210140627843072142) (lf 9372063005305799114848) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325167) (lf 14765572188) (lf 17114325167) (lf 17114325167)) (lf 16980484331) (lf 3375413)) (node (node (lf 31339370061861) (lf 127555160399920) (lf 31339370061861) (lf 31339370061861)) (lf 16040714383) (lf 1859795) (lf 3424627))) (node (node (node (lf 17985282052) (lf 131956428636256) (lf 17985282052) (lf 17985282052)) (node (lf 106114751783081) (lf 15570403340) (lf 106114751783081) (lf 106114751783081)) (lf 1135030266232520916) (lf 115457138711704186634616894)) (node (node (lf 101715631349897) (lf 9297942731852075089960) (lf 101715631349897) (lf 101715631349897)) (node (lf 1531963) (lf 15570567200) (lf 1531963) (lf 1531963)) (lf 130307766132901) (lf 3293453)) (node (node (lf 123156108132504) (lf 16577790088) (lf 123156108132504) (lf 123156108132504)) (node (lf 141300197744817) (lf 15839592556) (lf 141300197744817) (lf 141300197744817)) (lf 132507192090799) (lf 3375425)) (node (node (lf 128105521225897) (lf 14898937907) (lf 128105521225897) (lf 128105521225897)) (lf 134705007206549) (lf 16443547829) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 1966192) (lf 286739) (lf 286739)) (node (lf 15906349197) (lf 78074452721678) (lf 15906349197) (lf 15906349197)) (lf 712729) (lf 8523849851)) (node (node (lf 5570256915) (lf 8265105198911463276568) (lf 5570256915) (lf 5570256915)) (node (lf 103915996881045) (lf 140747018862606) (lf 103915996881045) (lf 103915996881045)) (lf 140202699514015) (lf 70927023808577)) (node (node (lf 52229017165851) (lf 8855446057362144362542) (lf 52229017165851) (lf 52229017165851)) (node (lf 1423205656064114740) (lf 120959567364138) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 136904835899561) (lf 3178785)) (node (node (lf 10773348927599102173188) (lf 990876586591281178) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 117661570228358) (lf 132507192107185) (lf 3178845))) (node (node (node (lf 9463472261) (lf 131952670539816) (lf 9463472261) (lf 9463472261)) (node (lf 61027123585067) (lf 11812274224) (lf 61027123585067) (lf 61027123585067)) (lf 8255168603) (lf 70926889492541)) (node (node (lf 99516071190661) (lf 105565196386356) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466535) (lf 130851816718356) (lf 1466535) (lf 1466535)) (lf 70925010313249) (lf 141304359002305)) (node (node (lf 122608365609119) (lf 9371954901322555981888) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341791) (lf 15570698288) (lf 4228341791) (lf 4228341791)) (lf 16040943843) (lf 3195179)) (node (node (lf 11342766243) (lf 1466410) (lf 11342766243) (lf 11342766243)) (lf 14832738445) (lf 2023669) (lf 3244397))) (node (node (node (lf 13355901063) (lf 138550948364346) (lf 13355901063) (lf 13355901063)) (node (lf 1450033) (lf 8707556834106585333772) (lf 1450033) (lf 1450033)) (lf 12839492374438441861204) (lf 139104664527069)) (node (node (lf 14429708439) (lf 131955757547606) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 129752707727386) (lf 3825541145) (lf 3825541145)) (lf 1053968771944571042) (lf 9482770506746634698944)) (node (node (lf 53330676293663) (lf 9372081032898448162936) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356162593) (lf 15973531758) (lf 35738356162593) (lf 35738356162593)) (lf 16980484325) (lf 3359031)) (node (node (lf 1333096279248805924) (lf 12617441340) (lf 1333096279248805924) (lf 1333096279248805924)) (lf 14295916691) (lf 8389599349) (lf 3375481))) (node (node (node (lf 43433863536647) (lf 131956697071716) (lf 43433863536647) (lf 43433863536647)) (node (lf 434227) (lf 81373390077966) (lf 434227) (lf 434227)) (lf 1826911) (lf 141304358887647)) (node (node (lf 828750302635278472) (lf 9150395800859894513704) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105016045559963) (lf 11006197796) (lf 105016045559963) (lf 105016045559963)) (lf 1099008066820260004) (lf 3260687)) (node (node (lf 123158188531864) (lf 12013649934) (lf 123158188531864) (lf 123158188531864)) (node (lf 106115557105825) (lf 140753327095916) (lf 106115557105825) (lf 106115557105825)) (lf 140203907735727) (lf 3547567)) (node (node (lf 8560118009301034123428) (lf 1900663) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 134154714497172) (lf 1040503) (lf 3211649)))) (node (node (node (node (lf 1335429) (lf 95668115193886) (lf 1335429) (lf 1335429)) (node (lf 129754989985932) (lf 999877191729397774) (lf 129754989985932) (lf 129754989985932)) (lf 696345) (lf 16980599019)) (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 90169885884436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9371954918371161129118) (lf 70926889590897)) (node (node (lf 34636696870927) (lf 8855392017465150701620) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107381) (lf 14764703786) (lf 12685107381) (lf 12685107381)) (lf 1117020816129425576) (lf 3293473)) (node (node (lf 12148056227) (lf 12013797408) (lf 12148056227) (lf 12148056227)) (lf 745551) (lf 141303419347177) (lf 3293533))) (node (node (node (lf 11074117765) (lf 123156980039726) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221927) (lf 14765064284) (lf 131403519221927) (lf 131403519221927)) (lf 14967087323) (lf 114852675792889672658419804)) (node (node (lf 954862087250813074) (lf 138550545711156) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2023615) (lf 87971265249306) (lf 2023615) (lf 2023615)) (lf 141302345490593) (lf 141304358772929)) (node (node (lf 122606218076303) (lf 9298276011418640646208) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 8707854091473201627184) (lf 12953575611) (lf 12953575611)) (lf 68726792478821) (lf 3326251)) (node (node (lf 11745419427) (lf 15569674282) (lf 11745419427) (lf 11745419427)) (lf 7449862223) (lf 2007219) (lf 3162479))) (node (node (node (lf 92368171745412) (lf 138551351017536) (lf 92368171745412) (lf 92368171745412)) (node (lf 62126769446953) (lf 9395585036) (lf 62126769446953) (lf 62126769446953)) (lf 1567320846489067604) (lf 9445872513900345131196)) (node (node (lf 1677910037) (lf 139653010145376) (lf 1677910037) (lf 1677910037)) (node (lf 16711622837) (lf 108862388912160) (lf 16711622837) (lf 16711622837)) (lf 6778806309) (lf 3195139)) (node (node (lf 1297089473536073758) (lf 96766150467632) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 70922862567457) (lf 15571058780) (lf 70922862567457) (lf 70922862567457)) (lf 69826572574767) (lf 3522871)) (node (node (lf 128104984289447) (lf 1622195) (lf 128104984289447) (lf 128104984289447)) (lf 981902380739747986) (lf 7852564533) (lf 3187075))) (node (node (node (lf 1216014783430770703) (lf 138555109113976) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482931) (lf 90169483231246) (lf 1482931) (lf 1482931)) (lf 69825364451359) (lf 9445881521099734106334)) (node (node (lf 1270064574955216914) (lf 9371783751342576058408) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 855787295844221082) (lf 13288898596) (lf 855787295844221082) (lf 855787295844221082)) (lf 131407277777123) (lf 3195157)) (node (node (lf 11208532131) (lf 792714901700608020) (lf 11208532131) (lf 11208532131)) (lf 141300197695649) (lf 9372026984762366017710) (lf 3260741)) (node (node (lf 1342130966965370923) (lf 15972810803) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 118211661586583) (lf 2023655) (lf 98966247473176)))) (node (node (node (node (lf 89070240841860) (lf 136350046027806) (lf 89070240841860) (lf 89070240841860)) (node (lf 34637904994347) (lf 108862389682208) (lf 34637904994347) (lf 34637904994347)) (lf 991257) (lf 17114816731)) (node (node (lf 10182836929063844724740) (lf 138549740404776) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 417831) (lf 96766955749396) (lf 417831) (lf 417831)) (lf 6510338141) (lf 70926621089889)) (node (node (lf 88521357615255) (lf 8855301948771138011194) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980123837) (lf 15972810794) (lf 16980123837) (lf 16980123837)) (lf 7449976939) (lf 3309861)) (node (node (lf 11342749829) (lf 11006271524) (lf 11342749829) (lf 11342749829)) (lf 1695949) (lf 1153054011731837160) (lf 3318163))) (node (node (node (lf 2617368583) (lf 102266661453876) (lf 2617368583) (lf 2617368583)) (node (lf 131403384938639) (lf 15973023854) (lf 131403384938639) (lf 131403384938639)) (lf 14967070931) (lf 141304224768221)) (node (node (lf 84023517438318590189256710) (lf 138550948364346) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361316282518) (lf 1062934181702877210) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1153045214564941984) (lf 141304224686273)) (node (node (lf 7010483411371519295630) (lf 9150666047623862812768) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 15570796604) (lf 12819325103) (lf 12819325103)) (lf 1639378441399517284) (lf 3211569)) (node (node (lf 15503515783) (lf 11812134960) (lf 15503515783) (lf 15503515783)) (lf 16040714439) (lf 2023603) (lf 3342703))) (node (node (node (lf 1155085) (lf 136353669906516) (lf 1155085) (lf 1155085)) (node (lf 1369155863667154990) (lf 13288701964) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 139103322218701) (lf 9445872510601273245884)) (node (node (lf 88520954929289) (lf 8265006123018195828766) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416524441) (lf 13288865824) (lf 12416524441) (lf 12416524441)) (lf 130307766132963) (lf 3178765)) (node (node (lf 123705863954585) (lf 1114231) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268019740704) (lf 15571075166) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 110621361578709332299202606) (lf 3178813)) (node (node (lf 101716168319113) (lf 14764703795) (lf 101716168319113) (lf 101716168319113)) (lf 6241820693) (lf 16712114357) (lf 3416479))) (node (node (node (lf 113260302033030) (lf 98966247473176) (lf 113260302033030) (lf 113260302033030)) (node (lf 1482805) (lf 103363622961166) (lf 1482805) (lf 1482805)) (lf 105785658228184424395685918) (lf 9408965512754617893054)) (node (node (lf 120407194820755) (lf 9371810772940340330536) (lf 120407194820755) (lf 120407194820755)) (node (lf 1126004372998078618) (lf 129753378816036) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 128108608413863) (lf 3326229)) (node (node (lf 1351717) (lf 16577101844) (lf 1351717) (lf 1351717)) (lf 9445602264933595545760) (lf 9372022478413690945710) (lf 3195211)) (node (node (lf 11879620749) (lf 17180917811) (lf 11879620749) (lf 11879620749)) (lf 1108007568553853078) (lf 141303956283625) (lf 1425454))))) (node (node (node (node (node (lf 286725) (lf 1753174) (lf 286725) (lf 286725)) (node (lf 12684927117) (lf 9396355084) (lf 12684927117) (lf 12684927117)) (lf 794711) (lf 1153058410315284664)) (node (node (lf 1543675923) (lf 136349643374616) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 15570419726) (lf 103916265447573) (lf 103916265447573)) (lf 140202699612375) (lf 70927023841345)) (node (node (lf 981886983952621714) (lf 8265096203806836424750) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723839311925) (lf 990888681219162154) (lf 68723839311925) (lf 68723839311925)) (lf 136905372803303) (lf 3293467)) (node (node (lf 10773348927599102173218) (lf 12013748250) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 178127595274244) (lf 70926084186161) (lf 3277139))) (node (node (node (lf 2483200005) (lf 102265856147496) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060943) (lf 129751499767850) (lf 61026184060943) (lf 61026184060943)) (lf 8255152219) (lf 70926889607277)) (node (node (lf 10182981059645284720644) (lf 123156980039726) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1515671) (lf 122055723565076) (lf 1515671) (lf 1515671)) (lf 70925010329633) (lf 141304359002361)) (node (node (lf 122606352326807) (lf 8855446067257749012544) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592287) (lf 1071965574777389104) (lf 4362592287) (lf 4362592287)) (lf 16040960235) (lf 3457321)) (node (node (lf 8412526037914533249156) (lf 103358119960618) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1925339) (lf 958515) (lf 3539303))) (node (node (node (lf 10134610055) (lf 105565599039546) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731410574) (lf 8707529812508821061644) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 9224371956933029675162) (lf 141304224653533)) (node (node (lf 10671546515) (lf 131955623329876) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 120956614574106) (lf 8120639541) (lf 8120639541)) (lf 15504023779) (lf 9482770506747171700960)) (node (node (lf 1318945) (lf 9298276037806919712880) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 14899789918) (lf 17114325151) (lf 17114325151)) (lf 16175177957) (lf 3391797)) (node (node (lf 1333091880732508196) (lf 108864268107827) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 12470404365078758055954) (lf 1859763) (lf 3473779))) (node (node (node (lf 13691363460) (lf 136354475212896) (lf 13691363460) (lf 13691363460)) (node (lf 132503030849705) (lf 129751768203276) (lf 132503030849705) (lf 132503030849705)) (lf 1135030266232520908) (lf 141304358985967)) (node (node (lf 6789122479188201341064) (lf 9371729708147047514152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33539064422427) (lf 129753110380576) (lf 33539064422427) (lf 33539064422427)) (lf 134706081079461) (lf 3326221)) (node (node (lf 1008911880453079192) (lf 12013633548) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744801) (lf 15973810286) (lf 141300197744801) (lf 141300197744801)) (lf 140203907735783) (lf 3408193)) (node (node (lf 128104984289417) (lf 14899634270) (lf 128104984289417) (lf 128104984289417)) (lf 134155184283858) (lf 16443416757) (lf 3408255)))) (node (node (node (node (lf 1161947396767268868) (lf 2031736) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 103365905514636) (lf 846754804398522382) (lf 103365905514636) (lf 103365905514636)) (lf 794709) (lf 8389615675)) (node (node (lf 10134659219) (lf 9150548914451132366872) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 84672327663636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9371954918371161194702) (lf 70927023743073)) (node (node (lf 34636831121423) (lf 9372026949020989390894) (lf 34636831121423) (lf 34636831121423)) (node (lf 1423205656265465908) (lf 122059079008298) (lf 1423205656265465908) (lf 1423205656265465908)) (lf 1117024664621465828) (lf 3211553)) (node (node (lf 11342749859) (lf 127553684004890) (lf 11342749859) (lf 11342749859)) (lf 126457663250566) (lf 141303419363561) (lf 3195229))) (node (node (node (lf 10000343173) (lf 136350717116456) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810447) (lf 12617580604) (lf 61026049810447) (lf 61026049810447)) (lf 6376087579) (lf 70926889361469)) (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466519) (lf 140747421515796) (lf 1466519) (lf 1466519)) (lf 8657838113) (lf 141304358969537)) (node (node (lf 87421577519247) (lf 9150666030031676768320) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 129754184122416) (lf 8523341883) (lf 8523341883)) (lf 16846282987) (lf 3244331)) (node (node (lf 11745435815) (lf 974890) (lf 11745435815) (lf 11745435815)) (lf 15906480269) (lf 2056437) (lf 3260781))) (node (node (node (lf 13356032135) (lf 123158187999296) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 891800696545083404) (lf 35737416622121) (lf 35737416622121)) (lf 1567305453124927572) (lf 139104664395965)) (node (node (lf 14429642887) (lf 131956428636256) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 130852219371546) (lf 12953526453) (lf 12953526453)) (lf 1876069) (lf 9482770504547611443392)) (node (node (lf 53330676293657) (lf 84671522562074) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862583857) (lf 17181491328) (lf 70922862583857) (lf 70922862583857)) (lf 15906676941) (lf 3408183)) (node (node (lf 92919941079177) (lf 16577429564) (lf 92919941079177) (lf 92919941079177)) (lf 14698602707) (lf 8121131061) (lf 3408249))) (node (node (node (lf 1215997190170861574) (lf 136355548954736) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 483379) (lf 84671925010446) (lf 483379) (lf 483379)) (lf 69825498701911) (lf 141304358887615)) (node (node (lf 828750302635262088) (lf 9371756729744811786280) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 138001528627387) (lf 96768029491236) (lf 138001528627387) (lf 138001528627387)) (lf 1099008067021611172) (lf 3293455)) (node (node (lf 1335331) (lf 9530433550) (lf 1335331) (lf 1335331)) (node (lf 141300197728417) (lf 140753461313646) (lf 141300197728417) (lf 141300197728417)) (lf 140203773452463) (lf 3178821)) (node (node (lf 8560118009301034123400) (lf 2023656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 134155184283796) (lf 974951) (lf 1245208)))) (node (node (node (node (lf 1204359) (lf 105563719991326) (lf 1204359) (lf 1204359)) (node (lf 129754989887628) (lf 9933226004) (lf 129754989887628) (lf 129754989887628)) (lf 991329) (lf 16980599003)) (node (node (lf 14161240211) (lf 102265856147496) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 108861583605780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9371954918370892693662) (lf 70926889590849)) (node (node (lf 52228882915343) (lf 9298113875234985246772) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021045) (lf 14898937898) (lf 139100906021045) (lf 139100906021045)) (lf 1117024664621465768) (lf 3326241)) (node (node (lf 15369281699) (lf 10738393120) (lf 15369281699) (lf 15369281699)) (lf 876623) (lf 132507057856689) (lf 3342685))) (node (node (node (lf 11074183301) (lf 131953073193006) (lf 11074183301) (lf 11074183301)) (node (lf 105015240155279) (lf 14899282014) (lf 105015240155279) (lf 105015240155279)) (lf 14832853203) (lf 114852675792889672658419772)) (node (node (lf 7822230218758660702340) (lf 139650057355316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1368215) (lf 90170288537626) (lf 1368215) (lf 1368215)) (lf 141302345474209) (lf 141304224751857)) (node (node (lf 122608365592731) (lf 9372062987713613070400) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575599) (lf 13289095228) (lf 12953575599) (lf 12953575599)) (lf 13429788193594314408036) (lf 3359023)) (node (node (lf 15503515811) (lf 108863462727728) (lf 15503515811) (lf 15503515811)) (lf 6375989263) (lf 2056439) (lf 3211631))) (node (node (node (lf 756688309476966532) (lf 139650862661696) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369129474381430824) (lf 891809492638236684) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 123709890978005) (lf 9445872513900345000124)) (node (node (lf 2214797333) (lf 136355548954736) (lf 2214797333) (lf 2214797333)) (node (lf 12953526441) (lf 10737762336) (lf 12953526441) (lf 12953526441)) (lf 7852630117) (lf 3227907)) (node (node (lf 10625756967207516225560) (lf 13288669235) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862469153) (lf 129757136912476) (lf 70922862469153) (lf 70922862469153)) (lf 110621361578709332567834670) (lf 3359035)) (node (node (lf 128104447402121) (lf 1622135) (lf 128104447402121) (lf 128104447402121)) (lf 1744981) (lf 16980582645) (lf 3219847))) (node (node (node (lf 9961593105864873598982) (lf 139654620758136) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1532083) (lf 9529802766) (lf 1532083) (lf 1532083)) (lf 69825364418591) (lf 9445881521099734106302)) (node (node (lf 1270064576834289691) (lf 7822284270745919422504) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1126004373065261234) (lf 120957285662756) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 128108608643271) (lf 3227925)) (node (node (lf 15235063971) (lf 9932529684) (lf 15235063971) (lf 15235063971)) (lf 141300197630113) (lf 8855513644349823500462) (lf 3293509)) (node (node (lf 1342130966965346338) (lf 15973376110) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 122609976533143) (lf 2023639) (lf 116558433779736)))) (node (node (node (node (lf 1089541) (lf 138549069316126) (lf 1089541) (lf 1089541)) (node (lf 26941189349391) (lf 10738532384) (lf 26941189349391) (lf 26941189349391)) (lf 12691900407449786155032) (lf 17114816699)) (node (node (lf 10182981044251920580612) (lf 139649252048936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123072213014) (lf 8117360107336654782484) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010329693) (lf 70926621089857)) (node (node (lf 88521357615247) (lf 9371810782835944980538) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980091061) (lf 17180917802) (lf 16980091061) (lf 16980091061)) (lf 7315742763) (lf 3326245)) (node (node (lf 15369314469) (lf 12013830180) (lf 15369314469) (lf 15369314469)) (lf 1794253) (lf 1085498367919587504) (lf 3342687))) (node (node (node (lf 9597689991) (lf 105565196386356) (lf 9597689991) (lf 9597689991)) (node (lf 131404458745999) (lf 17180983424) (lf 131404458745999) (lf 131404458745999)) (lf 16846151899) (lf 139105067049149)) (node (node (lf 10268893331) (lf 116561118134336) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 96767358402586) (lf 1515577) (lf 1515577)) (lf 140752589668512) (lf 141303956250849)) (node (node (lf 8191075032088930599054) (lf 9298240000213807661152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 129754989428796) (lf 12819325087) (lf 12819325087)) (lf 1639378441600868452) (lf 3260721)) (node (node (lf 8486285992611741450374) (lf 16577331248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13893165199) (lf 2056419) (lf 3482023))) (node (node (node (lf 17985282052) (lf 138552693194836) (lf 17985282052) (lf 17985282052)) (node (lf 1369155863667154984) (lf 1153030365654286348) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 139103053717709) (lf 2089087)) (node (node (lf 88520954912905) (lf 8855301933377975222302) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622825) (lf 1062958374448889888) (lf 16711622825) (lf 16711622825)) (lf 128108474425509) (lf 3195149)) (node (node (lf 123708011454623) (lf 2023560) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 129757271130206) (lf 106115691421857) (lf 106115691421857)) (lf 110621361574202983892762670) (lf 3277117)) (node (node (lf 128105521160357) (lf 14765416540) (lf 128105521160357) (lf 128105521160357)) (lf 696341) (lf 16980549861) (lf 3441021))) (node (node (node (lf 113261375774854) (lf 105563317338136) (lf 113261375774854) (lf 113261375774854)) (node (lf 33538661720085) (lf 13288718350) (lf 33538661720085) (lf 33538661720085)) (lf 140202833862871) (lf 2105473)) (node (node (lf 102265185853586) (lf 9372062974519473537064) (lf 102265185853586) (lf 102265185853586)) (node (lf 1548349) (lf 130852890460196) (lf 1548349) (lf 1548349)) (lf 131407143526599) (lf 3277079)) (node (node (lf 55528088969251) (lf 84665818234906) (lf 55528088969251) (lf 55528088969251)) (lf 9445602264933595480224) (lf 1974385) (lf 3244363)) (node (node (lf 15906250917) (lf 17181335680) (lf 15906250917) (lf 15906250917)) (lf 6510272597) (lf 141303956283577) (lf 1474612))))) (node (node (node (node (node (lf 155655) (lf 1835104) (lf 155655) (lf 155655)) (node (lf 15906349221) (lf 1062926487001071628) (lf 15906349221) (lf 15906349221)) (lf 6510272537) (lf 1121531563521933496)) (node (node (lf 1812111379) (lf 7822284261949826400280) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 129751902421006) (lf 101716973625493) (lf 101716973625493)) (lf 122610245099679) (lf 70927023808625)) (node (node (lf 1302559) (lf 8855392014166615818286) (lf 1302559) (lf 1302559)) (node (lf 1423172670715281460) (lf 12616957994) (lf 1423172670715281460) (lf 1423172670715281460)) (lf 132506789404841) (lf 3326235)) (node (node (lf 10773348921001831055364) (lf 10335739930) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 127008023044231) (lf 132507192107241) (lf 3342675))) (node (node (node (lf 172037) (lf 105564391079976) (lf 172037) (lf 172037)) (node (lf 61026049810471) (lf 140746616209450) (lf 61026049810471) (lf 61026049810471)) (lf 6241869851) (lf 68727732019293)) (node (node (lf 99516071190675) (lf 131953073193006) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023609) (lf 15570468884) (lf 2023609) (lf 2023609)) (lf 8657838173) (lf 141304359002353)) (node (node (lf 105014166282383) (lf 9150593972437638709312) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523358271) (lf 120958090969136) (lf 8523358271) (lf 8523358271)) (lf 15906726115) (lf 3522857)) (node (node (lf 3154452519) (lf 13287972906) (lf 3154452519) (lf 3154452519)) (lf 128657491869900) (lf 1007667) (lf 3178861))) (node (node (node (lf 11208351879) (lf 123157785346106) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 84671790792716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1810525) (lf 141304224653501)) (node (node (lf 14429642899) (lf 136353669906516) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 122056126218266) (lf 4362543145) (lf 4362543145)) (lf 15772475619) (lf 9482770506747171700928)) (node (node (lf 35736342749209) (lf 9372063014101892137072) (lf 35736342749209) (lf 35736342749209)) (node (lf 9371810785588751483038) (lf 1900742) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16980517101) (lf 3424565)) (node (node (lf 1333096278779019300) (lf 12616958003) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 14430150867) (lf 1728691) (lf 3539315))) (node (node (node (lf 1171471) (lf 138553498501216) (lf 1171471) (lf 1171471)) (node (lf 12953460905) (lf 130851279847436) (lf 12953460905) (lf 12953460905)) (lf 1135028616763703500) (lf 141304358985951)) (node (node (lf 720660063086346376) (lf 6862999535715749363752) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550665770) (lf 130852622024736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1062977070778040484) (lf 3162383)) (node (node (lf 123158188531870) (lf 16577036300) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115557171377) (lf 17181769856) (lf 106115557171377) (lf 106115557171377)) (lf 132507192058031) (lf 3440961)) (node (node (lf 128105521160329) (lf 1900595) (lf 128105521160329) (lf 128105521160329)) (lf 120960574963860) (lf 9298276040562678857908) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 2064508) (lf 1106053) (lf 1106053)) (node (lf 129754989985956) (lf 9530572814) (lf 129754989985956) (lf 129754989985956)) (lf 6510256153) (lf 8523833403)) (node (node (lf 10403094675) (lf 9150593950447406153752) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 87970862596116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8265145767599913156766) (lf 70927023743041)) (node (node (lf 52229017165839) (lf 8855301945472603127860) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187765) (lf 129755660517418) (lf 106115557187765) (lf 106115557187765)) (lf 9150666052579048063144) (lf 3244321)) (node (node (lf 99517145063587) (lf 1071941381091909658) (lf 99517145063587) (lf 99517145063587)) (lf 126458200121478) (lf 132507192074417) (lf 3244381))) (node (node (node (lf 11074084997) (lf 105564793733166) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122137102) (lf 1622152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6107586587) (lf 68727329366109)) (node (node (lf 810731505810817156) (lf 131953475846196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564839) (lf 8707854076080038838292) (lf 1564839) (lf 1564839)) (lf 141302345490653) (lf 141304358904033)) (node (node (lf 122606218076311) (lf 9298239982621621616704) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341871) (lf 130853695766576) (lf 8523341871) (lf 8523341871)) (lf 1126030764565946594) (lf 3260715)) (node (node (lf 11342766215) (lf 2023466) (lf 11342766215) (lf 11342766215)) (lf 129757137707148) (lf 2007267) (lf 3309933))) (node (node (node (lf 756688309476966532) (lf 131954281152576) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62125695688745) (lf 87970325725196) (lf 62125695688745) (lf 62125695688745)) (lf 1567320846489067610) (lf 139104127525053)) (node (node (lf 7895918115861830975622) (lf 136354475212896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 140747824168986) (lf 12416622761) (lf 12416622761)) (lf 7315693667) (lf 9482761497348356702400)) (node (node (lf 1297071879269629976) (lf 90169080700964) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 35738221944865) (lf 1153052359779156078) (lf 35738221944865) (lf 35738221944865)) (lf 9298240007368016167116) (lf 3424567)) (node (node (lf 128104447402149) (lf 990895278289027123) (lf 128104447402149) (lf 128104447402149)) (lf 14430134419) (lf 8389566549) (lf 3424633))) (node (node (node (lf 1216014782356905990) (lf 138554572243056) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 417827) (lf 891800696679301134) (lf 417827) (lf 417827)) (lf 53332690001951) (lf 141304358756543)) (node (node (lf 1269787) (lf 7084387486198430908456) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 8117360116132747804708) (lf 138001394393243) (lf 138001394393243)) (lf 1892455) (lf 3326223)) (node (node (lf 2885984291) (lf 16577052686) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 1153049062854885470) (lf 106115288670369) (lf 106115288670369)) (lf 131407143362735) (lf 3195205)) (node (node (lf 1342104577880973346) (lf 15839158380) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 1761367) (lf 2040055) (lf 86871619387416)))) (node (node (node (node (lf 1335431) (lf 117658348077086) (lf 1335431) (lf 1335431)) (node (lf 1062952877964951692) (lf 108861987029018) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 794649) (lf 16980598971)) (node (node (lf 7748434236364146507923) (lf 105564391079976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466983) (lf 9932455956) (lf 466983) (lf 466983)) (lf 9371950412022486253726) (lf 70926889525345)) (node (node (lf 52228882882575) (lf 9371900851529957670964) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091067) (lf 1900586) (lf 16980091067) (lf 16980091067)) (lf 1117024664621449384) (lf 3178789)) (node (node (lf 125906229436579) (lf 16577200160) (lf 125906229436579) (lf 125906229436579)) (lf 876635) (lf 141303419347121) (lf 3162463))) (node (node (node (lf 1105927) (lf 136351119769646) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 1900680) (lf 131404458762415) (lf 131404458762415)) (lf 16846135515) (lf 114852675792889672658288700)) (node (node (lf 954862087049461892) (lf 105565599039546) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2023591) (lf 108861986258970) (lf 2023591) (lf 2023591)) (lf 140752589668572) (lf 141304224751809)) (node (node (lf 122606218043535) (lf 9298167936022699835476) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 120958896275516) (lf 12953575583) (lf 12953575583)) (lf 1639371844329750628) (lf 3408175)) (node (node (lf 11745419399) (lf 11811577904) (lf 11745419399) (lf 11745419399)) (lf 7449731087) (lf 2023651) (lf 3285391))) (node (node (node (lf 92369178402950) (lf 123159530176596) (lf 92369178402950) (lf 92369178402950)) (node (lf 11216124835161333678120) (lf 96766418878476) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 139103322218715) (lf 9445872513899808129212)) (node (node (lf 88520954929301) (lf 138554572243056) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526425) (lf 96767761055776) (lf 12953526425) (lf 12953526425)) (lf 7315693605) (lf 3318163)) (node (node (lf 1297089473536073752) (lf 1114163) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 96718788228421268288241712) (lf 130856648556636) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 110620845065368920025317422) (lf 3440955)) (node (node (lf 97318121808009) (lf 2023622) (lf 97318121808009) (lf 97318121808009)) (lf 696403) (lf 16712114405) (lf 3375485))) (node (node (node (lf 113811198828687) (lf 139654889193596) (lf 113811198828687) (lf 113811198828687)) (node (lf 1466531) (lf 891809492772454414) (lf 1466531) (lf 1466531)) (lf 105784551419033653416149022) (lf 9445881521099733975230)) (node (node (lf 1270064576834265106) (lf 8265006128515753967656) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224227824150620029082) (lf 122056797306916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 131407277777095) (lf 3277077)) (node (node (lf 15235080355) (lf 12013699092) (lf 15235080355) (lf 15235080355)) (lf 7121298999747529801888) (lf 9372026984762365821102) (lf 3342661)) (node (node (lf 10994736881380318601250) (lf 15972884590) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1108007568553951382) (lf 2039929) (lf 1294366)))) (node (node (node (node (lf 1409392645) (lf 139648580960286) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060971) (lf 11006967844) (lf 61026184060971) (lf 61026184060971)) (lf 1794139) (lf 16846250171)) (node (node (lf 10182981059645284720658) (lf 102266258800686) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1515699) (lf 103364025614356) (lf 1515699) (lf 1515699)) (lf 53332690051105) (lf 70926620958785)) (node (node (lf 105014166282395) (lf 9371954898024021098554) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135012671898730676) (lf 1062970465587003434) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 8255299691) (lf 3375401)) (node (node (lf 125906229469349) (lf 11006828580) (lf 125906229469349) (lf 125906229469349)) (lf 1925325) (lf 1153054011731837104) (lf 3408231))) (node (node (node (lf 10134560903) (lf 123157382692916) (lf 10134560903) (lf 10134560903)) (node (lf 855780697969049742) (lf 78074720927756) (lf 855780697969049742) (lf 855780697969049742)) (lf 14967070875) (lf 141304224719085)) (node (node (lf 10671562903) (lf 123158187999296) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 103364428267546) (lf 4362543157) (lf 4362543157)) (lf 140752589652128) (lf 141303956250817)) (node (node (lf 8191210140627843104918) (lf 9372026976508780085344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 130854501072956) (lf 17114325179) (lf 17114325179)) (lf 16175177963) (lf 3309873)) (node (node (lf 1384489) (lf 990888681219186736) (lf 1384489) (lf 1384489)) (lf 16040845519) (lf 2056403) (lf 3359091))) (node (node (node (lf 17985282052) (lf 123159664394326) (lf 17985282052) (lf 17985282052)) (node (lf 11879702697) (lf 120955675049996) (lf 11879702697) (lf 11879702697)) (lf 9298167940976811344076) (lf 70927023726687)) (node (node (lf 101715631349909) (lf 9371954882630858309662) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622809) (lf 120957017227296) (lf 16711622809) (lf 16711622809)) (lf 130307497681061) (lf 3244301)) (node (node (lf 123708011454617) (lf 120955406614579) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744829) (lf 130856782774366) (lf 141300197744829) (lf 141300197744829)) (lf 132507192090855) (lf 3309885)) (node (node (lf 128104447385737) (lf 14764925020) (lf 128104447385737) (lf 128104447385737)) (lf 6241820693) (lf 16980549845) (lf 3539325))) (node (node (node (lf 113261375897743) (lf 116558433779736) (lf 113261375897743) (lf 113261375897743)) (node (lf 93091568025198314593337380) (lf 1153030365788504078) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 123710025162911) (lf 70927023841401)) (node (node (lf 119857371898002) (lf 7822230230848925761582) (lf 119857371898002) (lf 119857371898002)) (node (lf 35738222026805) (lf 140748495257636) (lf 35738222026805) (lf 35738222026805)) (lf 131407143297191) (lf 3162395)) (node (node (lf 55528894275619) (lf 792718200235491354) (lf 55528894275619) (lf 55528894275619)) (lf 9445602264933327044768) (lf 70926084202605) (lf 3260747)) (node (node (lf 12685025421) (lf 17180917879) (lf 12685025421) (lf 12685025421)) (lf 712789) (lf 141303956185273) (lf 1523770))))))
set_option maxRecDepth 524288 in
private def p31286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152642c287057531ce5a583b316891d763ae8b348f53021c04d475d98e61ea43ae8395169229f429c83b50f561eb45a287c90f6e1dc43c88c8516860e4c643c3d908a132161d584b10866118403283d5003a00cc1c28c8389ae2bca621c4b31885320601780e303b6016263fc66b0aed31f62ea865898f7185c17a4c71805601923d4cadb0eba31e41a7839504b61cec3ea87a918e131e653e821d16112c2e3e986ff16152b7656e806498ef0b5c1bb472985ca316c18487290fa61d6a63ac49d089d316e1ca8c62961f2ebc3d3475d8eba2cd256ec39d01fd1d763ae8a95020e047456e4b0b8726300a56ec39507262d2456085390f4e1f4c37f80f505ca2c2254ac3b115292b4e01e80dd00a12ac61d88129152b315c5174a1b84320d2412d475d8eba2cd250bc033041d1d763ae8adb1436041c1a78395168a2d2429c87a90faa1c34422c4a302a51d7659a8c731436041c09c813315620d3c50b834f04960e543ae853909da2c3c17288451092212c35d837c8ebb0d3c1c987a70f521eb43e987d50f6e1bfc386873b0eba1e4407a80f3029e096c18682e50106021c068821904f60ec403e800f152a0e4c5e480b507aa11445854ab19436041c1c98add15622b4c3d34a1b94360d3c1d8839518e2316c3d44a1b80ce0ec450d4c7394b60e5403086e30f361ebc638c539169131be3d6830918db1edc3ae46e58ec21b92561c03d00f91c463db8710942f0ec41ca8ac3142e14e401e87a900fa1f5410c8c6b8e76096a634c7290fa61ce2633c7d50f192b4e3e986ff01ea0b9456947a18f421f443f3443b892210ec1fcc5f507f13196628800f00f5318e17281f298c310cc2494c5b8faa1cec62d4a6f886619ac5374c5f886629be2578492943729bc62b8a1a98bb177c3294c5b84b6086403f4c59811e196a62bc03d00f531560478c53887e03fa628c3ab00c92b761ca853915b9313e2fa85f1092d31361ce839b189717d42f8848c98930aac2e28500988f076c02a4c4584f60692558c12902662ac25ffc05d010e2ffa381c7b70e05310e33584929883010c1c64c3f847e15ea61ec39f0736163427b8570986330c402f4c3b8c6214e461ccb7d00c130de24a8792986b0d941b982ba986709e413b801a98632df429c4c2f983e2dd20a6c0d1029a01540df825c985b1e6c39f4c2b8252123a614cc2916b2126c5b04c298942129c5a84c2796ee0aec1c6838f03560ee400d83cf07ed30960f38c2381c2015202ec01f00b93086029805105b603a260fc123024e0aea60ec01f1837018c5be8536892b1e6c3d74491892a0e842484c1987460e942474c17818e0fda5f3c5f1067e2f9a33bc5f10ced0bce18b86170ca50a3e13a831305220a3c179803503263056047801a982712c423247838f060e62608c33906f118162f786048c1317bc3044c0f8dd230363ea87a8973b17bc5ce4c0b85be2e72174c26d05d1302615282a102751f863b187658fc61f821abc76506ad301e216811501e53016158837e9807021c0794c018eee017a3b7c7d50edd2ffe0798bfd97061b6a5fdc0cb17f30f1c1fc47778dca1d843bb47df856a04ea3b4c7690ed61f7a3a3c7d10e8d1d563f1875497ef0d0411f4263866a098a5fac4db0b9105060a0828084c706b4131823e97e716142c18b6897e30cdc1bf4bef868615d2140c26b05011ef62f886110ce51c963de87248f9f1d9c3dfc7d10f9d0a5613982948e8b09d43df41418e8a1f3209ec13d056205025f6c15117d71b745f4c7d50e191efe19982f28f471ef43d146038bde176c16986028db31b643df85a88ecb1d943a2c7db0e892f9e30e86768e971b643a5829c8e471d9c3e8872297cb170415d4be384660aea5f0c273051d0a4e139829297bf1834173c26d05cd091628e85388487090c157824497bb2f6404e4bdb82e606f25ecc7730def1edc37b4bd7878e0faa32dc43901fd0a36139828c8caf196c2d68656977b17d406183c707ed175e2f785d7178113b613a82f285bb17bc16e44e78bde2ef21c0c5f3036a132428040ed89ce16bc27640e781da0a94073437d87020a841be42dd85ba17643034bd5925624fc34e8942928b24b44a28685128d1ace35983390ced2f4e075812b05752f461b8836305752f3e3d58bcd8f921dc25e5c2af06f12f261d58bc7806201925e2c2d90c1115862f782dd0c110fb62fa8561074e0f34242861b07ee0ac433b43e787ce16c41f64bc38b5a16fc1f24bc185ba181a5dfc2df0c112ef616f86069777175c3004bb9819612241a283f70b7e19da5dbc021176b017c12c8bb38dba1f5439d4bb180f601f4029805101960d0416d8b76975f1f4c3944bad8dc22eae3db87908daf1b5c3984ba98a4a0e9a5d3c0dd015d1c6e3cd871a974b192c2e4472b8faa1caa5d1c22500e12dfe5bf872a974310fc1d34b9f8a42087c0f84b9d8baa18125cdc01700262e660f28052972f014c02882db03d51f063ed87c0972b160429b4b938a3a14da5c8c29d0e861f8c3a54b8f83ae014a5c6c4f707192e2e39487d30db52e260ef8052970f1b6c373c7d30dcd2e1606d82ba97071f4c37f4b818e022dfe3ea86e896fb1ebc3cd86e296f71b7c38cc7c90e31173e22485cf0c6d2de61df857896ef17cc0d882ba96eb0f0c0404b738372140a5b8c0c307ed074e0f181d30575066e0c6819b0035) (ReplayFast.packedGroup 6 0x2ec21f6c56907d9198e1e18cb88bf30efc62144f18bda13c22f4c5e90bf117ae2f586628cc317ac330427f84d609fa141c26b05051e6e13a8c7a8f2f0f04663477f87762e323b5c3bf14dd1d663b587588e4f1dac39347618fa21dfa369c7d10da51cce3b087328e3b1d8438e47078ec21c1a37dc7610df51bbe3b086ee8ea31f543a8400d8faa00323c4c7db0fb11cd63f187348ebf1e6c3af477b8f6e1dea05dc7b701751b563e486d48f0f1f243c446fd8fa61bf2368c7d30da11e163e987b28f031f4c3cb45a98f8e16a23bfc7c30b511df63e285a8878b1e1c1e2477b8f0a0f121ccc77f07311de63be83988ea31dec1cc474f8f020e6237ec77907310a763a8829c8da71d3c14e40bb8dfa02ea006c6d300191b5636a800c8da31b440064c0b8bde302a5e2c3cf182d1ace2f886b2977317c45dc4bbf8bde2efa5ddc5ef17752f062f78bc496e717bc5e046738be219ca17dc27505f50be613a82f88cf717c433d46758be219d2303c5ef0c0d18062f786008cf317c433c409784f2025a148c27305212dc62f98b728a0717cc28145018be614020bcc27702f1285e2fa8b7087ef17d41fb43fb8bea0fea2ebc3c3142d16ee2dd8c488a17142c2eb47718ee233fe52c8cfb8f8228b23b8cb3d166a2c845168cf3153e007c67f8af107ba135c1c287710f921eac67d4cff808600bc5c74cfd8576037c14380ae99f7334429b4cf987760e9a650c437194133de36e86e899eb047c08d82ba99e7010c678c0dd19df00b40284ced87ba0272675c39b07421182674c11d0cb6059c00a809306c20dbc03c8ce784620aea3dcc79b0f71336e28e8c1c99b3197c2ac4c2b878210cc2588c2a99a3147458346dd8faa1b72655c0dd1955333e1b78cb68dbb1b7402f4cb7807e32da666c361046e09a265bc041057532ae64580b0994f03440b14c8b802a013a612cbcf0a6d1f061d58c708e9b0f7454f405983ca015e02b800f00b11cfe318844e887710ec59a4729805a309237fc29d0b521f043a6452d87b2113221dc731199e1cc437f873f0876041c08e8ac116120b944128251194d10ee398843b18e61cfc5a389d713a60ec450b857d049601fc03d8219047a0054007804516120aec6718add0a5a1ca456048258726322a394c72905ca094c41281dd041d30be0ee82ba8e7f1bfc21d873118e615f41d88623185e12d450b89d313ae2d1c39f81270246323250bc047047601f239fc07f00f608ec11e804519191bfe21d86ff0e7d1ebe1bb82cd05ae02ba3c6c2cf015d1cfe61783b1072a0e4c5a28adb16922d0c24f834f089e1e4c3c6879b0faa1ebc39f875f0e1a14ec1868a17020e2ac254ac12d0575285e13d84cd00fe01ec10c800f002e09540df8181034a2bca37fca950876092c50b86fe994310d42e446ff95b62d140838a5b00c21b743ea870d09462ac2296c4ed05f214b465c443b8e62333c1d886ff025210ec6664c7d887a31f237fc731199e1cc46688393152a041c0998ca1093232dc1a786ff19b632aa37fc34f0726336467382e501ea1bfc3e9870b02a5339e56286311595336658c8631162532de66c8cb6994333446668a95020e04cc1d8824b0e6215f46508623196e0d3c65584a9100d3396647857099572b146558ca6996f0e4c56a8cb7156609446454ce38496084a666cccd0e6133863c687d50e1a054a66fc1e70575337636b87048ea70a743b5875299a312bc398857d04960ec46668a6f1942041c099862319a131f63658c7d0d99336e0a98be9089d32de56a8cb715651c063ea870099b32b943188ade97d32fa43c64cd78a2e1454262850299ab06fc12a4cd38bf61b3a668cadb15822c241a78cb6999f2d242c28b4c999b2d242c08b4a998f10fc0998cc699971f5436e4cc986aa21323c8c7910f6e1dca663c0ff198b005403d4cc3823a3162660c61b0ced32fe3188538997b2ecc12d4cbb807a322265cc66d047a15da17bc275067a0bda65bc2e5194d32d664783a699671bfc04e87d30de131e61a7825a887701ec02284b30cd610ec63c47418ec21d02611c1db1845329e1c98ca6996300c404780b6995f28641728a22995b2b3c1728b1c99572b141728b1299530f846474ca7861203d45c1875a994319ac6504ca589521132651c0bf1841328636586c505b20ddc09c823d09260e942bb4a1b8d96286c2bb47318e622cd2379c7d50de5327e158837697f717d45fd4c9d81aa027264dc0a30deb1f2437a4c998dfe1f4c3b6475d835a090217ac27505e91cc63ae824b0e62285c6174c978dfe1f4c3854c95895e0eac649c43308c9285e50b8c50992300f401580528e2b1d8438a4bf98bea2fe2647c52d0a561722398c75d0e6230ba63cc129188530be5a4863116852ac61a781528e631d7463c8ab1185e31cc5a48a5b168a0ed43988a7c9917316c172872f0e0603d2398c62b169a12d464583a50e61322e3118464985f188c609c43318252ac663c875d073e2ac46398b4914b62d1431583b5169a29f425a87318c562d3401189d313ae188c1d8805f0dc61e6c39f8731168e163464585770aea19b427c8c8d054a01146174c8d986a0aec2ff86ce99170e5410c825b16120c040f94ab198f21d745a4862b169a2ac453e83b716962d1c2c6880a98f30ec452d8adb00c20d3c371879b0e7e096c10c8c7900fa00f45174c89805a)) (q (ReplayFast.packedGroup 6 0x28b40de8c7114b135ce24d844c97430efc5d04d718086006a6b7c6290b0a14e263ec5910bf20dd4259866b18f935b610e8d6b0dd201c26b5c51d0ea133fe0de8cfe998f331c68c416982d235a6068809c9ac70e6c0324cc7967e358c6634d67884235964e581f09ac72cf42c08b210afe2d041ba87b70a36059c24c84b3167210841ec86fd0f1611326afccb7009d331e59f8cc71abe2c826b0c537179e34ba6afc22519f7019c12187fa998f2cf428d81bd14b207ec5838af1045a2de60b784d703e22c3c29b49cb8e661e0a3dbc1bd14b233ec59b41bd967a06f459b87b71396331c6ae8b3f16f229ec59a804919a31dfc59d4b799aba2cfc0838395072615f41da8b351672048455f80610db633443738b83164203cc2c2800716822cec036866b09ee08645bc4d5d87660edc59c812914f5331e0308b3d0f6e272c6638b3f076206f459b8d5d14f63474590843b0ee31dc459d4d5d998e2cfc1d88395076a2cd459c8d3519a22c8269ac57d0b0a2d0459d866b0bf213dc674c3a50ae1334637184950afa350429d84cd145a2cec0f284f70a21331e1db87c314f5272e03089cb00c22cf466886e117561b6c6748b3d037a2cdc37e841f084e331c55f8b411a1218a454f84a71a69356e0f28d5981ba015a674cce9145a355e0218b349aab16fc1fc4ce98f6e2cf459f858116422cec02d8a2d03ca33a26a8c3d9070935360f282689a3f08b40f847b78f6e29ec6a88393072a0ec46a68b350092018408e8abf020e1b8c36d86d7170603cc005807d0432347a6a8c7b714f6353408e8abf1aa2354e36d80609aa306f459b8b3d19a234da6a7c03d19e135363db8d189a97331c5a04bd3846a0bd250dc3bd0092086404047b7837a2cdc59e87b707260e541db83b5167e2cd459c8bd31642286c0838121157e018436d86e7170603cc00387c500d9286e0308395076e2cfc59a83b516722f4c59083b10dc6125461685390c4618a45a084b30bf219ac1d28a1b0b1a2cea5e9cd410a721ec4372805d17a62a7a6a0c6291a8212cc5a047b78f6e272c6854d4982e6006a4e5c1bd167a1b6c59b8cd11395351e1ba859104d11ede3db8d0a9a8b1d643f44d43887e17e2697c3df07091ede3db81bd166e2cf46688d2e9a83188c3148b4106ea164469fc66b0d9534f606d81d09a77126469cc3db089934be37184950dca14e43148b410f06331e20f84210bf22ce23dbc1bd166e2cf459f87b7198e0182696c1d100ad33f601a8cfc9a271ee42ab4cc78a361b6c4e5c9cb1a6e2afa4e5c1211a59271e02180528f6f2cf459f81bd166e271c4e587b716420184112851b0dc61b6c6638495185a1ee4373853904b2096c60b855700e201cc314862703520c9416385eb00721b4c3f347b7967a2cfc0de8b371a2634bc4e489cd145a018c00e801f00422a7c57880dd03ae05841b087b69a5f146c37186db092a34ba69bc4270df934d61ed84529a67109c698c08701ed34be29c8629168212cc696cb391a57108437e4d29805e34a2689c1bd166e344c59e4d2983ae013a689c16706ea2d0432b8629094e2342684c08f01fd333e1b08cce971b0374644477180922e320dec1bd0ee229ec08e8abf0f8e2cd454f804919e228b2683c23900f92f4e6798a2c837b1dc453d87c303791dc60de83b1076e2cfc59a8a2d008634220decb3d0ee22f4c25a8b410b0a2c8459d81bd02b601645164bd397a6342a674c215005e014a5e9c1bd0ee22cf436d86e719d22cfc6838a7b0252047459c8bd3157d341e0838a2d1a26341c5904d2789ee15d2689c57d1a26056402c8b3a9a2727244e6816b017e03740718a9f1a4a07446894d25820e04ac08f8b39157e34862168bfe99d31b6c2be89c9139a15fc28d858116822c8459d83751a4229ec6748129157e2ce4691c42d0df9348636d86e70dc61b5c0838a2d03ca09a410c80750012347e0f88b06837b06f468547b782c2333c02740d781ae037c15d41bd8ee215f459e86db0dce1e040de84b5168215fc2c28b3b167e2c8468f84b1167212644e489cd0f6e2afc32d8011002a024c51681e5009e3334071815f1a270aec11982689a0b0eec1c547b7822a10b423b83ef166a0eec27b8391006e01ba0dec771167a06f42c08b3f1a0a1edc53d4d058ee22cf40de8581167e16145a0876b16721b6c37186d71a0a1b9c6894d1f94f6347611c8d1b878601fa0decb3d0ee2346c59089c9139a347455f865b002a00640498a2d02c6059c07183610576074411981bd09f22cea68ec6df0dea28b40b180d101ba2a7c00f8ced810e33b268dcb21167e15fc5a0837502cd346653d87d18fa228b23dbc3c30f6d345e1de80490101345604780b09a2704546834d1189f206f2687c6e91a1b332c685c02300bd34265c68b3a9a0f1f140394d05957e10e408082e3160e340e28e8d01843a07ca663c6db0dce1b8c3dc851b044a305c03984730df932e630e833f05e931ee1dc8b34989304546038c43800e01ba3b8c7710496016c1094c178a3608942ac4bd3885a2c1c5d8c51d0df929be024877e8fc707c400480748fb713bc1c641d183a2078415d47d987ba0e123eac3bd009201ea3e9c22d160d1f4662b83bd16691f26038800903e11f1e083812917fe10b459c479f8f3e1e2431b47c5843a2c1a3e1c3b10f6f01ec0248b348f6702fc5e94569807a) (ReplayFast.packedGroup 6 0x10c59d877f167e2c1c28d87d303e137560378b3b076e13dc59f4dcf876a373a6e9c087013937462bf86369b9f043c0374cf799ee01ba6e6c3a90c960f8c2334dcb80e60e4c1db83b501e62cfc59c8abf1b9314945d04dc780d62b64083810918b22afa6abc3b1076e0e9c2928b3e8f8b1f140fe8b20918f119c08187c7867a1e6a035c7c700d60eb4442cc7114591f462928cf88f8f28b44638a7b110a037454f8a590f8e1f42463ca2d110a037454f83dd118e34961f38802919f1ddc69748c7945a221406e8a9f01c62cec46381e503be075459088cf15e1231e59a8a2d110a037454f806b16760f740688a59004627244e688c7157e021c04e806319eb1bdc37048c780860ea421c88c70cb6056c08f812108c21f0c5de8c7b89f60e3a463c01100a522165168b3b139227344428a7b00ae079c0ea8c1f0fa122165168d5714b228b459d80231b8e077c02f86e117561b6c5c181e7118e00b467a8b371b6e020c0478abf084e301c59c8c7b166a0e3428483d9089a105420b888499eb28b4463802d14b201ac59d80591642008c6e381df00be1b6c37386e30e36079c0df89c9139a0ea459a8cf507c60f845f08db9015e023c0468abf1a4a0e2c1d3843307ed34961dd83b9167e2ce41128dc299eb01ac1d48af1016609ec5f081830c9600246cd8466918f29645168b3b00b22c840118dc703be2bc402f86e1175607540f38a9f166a233c59b83df0bf20f9c59c887f0772106c1c68509118d233e52c802300be1b7c37a86db170627244e68d25119e2afc67a865a919f021c4674d2594b2008c02f86df0dea1b6c5c186e30dae27244e68083119e2afc21c80930576372469281009b930b8c5838db5843a05bc0f748cf80d60f741d48a59004636d404e8b39082e106c60984b1119e19145ce4dc780ae28b205cc5db0171371608a8bfe9ac300bc6b047c7823a1f1c55f4dc3876a0454039418f811e02bc0c7801a9b8302bc2f280b085ef185c17b4dbf82520f0462b4dbd8786175c60f8c569b7712d42324d078786341a6dcc5290a4e17226dbc0af016217945f04db39b662cfa6dac087180d36ce5838d1f8a4205bc68f4db18dca1e0a5d2c3a9074e11942948ba49b5f32842e48529074d36b63a887989b5714042e183f69a4f14941dd85871a4d366e219843916722afc1da8d9a81730b4c30240b3817200440594da9823a02026d3c16f160d369622085c89b470ea42a78da18c9632841d34d9f823a34226cec521160d366e08a806e9b330f7c04e4d9783a2013a6cac63f0b91364e1d48d918c8a153a3e4c6e30db61b5c37387c89b1f00240384d8d804205bc0318b8b173d362e3e180569b13079459d4d87975e361636d80629b071b3c36686110cf5360619f861d0cf52fd62708bf49aff13142804d7d872a07c23d1c6a50ca90a763d1829c9ae72e2c0f84d6f80f6011415d4d5d8c46114267fc3c707ed32663818398971f00bc01e8b8e98fb109c07b4b85884211323e1c0e317091dc61fa80ce8bf310846b940d78dca018a035c0d7076201ac53d87c31aba2cfc3b88b34837b3264601406b960e01ac107806b1642087459e81bd14b2035c1da8b390bf2041c59a83b7167e33fc59b83950066019463e87a70dce2ebc0f88d41801201b263ecd6f16822cec61ec66b187901ae59e81bd14b2035c1da8b390bf2048455f83b7167e33fc59b83951a8207ec578802909ae05bc69a853b00d61e9c3d586d10e322f34041808703120e1454f827b07aa00c405b45f981ae0ed459c83b7167e06f452c8cff166e2cf463e8a9f178e0e742fc8b410cae18a44074d6183be013a69ac4d702de14ec58781f098fb2cf40de8a5901ae0ed459c8b35076e2cfc67f8b3707620e541c983df18fa2c8469a8d6109ae2bc40198065073a17e45a086291ade1eb45d5845098fb33fc59b83df0132035c1da8b39076e2cfc59e8d4118fa195c42ec3e710b91f0e3e180d69ac3009c6b04ce98b1a17e43358ce8994f1b5c0f847e3800a07c23dbc66b0919035e58387e3166e2cf43db8a7b194e04a459c811d157e10b428e8779179a035c5788d778052135c6a840d7837a29643db8a7b194e041c08e8abf02522ce421687e3166e2cf428e83990e06300c54f8bc707361d3c24a89c9139a07ec5908d6f16822cec06b804700fa06e41c68b3481af048c0938c1f186a035c14385ff03ba0b823f1cb3d037a29643db8a7b194e04a459c811d157e10b40838bc9153e2c1c043851d07321c0c07947b7960e06f452c8ca7020e1edc6bb8b3d0a3a1e0c3bc8bcd0e661c743a886e9145a00ac6be8af103f62c8410e87e29afb00a426b816f1a5e0e140c48a9f07aa09ec06e80b89aef109c2108abf02422ce26bac11f02060bd43cd85bf1a9716b469dc3eb08cd346603a8b7f03e1329e68c8ca7160d331e0df82588a6714cc2284c99993234ba653cd75073a2cf43db8cc70a3a28b46bb8b21043a34ec68181f105c600240808abf084e329c3a886fd153e1ba43d380dd00ea35bc0b18115168212cc59c4ca7804e0f7c6534d3b975e1b5c3d3874f1ade352a653c427010e1e0c37e86fb0f16027469d8ca69aef06f452c802b167a1edc66381fb15e200a426b8d771a5e0e1454f83d501ba02c46bdc01500a135e60b781f09aef1dd43b684950dfa14ec2108d4116710e2627b83889aeb))) (q (q (ReplayFast.packedGroup 6 0x2cd62928576964304cc62a4af18bc62c82516cd130e9d272610c81f28a5b08646fc406b85ea187c1d3400d80d614b4006803113922cd471f8a2c95b336b423b4abf8dfa36223b7c51b0ede1f1253dcce7026f04dc03d48858a3a14dc3b7c4950e9d01ae296806b15b222141d58b3714f61ba4633876f167227362108ca48edf29ec374876f145a14b444283ad167a0eac59b839d001a00c44e489cd1b3a2afc0478d0902060cf40978e4501c232dc15d83d9003637540b98af09c8b14b401889c9139a02c405783d51baa2bc41438cb71c17352415d4dd58052135c1c24d9d94f61ba4633852d110a0eac59b806b15b22cee2138ca494f714b444283ab166e003453d8abf073a023c08183d91a120cf41d5880317860bd253dc885145a003453d8b3b0736367459a80431baa0e326cec52d110a0eac59b8427001a29ec59d806b15b2001c0798b831b131e2c6524d199756329259dc06b15b2042459d8abe967f0e5c6524b3b80d62b64083810f1a1210fc59c4885910a14b2590c1a317c1003629689c9145a00ac0068e3f16692c1e23b83ef07151d360218e4a801b29ec0358ad9166a393c59c83b5021e36245908a2d00862cec3bf8b3f044a367403986e90e561d3400680091c16391459e400d801a002c68c8b069c9f2cd451680430a5a00ac0358e4d8772392e1c583f51841392612188a29c8f08940394d89945a010c296802b1b12014a722cb071c87087454fc51d03e11f1e08282e303e905fe08187c701fd00362968a2d00562a7c01386f30ede0034051838502da09ec0bf84cd15e239060ef81a49c7f0ef4021838d0ad20e2a71ec00b03e12e8e1db8ba29c7718a425584529c730b142f44e37856a0902705c52d0406382a71ac46508c2177c30985c89c67021c6f9433f8c3a0cfc33a4e2f8872050c716c33d0205389e3c486349c4b041c0a84e19878e0fa270bcbab0731380e5c28dcf1bdf1bbc3ca4de9820e01ca651cca300a132961ec8ca4899306d426481788f8b135c5ca452d8f8a29ec59a83bd0a59296601e8ce703a2038465d452d8a5a29646d3c17b04192e5628d8b9494b314b46d38a590a5a00843e28a7b145a00f403e8063171637ba66fc0d100a933460ea8cde8a5b29644e689c90f8a29ec5168af1166a0ef46f48e03164214b40478b07005e00f400d816d00c21b8c36b8b9f19a22cfa6f4ca59153e007c6f487c514f628b401e8b35077a2bc401789c9171e2c8452c801f0a5a273421c805d0dc61b7c36b86f51c4a01540688e17167a0ea43e883a7167e386404a8e1309ca36e270bca2d15e200bc3e28a7b007a389402a80d1166a296402e86df0dea1b8c36b8495171e2c8400f8b3b0efe2cfc2c0851b0a6e13347098e169c4b28b47168af08a5b296429686e100c114b67128b3700d62b642548abf084e2eac2964e2594b201ac56c8abf0046018c37087111c5e03447128b390216128c0a84e258f8a29ec59a83bd139a27245168e251c4e2cf41d4803d071610cc1f88e31874e37346dc4e2f8f8a29ec516803d15e200bc02a8e2d83be2cea713ca59139a27243e28a7b145a2bc459a83bd1c4a380c5908abf0046018c3718c2d0db600f41c6802f16761dfc0ef872909f62cfc02a85810a36036415d8e27167238ae2168e2987661bf2713c06b15b21f1453d8a2d007a04e404082190686096c62f8e0786aa2d02701c03d1c06381a712ca5900d62b6455f8a9f1c47021c708c01f1c220172673c07b19ce01f2710c2d10521387e04e8e1d8df61e5270dc44306760bd270cc7c514f628b401e8e1780362c1c70ac16d173d384e00c8083034a09ec04d4e118dbe1bd46ef4e0f847608f415d4e0d87c236e2705cb21173e2c1a704c10b02a5381e01e8d288807100c0a84e0582720aea701c07b00fa038406c8ce78682339a700c3cf07f12e1624f8b849bd3296459b806b15b2018c3708bab0e221b7c37a84a9153e0f6c06a844d02a2107c21381071bd22afa6ffc007013937f604781029bf70e9c081861f05e937e608380809bef020c00580b704f606226fac2e90eb216a26f9c10b085a03ca6f7c21904722cfc5838ded8a4207c254ac13115291f1652c8023145a29640358ad90f8a2cdc4e489cd00c61b845d584a9166a010c1ec85f9089a2ce420f842707722cec55f838b071a37b41fa84fb1bde0aec09a8d089be332e424b4def805a03840284ded94b21f1459b806b15b2018c3708bab0e221b7c37a84a9153e0f6c06a844d02a2107c0838de89bd7038465b4de980d62b6459b8db3153d379e00b81a48e971d2c38f81c89b9714746e3c1f5171601826d9c0ff1aaf020c64ec3db19391f4e68f8b7f00e51f163e983a9166a296401180630dc61b6c36b86e7170636cc54f8dc71aae00dc00387c51b9537961c28d9b881a104c0a84d578752366c6ab806e9b67008c0358ad900c61b7c37a86db0dce1b8c36b83a91bbe001c5168d9b00861f146ab80708f8b1f1459d8af10efe36ca6f1c10f094637866e781511baf1c4437547d3966a296459e8dd7000e00dc011806b15b2018c36d86df16761b9c37a877f167e0edc6ef8a9f1b8e1f4c0394ddf87ba32726eec02f00a1375e0118dd7153e371c5168b3b00861dfc59f83b719ed376e06c82ba9bb3013415d4dd7804601ac56c805d0dc61b7c36b86f507ba035404e8a2d0016) (ReplayFast.packedGroup 6 0x9b4137821d03dd326e64d86de9ef303dc4c7470f8dea1c3a7bbc26f04d600840c14f7584da09ac1a783069a7b10e42334d2d9a5a014469e80529a5b010401f87c31a593dce0908c529ee3001c38686f301393dbe36f8f6d979a3dae1ee8dd4976f08945db47778eee01726b1c2df0c0932ae0168caa835b00f401580651ac60e6c0d68c569ed30ee41d34d1389de344a7b3c0ff074201ea7b2c7190e593d8e1d98a2c9ec30f642fc4f5f814e006a22bc457074d32166a48c849ebb108422747d7885218de36c87d70c6d3d6e1d588c7811e10e44638d089eb31b643eb4bd3888601fc5e98f529cb710fc72d4f57884e3b52583c3b5160d3d561d58e669afb08746be8eec9bc310847144d45807a341a330c10f1bc10dee0ac837a8af30cb430782e71a8a19822b9c579074615ca7a9c08f01f935260268d489ea3030c0744f4f8c1a18da056c5e5015a38827a6c34104913d2e371805e9e932e2c54f4f478eaa1d0a7a2c33b047d0a062e882808ed30b242e583010c1a0d643b486349e871adc16c8b9c9e8318341744f3f868619e279ec60b0bd53cee19d85769b2f04940958d969e732ebc5c181f303de0e5c00580f68fa70edc3e94edd80463b725bdcb7b03113cde32484649e6b183c2f540f38bb63cd2037c06f01e51b4e01c803b0da53cd616986069e670b4c2ed8be09e630c742334c6d98da1b82037c39300dd3cbe10c82689a6b14841168d34982316fc33a4779979a1de2356c2d90d5a3042796c11d15ba019400a839b00f506b61a0805100a63a8465180e1035a0aea795c5d909cd3ca60dc82469e4f19bc09584929e4b109c1728ef519ba39f2791c2db057539160398e4504b51a8e1a8862d0d453c8612c82c704b53c7e0b78b9e8c9b19342e44f1d8092006a78dc4ff05753c6672282589e2f323c7374f15843a0962789c131011e37ea73ec5211cf93c4631d85c898cb0f040948c649e1f0b441464f0d81aa0542611c02f18453c2e01789c69e1303440ab4f07867a0aea782c08f1a12110432d8f039b820f940584f01802e0e041c64eff8aae3bf639987ba9df7347c5c5805c9df31c1477bc6d703e93bd617280f69de7024c08d80fe9de30b3c1464eef975a0182776c21d00e13bae27284df0b913ba6318851b186113060d484c109e13b9e29283a91cde33041d347e78fce17aa1ccc51d05ca0e643a787030dae03dc0058e849b9f127c210873e960f10843c086e7093e373c0878037160d3b3e1aa8ece9aa3135c03186df179a3542772c0cb07ed3b8e08e87d49dc3113c76fc0d70f293b766008dd49db710fc1f8809507a53a9675280629db304a43ea4ed797fa018a728c433095e394276acea500c131ee0268c7a9bb3012c6ec4ed38f8228e2768c13302093b3e25681569d9b39a41414ecb85ea040a43dc27d10f5201602483bd07150e261dd838886f70b5c1bd4401901a200c20088049bcf003c6f34ec9829e041c5ba4ec780320692762cde7009d3b0e06a87f49d83200c1c188089d7f120c1a286789d7b0fe468983f69d7705cc0178041003539d627b8575047e01241fb8390970309d41398b8099a719046694c498c92118a5c0c36d0c920c7a49cc1990bcd223e5c186e7076a3122446c4db1941222e6e18b810dd2000c36e47e5818e006a20dc4fd072110263058e750c6e1e243f2435b864609340d3835a880b1014204888b082a2232204c41b082e24e2202c4050812102c4474e398b9a38e275cc5f30be215c275bc04b07193ad601a80ae980f021c5c0cdc31702301a753c3db1d4d3ace2c085389a3334643704eb180460f7c0438ea71d5f105c04e4ead988603ca755c42701e53aa601580509d4f0174752cbad089911a6021838a88c7118c1ce84689d470d041204d41843a096c39d87390e561b9c6a08a9e9d43032405f80509d3f1c440a84e9d8cbe11e274dc5210afe156403186e50f753a6621f8121091d3a5e65b80529d2b1f0c6cb4c03884e300a749c3db0bf13a461e18c569d1f1e442284e8d85ca1e0c39981f29d170374016836106d60dbc6db8cb7011a365a744c3ad178d35d66ba80fe850b038414280ae9d0f1b8c376805f000201ba742c51d03e9358e0158d6315850d6e163835a9d070f0c03e477d8e4a1df2391c6790ce60a842d686048acf159c0dc85008d6710fc080461588fa1acc2df8a168367006c61981b305750d6e0e4872306b5184e3098615074d3a0616f80ea865f0cbc3304e7f847a049c03f4e7d843e07ca73dc0430efd39e61d5846096e71b3436585d516e539de02483bd00f939d63058660864f0c9c1ac4e738b5616e41f54e718c2219da63ac42118e939be21983bf074d39b6010805e9cd71184234841f0c46306637e87a70a7112361d18c19091a0d1433a4e698e4a1d22716ce2d1a11393e2198e4e9ccf10e42304e65874a1182731c4af0f6d398621c81028f6f0efc3db4e5f873239765d5844a9cb704846844e598bde143a36ac6d50dbd395e1e0812900f5385e2fc84211c2d39560948166988b191425a8465074a153a050cc450141394e084806e8e3b1c743d84e518c8a117a0c3c16f030d393e1e0848e96fb2df402f4e4b884e1d4268ec1291a39391637387389bf312bc2324d9d843a1b9c5d78ba300122a7a6c4c4fb0575344e1dc838c967b10fc0a14b39899a311259bc41f0205)) (q (ReplayFast.packedGroup 6 0x11c67349b180921f540918ce6935317cc2fa80490721269608e810093470f1c1f24999823a330c21c865b0202005404a898f05ea1e6c6a5495580460b944aa8062931f08d409380789317078402b497f9cee08d41188ed9077a01240f0838d0716015c2f98a170b8e1f0a4bec0dd197525ce0f08e77046a08c43ea83bd007a00b46ef8cbb1866038452c85bd12e317cc1c841e19cee08d43ea83bd1a8a00f40f281e1071a0e2c2dd80cb16ed22e601e88af986638fa43bc16f1bd91cde1d48dae8c670ea42a783a508bd169e5118a351476169621085211c510c2e2138421158d0a6e1e0803d14f50a66216810b01e909c601e802d173109be13c82750205031606280bf1d6909b603d812d19cd01a669788b910ee09c4136802300be1b8c36d86d7170601a445789a3130603dc1cb8f2680d3008c137827100be1b6c368803710ee01a44bf8d071bd101a6011805f04de1b8c3af86d7117221dc223806905360a641368531135207bc4e2822f0e6e1e242d385a504da09ac4c8800d06160c1c1a98632917321dc138826d04de008c02f86e30db61b5c5c186d1006e26a46e381ef138a0e5c28c8219117209c413689f313062dd408380f89173008c02f86df179a193c1d48d3d07aa0e14266854f13e6161c4f3487792e621dc011826f04e2017c36d86d1006e1b8c36b826d11722ff44b8897d173e07bc4c782191d0522e6011826f04e2017c36d86d1006e2e0c37186d704da26c46e38b9f03de0e5c501821916ea041c08e80f9131521de4b98877115f2644636800c90ef25cc103802300be1b8c36b871b04da09bc13589a9133621dc0f78f7713e6279c126824f0b0e22bc45c830f118125ce4b989b7004609bc138805f0db61b4401b8b830dc61b5c1368d0712e225f44d289c5072e3de24b8c02304de09c402f86db0da200dc37186d704da047403d8079074208646cf81ef12e125ce034802300be1b8c4b98f35040226645fe898292e726dc4b980690046017c371899904de09c436d86d1006e1e0436b89cf132226a46f489e3134a08e41e1858b0a4a2dd42bb8421093e0e54083865d08f1273e1e0813300f526663af86d70b4e0a6c14c85a504da09bc1358531139e26644d8830b060e27140f78353045e18cc3c4873692e708044b94c6d804631b24e0c11d198a196a4dfc6e117563d824b9c9bf1e6a25cc68586e116422eac7b089c09e97023c01a828b016d36962218da492fb25f45fe89b09e4f26944d449a399863e6a4bfc27104da008c793897f00c61b8c36d86d7170603dc1cb89a513453c9e07784391f323c9a4b8c9b11efe25c24b9c9731efe26fa79ac97f17fa26fa6e3c26d04de371a793c97f1b3e25ca789cf1318b131b67ba8c6d00bd3c0e1d4864f08cd3bde1e0812900fd3bd61e080809d0f023c0824d6f983e35ba740c049077a0e322dec5f501960aea274c5ad0b7a13a272cc5f31cb139fe1d48f9699b30ecc66c4de9804637a44d44ddf81b232ea6e2c65f10e1350e25b81669a5f01a44b44ce9817e03a2622c0c71e0515a60158568837b009c0de418f806a063a3e9c22d0fa51da634a8768982f10b46e24bc5875231125c4c0271bbd28061df8ce893b3160460b49c3884e3bd24dac4b31e4d0a1601682848ee3012c3b849b3804e34ba1bdc33706f5269e1968f3488370eec20d498d896a31224afc0c31d01254e1e18e7e92a304846a1494f878204e41a18080929b17d45e2406980d2253410089531ef625424a6c94d129e257c7bd89c292bf26cc4a7c023129a017c37186d712be39ec4f98877938a26a242ac52103e9046e43a88550d2a21da034c0691ef625440348f7b129e26ca034c94d0236257c1d48069004625fc4d184390fa237a24a7c94d12be010c4a78981805e2e224afc9b51ef6269a4a7c94d00b6083208dc94d130201a47c0802304e209bc4c589bf00be1b8c36d875f0da23dd401b899912be019c08d8f9a929b2534011894f1e9601a436b898d13e626cc4e2c521134926361d48525131a276421c8cf892ab1b8c2908ef6929f3e04500494d80d23e0401189c503fa017c4aa894f0dc61b5c4af894d12a20ea421c8d1f0fa227ca4e2c06903fa3a1c4e24fa3845a043c3e94e87930627444cd89a91cf63e6c4f9808f076e347c32d86d7020e3a1a6f4c05f13e61b8c29086d7134927167c089da934b09b413781f4930326947c089cf00d2260421c83a904da09bc4e287d113e60edc290822d03ee1b5c3768f9b1bd234227d0c33d0dab02fc0a1406984e209b413786d500c21b8c36d86d7170603c407b8069072e07dc4d44f9f887211927cec15b0cb53e6e4ba8f9987ba326a7cbc64f1825326e011827104d6326c0304f7b8046361c7bd4f9586aa096a7c9c335048d3e462d886049f1f193c69e4f8d8b02155a7c5c42108ed3e2608381049a3334646854f819f023dfc4ba4f878f0211e27c0c9571f0227cc033826d04de2ff44c189d10086046c4c88d0b0dc61b8436b8bab194a0e5c4d4822d03ed046e0168e5b01ba3c1408f811b19e2050a7c2c3d51f053c0e06183f31e053e0636a803713a21dfc4f34bfd80c22ff47c04f83805a037468a4f8184e209b463e46d584e209bc01186d500c12fbe5f7857086c3047c1b081669eff008c138826b00ba0f7c64d48cf8046233c02e4f7d84de09ac01081889ef7) (ReplayFast.packedGroup 6 0x86e011805f0dbe1bd437186d7099e135404e8ced0016022410d408b8046017c3708bab0e221b8c36b8495099e13541e1802f007a27b44f489eb13ce2d1c1c6838b09fe286c5538c231e362d6c4a68b85162e006c5a9851d048a05b47d781f5159218341728df302163c9c04586369437279c4f5802300be1b8438886df0dea1b8c36b8c2d092a133c26a80d5013a286c676800b011237d458b443b8a3a38fc21d81f2991f2d245378b6287a7145c28885fb09f20aec7e9866300320e941e98c8ea09b086454f4fe3869e3f8c63c4df5848a086e54f8dcb043618346fa4f5d893e3d72825c2e317313f5e1458fd71f6d412601e8980a08f0b9479c4f97807a40146de4f1b877a00f47cb8f1a8db3331436c504584323ec2821cfaf1579410658a8e2b1571269621c89a4a07f1474511503d9a422d1281dcaa716b6348456450398ada020451a8107023a348450c4ddf899a0e0c6ef81a49f9308647e4503796ba2aa46908acaa06b2b9c5be8b94a0672a5468b502395fa408c55a4ed78b022d926f9ced71be540c61aa8156a05f09cc05a502d89ae2be27cac51d162d3d6654b8fb1152538fe2c28f94998b147c21586fc885f10c4217863699770c0412d4ab7859a0aea457c5070b3910ee7a7860d1eb106b60d68cc51e5a32ec21d8a39145e28ec02483bd1db20e3473b851b09de086451a8a191ec61604515443b998a00f401588af164606b46628f2d158232ec0158e3f1b7e3cb455b802b1c7e1f04102843a9c7f27bc71f8b48997732ec815ca2f00921dfc51b4cbb835a33142eb8953078600f4015805101c630cc65d89d71add06f621381bc9ec710b47b150278092409a21dc00d168610ec814cfad1611409e1de838d204b39dc0dc8d2e956f31cc5a58ab715e53d9e1ea8dd4998b06b45328f6714ce3314523811d140a296c1de8c56998b146c4b28a0514b600f46df8cf1077a33145308a411ed638ac3b64f67940a296c531803d0efd3cb67b38f2ca047146c715502181220f9280fc51d161140761728e7ca037404c58c456d878204a4040456b8ad615b42875019820e1f527b3c00f002204747b3486b884e34e2076c0ed10d5405e2fa85f109214056318853ca027087c808c52102de3592807c3bd071a1f5427d81270246362e6688d8a8ea31d443da500d823a196a805c3bd1cee1f540938c1f036606e4804c94d0721401e01e8ddca00b00bc0718c46a0070cd41bc4ad3805e2b4a800c33504811ea613e87a89fff2f3c29d4ffd8a3637827fdc35115d13dd63188f749ff30f1c50b80ae992f0a6464b8fb29fef16047ea4ff5973e31a47ea4ff387ba2a827f8c6c306f93fbe06a8156983318c460c4fed867219e27f5c03519093c5e3208f169fd3187c17c4fe7821610b423c4fe589fe0e4214cc2e505310c7618e80b294370d3c63c8a1b029d3f8e10c8ec89fc30d3c7ea4e87843e3a1a7efc1bf03493f7617288b698df0d446374df9886637e27edc51b0a713f661d584669faf006405b4fd5843e096a7e9c0351f6d3f467bb87749f9f345c10c8c789f6b03847da4e0f885a36b423b4e05805e077c01e8055184603647078b7517b6381271bc2b11c6d3f363d380051f972ebc54f4fc982da2a7a7e3c09300353f16139827703493f0e01680d9011a02c27e0c6491f7f12bc2314fbd855e04fa7ddc1db039a0aea7dccb93173e13340b68fb7834a0a2c1094fb5850e3ad27d9c10b15613ec628e8d789f5f2a5462c4fad884e0e627d5c7291b120e327d4c133011e041468b8d491f4f0cec1204fa5877a0e2c061838d09f614745c98539099a188c7cd80e9057604e468b8219153e05b400d80a703493e6e15082df05ae090428b8d170b3e11fc24486c89f33096c50dc10714353c6e1c5838d18460fd478d4f97827208f468b4c8598b2023c05b812d026232120d6c1ad1f2e25724d4c3bd13513e5e0d685f30bea00f41c789d69eef125428e8f7717253e061c184509eff05b47bdc94d00353de650f87c514753dde36b871b030e093c6bc4569884e11320d6c1ad12ca256401e802b186506b62b481ad145d1c7628e81870e3a14ea7bac15717d2114a7adc21f0ab1306628d8581183131be2c2862b18de14e2798ccb1075610e47988f5a9e6b02fc049865a835b15a40d64b798a3a2de2793c355094a054a6efc27b014906b60d68a5a985f073c6174b0d875634f255bc51b0f8a371c3d38b0d1a462ada5edc4f917b515a66ef85689b8f087c6e34f1385ca39f466e82989d47125429d4477821610b423b4c99885a32647194e87869e0b9412d8f390e713a0e4ab895b145a288a714c08f1d6937b61ef8b849bd310e40804ad98842127c56c4ddf877a01241c684fb14de34ba6e3c877161e1f126d7c43f1d0d28b610f851b0b020ecc5168557085210ac3da87bb181a1cac3a087c50a6e2e7c790825909aa133c0b8877d8efa071a6a5c4d70a6d34be3ea8ea31ced15a62b483bd168d15a62b48b4699cf0cdc1bb456980920e2c1c68a630ad228da662c049071a0e2c71f8569005e2942661c49f1b9e2fa45584cbb80920e341c58e3f0ad200bc1084c6d87ba28525fec4391e252e6621c8dfc94f70d4c0a94a5987ba2a5a501c3dd155527ce01e802f1865278e58d82e51599113e0118edf089d04de0228136889f109c22749cf95ea2d5c43b8b12938b)))) (q (q (q (ReplayFast.packedGroup 6 0xaec2b6c2370cda15ca262c5170a2a131427545558a3a29d2201cfb114e90ff61728f391b090d7e0df8f2e857b01241c5422b82163c9a0d6c3d91521022e1458e2881130d7c33786cc810b022c596808b035a008c0428aed01122a6c0f3cc011ed502260d6808b010a2bb4515803d137a26e40118cf116462cac56b83bd14de0e2c1c68729165e13ec02f851b0db61b7c5e68dd507b2079c59382bb0b7a3ebc06c808d0ee20222042c08b035a100c0424089965238ac55e408595360f74515802f007a26dc4dd802307fa2c8c5958ad7077a29bc1c581df165e0154031851b01861b8c36f80e9092a1b5c37a8bcd057a0b7c5c483850016021404484cd09aa133c28b8b030afa3a1454f85390c1a08ac11386fe8807022c51589bd13722b4c017803d18462c8c59583bd03be015406c8fab01162cac5918a6f165e146c1de838d09f62b5c4de89b9035a008c02d805f0dc61b6c36f86e10dae2f345d581e7070a13342018b29170a38ac8218b26880704e45818fb71f92345a0f3c02300be1b8438886df179a1b8c24a86db16562c8c5378b2f0a360ef41c684fb137a26e41c183d90a6e2c9c2bf8faf16622af47158de51652041c4a78c5e8117079c51c81e7035a022c201443b848a2baa201d02b00462df47bc408b83ce40ac0d681e70116008c2018a3b0a3616045178a37142a01241de838d09de017c81c86e30432125461687b904b63acc2ab85550692188c1d9865d0d0a28d451e84b30d961414364440383ce28bc51d8049077a0e3427784031d0628d2201c58103ce28bc0248035035a022c011805b0ada086402f8a230dc6125461686d70875079e2018b63035a022c20189f113de36fc3318b69078636f462b81e7020e04744be90368cc706b4201808b07fa36fc3318b490faa041c08e90368cc736fc5ae83b315f627c44f7802d12fa03740f381d5183e3c14565842d203518de7158d8489f32a8481e8ac08807022c0d6803d0046017c37186df092a2f342018385172a0f746788ff3154e39ec50144038046017c36d8dbf09ae0ff457b8af305da1f5408e902287fb36fc01e802f200a401c82480db13da27a48058b468117022c815808b204e28ba176c2ed15f10f5e1fe8402811706b4045805b04210bb673d8af284372b9426b8ad0811706b4011802f011613e410d82ed00be1b8c36f86e1092a2f343888b95070a27d44fc8b4b07aa0f64209840d14062d5c6428acd1bca055c085834f06aa2d7c0068fc116d90bb601190348437086c56a84f904362b8c0ef808b15ce16044ca8991132e264c0d6802f007a008c02a8adb077a0e3402f84ef0dc628b424a86d71f4a2b82050c00b02da028210dc21b035a008c27c805f0dc22eac37186d7185a125436d84cd011600bc01e805b07ae308c33181df1f6e015413b817302ea036431b8b1b135e2c2428d858105760ef41c58eb30c461b645898faf05da410400681391f9d1b665c28b15194a107c2138fa915710bb61458fd707c22ef41f185c902720bb468b8335063d18de02d8fb702e609dc0b68b9f153e27e45a5821905760ef41c58d1702722d7c5de8b850c6d198e76b8b65162e087c21dccc71f710f5e10d81ad004613e402f86e30dae30b424a84cf09aa1334045802f00b60f541ec83d70876077c7eb82128c6f3edc0b68b9f1d0a2d5c1718fd71732278c006443b9dae2d944f589e708762c5a10dc1ad011613e431b81df0046017c37186d7092a00bc01e8055043625dc4bd8aab152e2a842c08b9f077a0e2c7d28f7e843703440d683830046017c36f86f50dc6125436d84cf09aa13340bd805b19362e246ef80a5011205cc10982fd04362c6c58489ad0a360ef41c58eb30186188c07482bd1f3609fc58a874307661b6210dc02300be1b7c37a8b890016326c37087110dc61b5c24a8b9f153e2d2c4fb82190436345c122810704a2053a21dc21f048a31e421d46379dae2a9c1ee8a1b168d13e60d6802315ca13e402f89f113de00bc01e80230dbe1b845e68711070a0f541ee83d9082610345a48b6315522d541de8c8503be2b2c02a80d91bca055c7d5810702160d5468b8b5d16d60d0c62f44f9835a022c5728b6303be13345b4802f0046016c02f86e30dae13e45548b191c2a3eda27cc02300be1b7c37a86e30dae2e240058b9f1631022e0d6808b07a6008c02f86df0dc22f34388838507aa0f741ec8413081a13e473d89d713a63fcc5a18e05168a0544083810b18b22b0227cc02f13da27a45a38aa716a63c6c6428b5b1592042c0a8408b81160f4e5718e7b15b5022e64784cd035a0f0c017803d0046016c02f86e30dbe1b8436b86f517560e0c045857d0b0a18dc73d81df0a2e275c4e98b4d00aa14442fd85ff161213e46fa8e0501b22d1415d83fb170a198c1e98ca9168537d60688aa101d2027405f800b209a01fa31bc05f0dc22eac38886e30dae0f0c017803d13da27a45a3838d071613fc31b8aa718463c6c5ad894d09462e1458b801b16a605b47d78a9f15920944704463780be1b8438886df0dea1b8c36b803d01aa02740058b17153e08641288ec881170e0c0d68023191e017c37087110dc61b5c6168495099a00bc01e805b011639ec0ef89d713a227544e98055161203441228fe30c46003410d8aa118463edc06c828b02da05cc15d8e85047a0b8c5ba8337063d) (ReplayFast.packedGroup 6 0x17fc6b742e18432079c0118a271442361c7d842878bfe360c25a815b075e0b840c981a103460a1c00d850f012e13d42df83d10a5e0e9a275c1270246307c5bb85ab0b6e17bc275850c990b32144e04c9b8b4a3612642c39b133130e60068c1b93560ff44c2497d85be335a3bbcb47007a263c6a283bd135239dc4c5838d046216ec3e141e783ce01d40118b471cee08e45b28ed91cee2c5c5ad82190cbe0ecc74d47198c561dda0f3c719088e01d461281e7187228bc6a28c1b0dff01d461c8a2f1a8a07944be86ff15f930e64bf8a6f147530966128a2f1b7e2d12612ced912fe28d238cc0750e323514608ca6f145d1c6603a8a31147615fc38c4a3180ea00f46df897f03ca014c0088b451696146c0118b430c6e403456047198cfa1c6451a8a2f1476146c1de87d51cee01241c6811d043213bc7b18a188e333b6438c8a30941335340ac80788e3312c472b8c2b025210cc1e08ef7008a0fe4249823518211b4628d8db08a6b30e429e41e7876614d203ac0750da2079c2cdc59b0e31079e36881e700ea1c642c781d9141200bc73d8ccd13a6275c6964a0983b2163c0118a2f144613dc3bf851d0a22145400a800f099a02e40fc800d0c5614ec3d58bcd070a0f5405b8c6c8da31b4457c8a37168e010c678802314111b460f3858f0da2137673d80591736079466680db01c6274c4eb82bb196e137468846d183ce0d7c26b8023145e1dfc511800f006e05bc02f86e30db61b7c38d86d1179a37541ea8df718d90d7e1768a1e83cf079c1af8c1b94761c646408b4a86bf079c1af871993da28da2cdca3d19022d321afc1e70a36008c1af865919090d7e4f08a0e83cf0d7c57e8a3b03ce2d921afc02300ea331c60d851b0a62016c612859b195228dc5a38537008608543d387ab19e20dac5d78719179a0d7c52c8384984b146c03a8c25193614dc2bf8b1d147a347c6ad872d1eda2ab264dc0230f4e1eac5d78bcd1a3e0e145118d5b14b1309628d8a8b193615fc6124c1b8a362bfc2bf8c1a998f01d428d802309ae287c5398aff15d60edc2bf822d15e6010c03186e30f7233642ab8d1315ed079e0118d5b03ce2aaa654c57f16cd144e27585129937283c7b58d5b14d5323e08381bc990b288c5848c8183b23c2a4b1c043071d14d6314851b093a10846f08e5f0f4e0e0c29a496192c6258415d4be39bb20fd41c84b7d999e34a229ac51b0afe14d2569c62b0a792a462f88572945b010c0274a1b893205aa509ca3b207e15fc508435f9f620d7c0c34a118c5630c2506c72b03e11dde2bf8fda8adb16fc1f540758ada01d44f6877701ba282e0118af91413079c5534777968e27b4011804319e2280c25a877715f1280e1ba816a93db00bc0eb805313c7010c5a349e1805e075c029804314f926ee2f785f10d9915b603a8a3689bb33345f144039a920aea0b4c6e51a1501d61ba805b0b3205a42b681e51a9a086420189bb09ae137402b80dd13c212d466989e30eea1db424a86d70dce3ec458d851b076e059c37e853b020e107c311807508ca118c01b839b17ae0e2c58449e38a6237541ea898d042927860118777980237541ec8f6b15451bfe37f8aab0eee375226ec9bb09ae07940118e7b09ba375402b80dd1fe513763ba871b0dae137458449bb86ea16640f28d4d0a62016c4d0899d00ae0bb457980db01ba038c57e8043138e2a4c28d83b7002226ec25a89e1057606e463d82151d7a0f1c4c649e18686085432486ca93772bd402e86db0dfa37842138af71ee62ad2201c56d06ea16640f28d4d02d229cc2018f6b1ab229aa201c2190eea1b5c20149b78c46198e32e86ca8adb05a42b68a1f136e12d43318a330eda35da4dbca1f004630046ea8a1f0ada28ec28d89951466135c01183d500be1b8c24a853b0c46118a4cac0231aa1198e25984b5147628d47fe8a328adb25744ac8a2f089f16641dd84f7089e3adc2b681d289bb14746bc8187043206fc6a341698b320dd40ec8169096a334c26e802f19022e6c3a189c703f20a440d284cd0cc5253e56087c987fa2c22331c02300c61b7c5e68ff307091376507895d12b2137451d851b0046288c51d8659876e169e116856f8f92017a26ec1d9145e113e2cc866282d307642cc8375004605a40178d4d00ae014c5cd89c7043207e406e8015008215bc12482b305520cec1a08cd70bf638840d284dd001a169c56083fd02ce2c4c24c8631089d169e6d281048adf016c298859902d20ebc01781d900a6010402b80dd01b603441ba81f91a9a2e6c6408023046e00342b7863100c61b8c36f84950dea2f342d3853b1366147454b45a7899a377c72c8977057505a632c81d90b320dd413481f90432288c28e8023146600341fe86311432018c37186db0dbe125436b85a70dea14ec54f84b31cb604841c1800b02d2285232cc94f0cb126462668384929f0dd40ec859904d208640fc802314461474519800d07fa018c50c86db12a228d41da8d2a8ee3017c37186db0dae1b9c6c78a9e8cb32844505851d03b216641ba802304d207e410c8a0d0c620ff40318a090dc61b844a884951756284c29d84211f01123e1cd848e8adf00bc4ee89e10f86357c2ff82e10512068c2b5850f0d8e15bc30986588e8703740b545dd898a177428b46ff87b22d5a36cc3d91625198e1dd84f70efe145475b804d0bfe)) (q (ReplayFast.packedGroup 6 0xe341fb84fb0b620f8411a8feb098a257c16980b2971732cc6014b7b813a002c54f450199fe119a263c4c70a012dc65ac849f16c109b61368ac3803a28da136c01d04da28545028a1f149b3dbc02e426d83f209b2509c6e1175612a4229426d801a07642a8801d142a2814517895d12b2007c5098063077a012451e86df0b321bd45e68c6d070a035467684cd1432145c2ff826c846b2a5415d82350101292608382ff029d290e736888d975a114a270c4e11119262e099808092ff1b5c54f46338c8a18ca16fc3a905bd25f621f813301fd25ce0998dae84e30b9413848d38c5638520fbc00b03ed21de31884528f3b16943c58f5c8eef0b8c4d2413780ba04dc370464d99ba34c231ec27d12310a6e043829a8bbb1c1c3ce45c59a6e1e2a2dbc5211dfe21da14dc02504fa026a138c16f10a9099625e893e846310b4172816f0a423be4698421b84fa062209fc27d16f6018a00ec01d12e609c45a3401d803a04fc5c78c9103ca2be209fcb8f027e29420f0ccdd01e1007600e802b007a014c0f281e1168d04de5d58e9280f30f0409b40778052099200ec01d027e29045328f6b0eea296c36b8e77208a294a00ec203027e00740f28a62803b080c09f8a63003a165403b823100f2016203bc595007a00744c78203027e016428a89650f850076101801d027e09c4531401d840604fc00e8ac304620a6c531401d827e080c00e8b8f007a35141d883a1077a0f045268b45168e29045288a6714a607942db852102de014c10c80771aca3264008842101fe292200ec3a9007a351400e83c108662b0c118829b074e2d1c29385010719007601e8d45003a2b0c03d823105362d1c4c582bd071a02fc6d5401d87522e3c101813f007a35141d083a3077a2d1c0f285950a2a16dc02b8053043208c400e8cd7043619142a784cd14a629045288a6710ee1cb45e687d88b6f07942ca897f00ad144e1ec8a4286cf05bc2908d6682b33c3c02b4079807a01e40ac8268835b0f740d642df8c9e3e7a14dc1e50b2a145401e805704e2351403d80bf16e203a415e897c84c311fc1fb413f971e008c6a2813f168e39dc10c8af916ca2c5c0318b8b10ed04fe3bb82010eee079402b82710b8a2e3c09f823505360ef43ea82bd017e03a41b382df05a2098426285dd0b6216b41fb813305f60c7a130c261027d13e631e864c853704fc1188b8f03ca144c01e80530022015c13885c51a8a098466b82df01d20ab405f829b00f60e8407f8adb168a2b0408584f884370b7c25e8c0a827f1ddc01e81e500a6004402b82710b8a2e3c6a2807d00f225fc1cd83a1078202fc2be8599097a03a41508367043604fa289c5ef0be616ac2db851291a312ac5a8421b8262040c33c83171f3e008c031821b0dc22eac61c88d1095612945a848d1917e234434288d298732d845568ded16b1086e56a821b15ca336c5474be58b6a2f923bbc777171e016c10a4c0b981618142ec845e8eef079402b82710b8a1ddc1de87d5057a2dc605f859501d20b7c28b85410a9a0e9c1e6848707ed25fe01e897e9413233c4bb47778b2a079402b82710b8a00f43bb897f80f209a405f894f85ae03a23bbc2710b8a07942ca8515007a014c00880570046351410c823119ae0b7c07480bf00f60e8407f894f0019171603a803d1d061ddc02c8595141200f474580751d061ddc0f280530022165428a805901c625fc4c78dbf0046351410c823119ae1f0c13a85b30b821714302867b16e20dd4288854b0d96056c07e8c389d1701d41008e8392fe2d2272cc80b10021a3c40840f581e203d4005839703e938a608783531c4312b40a94e1586a60c22704c3dd07b22aba621c10918863aaa702c0631716347a6fac6451bf137ae15a82a301d1025604a83ea9bbf06cc0db82ba9b63191425a86329b0f0a8c6c34d8f9cf62d226c3c2a104910e561c9839501ef03dc00581f49b0700b47e180b704f20aea6bbc16f12a935be0118edf18eb18b463a479b87522e6462c833d0f3535660858a6c9aa308640f7479b84020bd43cd85290a9d34b61d2846696fb03745be8e8a8cb3148432c4d2b872a35e2694c4a71a2718b42294ccf811e02ba663c0d91abd32a60418eaa8b7316e41f24c25876e10b408a8e9c983f00b40298deb00ad306e16f80e897b73e240a74b9d867215da5bbc33d028518ee31d86ca846f0cf407f4233846608da55bc279205d28c616f8ce88a2b17cc2f78514944f107c68446598046196211bc23705751bfe23f838a89d7011419b8e5909d5166e5ce86050bb2119a275c1a504e62ada143c04717b5079e1728e85001603c20f1c0d10115039605f80e480eb01d40f18e77168e01d40f38b8f1a8a008c5188c25088e1bfc28d8de11b09079e03a81e31cee28ba0f1c07503c61ddc51b81e380ea08e410c81e31b7e09c45c7897f168a31cc518844708421bfc28d8de10f061b6c399805d1eb1078e03a8235047208c4298802300b6078c0ec81e706ea16640fc8287001a28bc10c83bd13521f544d8811d18350a1e15282a70bfe335c1de8ed90faa012408e828683cf078c0f3859a85c31f545a641e380ea0864298802305c206fc5118265133a078a132c4d71f623d940c341e384ca078c11884eb14431f5451742e180ea08d4118853105c2166451783bd1db226a43ea82bd02460fdc2d885c7098a) (ReplayFast.packedGroup 6 0x224c181889491c717042c989e891c309d41398301060a239a2e0c84b0b820aac154829f0cea167c4fa89b913fa09044d5821f11c62674103837911c20032471c84b0afa0aac154821f1e3e09044728baf0a8e1ce4471868504ad23861a888e09e732e4c6078eec9097212c4f4496185560aa414f82ad12c13b4613a8279083e109c76889849097256473d89d29087210c17f884a9e4712146604e6590ca219c33f886891af10fc6fe4449918a233422488d6938b1b9c3784861803e21820d1c3190345232615b89c490c3017467a80a4902f203c408867f101911d60af8ff088e30eb42a7446f87360e74249446d88ea11bc40f846d102d11be237847110c1029e16880a71191389e02683bb1fc934b61db851b0b4d217e1cf8d2c8347068c2f180ad1d8111d6434885f08ea20622f7c5ef0be21b126f1c4e30a2d068e1688be1015a068c76048c9852216c404b460f86660bd20d7c63107be2322055c0ab1ebd06ae0d781aa865f183c3aa876505ce087c19745dd87de17723c6c0571af61e3479c4ba9821e378c7b88ec88baf043c723407b878600f42eb805100a620ac03d8f22882320342088802835706ac00d46198c3219ca587c3c31751170e1cf8e648317389c3e64185831600140c245af85b2181a1fdc51d02de14ec58781f487cb170c2d783e4870f253400d8387019a0fea7b7c2af054207a207bc0f70f2901ae21f8d091bfa04d4102806a9edb04940958fba9ed3047462b4b7798b22e640258b769aa7223c6a94f6382163d765f680609cf30cdc1bc45dd980617747c54b75847a2dd26ddc3cb0792040a2e6c273059e0aea0a0c5cd028238e23e7c7cf1c7103ae15182b501d51a0632e868093870ea46dd42878606270a0e7c1cf050d20864d488208ed30c843b449d9876e27624d8c4b11cf1137e26f89b09c5b023c71642e7865a0b9a67fc02f19fd2ade0168ab69c0317644d140c7818e380273ac3bb1ce9309e6ec8c269bef000c6fb4e138022384a71ac3a51c693d660478e2d0b712fae5f580609cf310cc73c4df198e2048421f839b1be21aca7a7c3b50df93ce602b8d7b1b6e06640574f2780863eaa6a8c2e31aa2346a78ec04313013c6e1048cdc936305d427e89b09e332fbc11f4f118ae22fbc6604eb38a363aca786c3a30a9d284e1ec8a131a15391e1db8e469e03032c082404b8096024c1c580cb0cb53bfe3148631168135ee0088d7a9df303740b0494980220054029494588420ed43b749358b5624d47dd451387ba144a499c949126625124a5c681023524ce4a4894a8d031a044a289491df11a06343868f0d0224ca4a5c6991295252634e868b12913be6343867f125d252634a89489def0ab42e383f69803008c60083849deb3c640384ecb875a31c2764c4a31e19380e37a8b8881af2e1470187950002035a4afc44312bd36ee3228dba9d8b0efc2bd85750cd6168a3b8c21d0ee13aae0038c9c9d3b10fc7b444e989d2153a74dc6e717453a2e616825a9b0b008c21386fd1b093a0e07b87829cd3146c2c08cbe9ca3160463c47ef81ce1fba720c5d90c0d386609984929a7f12cc69f4e15897e383e1be884c9c170ea4728475b807a3bd2183c2e51e721d6c1834dab8bb238624a1c27f1cd2071a2dcc3e7011e3ed42d58935005e32dc2dc80d91c1516e61f3808f1786370404583e507923b2a2d5c5ab0b7124d62e385b307c903060608935124e1a3c4a149358d1a1a8449a40c18d3a1a6c343892a80f702fc060807a97f719fc42949b18a4e132a3dbc4330f6e2fec3b5482b80fa0d0403d4827805e3b12173c60f05cd20861de89b08e6712ac8184707879e031c04b46058bb21812128c82b104e094441040f78e0e1ccc07b4d7180622f242d985c704e609e41f280b69acf00145cf4ba7805a2e9a6a2c3bf18fd34de302850e84ef09dc13c8f1c9a6314941d48e6e956f037455b4cff84ee09cc2718e4099bb00740424cdb87d6117a66bc67b0d89334e10e8b78917f21f40a488be907b22dc41e4cb3872e114264cc3031d09086e0b78025043532460158b8e967b0aa4156827504f203f459e826e98730ea43e84c0b84720f0c292858b0ae92e3e13b82791ae1230e13b8279005a35c245bc8c3060622da4e1c5d11e9d25563ff87fd05fe20022ccc43904dd13e6011806312aa1b6c0058b831385131605882d1016d0af602483bd057a3c047bd426d8b320fd41f884f509f61312096c12d046b0074517412d84da00745028235025a00745908a19004613e45198ac3884e3b7c65244f9958601241de838d09ea0af41f88023003a25644d4851b03f213e450f84d700c61b8c36f8495179a14dc6ea857f07aa3efc51e412d803a28d428d8b8f146604b451b4b8f9bc2354a096c3bd003a0af41f78023146a0ecc28d84a31c1e04b450c4235801a08d400e895900920ef44d480231586018c15e838d0dc61b841fa83f109ea13ec24a8bab0e3228f42cc8bd1171e28cc1ec84a910ed2e3e2578cd31e2218ea11ac01d146a146c298802300c61b8c36d84951c56378438c8a19146628f451b85990469257e04782ef0205199e20e869502ad18ee36786cb0bfe19bc15d44c597a212bc66985c90cce18ea096cc59025a0ef429882bd046a0fdc2be859907c212f42318623186108d662c812d173209d409889a903a601241de801d057a))) (q (q (ReplayFast.packedGroup 6 0x36520a5c521043e1d4466c4147917e052c0a3888081ff10e405fc08f006237f407f8e2d02860b1405f80c91b820a3c0574d7f87b20f7454e4d679686126c5a240a58d0a1a2c439409f814a000c04f4d6387ea3c9a463c3a91f1e231a6a5c303101d34ee5e58f92837706d40dd801a91db23b43674cff83723e9a676c36d0d9d327e1528c9e8bd3129c57a418185820602164ccd10a2d062e2e582c9031617a2673cdd5179e352a3d1c6110baa1e8a662c2ff0019330655e82e5160532fe65f8225043e29d265fca79045a2c0a65ac4d716592df616081c6827f009409f448d874a123213ac27516f92f8e1568be28d030d24340465381aa194a053c0bd014d08ee0188d14839f08ec0e74487879a121a026c3bb009918ee4dd863a98ff007c31b4be3854a2f8a499c39f1c691a0634089328f6f12bc3db412d828a04b25cec3b31989194e0138cec89070454559430f86660b341878378862b178430b83150ca50a5e19a8b9c8397120c5f341c583960a5c0e24bcb85462f2a2edc2bf0bb530fe380872b03cd301617280f497bf06c42814b118cb22c422f8c5f305660adc2f88c3e834317941f5406f801600245c186e700dd064e0c981a100350a065ef8f47050122ee1528c04916f22dc17f83051175318621c8c3898bb12c43a14bd782421aca5e9cdd715612f160599021015d01be084806e976b3a3c4d94ba787ba2a8a5c8c3811afe06925bfc3b5084235b2173c58105ce08940008bb493fb0d242be825304a10a9e15082a3053e0a9c1528e94935700fc7e349a7887e0f0470c4261819609824cecdad08f125860cc8ef08f1b00b43c6426785aa099c1bc4319859a0c641bb49439bb20e42140c2c3050106062e9818112851d2e6048ce6864715c40dc8576858f0c8c0d382c70e9523fe29285870ae123f62558d1291f70f841f18cb48cc3128c06a8e11000e198247cc3511fe91dc610e87710a3a001400081f116fe3bb20c3c029030d23de2708b0e91c7119c42f88e291eb05b47ef48f38fc2217a478c93b127a1a5449248ef896a3cda474c9c30b2623a2433c86710ca1a5442648ed8aca1b22475c36d1a7d23a62708bc491cf0f542e048e58a361bf2471c4e10a9d23862df85ad0c4234ea162c2a50542050a0a0c2c5028122762f082909137184c62e41ed855e0a840f64487890e3b9244cc3370285225e1a8825a912b10841d98e5e9127163c0f28ccd0b9d212e5ca87a70f621b9c3728ba30002017a41cc43918b238b40a14837811e05fa416c11d1b3e386c7a944859b3e04741d08bd2888b0f34242844490470fc41c847e59d42050a3f0c3a51b9a38323e7c02b070d1f361da82250cbe156a026c04d09fe0e323e5c21f0b6d1efe72e87ac8ecf147465f47659ace017a275c3bf0b1231fa00bc239039e0f0c2c781d91a0e01fc134800f002e13aa22dc7f91016094c400426b84d60c945c885da88af116c22b46c18d4a39c216cc2d90d8218123b1c3391981176e2e8830504fd0b4e2ec8d628527176c1698292819b03343f247558bb22f5a0e3c5d303023b340e346bf878e3af235dc00500c51ac601586a783ca271a2e7c5cf008200fc6c545cf80a2014c0ea87c28b83133460045b38a360edc3c1432d92b20a1e4dc832d0b66007414345bb845a00842b745b393ea274c73d89e887d304243fb42739da210844f2425784ae09cc00e895884f30f04258812918c109ce13c827306b32594196cc9113a509ce4b58279065a095c2be89ab045a09cc4ce8d1f0dae0cbe3718e6c84e714840fe81d713de09cc0fc84cd001a14dc3d38baf03e207cc00282e51dd226142cc89dc84f30cb44b5832f04f22592197c32d04ae15f44b0859503f625ac4f7899d0a36135c29b87a7175e347c4d5432d909627d2193c49f1f150c8641988370d1220e2173c225076e3bd212bc84b04ae0c9c1738320864f141c2dd43219372212c4fa8257037e15f44b58225076e3bd412c80010e7625644e98ccb1922017c4b242e79d02274a139c02f1f89095e4ac884b04ae26e44f4832112d60aa44fa82e7055609044d5821f04e63372190c84b04ae26e44f489f505ce0aac1548067044a0edc123827313de146c013832113a509ce42589f519fe26744d5816f173e1cb45e683dd013216cc2e38273064e06041f588fe864f009c1c24321992225942b789aa85cf212c4bb895913ea00b44e98c9104ee0a1e4b2896b04f319644d5427584e609e45d342579372170433e884b0afa09d413989f511c627bc28d825706920a1c1738145065a00345c0831f13ba1a9c35a85390f4e0cbc15f832111e623c43e7832686430afc19083590ece1d8c3df87651c7223f46f089a6865f09d413988e711d623b46f082c9064e1f844d3432d84ea09cc44982ff11290b9e12b8993069e00341a485c104ea09cc18f86490d7227742548898850f095c1a4827504e6188c470831f0019095e2e0827504e6225c00686bb0c46095c35f831e84af1aec006884b13ea19f42be85b30b8e09d4139832d11d223bc47c860d058a38e40a087cb0f9a02643c48287088e095c47d86af11ee173c1f488f484af1d943aa832f05ce269c12b85a50e710cb633e827306da1ac43618993104609d44168e390f961f343b28789112a0a1c44c889d093e0cb479e48978b82239435dc8970d76226a472c27504e6) (ReplayFast.packedGroup 6 0xda418f44238692198a07cc635084603e46308e7b159234c4105800d04062a145ad8b2b08622c5a31ac4231a6203e473d8a8501f2108c6308e7b0b17298c5648d5316b5108e07c8e7b16a603e42928423075a33e420f82030b1639ec5428b2b0c6a2b2408484a9194a1e5438a820b1562003231ac2031cf62cac1d6820b1b9200345ad810f093e2ac43868c671ec1108e07c8e7b16a6108c2c580f91cf62be45318ac900522b0a211c0f91cf62d4c2c580f91cf60eec021853115f2279c4f58a630052018c36f86e1179a1e1c3888bab07b212a4652838508a6109421184d909a61d846208d050fba0fbc31a8229154d18d62548a7b01aa199c31a4a7b84fa0f6c06a886082f30f940bc43278dc22eac38886db0f02043c1da83271709162e07c858b1cf62b8a47ec70d0e161c043738eac8dd701345cb44eb805a3052114c02d0992305207cc58b15e629f411484eb1a622c2453e8b45076a2b6c08782031646082c006821d01f201cc56086eb01fe1c447648aa089d7080c59183ad15b614945a184eb17422b0425483d90ad22c24105878b043a411c00644eb84062c8c275875984160032275cb4315b62d1424f810f15621c346338d2884532c2452d8a7d15b600a453d8b451a6229f456d802914b627544e88b4309d60bf4014805f0dc22eac37186d702de12a41ec8ca5180215a42298393072e109421184d909a615bc0fa85a904521d647a044eb94b62b6c5a18a7b168a003402f86e117560f6465288fd07260e5c5a684eb0add29ee02f86e117561c4436f8bcd0db61b9c08783b500e6087459189cd168608040068a7b169a37966c884cd1bc9094e129825487af09f4455432787ae0c9a2c5cecb0b1534e64d987911a713b565988b271ade2ca26dacb5316ce35bc5ad4bb587be2ed24f4c88f0db523ae73d8a628b17162c4758c611cf6298c57c8a85159239b436d888f1a622d6a08acb5b1592045481d48eb8b1639ec54289e90b1639ec4758fb114c62be473d8ed516562d4c5b383d9094e39b437186d71b6a3d5c5644db597ae36d458b4fb1840227a2475ce7b11d6298c76ace7b16a62d6c6aec3d90842126c76a49e9801a162c73d89e914c62be45a98b6707b2129c3168a4293d3162c73d83bb008614942c48eb914c627a45a983d91a161b845d58d05009a3d845ad895107ea2b2461a84271aba34fa275c21909d51f262108ea68b1714942c587c9168e161c53e8a5b1a161b6c1068e7f1efe2d144478ac08f93162c5a38af314b62c8c68586e117561b8c36b8021168629f41ec87c9001a3ec45a684a71a523edc7ab8ac09f6f2f5c5848db585c636d2694cd291685101605c84049f63296c68586e1175623ac694cf6116891f261ec8f61168a1f246948b4c8f93161c29289511a8a2b0410c87c88b172d1c125832d0b1614527d7c2a507ed3eae0b68cb718293ea6589904715892eb67368bad0bf13a965898137162935d61d48d7491d7162432388ea999b06ac0f54cc7884e3a9264cc27b1bcd2c3e1d48439161d16e601780dd1f063c1408f85b8973700b4663451583ca2e6c02c8ccd0a2a036c07187c30466326253dc4a514f53e963e180589f370b943ff4f938042007c5494f8f87520a542f2864b08cd3e2e2518c969f131bac3888ec89f03041c1718de88907043c24148e78752153c473845e9eff0ea43278f5f11ce153a7bdc97b12ee17227bcc11d1ea53dce6688c1e89570d5425581529ddb12745344b3f967e07c2376c6ed1dd93c660838f528d531aa473849618ff225843fe45759e3215d25bac00d1c6a3fec56b41319b9219dc0988b75002a03f2281c28b1d6906ee0dd85028ecb332c39587649ee30d740b24e07899a381a7afc3a91f1d3d6e33e84bc9b230ea42c48d909e8f109c39f4ec780223b1a21ec52908793cde2908f5a9d9b12d42c98ecc9d2304747484f09810e028a77ac4b710c53ba61428cb698bb09d462e4db18b2636c231cc6390d8d32ce3188cb31875094e0df82531e120152275c52509d53a2e6288011075607fc6bac4391ae92cce21c83ab0a861192376c6ed043a3a2a577cb3304122bba772c10918093b462588e5c9d9b19142f788e88ce30e741cd86710256125a21ec43d074d262e1e0898a9d7b00cc0478dfd1f6a38b41718e95996e3a140b6801a9c0f1bcc3958e07014300140504d1182e63e9a627c2b9056604ec62744f387860ea4292858709e62c3c75c820d09c23442731c7010e5603d272ec3bf0866312c1d58e6f11f6170a6c8c5251b2138e61a78fee860f087c1834e359b5a2cc41a9800c9c3710cc1e083a68d0b1a1443848f38a8623ca70cc2cd051906060c080a29c1b023c7168dfa9c0f087c54f4c8b8022322a6f0c39703e1376613e83db1b99375e13e809e9b9b035404f4dad869e381a6d1c2eb1ea53446327854e993332dc68847e7a03a39f48258ab282b33bc40ac4431843a03e6172842d022a370c37487010e56326407c41138a42089480e86d7175e1cac376874f0e721ed47238ba31b8610c412d8f210ab2044c36983510fcd289e0838a269b3f148410f8f25084e002c6b24c99801607ba3efc3410fbe091a605c62105f12a462c98d9291ef1bd404f48818be62a42279c5250b2a0f0c6058eb909e6220245fc4331cc5220629283c3075223dc6d147518a7632640c4428f8c72)) (q (ReplayFast.packedGroup 6 0xb6c0cc86990d3a21ca0ccc8510d26214a0cbcb7115d10656252849d15bd064643688710cfe21ba066c84d10c61a3c43440bd8d361a3443a408d811a15141dd808d0026139451b802f033202f40218663099a03e42928197052e03ec06680db1e1606547dd40cd8026010c01783bb0cc613340278191032a3eec1f380cd0801066627380430a16013a0cbc0bd0026023407c819d07ce116c41d419586b228244ee40bd946e02f4021801301f206542c48cf106f906561dd80430a4a0a5c67980fb805e0ddc63b8c46817b28dc0218013005e023405e819f032e305402780a7003502f604685450026023451b83bb008600bc29281950a9630544214097909e1a14437408d946e073404681c7012e004c02181db005e14942a4819903261f4402781a3014e02f407d8ba11a8603a204bc1cd146e071c046854904be1f442a382570776010c331801309be08f40cd83d10ac20a0c13382b107ce18e404b4283814a0bc212fc043077615941f68390847b071c2a38549002628dc01783bb0086198c0e6808d009e0f9c5df87d10bce302c12f41c7946e004c11e81c683b700bc0ed82d1009d08f6021802f0332014a0e3c013146e073404680f9077622a40ed81c706fa0a0c13341c78776149411e86c7101620040e3869d0d32396440687a3101d08f6009818d03b606fc01783bb0a4a26ac11e8961100233143ff42f1968220044078199060a1ff216dc86f10da1a54427425f8ffe1ff46a5800c847b08f430e82f106462f920e6c08d0776004c29285891d72097c51b802f008622a416d81cd1a0a030c7a888b1171e30d2458ca3704be023400988a905b6010c6828f51116218fc27383e7082122c62c48d3f129a066a454c0131e1628da421c6c70acd20f664f894e907735fc4014809802a1fe64a68d0484bf004c12f8a368fbb246c4878303125d1da676a8a568e93008c77045e784ae137c29285e70a92369467c47259a1629a2363ccb91e7613b208dc8f10236250434e892882371a6434b8693124d029608d80a517f62142333c1631cf205aa046ca37008633c404646638bea25c231cc5e71b49023607c808d0b120df45ba88008c4318e46ca86c68bc70374516427784ee3e5a2e9c323047e15da2b3c1c500190cd66da8a62838b20f44218301060a20ea054c6cf0cca3652046c013011a28dc01a8199138d023604683bb002628dc02181c5066a066c0548ec0866b003400980350a4a02cc5e28bc30bbe08f43fe8d4b0ffd023600983bb0a4a3ae451b8335039a076c6c18935008600d40464335806a3f140d2801902e602bc7da8dda85070d9480183391669071e4aa8b40838b004c04c817b0ff21ff440482c10ba60a0c0e38749034e1c943fd81c5066a116a067c345068215da062c8b7116222ac4598769115102360468c4501b2031406744cb890e3412238ca5f1dda2982222c66b09661b32221c5df13450bee0608bd512761a2c492425f8086377207cc1fd002501f604780351eb202da009c07d04be0eb429283bb0fa2004c698843504060bec2c384f711fe2fbc23880f88027097c105825f05f6080c1d687d10026111402484428027161c1dd852509ee2fbc1d687d1087e11040098471855a0aac73a41318c420bd2009c0130262110a009c3ad0fa20124009844488870eb43e883bb0a4a349c2c3856682630eb43e8844108860eec292858709ee3ae47888bf5026211c211eccb91e760bd2098c63f09963692009c3ad0fa2110422189a907761494693858709ee2fd411e847111fe0bd409883ad0fa21624292854b0c7e004a2b3c4f7088a06dc2ba4445877613dc47f83910c3611122a6c57509fb0ad41fb8e2689970eec27e84cb02ee15d2009c3bb1d72369427e84cb0026019212fc25f00fb01f4517441b809a15d212fc41b04be0bec10085870776149427b8bef1a4e013411f425f841a0bec2c383bb0a4a13dc5f788ff1d72349c125832d04be0e2422785111e46153467c441b94de0bee03e8a3681f314942c38eb907520e9c77384e11b2101f676582ed0ace34c403e8e7b16b6178c17d841b1cda1b8438886df179a008c07c8567161e01f473d8ac9021608ac6f28b668c6b39ec595456785da01f473d8b530bc60bec03e85671cda1b845d58e7b16762b222b3c5e305f601f407c856705da00f4275816d1cf639b437186e10dae2eac5a989cd16b604cc4b98d51162d159e2f182fb00fa03e41768e7b16a639b43708bab0dc61b5c73d863516b604cc2b38b168c6b39b43708bab1bda2a9a20dc07d1cf6106c07c45e391d601f2279c4c918810bee03e8e7b09e62b8c03e80f91a622c3c1e18c5705f6041c1ac898511862794690897689e703e42798ad114a22bd46df8d5d15ed13ce03e8e7b01f2298c57180291cf636fc5a98b5b137e018a20dc01d165501f607c89d300fa13cc5a3407d95e603e452d8021168601f456d80630dc22eac20d8b3b1581106e52d8021168601f456d80630dc22eac37186d708362d140998b090acf346c0b78219167d106e0108b4300fa2b6c03186e11756273203ec9d713a600f41e18e911b7e315c6de807d15820c2c584810704322ffc1fe80631542003436d8b8319520a1217dcb0f135239ec01e801d0786254c62b8dbd00fa30e421b848705f630e421a83a90a4a106c1c887371b42159c2a785e3041a) (q (ReplayFast.packedGroup 6 0x92c196817f05ea3e7c28085b502ba31ec0e980f884d335dc5114263942a0034009827d1cda305c37186d71a3e098c33c8d81068a37a455c4263957210e414b425195ee29cc50f81e51ab625245498c171aea2ad208acb5b150a19f403d81db0026080413182690cbe28dc1d48251022a0b1e06e89e319dd04560068115154e10e413e82979f1e22d2134c01316c9098e33e807b15f1094630c86730f7a13a20edc67d00f6004c1288a5114be28fc5338a610842076a128c67d00f609445a88af704020034614862d07b2290a128c19d0cfa01ec100800d1ade2bd41288c29096e356c0ac8aa307ce09f41ee891084a319f419a424f8a4208b468f82499dfa15620f6cfed1e7e35320edca53039b0edc0b78521045a35920ceca05002628ec50781978cb2288a0c6c0131475046e25b893e81f309241344097812e2caa03dc20900f5033606082fb019a1a7c3488946819b0bec06089310d1224b204bc58316c901ee03d801301f61ef404b87bd1e86396204bc80d10161a1c408408d96ae12745af407b8412004c04b8197011a025c2718013041201ec0c680f91475025e009808d09c603341d4854f0c3214a41d281fd0486082403d8207012e077c0c6800d039a06740c9860f0235073652a8a77164a19645804097812e119c51581cd10de21c433f868310da0b64431411b90de21c408d867f017221b204bc097034607362c18a3a8347295c0cccb03165e196453c40cd833203320cec5831695066600981fd0412081c07d8199033a160c0068a6716ae35bc5af419d9fda21bc43886831de906663b4800c832f297453f8b11169d03360098209019a03ea0c9c251032e27f40c940cd83321c8c61480cc832f213c1268834831b010c234802f03be01546f180e31f22285a046c209011a2d1a05ec3a9074a10dc21a8eeb0a9d0236103808d03fa004c05e8a3717960ea4021802f031a013c0af81a308c611945c88bbd07420e420c6c19d031a01ec2a7801b098e4022046c08d0263004c07d408d83322d1c00981fd017a081c046860307522eec2a78529001a071417a833d1fd207b4763865a823721244378303108102f605e8b4681f72db407cca8b163a196453440bd802602f45e08fed102e2d9a05eca3701f202f40c6807b005e010c6208387071502f6009808d03fa090c0a280bc81f3004c51b808d03fa090c0a2819d017b30a425b811b106621341ad8828814f04c41d3408d977601ec2b08603005e010c0d283810c0218241c885b11f5d01ee1cd8f0c8027029c05e808d13a6161c29283c31d72004c0ed802f00f502f607c8d31011a03e429280a70b0e004c27183a90a9e065c6c982c701f6098c5a685730a1202f422c841081f7029c2c3801309c6149407c83a90a9e065c7a18de2817b03ec05e886d0d1221c207dc86910ca1a1c43140f9814e161c29280fb077e065c14b801301f2073433582070d5a0de416a8de281f7029c0098587032e093c07d86b703b6077c6f140fb80260824046820701f50b1e19c8e70855726a4819418b8d2a062a133c2ab04cd0ade2f78c8c85670934163426b857e09aa144c0a71d890a0618182808507160c47c42778b061f32133c2b51191097e16581c8849f03e40cb8013014e138c2c38525040e153c1cd81cd0d5a076c0ef8516839f0adc0e7423d968604dc55041dd968a0ed453e4197811a029c2c3801303b6077c07c819683b7023451741cf856608fc440419788b62c8a066c4b70199064e127882e81f72d0c52d8b45169a35bc00640c59d8e3ad2054c3510fb9029e5a3808d802614941dd808d1a4e161c27b8bef014e02a415581fd14de08fa054c3bb09ee23fc30885870a4a2fbc75c84e309be02a45f1866b185e143c05c85d51bce208c2e440a98b0e0eec29284f717de23fc75c84e31a4e137c73886a90d821aac2b580a903ba30bc1f98942814f023473d8959011a161c292801309c60eec27b88ff040e32e40fe8bef1d72029c5f1866b185e143c05c86ad0acd029e04685870a4a004c27183bb09ee23fc0fe8bef1d72137c0538665083613dc1dd8049039e0e444a6819b0a1e17fc2fd82bb07e61722053c3bb09ee2fbc33b85bf0b5a15341dd84f717de01240e783911cea2534152819b1a6d02360468d31002628dc0178b8f077628dc0218663002602341d484df0a4a368405380f9146e010c1dd80130a4a03140c98589052e081c07d41938026081c1be40c5877628dc02186630026023426f80c51b22139465089c2818b023461c80a701f20eec51b80430cc6004c017808d0752137c2928437086a328477582070a9e2f04062847508aa24e402740c58026023451b80a70776010c3318435005e2f0407c8207200a0de415883f7066e400c3b1827708da2dbc1908e6504be2a0c10e8b14814f08f41dd8a370086198c009808d18c20ea426f85251b4233e421b843519423bac6c88c0b014e12f40ed8566814f004c51b83bb0086198c04683a90a4a137c6d08cf9086e10d47758d91194208f463080a70ff2066a053c1450086302c2988197001a03140c980a71915065e21b80430cc610d477581970c11097e2508b28847b081c00941db8bca118a0e6c2970ba5065e2d882a505120fdc6f3838a811b004c103808c832b065c0ca88d115c1071e2418d5914e1067e1dd80430cc601343e180548333) (ReplayFast.packedGroup 6 0x12ec100801301fa197c252826501c60d540a342658cfa12ec07e8583028f2c9c52b802300c62c0c2d286da81fb12940098b57165e10841058a671d4e342c55586e10e2208ac2558733159a041c068808f028e0c4407e424f803a288a066c0cd1511045603d867d00262b9c32f83b3022a2b5c2c1824f16ea047456a424f80262b9c56a821f0492052e1038ad0822b01ec33e801315ce197c0a58115076612841d4801315ce07f45688ad5049e29c456d83bd04d2099208ac2030cfa052c0098ae70402197c25e84a1149e00340098ae7075219f414b8adb077a09a40fe8ad115aa35dc5598bfd151e045431e414b80262b9c56f8421059a2b5c0a58ad4859b080c14b801d14390a5e5278a7100262b9c148c65915a909a630c86730c360e9a131c21d1205058675f88dc82370df471a892481bf2fac714407b80f6037c08d8013204e2d1208dc0df00f6007451a40df84c6046c0b080df0b06197c03d867d0026269419f88d884c7058406f85830cbe19f41318269001a0d4400988d91fda2302134c20b148e294c216814a84c7046c0b080df0b060ecc32f867d0026008c131800d06a20474009867d0752003455c842d00c61b6c37e851910e219e46c08fed01531ef415080a915e2153a08ec24b043e09a479f893117960472131c0df02c201ec33e80130372098c33c8f3f024e345c584426382c2037c2c18dc48373160c1d9865f043e052c124842d040e2ad20b4c21f0491046e06f8169001a0d4408d81610b06197c03d867d002606e47968471096e038a0dcc5830cbe0bc40a58b13001a127435187eb18ce31d20b4c11b01be05841058a5f0842052c529411b82c2037c2c1865f00f619f4009811b001a0d446b78169037219e46c08fed0ce61ef41508f790b5a0a4405441b98496004c4988bcb16260476125821f2002243208dc5830cbe19f40098169023a06e4589849d02363604339861b020106e62c183b30cbe087c0a582490842081c57a416982d20bc40a58b0882d3160c32f867d00260bea0a5c5830766052a06fc29701be098c06f807b02c20a5c59182cd077a01241d480130c9e05a455e8439134a36a47798fa70a0206e41c8416996060ecc216816881bf01ec16c807b003a288c03d8013052e080400681610cbe037c00e83a913320c840fe82d4864319f417dce771e7e2362178c30b085a2b1216dc5211605037e03d829701be098c16cc01d0597080c50240df80f6058414b80df05962c8c584807b0752266400e816103fa003416acaf305a335dc50c40df85960cb432f80df05a2098e1318a5685a30ef4024800d0cfa004c4108ee30406263c1b78a4714a619e427682e5123a1a643508921123e150c22b40df8596003419680df059b0ef41d483b31606148468586db0dfa348c20f8abd074e269429482f5067639da06fc3b30cbe00744108ee31cee1f541b78219020e07f41668aeb157210b47368d210db62a5c3c080df143611e2166c02307fa2862165c20b0402295c5818b2307660ef40b4842d157a3da451541698a4205a43c1429782c20a5c1658b43001a31d43c585a516110b2e14b820116450a5e14b816100f6004c1659027076607f473b82190406297c529836714a10b2e03d8023001a3b8c73b80631ade08647d486da852f01ec0098201204d05860b0807b0026092c8138b4a82c301ec0098b2f019b007451d407b819a058414b8b290cfa01ec57b800d00262d7c58a816f05050a5e0b082970416298214bc16100262d7c0f6ca83036f196458a4161819a05840db81ed0b06197c65f867d0026082c006835104d23cfc69d893084d324347f6890283db06dc0b080cd03da098e3e08a2a83db19f403d8aed14f22c9c21081cd160506de0b08013075a31c451d4161819a058432f83b3036e160c0f6826304d109de7368bb3112d09a665f824914e9098e0b081b703da160c1d9865f044a045c52982498a42092478f4251a026294a08bc2250b060ecc32f80691cda2edc37186db0386070461687b90dce096c13b85591c8e0d342f684c309e2045c14e41ed8cfa07b403d8a7283db01ec0edca5103a7196457541b7819a295c53c8161031b19645814161819a19f40098b2f1512299c03d8023076a2bf473686db0dce05840c6800d1636067673686db0dce1b8c36b816f043a0ff40f780731f022b320c6c3b50046004c58d821d0ade370c28c8f7f159905860098e6d0db61b9c37186d716ae02342108ea71556056e0ad8b1a82bf223c566415b876a05bc10e81ef1b8601cc1718f1915990566121883481f332f468540e3927e3fb449240cd8406004c0668967033a038c07c8a6281c706740668a610026299c32f867d00f629440ed8201001a290413e8a6303da0f74250867d00b20564071815b1232245c302815f1295056e25083dd1232116448b4115851a3ccc16680c081f3079406e8275171a35340b081b71e99033600981db04020ea433e807b001a008c08a825101f207940f680591ab605644a480d101c606340668e6d0dbe1bd40ad8ac70f522a920adc65f03a629ac13e88b4819b19f421c865b0b360dec0ad80cc83a7197c73686db0f02128461288b504fa2a320c6caab02bb0f747368cf51bad03e651a8a0f040219f403d818d0cbe098c0098201145e063400683a904d2286421c8c59011e2e6471684391de6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xed41f9c77116110e061e180b50f8202140ac83f31cf6100451f8a5114ce0ed43b787c50f4e1b9c3c28380880302d43e0808507860fcc73d802300be085c36f8bcd0dc61ee425a898d0c920db41ea86cb1baa197457e89d914e50fce05a87c102b2296c0428a7d0046017c36f8bcd0db6223c5798ac11baa3dac1ea8f8315410f0e1e1808515090f0e0ac80b50f820f0c53142cf859e294a05ac0b516aa056405a83f314722d2478e8b6287e728e457d8085150e0ed42108b1920260fb65b483d796920f3e73d8b6285e3195c43740b585e202d45194339810a283a178c085016a283c0ac80b514460ed4210851d043a35940048b7e83bb090c483419581ba1e320afc3b5110a2c2205ac085016a05640ee82f115020ed419c815f032a0f36102800c832b0e1c0ca8ade82bf0214540833915be2d4c73d8b5702be303c2eb43878b022d4c73d8b5686732d4c0218e7b19e22d5c55183e70b020f7442c42f183ba021405a82f102b10c8654482fb9cf62a1208ac1150bad097e3b7825f16350bc61788f1d150a0ed4102800d0c6210841ec849b1f2a397a178cc7107360a962348c4109921f3a0eecb43010a02d40ac81dd05490b3e6b5821d0dd201ca152c421054a081400686311ace0f6480f8e5e854b1084579825f16110a761ec8dd50f220c8212fc4d700520bea127c6cf06721b120dcc29d0ee902d605a8a5b016a2d0c0ac8d0b016a0214372901f0371040e1e683cf020506e621081dd0f0502d6178815907ae021405a8e7b01da294451f8a5f128a299a076c0851a161b8c36d86df0dc212545e68bab02be108407681b9076a23941ec825e82bf2bd43e28b5681db10840dc83b511ca223c7a78afd159a0e846ea8f85155502d6531815905e20f5c0428d0b0db602d40768ed716a62a141c38ae2816b2d4c8168d0b0dc612545ca8c0107aa1b6c0218421049e00b406e8f8300aa02d40af81b8816b013468281eb054a0b3c05a809107ed093e81688cf049d0f5e1788043130205640428a6307a32a141e1c3b50ee22c5a1d0c8cf07be14ca1c3c3bb160d0bc60ac808505e228121c0c9d908e6391a1bdc62308450de610e8b1886ef38e400f86dd0e190dbe4128fac86cf360418f435b929a3fe405b435995ea09f45514353968640a456043459dde1cfa11ec23d14b50cfe25a864919d90cee0878cc2832b2a040ca8b12866b1dc456a4331826e2a9a190c421093618c422542fb8a3a3ddc3a742f1941e0b561da82d485b314345ef851685ab1dc451142cd81aa285214ecf7714e9093e535824f152d0a5e020803f1869097e5738b8516ad093e1da877084573a9454b41b994e62a240dc8e6c844f29a454583b50ee22c720f6c6690d9906e61d986d0835304245584195869e147410e86ed18f20024506873a81db40b40764183877613dc02683891d6e15d41fb83c70b8505660ac8b5a82c3160428d8225076e212c1738ba313b2391c79085570352130401c8331053905660428b5d146a05845418b5f165208942c0815882c339ec5a241478dae30b428e80fd043a32ec680413f8dd2391a08ece47022b1bbc2d940fd8a3a091410e8fcd1861033606e8502815319f4009807b015203340718b5f15c22ca42c1835504160df446040e3819a02a403d801316be2b845308b290b060d5458a80df843e1d9463540cd840602a4530801316be28d400e81ec818312ec0ca8862815301ec33e8013022a03041d480cd01be082c006837d1c6a038c21c820917923e3c07e865f01522bb41eb8a9a81fb2bf41eb8aaa81c719f471a800d0752129400980e30cbe0ecc0548abd19822c0c0858fe71cc61e62071cb2f159a325c58d40df819a03041d48115094a01ec33e8013027e197c06f80e3001a0df471a80a901fa295a054c67d0b0624c433c8d810c3202a207ec67d1c6a0df421c8f5b0026051a071cf5b05bd037e03d81150182033409f865f094a19f400980df06fa38d407e8a57148e160c08580e302c224c207ec1150182033409f80df0cfa38d41d9865f094a004c01180630db61e047f38abd0b06047455c40df8766197c07e85211606037c55c40fd8766197c25280fd157a06e455c413f802604fc5334147925618643de88e6827f004c597811b159a0d542528d0b0dc21c440a98157020e316406a8aaa82372fac11540df894a08ac216810b1f0e1c2a066c203022a08040068353094a033400e8a05003a008c03186e10e22054c0838a20819b0454060807b1eb6004c100800d019a197c1a984a50cfa07f408d80df147e29447d18a5281bf0ecc12580690046037c031896d14e629d437186db0dbe05bc290871b0dae2e7437a81f110aa1bf411382e308522e64535813f04fa136426983830306027c2d4872704bd046e0e3813d02363fb446d411b838e04f446f40cd94ce037c06640fd885a042c4ce40c1822a129403d867d002612ec07e800d06a6051c08d837d052e18b41278c7512520eb43ca87bd0e2a24ac060865f0baa19543098e2915120ef45a5429796ae160c593424f86a6129433e84210c5a24a43de892b0cbe1d2453341478406045407e800d028e093c134c01d1465093e52f80df1501051e0a383b30cbe1294210862d18ea1e743c587950f021b9423c810f049e09960308a3e828f12940098b5714ce1084316874881fb082c08a807b0cfa) (ReplayFast.packedGroup 6 0x1bd47598b950c4618bc31386cb0d9e11245368427012629ac00f83db010e300c6998ea70146027419582c3080e034c08c877b0e121d1c3b084d104fd024e06e81651106233424480928893111c72d8e991b561122225cacd0cb22ae2092c423001a0db41dc84b300c21b8c24a87b908620494222ceb3136e2762092c0610dbe1bd4211800d06da12cc5668427024a3ac4555412593ea010c1dc866301ba0594092812b1e4e2d92218c6d70f722f5c21f812105c6124c681865d13b22c6a211c63100c21b8c3708495175639a42118acd084e321a211c0610dc6125473489f50dc22eac31880430772198c259843f0242396c74c89b509262aac1fa83db1966114476b83970a76310426682b789f60b2435282b688070f5c2014411818e123a1f6cac11cb62a821ebcd0b063b1b8c36d8c2d0f721b9c5a589d113aa05820f3c3d7063a02d41f68e7b03ce0db469f864916a5079e00680b5063a0fb468586db17061b8c36b8e7b016a25445a98ac90ed6041c0f38b1687db0fb41b68d3f0c922d0a1f6c00d00c21b6c5c186e30dae25445a18ac10ed6041c0f38b08863b02d433584b3063a39ec109836d088a34fc5b980f30c86139c5b183d918021334413902c863b2d244a883ed06da34fc3118ac1084e01843708bab08a20f541ed8aa101ba0c72201cdbf14f90fb622389511b7e003453e8ac100c21b8c36b83531612087462d43a5950e0b8632c8b1884a30b94326423d885a404a05ac1591d9602d20f6c0871e4906de32c8b08816b02d452b81b7016a05644b28a6912ce23a40098a6114be108453383b314b63c741288a50836f02d4531415b87ce0772091c03d1352403a05ac159036e048c05a8b6113ca3b3205ac15b036e048c0ac8d4f016a2ab40f68acf1a42041c17041ed93820ef45a640b5816a27cc76640b5802602d4106412382b6048c5a88d4f154a2d141de87d51ed2041c563830b17fd048e0db815b1a9e00f411e89a9077a1f5474088051056048c27d8ef71b1506de0ad81590333004c8138b4682b7056400980fb002606640f6815b036e0e944e141b7896a19142f78d93099a239c60084e107aa0f7455b897682b7056c0db8a811506008c64d8a74871f081c00641b7836e19646ae8b1282b7004c5448b5716be2d2c09b8aab005a03741e18afd1cda1b8c36d86d70dce056a0f6c01303da2d9454281b7044a12d41d486451f3e0e3a0f6ca8500262d940db801316ca07b41e7c659162507b60f68225066216e41c7c88b159107b65a9833103a603740168e6d0db61b9c4478e47020e3c1456441d583aa334461a81ed17ea10442e44367849e335a0acc15900662cb2113c6ef197e01ca0acc1590066089c51587c1164e10840428a79076a0f6419c800d040a2bb45818dd517621db219cc7c1164e0a7419acaed05af2c8c78e8b2a859f17cc1c74227806628ac0f4c08514f2295c5918b2b1cf6067e0c68b2e830730b43dc86e702c103967da8402816b12d4324836d067e1d0c365829306cd024e20388ca8067021405a815900662a1c0728ae5021e024c0cf8acb1472060c102800d038f128c16b419f812602145438ae5021e0ed407f8aa906f23e24039418395f602145438ae5021e2c643e983ec812702145438ae5021e0ed45328d531596024c57d819f030600320cfc439150e0de403986e919960174554832118b1060e011810f069e017c37087111089024e5328e6d0db628e45a486e70bae024a072c159006602d47698085150e299401180e5159627a402f40e5947210e47798a65010a2a1c4f889ef042200bc072811f1f762c6432c8b69033e2d22072c65b0106006462c8aa9005e008c02e86df0dea2d8c0ef83dd18022ce40514093879e2da2019c0930672060c04980b502b207a4072803318a103960ac81830126021407281c7076a28642168d53059d03960ac80b50306024c0428335087207a411382c504260c8407282cd0fd90c8671686d50115089e19a810f18b20b343f741e9810a08441908c510022398432d82c5044e0ad40f4820f06223d140c94227828622647b78226866b0ed419a8a4e8127056405a8183010a024c190c13d038e1fda0dcc4a31f65024e042809314e2108c07f8a6b037229cc102800d14ea0d3c2518e3914fa1c4c6168ff7064106e601384d703723daa211c093010a108c214ca7d1e3a2a12211c085147e008c02f86e3092a29cc3e2840195120bee17d8a7c85af0ed421682d68787077c51640938f82024a16bc8fd15610b5626b8fd11ba908fe28d8ce6812708440428092844f0d040c94093805e024c2c581df138e100452d4093847e2d1c0218439005e024c1138ca2812710e4684865b0126308211fc5990872077c11f82c505aa33a46b08015007e38ba16ac2c51c5a050c15cc2b9173508fe0ef84391a12196c00a80931ac203a415182a105ae08fc0c94227805a342471687e48307089c51e8227010a283c05a83c3044e02140ac82d5030608140068095144610c450c4095875612d421c8f551f3e19040bf808f0129060e1d583b5096a287c51781831476160428d8e6b07aa339a0c1c4b50305104627a850c85ab056411382d514090f0e1138a3687033ce43d380091f95089e04280b502b21f0411383c3016a05641c0802f03be10444e3841b8f82296a208c1df005e02144e38a7d0803)) (q (ReplayFast.packedGroup 6 0x2c20b2c16514ca0cae66e8a8716922d8c73d82e116d10c3666e8a8716922d8c1e18e7b145a2bec5b481bf176d0bc653182d5805e077c4e38a5a82c31b6c37386e30f7230b44cd899f05da058457e40c585160312147c9df13b6342c5a986e30db630b43dc86e702c22d5c127ce7b16850336066828b1d8e077c58b42219cb6023c4af8c29096e3704328893c82cb00042c2880a81fb18ac1a8858501f214d468582210dc630b43af825d16fa0c32069c67d05e102d607e8a9681272ec43d3824480ef0da41ae82ba800302d4000807716623b2c25987c1164e024c54d8165040a0db457680d302ce32d46478abc82cb024c0068131965a1f045938631153604c455e8427176a32d419a413189661f04638812108de059c3558164812712cc06e816b06da024a03bc0011d96000405a81310f822d645b58077155a0f7c013824f040a2bfc16a8b1c849f01dc3e08b6b001a195c55687c116b205961f381ae80ef1f045ac8dbf15162dac06e8165040a2bfc58e821d00ee07560df805682cb195c77f880e826302d425980010f8204c4102836d0e8605945aa8af516262a8c1ee81b180520b520b2c7c107ce0f644014163a05a2d8a098c0b500021f04015800d01260f9c0988aa316aa0f745a98163070e3c744e383591de2244a0b1c7c1168504c604984b3005604c464880430772198c0b18165138e173c620866f06ca1424366416587b20034553802716c618c45648427010e11443c78ea90dea35a20b1c4b318e204843598cb908dd04c604983d90f820f9c5a384b3023200ac09886231692274c4eb8ac11542109c5da84cd09ae173c57982a103be260444e8de6826300342598b4915822a843188427010e009c49b8451082e387a08ccc71087e04842088c52812712cc0158bc701ba35c41cd839d189a05ac0b189b506e6357c7b6820e800302d40498001166212cc4de89b916460ee45958469051e3102000c0b5000229a40498119016a0004534809314be004c5338dbf147e08941ec8a5b026204fe1f38e4882630ee402184b312ce259401680dd14c611a4516872918820fd41f88c270a12075431f824e8003024c05a8dbf000204c408cc433138500060498013016a36fc0008a8b02322db2000c165016a0004049813f07ce004c6df81b1056f2a041e78b568363191c259836d0d9619bc36785ef002636fc1ec815b077227d45b284690bfe31041fa8d88827f004c5a58dbf027d059605a80010126191c259836d0d96004c6df80dd02ca041c244848b08d2018436d86e71696391c53e4001812602d4000801316da36fc54581198cb22c72000c0b5012604642598dbf0362010c1dc8663000225ac620838b150a0a3e1fa83f109ea0a3a000c0b500260adc1f382250cb2018436d86df0dce1bd45d18001000e2c4c05a801307b22a5c04e8301877212cc6df8c41082e3a9c482841f136a3ca2147c4fb186a0a3c31d42b780860ee433184b313ea2d5c1958aab119e2b345b284cd087e048474c8c41136a124c1fa82b68363004c5a5813f836e29f208cc0b5001a024c06e802d0132004c08c80130046018c37186d7027e0cac80e81b1162509562848620836304fc01180630dc61b5c009832b203a1b845d586db17061b9c61680430772198c06e802d096636fc21386d908a2188c620838b00aa0fd40df81b104aa25ac61a863b150909561128ba304aa001c1808c7c8657008c03186e11756010c1dc8663096627d45ab83d9084e11445b2862318820e2c27d83f5186a18ea09fce5b002636fc2258a6c823336fc1f6802300c61b6c3738b8316962d0c2138a7d044a2e8c01b8007023104960098b4a812702d40498a57165a028c09f84331b7e29e459783b70a362cc459183b9136a049454d801f160632fc2b74125877226f44dc8125165504fe6df8a79165e0edc596851b164e04fc5938a9b07b636fc59783e702b7090c65f88a2827f396c6c28abc814718d45914093816a028c53484b31b7e28fc5328a5b00860ee40f38a670b020894195836d027e10cc324898d067e26d436588a701263ca43aa8390827f0db46df8a670a3612cc52f813f0a2628fc53382250b02056a09fcdbf147e0edc06e8e5b148e05947258107027d0cae6df8a3f03ce299c1db822514ca146c2c08a5b0772010c259800d0656297c21989b506f629041ee8ce714c62604528437b805a03744668883114e103c10b8419048e23141e188d505460f8c303432b8a3616040218e690f4e1e143ed855683cf23ac52d40a3816a36fc0518b6b13fe27ec54587250dc61b6c5b38c2d0f721b9c0b08b6d1cf62d32051c0b503ce028c5b48dbf0749046663e80610dc22eac3718c2d07b211441808cd500a9028e0f380b51b7e028c54485811015028e05a81e70806028c08c427f805a178a051c36d01460ee425980610dc61b7c24a87b908621bd45e6844507722d5c5668433136a09fa08cc403014612cc03086e3092a30b43dc81190b02089475989d906f6096a08cc0610dbe2f3437a83b916ae10cc4da8119159a09fe13f8aab010e007c1ee8f6b16ca027457e80d1058700bc1e1427f93ea010c1dc866316ca04966b1846882330ee40908de91972317a051c3b91b7e049454484230145034e0908166814700341b685811b7e25a44b684b308d6051403086e30db61b7c37084951706) (ReplayFast.packedGroup 6 0x31c203dcb49007200040268c71073a0e6c015825700f612cc62689b50b9d01ee000857d168a108403d40b58b1a00ac12b857d01ba014400a8043008200fc05883d50b5630d40b584b3016a057e5aa8b57047e2bd205acc7300562f1c1ce80dd032a0d7418580b516d2406c57d40b5861631cc12f8af280f729f45a28c8302bd014e58e8a8b16d6334c57f404d80720004059859d00f62d1c12b83bb0086198c015804d1a0a014402987c318e20e740cd89b5129901ee000859d007200ac5a380430dd500e601c807b1a9e19f46df84b718520f9c19a8856811b197c0b4407b8072023452f807b016a0f64103816082fb0f9c418416180260e9453340b5811a000401c867d0166167c73d8a5a80f7023451f803900f6004c5338225076e2944000857d14a616dc12484ef0cbe296c53083b9188101ee52880010afa01ec532408d816a02340008039022e15f41b94117802632fc5448013197e03b610e8b1a811b02d400982b7016a004c68586e30dae03b468586e30dae1ee461680b50026000401c867d016615f41bd811704fe0f9c19a8c01011a0ee462084ef0a0a090c0698161076e08942ad825b0d1624220b0cafd15562c6c253817d1d4e08746f0408d8026023432c822a822f004c2be81bf01a503f60db8b4a81db29cc1b48a88819b045c58a408d95562d7c04687c8816b000401c867d0166167c73d8b43000200e433e80b30b3e39ec5a480010afa00e433e80b30b3e03b473d8a7d004618a4618805f0dc22eac1cb83a10a6a133428e80b5019a03f400640ed800200e433e80b30b3e39ec5a18001007219f4059859f1cf62d243148001004615f461885350a3a135c57540b38b46004c2d040978dc6060c36d40398002095c0598039010a048c2c98b4c807302cc01c8a690002164c532858d14b600042be8a5f07b2299c28d8ce71e3a294201cc0b30002066407680010166066401c8d0b1e3a29f418e8b488073000405981990afa025c2c9806916b227fc5458b6d15fe0edc1128bb707b2342c60081c303821b8c36d86e109a630b43dc86e71756096c5d18e4700720c943a987e90f4a13c42ab855b0bf2147c2f54097812e0cd4685832b0dbe2f346ea816114e5025e0ce80010afa00b406e81a3145a22bc62083d9061a0ee404b41a394fa0f5c186419d96aa2d5c5408af509ae212a0ccce7b0b1a2d32059c0b302cb066404240b394c602cc0008165066a0f9c5a38b5316ca342c36f86f50db61b9c00085a100460cc45428aa716b62e8c11283011bfd05962be80dd005a2d1c0218d0b0dc630b402a81bf04b22a141128b648167008c00080130b462d8c0598335150a0a3c02f83d10dbe1b8437a8bab16b62a9c4a88ac9010e058e757886a8167058c5a380010026168c2be80dd0776010c01780131a0a310402a81bf1a161b8c616825d06922d4c0b2828b178a0d6c05986430bb212cc4764165801a342c3708bab0dc612541868cb3070640520b1c013168e33cc19a8163180103b62c980fa81a7342c3718c2d04b23c5465f8b1a812f03b460084d715ed01ee6698a52800305940698013000201ec6df80970f82068a092c18d14ad025e0698ecb024a034c00081650026067404b83871e3a2bb21c3c16514ae008c069800100f636fc53c8013070e2cba0cec165164e04941ec8043118a33c41f34165824a010c069800100f60ee433180130cfa05943e083a91cfe12c4219843d074e149c24683f1041a00bc5c78ba482cb034c76580d3000201ec0ce816507da04940b28f1d14c50e9652f84a70b0600341d283510f2630b47ea8a5287db034c6df8cbf0002160c1b9c207001a0d4407c416580020674069807b1b7e05945398373147d0596092800101a606740b28a510b0601ec1dc8c4109de0edc3e58a5282cb0674092800101a601ec1dc84690cb22c4c0ce812501a6000403d80431b7e08942c18013094e0f6412189071216110c7008164833b06740698013024a010c4c08b64833b034c009800100f62bf47658029002636fc5448a671cda1b8c36b83ed1cfe003458d819d043a34aa1f6c01314ce39b43708bab0dc61b5c5ab84a707b22c6c10e8d79072e11321d2cd1300190e1e03186e303bb1b5c68f8b02824b2c8c00080d300f6077473f800d06a21f046df8013024a28fc544858301be29d2092c00101a601ec0ee8e7f001a0d443e081250b06089407c8a5a86f706dc09241dd81a6000403d80131b7e0dec53e8b4b0b0608941c383e716860f640ee43879cb6296c0308b430dc22eac560842707b2129c226437b9d96034a1b9ce6d0dc61b5c1b4cf1f14e907a61c983970add059633e84b703220ee423e838a81a700040b28b2d03d21f04593862901a608145768b03196a00a428e871d0a7606fc3d58057179a03744d98a9a81a70594596800101a615fc1b2c0a3165d034e0f48165165a00043e08b270c52034a0f4c16503d1088673d8b2282cb00040b287c1044233745438369163208741f38b6306ca363c5f9436596aa2aa41ef8cdd06ca241a1b4c0dd1692010c75443659b1e090a1aecccf062637f2110c0010b0a05943e0822107ce216419ac3d9174d088666e80010b0a05943e0802b032a0814110862915022bd46698b12844303742c2867d04420cd457a8aeb156a17a41ec84270f7e091219ac4d70a7a1eac6bd8bcd1ece))) (q (q (ReplayFast.packedGroup 6 0xd760008ad686b70d5406f4353818a01da13ac2750e85062e0c5841c86a32f6478440e580860ee4331802f18aa023c21f8e2d025e0392136c3b9071a09b41c5434d9e2e23ec22f41d18cda07421a2c42b0fad036e1d58f9e812f0a74006407b80b2036c0f2809700f60d8427d8fa486730f7c0664333850a3332063c02b02420ccc0638adc82470f7c091433383fe37c2198c3db10ed070e4c58133038637a2095c58f0a2900561b58ef901ba04ac00a8d96865704240a84015802a3ba210dcd1f1eca086a192c21d07022e4a190c6230d010c761308932861b19645124301869e03e201fc061021200fa174c439011e00d47168d49098a345479a82ba85bb148412841ef87520ee421983a70a4e10f425889c3091a312c0f742d59f32053a167c1330fa90ade68f8f65052f135c10d40eb87aa03aa147c4391c19078617281091cc61ba47298009000e07840fa427f9c061cb20fbc6e90e021cac0fb80f084ef01d451c425f877e0fc427b8ce4817f2f1c1ce80be84af0b941ca42218756304c4d884b108660efc625889b04421eda128c42d1d1903de28e80f6845705bc6b98d0a84430eac737852b077626c42588c131266226c1f888be83df0fc449941c385c627220e0c1090fa506fe628800f1a0d06f602585008347165425a88e906ea26ea0cfc2b51f790676325845e8337253478083f6833317d416740f7884e03da0c1d025072106060998d5718a505a629085ba814f0bd430f80a681d702c426280eb0f65059647b872c81ef03dc39f4161887e38320afc4270a42272c1384149873a37f20a3c58f077e048421f8c530d6607fc0088cb900ca125c1cf857109ee031a07bc2e501ed04c63e28c0f1c8d048e0438027084e34e44d981bd02922f7208cc28b00f9045e1908d08818302cc06040fd9eb20f9a07dc5811cd208943d8874118f1033631884d71baa03343ba83971d45034e33e858d02b103367478dd4818b00f4099897309d634443ad407787723104021822880a7127c029406986660cdc6d74053821e2f4c2eb4051a03a10b4128403998760e5c1a2400180a2000412b805300722c8a028c07700d23b2c01c87c1164e0f64000857d165a01441028aed160632d46ea8bcf1725014601c8b2d137a00ac0008257001a0ce459480c50b3e12cc09880dd00a20a5c0b540c58072088203bc03914ae01dc53c8013033d01de01c8a57007200040348a7900ee08842cf4077807200042c6819e80d32cac01cc0390f8201dc06282d500d1031603b80390f82298a03bc07700d241240b2807680f7010c62089630d7e33aa03bc069007201dc03d8001004629d45448cbf018a3c7453e40c58166167425a864507523e7c53680b587fa0e3a03dc07700d200e403d8f1d0002167408b838f000216740598645075212d47cf8023162e19641fe8acc80f703f403bc07b1cf62a1401c8013000201ec73d80b3096a02d44c6836d0c9201da05ac0010afa00345b18d0b0dc6051c58b407b94fa004c0118069000215f45a4805f0dc612545a381df00f602d45c98b08816b0bf4011805f0dc61b7c37a86d7185a133405a8b09043a3c5454f8aa1001605c41ee8180816b0374062407b96921cc41f94069816a00e43e0800100f601a42be8a5314a228fc6698a650026299c1db87cb09de298c2c98c410772057a03dc0430002095c6df80851cee048c1de87d500260ea471b80b3204a12d4322839107ee121c1e3845e80d302d4000825700a602d401c87c1000215f408c807b02c2164c07d80cd02d200042be8d8d02de01a40118a8913ee034c02f821d03861b8c36d8277185a1b5c373800d04b635e40f78d7d1cfe0d3429186d316be1d5c6e182e8819b2bac58d8cbf019a09dc73f800c82c3058458b416994e6196457e416196ca19645424119802639ec58b82ed02322d8a0afca5314a22984533808d14d102d605a841b007102d65a380b51b7e02140098c730002164c2be8b4516962c24579821f0492197c5a640b5800200e43e08b47016a15f4579815f0026164c73f8b4b01f631cc65f80cd0cb2092432f8a82819b033453a415f96122d2408cc02309ae3ddc19740b5968e00e43e080010afa003405a8b4b15e632fc03d859304ee03ea05ac57d002616345a6802300be1b8c24a8c2d112e046431580b5087504661bc8a86816b135c569409780ae25247ce407b8f82084203bc3bb0086341462088ed1e560b74644875480a7048c0b2404d812e017a01fcb871c8d00e601c803f00833b2c042403f80723b2c0268053007e000433e824f0b3d00fe00080530cfa167c01c807b18e20e6c1cf85f1007e0f9c19a8802807f31c4015825701ba014400a8041007e0a146e080b100ee0aec4d180b502d501ee026800100a619f42cf8e7b0072003432b862d00f6077c08c833510b904660008257178e03745c68cab002a010401f85ab17f23ed467e8667016b19c425b407b80a6003431683510cfa195c0268195066a0f9c491807b15f62aa413e8e19122901ee00680010cfa167c73d81af1541014e02680531e3a2d34029804d1e3a2d0c0268f1d16920004026857d00723c741028731001a01ec259811906a501ee78e8205001a18c42be8b450842024c5844053800215f4029804d007200042be858d016a0cd40af800100720134015807b0086271c283838d0736) (ReplayFast.packedGroup 6 0xa3677d828c80b339b402c86de864b015c16482d103a628cc1c6807516a90b4616482d105eb000450242d183ee281452083db14a20b44532820114a6347c39680598dea0254068805885a30bd452042c994c62be45538efb162d068e36b8d1f152d02566eb800c80af0c94223809500ae038e000819680af0b2402b8447012a092c1968395074216540d18d5b147a038c73f8e5b14460b4400643a19ab609da1cacd5b143d0bbe1638a3680af015c2238197012905a60b48a2280f7146c1db85a715d5015e223809500ae000414840578592111c04a824b065a015c1778a8f12f60e54100800d154201ec5468d77152d0e5603a8aa885df015c1648447012a0bbc1c6c201001a0e1602c80d102b90bbe02b8447012a0bbc192c44705220252177c0211c0a0a3603a8b1880af2a4c1648447012a0bbc2238095003e092c19681e513422b4410083dd001a015c57980d100f62ad46e986f90dae0a32177cad100ea2bea164caf9088e025473686e30dae347c58b429580ea2d8a146caeb045a1484631427f828a003414a81c104fa0d3c13f88aa8383003414a887a823b07bc0fb811d051a2f240a2855101ce0b340e0824305dd07060ff814501ce003450f82950382285214ac3ab052a17842f28d3c851b05142a882c91792039c50f82cd142a0a0c51c820b001a09f43f9828d1b0e0bbe65f87f085930edc0ff8203001a0bbc58c82c915950bbe1db851b143207845114283871a28620e0c0d510f504761b483ab0aa20e141218cbf023a0c940e08283001a082c57d8b190fa6041c0878b491bd22d741dc82ef06e6310427a852e85070eac17e834f1792083c1a28a93152e05bc3e98283021e2ab46fa8aa4868b051406a8879105e09fe79a894e83830c9413f800d04162bec58c81c1159509fe65f855104860eac17e834f068a09fc1078395130a2ae44c487d311e6043c5608373158d0e5617e81450212204c3a5882e84ff0bf465f855104860514417874b1026042455c827f15190d161db8aeb05922ad2192caed165a2c0c105800d179209fc54d411d870a32fc1db83ab028a14c41ca8581068a083c17e811d0872316407f8dfd020e0c5c0988e451bf20d5457f411d8b0204745bc813102122ae208ec581076e267c4cd8aeb156a367419281090f4e1ce426784d5023a3f6c71f842e868b16041db83ab0742267c4cd8aeb1b3a0c943d38739099e13547ed8e3f1fc2188c57f8df915ee0d1408a43a18b0208fc5bc8a58872b146c1db8aed160605bc68f8d351aca1cb4311841f179a37541ea8fd8871b3dac5ec8652870b1ac40ff8bc9001a2c2455080d507ba05945794321821e2b1a164c52103c107de0fb8a5e84ff03541ee816483ef07bc0fb8a0505e228145288a57147e09fc1528e470dd21cac78f8a5284ff294451f8a57044a0514531896512ce154452080d514a6090c3f887d30422296c0878109075229845238e9d1e6a306c29f854101d20a8416441f7940a07bc5318a3f076e25944b3832103fa00bc532851b04fe296c1e18043184603645298249045a07e40fb427f94c607f4532851b005e079451f8071876e2904529822d00e1086e0fc800c8143042432989c500e501c61ee802701aa086c1c284cd01421ba40388009000e09fc54f40a18de61cac05081f0864307bc51f8a5106420a943e98a52854b041c08482a48643294452080d506420f74529816506f30804006416584fa059468f43219482294453282f59ed60ade3ba86d71a3e294a152cc59148d07de0068a4702120b940fb8072849313ac62c8b9902e63c1a10dc7750ee61b5c37b8e3d171107be1bc809503de2b7c5a1821b000228ca10dc6b1146507be52f809586f202545278adb143a09245388ad7044a0edc10d82a515c203fc55984831b861ba439582b703de2b4215bc7d315a90a96021872915ae264c4cb83ab0aa210cc1dc837308d2310428c88f307e213bc27a8ae512661604257847d0aae2ba42cf859b0f6a1eec60687411fb60c8412d421b805629c41248ad7044a0eac54782b715c2086c10283c3180e2acc79a80e905420b146f482f50c2e238210dc3dd15a208fc572820b001a2b54152816f04360e8c14184cd15222ba215bca8f07ba010c015824914e22b5c1d583b906e611a4620851909de0adc0ef83c315aa03441c6820915c90e3611283b70b02155c1928e070f690ade568823f15ca082c56a84c9001a05bc00d82830e0e2ba42578b32847f160411f42498d6228720f7c205001a044e3f38ad4812b0de41c687c1012a283c3e08a2f076e082410187c10aa225744ac8a2b143e23a40f78225147a092451a40958f8228e450783b70f82256c4ab82b7145616041ca8a1f040a00345118d9d02261e9c50c8719012a28f21cac7c1056e28ac2c08225076e146c1d58ce70f8a0f543d389b11cd61e1451a84b519b228f215bc7c1075607fc0fd8bc71446003450f82b714290e361bc8a3f140a0edc4b289670002356c02c8a4101a2009c1ee8a5b1e3a01ec5288a47071a08040068dd30df21b5c1388a52871b259c4b2800114b601ec5238f1d14a2010c6ad8a4114ca146c7b584d70eea1db424a8d2314c209b4534857f1726294a1c3c16f050628f21c0c58304b50dee3738cbf00e109262c1865f0492288a1bccb5306d2298a1b9c3b908660e9a1b4c7c1146d)) (q (ReplayFast.packedGroup 6 0x492203c0d5080d103e00f805d0db61b7c37386f51d562e8a203c44707b60f9c1e7c831048e1fd2190ce390e1e3762170c0d51751091e6f5824705620ae615080e8850f2a8c00f82d0845b010c726421b8416058207cc34f01f2342c37186e1185a1c4412941db9a1a1ed20e9c1090ad237bc7234197979228ca00ac1090641001600281970029025651984a907b207f40db8a3880f712b42548b58800b01ec00a800503fa0b82002c015057202542548447000a1b640dbc1f91a1600340ed86e0812b00541e7801503fa0b8400a82b9012a146c32c8b09004606dc58e857f1422086a0dbc1d7005e28b40688023008626bc125828704da2c54251810f17da018a04ac40f002900161168d2d000a3d24685407b836e00540cb801505720edc03d81d300420f3c03186590db61b7c3708b190dce2e0c37a8bab18862ae436c8f6116122c5403b8a9701aa080404a407b802a0f3c68586e30dae265428d8aeb00f608b43f141e580ee2d420dbc015081e065c00a82b900b2019c0f281d3036e19642038b1902ba2a5c0168a2d08222c546a98ab918b23e845cc441183ca00b451680d100860664125832d00ee09b455c8b1d00c212b437087110655057606a815d06f1101e00a82b90cb239b426b86e118021c4420983dd081a2a5c1958407157201dc58a41b7836e00520e9c1d30029103e32c8b16880f0ae40878015076e146c73684d70dc61b6c60084950dce1e041ff80730a6e154c23d440394162d8a1fbcb63159239b481686e118021c44209840d06550fce5898ab90952331a1e8c631111a018a15cc01500b20a420afc3e70fe901c655a8c5515ed005603881fb002901c600a81fd002a281403381f700b2293c25483d9076e299428d83a5148e01c452d804309d6294c0b6822d043621dc4bf879280e3299428d8015140a075c017805900e2293a00ac2b9002a0f440af83d907e6287c1fb8e8914710fde6ea87750dae347c51143f387b2080c35881ff001a2bcc0668b4887a3005415c805902be111c1ec83e707e60f4407382cd10fd0f4625483d904061ac45798b49056f37543b98bab10ee0f5a0afc0150572019c08e83d10d622d0a00ac06703ee294450283d9056e29941bc801514a2019c0fb83d9076e294c290815f1c2e291c530807714b50056528806703ee0f64223801514820f9c06a83f714ca0804006827d10fe3c3c45643f787b20ade15b8dd487a3019c08e8a328573298c10182b903fe2f240068b5316c60f640668af88573298c10183d103fe0ae400643f3840601645478ad115ca0ce41eb43d180ce04745a943a58b8a15a20edcbab10ed038e1988c370ecd016602c81db01c5073676f85f8818f2bdc78f8b1480b3076c0008059140a08240e680c7000228d42108a2b076e0f4450f41db80b20514033820303fa00520e6c067028a07bc0cb8001028a019c0f7805b002a0e944f6405980b207340ed8a3900ce051402d81ef018e28d424d83d90a36225431883cc83b7073402c8a3900ce051402d81ef07b2031c51a842103b6287a0e6c059000207ec000805903fe0034033814500b607bc06383f316ba2bec21081cd16310fce1ec851b0c620fb457b849b11290fb626b8fff1ba904862be8bf300650166090824b000201645024121824a04840b1c277140904860a28067002a031c000812114c207bc532849b07b2146c44a86310435048600083a50529031e0908163018e1d621e8d0131445031e033814502c6016c0f783d1018e0edc1f98e5b07da28621f9c067028a058c02d81ef07a2089412583d9088e154409f43ed9b3e288a1e8c1630242031c1018a2a8743021c7928a228243019c0a2816300b607bc1ec80c707a228e411f8a1f079a019c0a2816300b607bc06383b71cd230643d387ad083e109c3c28bab143227640908d090cba28541d083b9145d0f460638a3902c6031c51583d107af07fc00643d180ce05140b1805b03de0f6406383c383f6033450f43a18c620f6c19884510932107c213849302422862178c51b1f19058e0a2806705e2031c0cb405980460162063c067028a0e8406381fb0001031e0338145074200040ff8195028a019c1d0802b000207fc006820300b607bc15c86a7018e2d241ec80cd15262ad4013816285732a9c57c833916c5039664880e481a7004c06942ad855a0ae2019c24b00650a8e23580a884cf0a8c13343a185e200541d083a5800201d464081fd16910e8600a89ed0001058e28d83d9076e109c04385b30dfa1bec3c5816285e328141788014872b2aa454d897512f20132192ca15026e28d2177ce930b4a1e2a164c7670f4e1eac5d786f516f5076e1db851b059105a61218832802b005402bc291149d00561db81db002a015c000816885a3276c4ef8b27009a2d52146ca2b00b3256c4ab804d1471015e0ed805900ae0b441778325076e288c1169011084e10841464325805a1a9a168cb471ab628ba146ca191cb628d202bc05900ae2d0c519802d0d4e2d4a00ac2f503ee076c02c8a0512ca259c1db802d051a005453084210402299428d83d905931de46ea428d876e003452981cd02be10845238e5b14c1016602c8ad1151e293c77d8ad480b30b4402c8001142a000450f8efb03470004511405985a201645498e6d03461b8a02cc2d10592074c1928efb14460f6c146820100b1) (ReplayFast.packedGroup 6 0x4145188826812b015c0bd80431cf637745538b1701a20f7402e8e11007e1b7c37080830016022c37a87111b9610e40fc809f05c6003402cca490209015e0bd8023065a001455589f916ca2d2c06a83dd00ba384401f804305c21b84041800b16ae2c6c5af87111b9610e413682e316da04142568e24809728ec5158a37145e28540ec858f09ee0f742e08510806b0134196800500960d9404780350046016404a8b0913ae147402f86e30dae015c0458b9918b23ed4171833d1f5607d204ac1d7006a008c02181991cf6308c02a81f901b200341248b5309520f641e8405993f22d945a582c300860364070824916ae015e25483d9036d012e026832d000a019c51d8a2b012a28dc517895d18b20ba421c858f07760e242278e2d0096050c5dc83e304bd013602b804d018601641768e6d1dba0fdc370840d082639ec388832b158101660028afd00b22b32061ca1f143201667368edd02121b8420684131d3d015e002805700b20bb476e840307ba02ee73d8aa080b32aac5268afc80af287c6368edc809b0134002806700ae0164016808f009a008c1768e6d1dba135c37186db0dc20f54206841307fe1c6c37387111efa022c62c80b71bee041c13d8155030a0624004816f017601b44d682b28117093c5a9405980ae2bf45ab8edd18b210e45a583d51c5a3f0c03b814280af0cb451d808f146e28bc50f895d14660eec3bf8edd18b22ddc00780ea809b00141ec8edd06be2bf201fc4a901aa01741ed88610dc21c445d5815702a20cc471d8453057e176c086835680772a4c0b78a96800b016401d8067000a0a440f74005800a015c026808b007e00ec02c83b715ae2b6c1048ad500562b448098421045a2b82045c00500ce015c01f803b00b22a3c56b8cbf15ca2b541ed85810116009c102800d0592105c071408b95ae2b545728dc715a1016e0618c1a809b00ec02c8a1c807f015c01f803b00b20edc50e8ad500b6082c0068d9f156608240268ad080b72b544cb8993076e2b942c08cd315a2016c5598fad0799016e1e68e6918321e9c20f8baf1d79015e01d805900ad00fe01d800500b22b5a01dc08b00b600ec11280d7007e001402c855100ce03f41f381311545022e01d80d700ce07dc0458659007e2a5a01dc0d700ce03ec0fb803f007614c400280fd153a35fc58280d504162bbc0b2800c81fb035c03381f70076082408e40fb807e00141db80671536017470886db000e0dea06bc067000a0f6401f844707ce15440ad403f80763a2401f407189522f241d688a509723154240821a807f00fc11280050aa233ea01fc067007e07dc002818c807f0f64254803f000a295c06b8f5716562ca45918abd00a73c7403b403f800a28aa01dc00500b20edc2a88067024a089401d803f00b6014c223811d040a00340388243069e2aa40508345159501c6102800d076e019c58c852103c22b2c035c06b01fd014e01d80531c120f9c0928225000a15440338e4880a700ec5aa803f0076049400284a907b2074c03880fb15960f34112855100ce014c5ae843f048603f445140fb824a12a41ec81d300762b2c1db8afb1632013602687d280e300ec51c404d944e404a01fc03b024a019c026844703ee196401f808b153100fe0928067009a111c0fb803f00762b2c62c81071a1e391a026c03b024a019c026807103ee2abc045c0611c221b6c0038e9a80e300ec02683e7024a089400280590aa2019c09a81311489013601d8067009a07dc32c8b1e809b00ec09284a907b2074c0268a4b0cb22aea026c071009a0164033808f01f6003414581191e96257c0458285087e110475d8b3d0b560f942e480d90bbe0aec1758f5311320c7a07dc00505fa084a038c0050421013601d830d140d00ee0928067009a016c0388447023a081400685810a3608941db834f18f2391439d8739021e043460686e70f0a14e438c8b9517460bc44ec84cf00763cf43d084f080e301340928071022a03ea098c0d507ba0f3a07dc335047e03ec57a411580e20134092819701f62bd40988109021e2d0c0f28ac481f70f342c0822518f21ce46ce8b1280e30134092851b044a00141db855100ce12a41ec83a5022a08fc09f80fb001a081457b8071156a235c08382e31c8e2bac374872b1a0505a61028a1e809b04942c0851b044a0edc033804d088e07dc0118d0b10960b9c1808c3103b61b8c26a82f113b230b4260860b1c7e1e7a026c00500ce01340b4828703ed05a602680670aa201640028125044a04d42038a40826b04940028023081e0e5208ac421022901360028067009a07dc01182d0809b001409a80590a36049411283b70aa2019c25483d901f60e940068169148e260c4c38023009905a60b484b9087e077608c8210826b2814011828c824b00145968125000a28ac16b800515362bb40ee8f6a824b146c092805b000a0edc0338227026a111c08e8205001a01ac58181e1157901ae1d5820508663154047806b02fe120406d4135824a089c28d800513720edc51589bd164e12a41ec83a5157a315421f8135025e01f45768dd503bb07743ba407d811e03f47da807d04760aec65b81730155089e28d805b000a01641db8067044e111c08e80ff040a094400642278a3600141db806716522c9c0878421044e1e0a128cb29157a32fc1288b0283170c140c54125800a)))) (q (q (q (ReplayFast.packedGroup 6 0x54007824b00ce302405580b7011201ec5a68bf119910226335858d01660ac41a08089024a14242b940b7809e003c01a824b00ce12fc2c680b3056204940ef8210816700b4750813a80fb005402b804f008639ec03e40ab849600343a5834f100101f65a984a9100e01f43fb8109159101f623f8d04802b015c0278067002a04f425c80a11031015e007804f006a019c02b80ab167a3154097843f1c5a37f41df808f005a092c032839f00fa022c03d84bf1896334441480b31b5a383a059c02d050a0c446ef811c811710fc1df866b0b1a3514191808a80fb00b4032839f1c5a023c2f8807d183e0ccc10740ab80ae003c0278035075e092c1df843f03ba383202bc00f00ae019c05f4057809e12e4007808f006a092c033805700f602ac73d8b4d06aa21341be88bb050a22646d1837e8157092c06080b3006616145b14057809e0ebc01a824b0cfa034c0198b5b168e010c1dd84b90946043c40c805709960e9a02bc3b5021e0eec28c855f0ac60e4441983ef043a2b64589404f809e28bc01a804f001e02ac02b80b9147a02dc0848a188173019c21983bf189e12bc45f876b07ea0fc409d82a9068204d46a2858d146d015e0278a2f001e31640838067167a02ac01a804f00ae28f405bca3906aa16146a08a2280af10cc1df84af1896015c61e8a36815700d41258447015603f425184ad16b6034c5b040ab801e019c0278c59107203240658d05145d013e0278bc9001d013e0278b49006a003c086804f016e02ac5a683550b0a02e41528d4114a502e62c283551a161b8c61681d504b902ae08680ab009e00d406880b701b202e42568b4c81b3042456040b9969a0d540aa870d1996342c52d40b7849612bc3db8c49042502ae027810d006a019c007802d011e316459e812f169202dc24c84ad015602c405787b717f21012055cc59086638b404780ab169902de5cc8c59011e00b412580b7016202bc3db80b9061e0c545a680a5814a072c43340b798b204bc2198e2d011e092c07080ab06fe02dc4eb8f72816f092c0598b6706aa161442740ab81c210cc1df802d095e1edc45f8c4b1892118c05b85bd196e1904055817317c1013e0868035001e39ec5b1824b009e0efc02186631cf603642568b67117e0fd40798cee809f0efc0218663005a0454098804e81e7126403388bf0ed60fc409d82a906820cdc19e81351a8a103420a813f01e63cac35a8c490acd04fe33586c910b6117478b413588660efc1cf834c81b3010c06c8cee826310cc0478c591c5a02bc0d5812f0b99036673d80430496001406c81151a0a04c40598bbf16ce0d542c2884f10c60df418d8615032104c6033867d095e1dac335813b10d20d0419b833d10662134423821d069e15e2092c13b06820cdc0c9411d90660934426411581c203641df80430cc639ec219802d011e316471684eb11860aec0d984ff1c4e05dc14483f106390436007810d00ce111c08a80fd09462d1208ac02d18b23a8441c410d806a092c0338447001e010c73d810d01fa128c5ad410d98b22e6441c82c5067a0ad406c82ad031e07aa07ec067027a005401a8005103212f433e803301f719f40338015027a206435e86b90d861abc40d881d102a207c2e5834f06961022071c3cb079236ec11b8dfa81770c9c68540a39d4e0e4c3b840a1894612a45a8408b97ee3d14082400f8116003c50a408b8146003e1ee80a101ce003c1f38ec2801f022c1d580a1146e28bc3bf800f00c902860458035014202ec73d8b491cf60f7401380d5168612a407b800d1612087410280e31ed60bb207bc34f1ee9038e3ba87730dae1bdc54f800b1939028605d8e7b169202ec73d808b006a03dc584821d01c62b04084865301422c2c37840e3875639bc28c83dd01f6038c5a684990b0a38fc673873d05da1c441028e39001903ee25787b71ea903de1ee802705c22d12071c0db1eaa177c1798dbb07d502ee04580bb077e00ac3a68b4681770f7401382e116b5022e0458a15006a281402e8e110dc61b6c00580070dae1b9c6be8a228117022c051c0bb154d022e06a83dd011639ec0f3805d18022d2476e86df099a0bb437a81df1302326404f408b806a079c02e8e110dc61b6c00580070dae1b9c6be8b16806b00d40458005165d022e01a8a2b014600d601a80e301161f04075c005147500d6071803501d5038e04580e317921f0407380f7147207ec50f8283142903de3e082cd03f6287c0ff81c11429015e1df805681c700d406bc1e71409022e002808b165e035c04580a281af28ac045c035000a038c5ab808b01ad038e01a80d701c603dc0028b4b0d622d9207bc0f716921ac45b140f787b212a40fd82b705d9038e01a80e301d7001453340e3806a079c06bca33140a0f6451c81ff07860032061ca1901ee288a04ac3bf02c1015e21c88fb1ccd01361c98bff155500d6002803516d22d245b18e7b1471012e54d8e23157900fe5558e23159900d601a804d000a015c1b2803f1582012c584403f807e39ec564804b162d00fe0028acd00c21b8c36d803f1635015e01a804d14562864511804b80c21b8c36d803f83f21b5c5c18ee5001900d60268005006a012c1b28005009a00d4025817b03ae015c04a8aa1168e2c2406a83dd00ba384401f858f1686300436f8083001610e426686f51b96145c04f82e304f6) (ReplayFast.packedGroup 6 0x14741158a2f076a00240b88a1f09ee28d40368e5b020e28646578a010222003451e828b0b0a1ff4122826b04b5019e0038001145628dc517877f071213dc01b83ef144628541ee8c01099e1354011805f0dbe2f347b58a370db61b9c37186d7185a1254372895712b6001c10e87711c8607a403683b5001605c41e28107146a280451e8585048a3c5479086250ef9015e06b800704ee001c14a8007001f163c26e4007800a001c573800f000e2872019c439074d003e1e9800780ce015c0078203041600cc0038005159a00345978b5702120d3c2548ce11675015e5e4805680cf019c0198007001e00145668a670212018437186db0dc21b5c5c1871117562cec5ab83a916363014006864f192637e424c8b6d02a60d541008b2e80cf00cc003800f000a019c1058203000a2b345af800d00fa2cba033ca67159a354c5af40578066001c0078057000a2aac56681090ca6021c3788b83041603c400682e51635015e0198007000a00fc5334007800e00cc007800500ce015c5e48b1b16ae080c5978243043a01c202bc03301d6003c00380330416015c101800515562d5c597800d095238e438686f31bb2082457e40578f82001e019800701d500d621c83a70fc2231a003c03507460e6c019800700ad00d601a8007800e00cc0028a6716ae008c1ec81cd16962d940298b5e806b00cc003800f0a6200145338aab16ae0cd468580d5095234644308b4b0dbe1b8421284690f0e1c445d583ef02ae062c22940078066003c00283a9006a001c1d883a300d2316408384391c5a00b404782fd00ce299c0118cf7006e2d2c74e82c50daa37746db40698746015a003c03505fa003c1d48033051e003c0028a6715562c6c1ee8e1100ba035400580070dc61b6c36f86d70dce1bd46be8dd7165e07f457e40358066003c033803500d210e4716802d18b22e64047800d05be120436a8313015d01a61d183a900af00145338aab0cc22d2c74e8b5e806b10e400783a90066001403383a7006a231c59e89f90fc100d6019800f000a299c0068aab05be38443308b4b01062d7c02186ff0cb500ce009800f801e00d4125800516d200cc0378b5700e612a4006833b014a2d7c555808b00ae00c404780690f5d022e5b4800d0c62284c533406f8066003c01a824b000a019c037800d06fa327c04583ab014600c40558acd0e9601f45af8433095e37e423086ab18be12441dc8bf8815710e40478e2d0f5d028e002800f16d200d4037800d00660d2455580ab159a0014555824b00ce090c051408b806a01bc67140898872023c7168c7706323ad410b406f80660d24002800f16d200d403783ab01122b34084831b163635040908bf31bf22db2044c005001e2da401a806f040a2bf40448b6d1636147410e8d7918d238fa037c033069200140078b69006a092c0338a6701162aac0598acd021201841f486e30db61b843ef833706320c6c18886d700de1c443fd87fd101e1ffc721814f04460a02059c033069200140078b69006a022462c8b6d1636041c5f98d40811700140078033069200d406a805d0dc21c44767814f16da04240448acc806700140078b69006a00cc006834f01162d5c254833b0c622d7c42980a5155602cc02bc057159902ce21f8836814b12a406a83db01ed022e002800f006a00cc006834f0496022c2cf8b6d17e6213a045c08b075600d4019800d069e001400780a5159a042403e8b5f095e224464982f71fba2c6a055c00502120d3c06a814f0e1a30fc58d40a581162f24002800f006a00cc006834f0496019c55580d510fa091c051c0ed0689022e01a8ce30067003c01a824b000a019c03980330b3e2db41aa8bf30486098c58d4073801e00145ab8073159a022c2138b6907b232943c78205179a375457e408b800a003c254801514cd01ce002800f16d22d5c01a808b163601cc5af80a314762d2c0728afd07b206c2051c005001e00d45ab8b1b043a092c033824315560f6c0be408b800a003c5b484a9006a092c53380bb16be019455580a3163500ce3248033192a003c0028089159a2da401a8a6700c21b8c36d86d700de390c58d40338112111c33e8005001e00d45af8033094603ea044c649000a003c5b48089095e036c6248a6707aa3b7457e8a3b16ca3c745a54089887200d412580670112045c07f8210811300140078b5f16d200d4555800507ba1984533820515fa06c458d407d8212071a039c21d021e0ed421080731ad61ba2032c08f18a6041c10881e31eb9013e254801587b23d5a007c04f002a003c032807d146628e425480c3001901f601a8a3314720f640b4807b8362288a032ca33095228141ec8f571431003e03280350496019c00a804f001e023c03e800d069e022405f8bc7073e022c03d8e14811328cc5028a390c62284a03ec00f011e019401a824b00ce013c04c82fd00fa00c405f8c55178e235c1cf831706260c440458cb1015e01ec25f82d3107e02940a0886480fb019c0078b3d011e019401a824b002a013c51984a9100e12fc25c858d087e314c46b81cf1c5a04bc1258311042230bc22d4065802a28da02bcf4717d206a200ac05700fa02ac007802d011201941cf801500ae013c03380b7016601ec25f880681670efc2c680cf016502de03e8b46811301f402b8089015703643fb4089806a013c02b807d168e)) (q (ReplayFast.packedGroup 6 0x1ee405c409780ae28aa03dc057165e01cc56b820b14ae0f640278abd16422ca41d982db1c2d015e02b809700f601cc1058a67041629040538a4714a602dc099843f017602fe78f820714a102ee52080a7148e009c39686f51b6502de5208a5305de2982053c6531c3a2cea02bc0a7007a025c03d80731a320e5c2108427016e015c5558b1b159a0174708898b0dc6002c10c8ca680af01ec04b80bb00c21b8c5538b170dae015c70840bb80e6081c039807b012e346421080a7016e09cc213841f072e0e4c05783e71f26018c37187b9016602e45848d8d15e502e601e898b1c6e08640998edb1d0213bc27d84f50aae157480082411f4e15f432e82a1020a269c0748c8b04aa12fa059c0b3157102de5af8b151b1a081c57b407b80e6025c053820b00f6299c1038a5307b200f42548a511e3e1cbc5d5856914b6291c1148e8080f712a403d802307b200540e68acd16422d7a03dc2070952342c37186e10dae2eac01183d9002a3d840638b2100f602ce6c68ab4815f26a44eb40a7812e01cc1058a050952008c1ec8015039a28bc50c80a5859e28d204bc07315ce082c527820715aa01f66c68ad080e70214039807d14ae0eb463880968127148455f407d80e601f404980971d9600341a78a4107b603541f380a390fe20f445e409780fa024c07382cd066a057a049c0931d96024c0398a5b005a22e2049c0731d122812045cb21146901f60398a4f1d962872039c07300fa2b5c54d801f0952017409b8ea70dbe2ca421386f503022af203ec00d00e60184370871100fa2b6c2548e39154101f600680610dc21c4403e84a920322ac203ec07307ce06b4401407380e628ac56b8b231606018436d84a9165e169400a8b2906a62af2039c00d00e62b6c5a58a2f161212a401e802d043e03e2039c02300c61b845d58f6100923a0403988c3005a01f427584c9036a308c06282ab15c2028410c80f880fb008c03186e117560f6403d807d159a2cec573407d843e13e455984a901f101ee1f98ad480e73d8450e8a3516760b3c50c40698dae2d5c589821f139e0a2c034400380060212034c21f0b02125461686d7172a09645cf84cd11e9000e001806904160bd2034c0011476000c10380690002287c6c68a228007000c042406fa03a2c4a02bc00b173d000e02b820900060bd2036c6f30e5638f404e4003800228cc0008a3b0002000c50a8137146a00340008a2f146e3a0473b84fb14463e9c27c8bd71431000e0008a2f000228ac0068a23000628644168e768007087c792800307f9015e0008a3b00ae01b45a1800d000201bc5028a2b142a3cb41d08a1880df01b47448a5a80db00340378af514a22bb47968e89156a2a4c0f6806c80df00340378a5f1e5a3b647448ac516a22a8c1188b1280df00340008a051e5a3b647448a1900ce2854118806d877a01247968ed9204a2ae458a87d507222a5c1d9849b020e177202bc1a300da015c73686e30dae3c7c591406d8002287a02bc00d077a01242908e6d0dc635dc36b8f1f1af22af410c8da88087095c7d6402b8c62002617283fa800f0d3c3188308800b010c0028009000e00ac55580011ab60b1a015c005001200ac003805715fa00041018a67071a2d9202bc1fd000100ae01580430002001a015c009000a2da40048005147600ac00381ff032a00ac0ff8057001200140fd8b571556003419c8afc80af00ac3e08043801203aa015c009000e00145b48a6700ea003e0008a3a8013004c0078a39001e0024003802b000227bc4f8889316c5003e00380430496000402b8a1f12b2003c004806d1da228cc1ec807a80db092c0008a1507ba01ea02bc0070086092c0008959001e002402b8a3307b201b4006863100de396c50c842708a21e2c511821d208d01be125800112b2015c519800d0c620f641f38a1500de286421384510f162e0c6578d3280df254432b81ae80db08140044057840a0882021c007001201a4196800f077e07ec0ff8221001a010c0188bc7073e015c2c78eb900de01b41af406f80d20cb44498a3280af00345a9805700db0f640664057858e287a021c06903fe003419682210086051c02b806d066a0332036c069065a287c4d0802b1125015e551835915ea2b1419a802906a23daa021cb53001a18c457c804306722a5a021c51d066a0fb201bc57d0b0a0562007c009000e00dc021800f146a015c519400f800e003c0004043808600dc51b8009000e00040fd8007000200240ff800d16a618c41858007205a2ed41638aa6808700dc0048007008601b41ce806f145e09bc095800080df010c5a3406d800e31c40364043800e002401b804300db28d45198a3700af0ed451a842100ae01a40698a3d0b0a18a40498a2280af07ec0ff8097143d010e1dd800118e232440158043073a0e7c33182a71de608cc02b84b706c20aec27f8e2709fa15ec5f3810280af16446a381d10aed00de00487c100de28bc00387c1146a0ed4404806d143210b402b80690efe00dc6b68a2280db0eec3e083ab00da398432d806901a6047c5118a3d014e16141028cd3143d01b61d5806c80df0da400440578f8207fc5118057001901b65e38e8a80d300045154067800228d202bc42d076a0e62004c00701ae015c0008a39145628dc033802300be1b6c37386e30dae30b424a895b144608743b88d031c86) (ReplayFast.packedGroup 6 0x27418283d502ae126423140a381aa015a050c077092a14ec318800d011f001401081f914e501d60028075011e100204cc00505f5024e73d8a7c811f001404c4075800a1b5c03a8a6d0ebe00845398077001228fc02b896f12d6023c15882af14ea02840fc8a83001a0b9404981f311a603d410c8a8b020e2f44257866f18be0d1c24883b91aaa0be2050c00500ea29b40108a73001228fc02b81f9001a0a641728092811f001436b807514da00845398a7503f200342768f9a80eb00140108a73005e25bc4b584391732023c7168a7505c63ed474a402180ea1b5c0104075800a00241978a3e804300840028009132a28fa010c0050e3612540048a3f09ae008403a8005001228fc010824b14ea001438d849509ae14740b78187153e2e4c742853b03120b0419481a70c1a17440e4871f0e421cd43c48dd1045d02662a8800280ef00142aa407594ea14740b78750801300140fd8a7304062a1c0ff800d00ea29ac26b8a75000a2f24540863100120fec53682e302922f1a03ac00503f629cc1018a8703fe003419c87c11501015e002805713c229ca02bc00514e201d403b8a87040200145458077150e00340028203147e01ec02b80a90b2a2a1202bc00512de317402b8a6a80ef001403b80a7000a2a040068339032a29aa03bc0050f82028a03ac00514e202843e08a3f00ee01d45434077800a29c404c8a6b0b2e01da050c005013229ac540807b150e028419c800c8143001403d80a7150d0266002896f01322a0405084b300062a0c0098a87053a0034053c1ff014701d451f40a181ba280a04cc4b504e901de0028a7106ea05ec04c807b096a0804322800d0d961b3c65c8293038901c603b8b568053008c0148a508087193c1d48013008601c204bce250cb501c621c8b4b077a06f4234404d803a2c0a021c0130402010c290822b043e32fc8138b22808700140098a75204e2c22015c005002600ac5368acd003a02cc55e402b800a00a4009810b009e37cc1d883b318e601340418a89009200b4279801a802f001403d8a39141e02145198a230056285404b801713661dd43b687730dae2e0c5d58043143a048c6f68a19146a0b3c11a4043800a009c1ef8a0f1e5a2864021886b001a12640384017800a283c03d80851472133426b8017146d025e0028a0f010a058c50e808ba05601a2015c00500f6288c5078085146e00ac0b18a1d182201a2015c00500f628e45078085146600ac26684d7002f287c00b80028057001451c8a0f010a07fc00686310a3a00ac29d8a1d0f4e1eb45c18baf1756010c6e7808b143100ae0028a39141e02140b181fb03fe3cb450f800d00562862049c7050e061b5c37086bb1d0901ee0028013000501de03b8b27000a28cc00e8a8080ef00141258551006101ce1c38a2280e3021c1b5816702d6041c0688b8a80df007c6cc404f894601847b186db0f02102c23b40418002003403086e30dc21b5c388804103722d7c80e8b148083044c5734003800601040ff803080070104018800315122a041ec800d04062a1c28d863107da07ec5394041809e010202bc3851509013e0278003147e008c54083d90062015c5438075141e29c42548edd14e6346420f811907a2003202bc04f000600c45408a3f03fa283c1ec8a73175a2a0c03b8a7c809f000c51f800314da00c4540804f14e201d454380310402000c5408a6d1512003427c8a74806300c40018a7915022a241ec805700de29c4254807314d629e4105800d00e20824539407189520c8202bc00315020f640188a79151201bc53884a900ae29b40388073950e08fc53983cd10ee30dc7344071997e090c038405780062a04544803100de29c425483d90ad21e4c24a8a7900ae2a1c3e28e69079a29ca02bca8114e212a41ec85690f261b5c53c8a890416015a037c001141d015e0068053a03a29d2018c003008200c453e404180062a0453583db1a4900c60018a81147e0f640118a0f000229c425481cd002a2a14541805314d9000e00182690006010411a801d00de05142548031059a039c03982cf00ad01ce03983d680630ef413387d513520124125832d03fe00c40068073011e2a5460a84c503f605e2039c06f0406007425480c3147101be00e8a1d03fe003473b82190faa041c101801d1e5a28e450c836f14450106020800280d3007451c812d14750106020823480af12e41f38335111101060348041059e007450e8a3b146a108402b4069803a2814020801d143a013c50c40578766024c51140418082007402b8ed9145d015e00e8a05003a0c92020c01d02c60804006801d090a28ec00e8a05143213e451140038006015c0348041146501a6042806916ae2b7c55180d514be2c9c1f3833500e600341a780a280d328cc034806f16ad01ce103807280df297c011803d09d605b459380630dc61b5c5cf8b1280d32c9c52f8a33005a01bc5aa80610dc601a452f8adf164e2b145aa80610dc21c443718c2d16ae16040068c79043201ec5588fb3020e1d6c5a8407b869e00f4050875b020e05340a7406f94be2c9c5ab806f00c21b8c36b8b571626087c10389ce80df297c5628b2700c21b8c36b806f001901ce57a8d8d1625015e001808500ae01ec54d8073012e082c52b8ad7137a26e459783e7014e2af4581852105de2ca421f8d1900c20e4c5958b230dc6))) (q (q (ReplayFast.packedGroup 6 0xbfc7f7405b802a001c00e800919ba014c52b802306ba000401e83c11c162cc4020800d16ea018c37186db0dc21b5c5c1871100ae2af44638a9b095a3fba02bc3fd0a5a3012020c0150866001c7818cdc8013001c02d8cdd071e00540208433000e019466e83a907820e9c28c8009003a00045738d0b0db62e0c37186d7004600f402b8acd118e262c555821900fb07c4035c00b1c2101060048007003a00040328ae719ba01045b6801516be01ac08d84a5001a2b34463808880cb001c02d800900820074000806515d2342c37186d7173e002c73e801519ba01f40068cad118e3844556407d800e081c66e40658b06016c0208009000e00740008cdd01be081c5ba405b8012001c00e800100ca01040048015000e00f402d83c1086601f457e8b6d19ba342c1aa83a90dc61b841d386d70e2214646bc82190102041c710407d8a42087c03e822b15fd01f62c1835a80d7001c5af8b6d19ba046c7af8acc80b7014c003801d041a01dc00480151ebe01aa020c00719ba005402084390012001c00e8001007a0ea432288c71ebe117c006849900fa022454783dd180213345718adb03be164c1de838b0586016c28b4089800e0074000807d069e0ddc555821f005e001c01e876501be1c3439d825280fb3e4c03280630dc21c4471c8a931b1a2aaa020c009002a001c00e800100ee1914705804100fa01ae0358afd00562d7a03ecae715a22acc57083b304790106003801d00ee00040208ae715662b8410f83b305ba0e3a020c009000e007403b801500fa2b3401f8207008101f668586db00460ea4290821f016a2b1c1d986fd083e119a03bccdd000d01ae03086e30dae1b6c29080b31c56031a032c07d15cd00260298a63000e014c0328a5119ba005427180090c8a217c5484009800e0074029806514a2299c10f8cdd0002293c00a800900d6231c7af8a4106fa03541ee8887120237ac71b82b9048101ae0298a4714d2160c003801d0002293c66e82071d0e0032032c015000e014c66e8a67043e00740008a4f1e3e2ebc39c806b14c2382c032406b80a6298c0038cdd0752259c4b283b300d629a4322859311c501d61d9806b8b060232032c009070229a202bc007003a00045738c0507fa0a6408382190eb62d7a029c0071d96337201cc015006f001c010c01319b9006678d8006802b0014003801d0061002652b835514d1001e0028009000229c400c8a3f00422a042548007002a29b2003c00514e22a0425480030026001c01b84b9100d00de0028a3f1a161b7c37a86e30dae12a421f806514d6007c06a8ea7193a3d7453a83970106002c08387c6800f00145408a3f14e229e45438d0b0dc22eac38886e30ebe003401c8ab1000e3d1c01b810705c61acc5364021800a00240008a7114f20084006834f00a629b402b802d0156200202bc00500ae004c5448009000229c400c8a3f0042003453c834f14d6007c06a80630dc61b7c37086d70dea1c447f78ecf09462a2c5418e0b07aa02740058b9f14e9015e002805314da00240008a71003228fc010800d14f20d3c54380610dc61b84616871100ae29ac06a8fef029e3b3c251810715162a0c3b58a891fee29d202bc0891001014e0028009003228fc0108a7919c600140068a7900c21b8c36b801300a62a22010c0050012006451f8a7914ea00842148210804300140098207151236345394019800a2a14002801900d601d45444019800a002400080211502006402b8a6d011e2a1c53983ab14e229e403b80ff1e6202541ea823f151101de002807714e5023e0028a7314e229e41058bc900ef29ac06a827e80af001402b800d00d6100203ac005012501ae002801904162a1c0048a7914ea371c5394057800a0064004800114e229d40028a79069e0bf407782e5000a083c0098a89048632fc4508745113d0066002802115020eac004800114e229e44b58205001a015c1048a8714ea14740358a6d05ca31bc5458f8b150612bc6fc8e5d0c4600645444057800a00240008a71040a003453580d507ba009c04c8a89197e29d4290806d0e76015c1048a8680af0014004800114e2394453c4021800a2a1400284470126000a00cc005001229d453c8581000229c41a78fdb0f621d047fb4009800a006454380131512002451f8057004229cc542800302ba29ac100800d1cda1b843888077099a30046cd810718b201d203bc0050b2a0804006801315121e6c03aca751aee29b2010c00513c1006600280190dc600241324019800a008453981d7001228fc02b807514d6017404786df099a1bd405080191bce09ec6e64019800a02840108a7300ea29d402b8009147e29ac02e86e117561c4436f86f5003e1b5c03b809b003205b40fa82e30146374c04f8a6d03f2003418182ff014e2a0421c8bda814f2cdc22840a18706023a04dc005004229cc017801b000a015c0048a3f00ea29ac02e86df0dea023c266801f004229cc0eb80d51c25023e002807514d6125403b8009147e015c02e8c1d0a761b84388808f15161a6434b80a302ad023e0028a75000a01d45358009147e01dc60e84950a7602840478a81014e028c04d40a7800a0084539802f03ae25bc4b5836306e23a5a04dc0050afa1b5c0108a7303ae026c0058f2f153d026e002800d00ae002451f807514d6017437087110dbe1bd4311801f0136) (ReplayFast.packedGroup 6 0xb451d8a3712b23b34039402d96522cbc1188abc805700945478a9315422a5c0098aab04062a6c02083bd1db2006c3ea8aa5090e01d400189c3155900960058758802301ec3ac82fd087200940bf801118a1009601280298f2e0102012cbc900823cb458687c101b61d6417e84390b320eb473984bd145e0ef401980e30a52149c29f83eb0bb200940cd8804804b32e4307862080430d0c03f401b8092060a003c01d000d006601387d8800b00640038021004a0064003800b001a000c00d8cdd05be126400280d500c2384437080830e22025a002c01b000600640038025004600740148005007a2a6c5558a9700be148410f86e304562a9c55086d7152620140e18064803700940148019000e00f466e802b00c200fc37186d7005a2a8454b8805173e1c1c0b6803b005e006a015c025003200a4015402d80c21b7c37a800b001a194c10380b28057001c00e804a804b006401280030f82296c00c800719ba00740128003005200f4002800b001a0ef46208805078e294c015843905be09840408cff020100ae00c800719ba299c00e8a571482002c0068a470ca61be436b80be80530064003800b001a00ac0108007007a00b4619800507aa00740018bc907c60f844b38a5714ce33741d48db91c362984103802914a2294c78f80750e5a29a45e68a6313222a42015c019000e00f40168c33000a002c006802500060f8c1f08cdd075202bc3f082071c36016c5798b45008600aa012c0370033002c0068015003200940ff808a804b005404280198016003400c80250063081c50f4025944628ac0098a3b1e3e1b5c371820b1a16281200cc3790017002c00a8031004a287c00c8a2b03f601340058a2f001639dc00a4031801600645158025143e005400b82fd075208d40fd8a23077a0124502802300c61b8c36d86e10dae2e0c388805714320a3c50a80310432345c4c581071d9228d2018c00b002e00645158015004a287c0098235077a0bf41d481fb140a008c511804900c61b6c5c186e30dae015c50c828f142a28ec290807c803300940058a1f002a092c0428031074600e400c8a228073004c51d80170b0628dc51e84e3152100c60058015049602140098a3b002e0ea40128a1f05fa288c10f8209140a008c03083fd0dc6286436b828f173e01ac50a4019801600541258085069e009450f8209002a092c04280131476037c502400b800e00e466e805300620d3c00c802f000e00141ea803d05fa004c02e800b1482299c0138a530a42087c53184e303be015406880ad00da0694763873b02ea096c2be8de30a221d5440281ba8017014c005803100c21b8438886df0dea00141ea8c01099a008c02e834f005e001c01e8b1703be015454b80d11ba6053c7098ab9020e196a005c03100ba0d3c03086e10e221b8c36b8c2d00260014003800b173e2aac5a58b6501aa0ef416a846903be15f43aa8de2801700bc003803d000a002c0b68e1100362a9c1e5802f09c6077c0d081a480bb001400389f3015e1f840038013000a0f841f1802f007a016c4c08b46806300bc00389f3000a00744de8077002600c41f183e10fc2016c591403180ee0ea400c8007003a295c00283d5153601a42198e1b1606146402e86e30dbe1b8406a8e110dae1bd4388809f0106002c04381f500622af2034c007003a00145918b2b100a01965de82c280a71f0417e8052804b009402cc039002d009601287c100b1016e1d4803d18660ef44d48c4106e61cdc27a82bc80b30bf40bd8053800e00741064025804a28e4511816f0a3a014c50c8caf03ea1cb436b86f50dc639b45028bc9059a0a6c50a4053804a05ec17e805317920852029c02502f60bf40a282cd01ce28540e08214804b257400a89590752014c21c8059046a0ef401a8033142a288c1018a05014a14640b7802500c61b8c37086d70e2207d476482e3020e040202cca2b00a6004c51d8a23043e148402c8bc90456281202cc17b05fa051416680e7142a07041064053802628ec1d4801512ba256450c805314560d3c5118f13060e28d413e83c10866285447983a680a7286451182cb002635dc51d404f947a01d4511404d810a08e403480848083001c00a403185c60162002c00700420022001c005000500560028a0e801300240298a5300a6001c00e80411b4e0054020800d0062001c00e8001001200f456a8a9715d62c5c1a7802f03be0f7445e883d00a901060048007003a000456a8007003a013401880710082002401e8d0b0dbe1b8437a8bab15722a5c6f68b150266262c21f897d0202004404182eb00de1d7466f404d800e337402080091ebe2ae2020c0310012010402780610db62e0c54b8e33162900c60028007003a0134018404f800e00740008ad4809b001c66e804f0122020c026803d005a30cc0048053003a00041d48ad5135e294c55c80231be62c541e084331c61013e002804d005a00540048053000e007400080b101a2000c66e8ad51636294c55c80610dc21c447678b1d1c162c541d9804e809b00140038003118e337200ac009009a001a004c053000e007400a800914ae2cbc66e80230a42016c59480651ebe18dc55e4065800e0074004805b16522cbc290805314ae008c66e835d002a003403186e30db61b7c37086d71c561bd43888abd118e2a6c2518b8901aa0f74005809f03ea)) (q (ReplayFast.packedGroup 5 0x1b7c5e683a91f3e0a8c00980010042003c2fd8045005a36c422f84cd09b610d400c803a805b00041ea8755180200442668ac1005a153c28c8c7e80370004574801b0eaa004456d403594ce00d47cf8a4700a2294a020c2a308d6004c01e8b670082010c2d684e506ce18cc2fe8e408087004c00083a9008601142d78366808b16fc21b8cda808717bc009800107521b3c3658607053e0a8405e867b0ada117a020c001001200c201ec645004202a41d48543007900fe02086450002002400983a9007e153c27180308083004c1d4801d007a00fe29380390a820b6200ec0a90041001e00e8006805f00bc003402b80563dc201dc0011ef5009e0018026806b0004520403380022a3a016c0011541007601680548017001c002803a8003002c0008017800a2b6a005c041000200cc01b80590752004c00e803f002e00d4005819f090e00f423f83f10fc206746dc40018002001a020c8c3000d006e32284628017002c00d8040807f02bc020403d9c360102007c00b001d00ee005835c8073002c8138040806f01040058084806b002c697804080671f54020403180160832016c03d008100ae0938040803b0ef40204017875200d200ace810081004640280408017010400e80078082001c0058084800f002c0038a05000a09dc50e400b8016001450e400b802e25640058ecd146d002e0108a23002628ec00180270cbe0ecc005800d002e01040088a2b0b063cdc3da872b203a39f43bb8a188023004c51d85210006009c1d9800b001a000c01380170082321450c8caf085a3a0a005c031146e004c00b895d000a256451d8a1d0006009c0058a2b11d2013a005ca370b2a001450e800312b2005c0548ecd0041001e00380251471001e003800b008200448138a288017005c5e481fb03fe003400880411476288c50a8a1f0016146c14b80031e5a1c5c0138e2b143100460208007002e06fc51540078082001c1258084800f004400b40038006000400a40039db200ac0018033185600b401583c100f235540034033805609e4001402d805a04a425990171cae0124023804507f2171c61a8e54805b12cc0948e4f005900ae015802d9b7e005a015cd1d1a620212010ca3d000a0004574401f803e087c1fe40078cea04e40104001800e0002013c067000e28d2012c013000600465e4800984120022005c00b1439002600880130eb20094015802d15ce2acc5688ad5004e09c413e872d0dea3c241ea8009143900b60158013005a2bac001875900222ad4172801315fa0104632820315ee2bb4216864d1cf900b60098003005a1f04511402d80561d640088013008201ec63287c10406) (q (ReplayFast.packedGroup 3 0x3cdc5844005802600e400b4003802600e452d4001800a000c00382070001000e001801d0026000432783a9001a0024001833f131a23bc5c084b51d9a3cac21b86cb005619ea004c0090001001e0038ad0801b00041b68009800a052c003c01315ce000456a85210016087c17e87590456293a000c0050026001c000800b001200340138a4f00662b845738ad5003e00a455940078032126423580a9003600fc00384b50041001e2fb80010012293c019806107ba1b7c3c38adb0022005401883ef0a1200bc20e80d1000d006e5b384b515c5006601e800d00020024009800b075200d401e8041007e0a8c00d802300c6) (ReplayFast.packedGroup 1 0xb200dc0098039000a0004009800f004e0ecc0058025000615f45a385930042197c68586e30f72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31286 : (runProg 6 (evenMask 217) (s31286,get4 s31286 0) p31286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h14 h22 h34 h36 h38 h44 h72 h78 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u5 := (R (R (R (R Z3977 u8 8) u14 14) u72 72) u78 78)
  have u69 := (R (R (R (R Z3978 u8 8) u14 14) u72 72) u78 78)
  have u33 := (R (R (R (R Z3979 u8 8) u14 14) u72 72) u78 78)
  have u97 := (R (R (R (R Z3980 u8 8) u14 14) u72 72) u78 78)
  have u86 := (R (R (R (R (R Z4753 u8 8) u14 14) u22 22) u72 72) u78 78)
  have good : Claims4 f s31286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4757 u8 8) u14 14) u72 72) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1136 86),(R Z6657 u52 52),(R u86 Z1136 86),(R u86 Z1136 86)⟩,(R u44 Z2226 44),(R Z3099 u108 108)⟩,⟨⟨(R Z352 u69 69),(R (R Z4914 u14 14) u78 78),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1330,(R (R Z7146 u40 40) u104 104),Z1330,Z1330⟩,Z2417,Z3266⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z5533,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1504,(R (R Z7569 u35 35) u85 85),Z1504,Z1504⟩,Z2642,Z3443⟩,⟨⟨Z898,Z6249,Z898,Z898⟩,Z1658,Z2863,Z3668⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4785 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1154,(R Z6805 u4 4),Z1154,Z1154⟩,(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨⟨Z483,(R (R Z5104 u14 14) u78 78),Z483,Z483⟩,⟨(R u91 Z1379 91),(R (R (R Z7257 u35 35) u40 40) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u44 Z2441 44),Z3284⟩,⟨⟨Z754,Z5707,Z754,Z754⟩,⟨(R u27 Z1554 27),(R (R Z7635 u40 40) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u37 Z2716 37),Z3509⟩,⟨⟨(R u86 Z926 86),(R (R Z6372 u40 40) u104 104),(R u86 Z926 86),(R u86 Z926 86)⟩,(R u101 Z1895 101),(R Z2910 u104 104),Z3787⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4834 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u85 85),(R (R Z6909 u40 40) u104 104),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u101 Z2320 101),Z3196⟩,⟨⟨(R u91 Z546 91),(R (R Z5144 u14 14) u78 78),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1396 27),(R (R (R Z7362 u35 35) u40 40) u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u57 Z2490 57),Z3309⟩,⟨⟨Z774,Z5850,Z774,Z774⟩,⟨(R u91 Z1596 91),(R (R Z7711 u40 40) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u86 Z2786 86),Z3551⟩,⟨⟨Z990,Z6473,Z990,Z990⟩,(R u101 Z1999 101),(R u121 Z2941 121),Z3835⟩⟩,⟨⟨⟨(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38),(R (R Z4882 u8 8) u72 72),(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38),(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38)⟩,⟨(R u86 Z1231 86),(R (R Z7011 u40 40) u104 104),(R u86 Z1231 86),(R u86 Z1231 86)⟩,(R Z2377 u78 78),Z3233⟩,⟨⟨Z605,Z5329,Z605,Z605⟩,⟨Z1446,(R (R Z7463 u40 40) u104 104),Z1446,Z1446⟩,Z2578,Z3376⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z6014 u4 4) u52 52),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1640,(R (R Z7811 u40 40) u104 104),Z1640,Z1640⟩,Z2834,Z3613⟩,⟨⟨Z1032,(R (R Z6608 u40 40) u104 104),Z1032,Z1032⟩,Z2150,(R u121 Z2979 121),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z4762 u8 8) u14 14) u72 72) u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 Z1140 86),(R Z6732 u4 4),(R u86 Z1140 86),(R u86 Z1140 86)⟩,(R u44 (R u36 Z2231 36) 44),(R Z3103 u108 108)⟩,⟨⟨(R u1 Z415 1),Z5022,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1348,(R (R Z7150 u40 40) u104 104),Z1348,Z1348⟩,Z2427,Z3270⟩,⟨⟨Z726,Z5556,Z726,Z726⟩,⟨(R (R Z1524 u14 14) u22 22),(R (R (R (R Z7597 u35 35) u40 40) u85 85) u104 104),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,Z2682,Z3463⟩,⟨⟨(R Z908 u22 22),(R (R Z6264 u40 40) u104 104),(R Z908 u22 22),(R Z908 u22 22)⟩,(R (R Z1812 u97 97) u100 100),Z2887,Z3727⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4792 u8 8) u72 72),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1162,(R (R Z6820 u4 4) u35 35),Z1162,Z1162⟩,(R u37 Z2287 37),Z3172⟩,⟨⟨Z489,(R (R Z5115 u14 14) u78 78),Z489,Z489⟩,⟨(R u91 Z1383 91),(R (R Z7269 u40 40) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u44 Z2448 44),Z3293⟩,⟨⟨Z759,Z5736,Z759,Z759⟩,⟨(R u27 Z1564 27),(R (R Z7662 u40 40) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u101 Z2734 101),Z3517⟩,⟨⟨(R u27 Z945 27),(R (R (R Z6417 u40 40) u85 85) u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1939 101),(R u57 Z2929 57),Z3811⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4845 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1200 u85 85),Z6926,(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2341,Z3200⟩,⟨⟨(R u91 Z555 91),(R (R Z5163 u14 14) u78 78),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1401 27),(R (R (R Z7373 u40 40) u52 52) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2529 121),Z3313⟩,⟨⟨Z784,Z5871,Z784,Z784⟩,⟨Z1606,(R (R (R Z7773 u35 35) u40 40) u104 104),Z1606,Z1606⟩,(R u86 Z2795 86),Z3568⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R (R Z6502 u40 40) u104 104),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,(R u121 Z2096 121),(R u121 Z2945 121),Z3854⟩⟩,⟨⟨⟨Z317,(R (R Z4888 u8 8) u72 72),Z317,Z317⟩,⟨(R Z1252 u72 72),(R (R Z7015 u40 40) u104 104),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R Z2381 u78 78),Z3241⟩,⟨⟨(R Z614 u108 108),Z5341,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1470,(R (R Z7467 u40 40) u104 104),Z1470,Z1470⟩,(R Z2591 u98 98),Z3384⟩,⟨⟨(R Z828 u72 72),(R (R Z6137 u40 40) u104 104),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1644,(R (R Z7815 u40 40) u104 104),Z1644,Z1644⟩,Z2840,Z3619⟩,⟨⟨Z1036,(R (R (R Z6614 u40 40) u52 52) u104 104),Z1036,Z1036⟩,(R Z2166 u108 108),(R u57 (R u27 Z3003 27) 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4767 u8 8) u14 14) u72 72) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 (R Z1144 u85 85) 86),(R Z6742 u4 4),(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,(R u44 (R u36 Z2237 36) 44),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z441 65),(R (R Z5062 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z7196,Z1356,Z1356⟩,Z2431,Z3274⟩,⟨⟨Z735,Z5618,Z735,Z735⟩,⟨(R u86 Z1528 86),(R (R Z7604 u35 35) u85 85),(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R Z2696 u100 100),Z3472⟩,⟨⟨Z913,(R (R Z6317 u40 40) u104 104),Z913,Z913⟩,(R Z1817 u97 97),Z2894,Z3746⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4817 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1180,(R (R Z6850 u4 4) u35 35),Z1180,Z1180⟩,(R u37 Z2296 37),Z3178⟩,⟨⟨(R Z507 u78 78),(R (R Z5124 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1388 91),(R Z7298 u35 35),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2465,Z3299⟩,⟨⟨Z764,Z5749,Z764,Z764⟩,⟨(R u27 Z1572 27),(R (R Z7666 u40 40) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2753,Z3524⟩,⟨⟨(R u91 Z971 91),(R Z6425 u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,Z1958,(R u121 Z2933 121),Z3817⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4856 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1210,(R (R Z6951 u40 40) u104 104),Z1210,Z1210⟩,(R (R Z2354 u14 14) u38 38),Z3205⟩,⟨⟨Z565,(R (R Z5176 u14 14) u78 78),Z565,Z565⟩,⟨(R u91 Z1423 91),(R (R Z7403 u40 40) u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2548,Z3317⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R Z5977 u4 4) u85 85),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1621,(R (R Z7803 u40 40) u104 104),Z1621,Z1621⟩,Z2806,Z3577⟩,⟨⟨Z1021,(R (R (R Z6569 u35 35) u40 40) u104 104),Z1021,Z1021⟩,(R u121 Z2109 121),(R u57 Z2953 57),Z3861⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4900 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7074 u40 40) u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2392,Z3257⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z5360,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨Z1489,(R (R Z7514 u40 40) u104 104),Z1489,Z1489⟩,(R (R Z2618 u35 35) u52 52),Z3412⟩,⟨⟨(R u1 Z842 1),(R Z6181 u85 85),(R u1 Z842 1),(R u1 Z842 1)⟩,Z1650,Z2853,Z3635⟩,⟨⟨(R (R Z1065 u5 5) u22 22),(R (R Z6620 u40 40) u104 104),(R (R Z1065 u5 5) u22 22),(R (R Z1065 u5 5) u22 22)⟩,Z2207,(R u121 (R u91 Z3038 91) 121),(R (R Z4737 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4777 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,(R (R (R Z6771 u4 4) u40 40) u104 104),Z1148,Z1148⟩,(R u44 Z2242 44),(R u121 Z3142 121)⟩,⟨⟨Z459,(R (R Z5081 u14 14) u78 78),Z459,Z459⟩,⟨(R u27 Z1367 27),(R Z7224 u85 85),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2435,Z3279⟩,⟨⟨Z749,Z5637,Z749,Z749⟩,⟨(R u86 Z1537 86),(R (R (R Z7609 u40 40) u85 85) u104 104),(R u86 Z1537 86),(R u86 Z1537 86)⟩,Z2700,Z3491⟩,⟨⟨(R u86 Z920 86),Z6325,(R u86 Z920 86),(R u86 Z920 86)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z2903,Z3752⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4825 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1184,(R (R (R Z6860 u4 4) u40 40) u104 104),Z1184,Z1184⟩,(R u101 Z2311 101),Z3186⟩,⟨⟨(R Z511 u78 78),(R (R Z5134 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1392 91),(R (R (R Z7324 u40 40) u85 85) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2483 u104 104) u108 108),Z3304⟩,⟨⟨Z770,Z5820,Z770,Z770⟩,⟨(R u91 Z1586 91),(R (R Z7707 u40 40) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2777 u22 22) u38 38),Z3545⟩,⟨⟨(R u91 Z980 91),(R (R Z6462 u40 40) u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1995 101),(R u121 Z2937 121),Z3824⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4872 u8 8) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z6984 u40 40) u104 104),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,Z2367,Z3209⟩,⟨⟨Z593,(R (R Z5189 u14 14) u78 78),Z593,Z593⟩,⟨(R u91 Z1427 91),(R (R Z7436 u40 40) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u34 Z2561 34),Z3341⟩,⟨⟨Z809,(R (R (R Z5998 u4 4) u40 40) u104 104),Z809,Z809⟩,⟨Z1629,(R (R Z7807 u40 40) u104 104),Z1629,Z1629⟩,Z2830,Z3596⟩,⟨⟨Z1028,(R (R Z6585 u35 35) u52 52),Z1028,Z1028⟩,(R u44 (R u34 Z2128 34) 44),(R u121 Z2975 121),Z3874⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4907 u14 14) u78 78),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7110 u40 40) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2406,Z3262⟩,⟨⟨(R Z644 u5 5),Z5370,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1498 u85 85),(R (R (R Z7542 u40 40) u52 52) u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2627,Z3418⟩,⟨⟨(R Z878 u85 85),(R (R Z6203 u40 40) u104 104),(R Z878 u85 85),(R Z878 u85 85)⟩,Z1654,Z2857,Z3661⟩,⟨⟨(R u86 Z1132 86),(R (R Z6624 u40 40) u104 104),(R u86 Z1132 86),(R u86 Z1132 86)⟩,(R Z2220 u108 108),(R Z3074 u52 52),(R (R (R (R Z4752 u8 8) u14 14) u72 72) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4759 u8 8) u14 14) u72 72) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1137 86),Z6665,(R u86 Z1137 86),(R u86 Z1137 86)⟩,(R u44 Z2227 44),Z3100⟩,⟨⟨Z406,(R (R Z4917 u14 14) u78 78),Z406,Z406⟩,⟨Z1331,(R (R Z7147 u40 40) u104 104),Z1331,Z1331⟩,Z2418,Z3267⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z5538,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1507,(R (R (R Z7570 u40 40) u85 85) u104 104),Z1507,Z1507⟩,Z2646,Z3446⟩,⟨⟨(R Z904 u22 22),(R (R Z6261 u40 40) u104 104),(R Z904 u22 22),(R Z904 u22 22)⟩,(R u36 (R u34 Z1726 34) 36),Z2868,Z3670⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4786 u8 8) u72 72),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1156,(R (R (R (R Z6810 u4 4) u40 40) u85 85) u104 104),Z1156,Z1156⟩,(R u37 Z2281 37),Z3158⟩,⟨⟨(R Z484 u14 14),(R (R Z5106 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1380 91),(R (R Z7266 u40 40) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 Z2442 44),Z3288⟩,⟨⟨Z755,Z5723,Z755,Z755⟩,⟨(R u27 Z1558 27),(R (R (R Z7652 u35 35) u40 40) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u37 Z2720 37),Z3510⟩,⟨⟨(R u86 Z927 86),(R Z6401 u85 85),(R u86 Z927 86),(R u86 Z927 86)⟩,(R u101 Z1896 101),(R Z2911 u104 104),Z3789⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4836 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u85 85),Z6911,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u101 Z2322 101),Z3197⟩,⟨⟨(R u91 Z548 91),(R (R Z5146 u14 14) u78 78),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1397 27),(R Z7367 u35 35),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u57 Z2499 57),Z3310⟩,⟨⟨Z775,Z5851,Z775,Z775⟩,⟨(R u91 Z1597 91),(R (R (R Z7770 u35 35) u40 40) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u86 Z2788 86),Z3563⟩,⟨⟨Z1000,(R Z6477 u52 52),Z1000,Z1000⟩,(R u101 Z2000 101),(R u121 Z2942 121),Z3837⟩⟩,⟨⟨⟨(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38),(R (R Z4885 u8 8) u72 72),(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38),(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38)⟩,⟨Z1232,(R (R (R Z7012 u40 40) u52 52) u104 104),Z1232,Z1232⟩,(R Z2378 u78 78),Z3234⟩,⟨⟨Z608,Z5338,Z608,Z608⟩,⟨Z1447,(R (R (R Z7464 u40 40) u52 52) u104 104),Z1447,Z1447⟩,Z2580,Z3378⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z6016 u4 4) u52 52),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1641,(R (R (R Z7812 u40 40) u52 52) u104 104),Z1641,Z1641⟩,Z2836,Z3614⟩,⟨⟨Z1033,(R (R Z6609 u40 40) u104 104),Z1033,Z1033⟩,Z2162,(R u121 Z2981 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4764 u8 8) u14 14) u72 72) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1141 86),(R (R Z6735 u4 4) u85 85),(R u86 Z1141 86),(R u86 Z1141 86)⟩,(R u44 (R u36 Z2232 36) 44),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z424 1),Z5029,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1350,(R (R Z7151 u40 40) u104 104),Z1350,Z1350⟩,Z2428,Z3271⟩,⟨⟨Z728,Z5568,Z728,Z728⟩,⟨(R (R Z1525 u14 14) u22 22),(R (R Z7599 u35 35) u85 85),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,Z2688,Z3469⟩,⟨⟨(R Z909 u22 22),Z6269,(R Z909 u22 22),(R Z909 u22 22)⟩,(R (R Z1813 u97 97) u100 100),Z2889,Z3742⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4795 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1163,(R (R (R Z6821 u4 4) u40 40) u104 104),Z1163,Z1163⟩,(R u37 Z2290 37),Z3173⟩,⟨⟨Z499,(R (R Z5116 u14 14) u78 78),Z499,Z499⟩,⟨(R u91 Z1384 91),(R (R Z7270 u40 40) u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2451,Z3294⟩,⟨⟨Z760,Z5737,Z760,Z760⟩,⟨(R u27 Z1565 27),(R (R (R Z7663 u40 40) u52 52) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 Z2738 101),Z3519⟩,⟨⟨(R u91 Z964 91),(R (R (R Z6418 u40 40) u85 85) u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1940 101),(R u121 Z2930 121),Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4847 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1201,Z6929,Z1201,Z1201⟩,(R Z2350 u38 38),Z3201⟩,⟨⟨(R u91 Z557 91),(R (R Z5168 u14 14) u78 78),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),(R (R Z7374 u40 40) u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2537 u97 97),Z3314⟩,⟨⟨Z787,Z5872,Z787,Z787⟩,⟨Z1614,(R (R (R Z7774 u35 35) u40 40) u104 104),Z1614,Z1614⟩,(R u86 Z2797 86),Z3572⟩,⟨⟨(R (R Z1015 u4 4) u52 52),(R (R Z6503 u40 40) u104 104),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,(R u121 Z2100 121),(R u57 Z2947 57),Z3858⟩⟩,⟨⟨⟨Z319,(R (R Z4890 u8 8) u72 72),Z319,Z319⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7045 u40 40) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2382,Z3245⟩,⟨⟨(R Z616 u108 108),Z5349,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1476,(R (R (R Z7493 u40 40) u85 85) u104 104),Z1476,Z1476⟩,(R Z2592 u98 98),Z3386⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z6138 u40 40) u104 104),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1646,(R (R Z7816 u40 40) u104 104),Z1646,Z1646⟩,Z2841,Z3620⟩,⟨⟨Z1037,(R (R (R Z6615 u40 40) u52 52) u104 104),Z1037,Z1037⟩,(R (R Z2167 u98 98) u108 108),(R u57 (R u27 Z3012 27) 57),Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4770 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 (R Z1145 u85 85) 86),(R Z6743 u4 4),(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,(R u44 (R u36 Z2238 36) 44),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z5075 u14 14) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1357,(R (R Z7207 u40 40) u104 104),Z1357,Z1357⟩,Z2432,Z3275⟩,⟨⟨Z738,Z5621,Z738,Z738⟩,⟨(R u86 Z1531 86),(R (R (R Z7606 u40 40) u85 85) u104 104),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R Z2697 u100 100),Z3473⟩,⟨⟨(R u86 Z914 86),(R (R Z6318 u40 40) u104 104),(R u86 Z914 86),(R u86 Z914 86)⟩,(R u37 Z1879 37),Z2896,Z3747⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4819 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1181,(R (R (R Z6857 u4 4) u40 40) u104 104),Z1181,Z1181⟩,(R u101 Z2304 101),Z3179⟩,⟨⟨(R Z508 u78 78),(R (R Z5125 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1389 91),(R (R Z7299 u40 40) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2471,Z3300⟩,⟨⟨Z765,Z5750,Z765,Z765⟩,⟨(R u91 Z1580 91),Z7675,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2758,Z3525⟩,⟨⟨(R u91 Z973 91),(R (R Z6433 u52 52) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u37 Z1972 37),(R u121 Z2934 121),Z3818⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4857 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1219,(R (R (R Z6963 u40 40) u85 85) u104 104),Z1219,Z1219⟩,(R (R Z2355 u14 14) u38 38),Z3206⟩,⟨⟨(R u44 Z569 44),(R (R Z5177 u14 14) u78 78),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u91 Z1424 91),(R (R Z7414 u35 35) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u34 Z2551 34),Z3319⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z5981 u4 4),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1622,(R (R (R Z7804 u40 40) u52 52) u104 104),Z1622,Z1622⟩,Z2815,Z3579⟩,⟨⟨Z1022,(R (R (R Z6570 u35 35) u40 40) u104 104),Z1022,Z1022⟩,(R Z2112 u97 97),(R u57 Z2955 57),Z3866⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4901 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7087 u40 40) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2398,Z3258⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z5362,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R Z1494 u85 85),(R (R (R Z7531 u35 35) u40 40) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2621,Z3413⟩,⟨⟨(R u65 Z859 65),Z6185,(R u65 Z859 65),(R u65 Z859 65)⟩,Z1651,Z2854,Z3637⟩,⟨⟨(R (R Z1066 u5 5) u22 22),(R (R Z6621 u40 40) u104 104),(R (R Z1066 u5 5) u22 22),(R (R Z1066 u5 5) u22 22)⟩,Z2211,(R u121 (R u91 Z3040 91) 121),(R (R Z4738 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4781 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1150,(R (R Z6784 u4 4) u35 35),Z1150,Z1150⟩,(R u44 (R u36 Z2243 36) 44),(R u121 Z3143 121)⟩,⟨⟨(R Z480 u14 14),(R (R Z5086 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u27 Z1368 27),(R (R Z7230 u40 40) u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R u44 Z2436 44),Z3281⟩,⟨⟨Z751,Z5659,Z751,Z751⟩,⟨(R u86 Z1541 86),(R (R (R Z7610 u40 40) u85 85) u104 104),(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u37 Z2703 37),Z3495⟩,⟨⟨(R u86 Z921 86),(R (R Z6369 u40 40) u104 104),(R u86 Z921 86),(R u86 Z921 86)⟩,(R u101 Z1889 101),(R Z2906 u104 104),Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4826 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1193,(R (R (R Z6861 u4 4) u40 40) u104 104),Z1193,Z1193⟩,(R u101 Z2313 101),Z3187⟩,⟨⟨Z534,(R (R Z5136 u14 14) u78 78),Z534,Z534⟩,⟨(R u91 Z1393 91),(R Z7329 u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2485 u104 104),Z3305⟩,⟨⟨Z771,Z5847,Z771,Z771⟩,⟨(R u91 Z1590 91),(R (R (R Z7708 u40 40) u52 52) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2778 u22 22) u38 38),Z3546⟩,⟨⟨(R u91 Z982 91),(R (R Z6463 u40 40) u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1996 101),(R u121 Z2938 121),Z3825⟩⟩,⟨⟨⟨Z247,(R (R Z4873 u8 8) u72 72),Z247,Z247⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R (R Z7001 u35 35) u40 40) u104 104),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,Z2369,Z3210⟩,⟨⟨Z596,Z5261,Z596,Z596⟩,⟨(R u91 Z1428 91),(R (R (R Z7453 u35 35) u40 40) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2568,Z3372⟩,⟨⟨Z810,(R (R (R Z5999 u4 4) u40 40) u104 104),Z810,Z810⟩,⟨Z1631,(R (R (R Z7808 u40 40) u52 52) u104 104),Z1631,Z1631⟩,Z2831,Z3598⟩,⟨⟨Z1029,(R (R Z6605 u40 40) u104 104),Z1029,Z1029⟩,(R u44 Z2130 44),(R u121 Z2976 121),Z3875⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4908 u14 14) u78 78),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1307,(R (R Z7120 u40 40) u104 104),Z1307,Z1307⟩,Z2407,Z3263⟩,⟨⟨Z657,Z5372,Z657,Z657⟩,⟨(R Z1499 u85 85),(R (R Z7543 u40 40) u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2630,Z3420⟩,⟨⟨Z883,(R (R Z6204 u40 40) u104 104),Z883,Z883⟩,Z1655,Z2858,Z3663⟩,⟨⟨(R u86 Z1133 86),(R (R Z6625 u40 40) u104 104),(R u86 Z1133 86),(R u86 Z1133 86)⟩,(R Z2221 u108 108),Z3089,(R (R (R (R Z4754 u8 8) u14 14) u72 72) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z4760 u8 8) u14 14) u72 72) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z1138 86),(R (R (R Z6723 u4 4) u40 40) u104 104),(R u86 Z1138 86),(R u86 Z1138 86)⟩,(R u44 (R u36 Z2228 36) 44),(R Z3101 u108 108)⟩,⟨⟨(R u1 Z408 1),(R (R Z4918 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R (R (R Z7148 u40 40) u52 52) u104 104),Z1345,Z1345⟩,Z2420,Z3268⟩,⟨⟨(R Z670 u69 69),Z5552,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1513,(R Z7572 u85 85),Z1513,Z1513⟩,Z2678,Z3447⟩,⟨⟨(R Z905 u22 22),(R (R Z6262 u40 40) u104 104),(R Z905 u22 22),(R Z905 u22 22)⟩,(R (R u34 (R Z1737 u33 33) 34) u38 38),Z2874,Z3703⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4787 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1158,(R (R Z6815 u4 4) u85 85),Z1158,Z1158⟩,(R u37 Z2284 37),Z3160⟩,⟨⟨(R Z485 u14 14),(R (R Z5108 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1381 91),(R (R Z7267 u40 40) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2445,Z3291⟩,⟨⟨Z757,Z5734,Z757,Z757⟩,⟨(R u27 Z1559 27),(R Z7658 u35 35),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 Z2729 101),Z3512⟩,⟨⟨Z933,(R Z6405 u85 85),Z933,Z933⟩,(R u101 Z1901 101),(R u57 Z2918 57),Z3792⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4838 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u85 85),Z6914,(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2325,Z3198⟩,⟨⟨(R u91 Z550 91),(R (R Z5161 u14 14) u78 78),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),(R (R Z7371 u40 40) u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u121 Z2516 121),Z3311⟩,⟨⟨Z777,Z5869,Z777,Z777⟩,⟨(R u91 Z1598 91),(R (R (R Z7771 u35 35) u40 40) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u86 Z2792 86),Z3564⟩,⟨⟨(R (R Z1012 u4 4) u52 52),(R Z6497 u35 35),(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,(R Z2086 u33 33),(R u121 Z2943 121),Z3839⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R (R Z4886 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1234,(R (R Z7013 u40 40) u104 104),Z1234,Z1234⟩,(R Z2379 u78 78),Z3239⟩,⟨⟨Z612,Z5339,Z612,Z612⟩,⟨Z1455,(R (R Z7465 u40 40) u104 104),Z1455,Z1455⟩,Z2585,Z3380⟩,⟨⟨(R Z826 u78 78),(R (R Z6070 u40 40) u104 104),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1642,(R (R (R Z7813 u40 40) u52 52) u104 104),Z1642,Z1642⟩,Z2837,Z3615⟩,⟨⟨Z1034,(R (R Z6610 u40 40) u104 104),Z1034,Z1034⟩,(R (R Z2164 u98 98) u108 108),(R u121 Z2982 121),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R (R Z4765 u8 8) u14 14) u72 72) u78 78),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u86 (R Z1142 u85 85) 86),(R Z6737 u4 4),(R u86 (R Z1142 u85 85) 86),(R u86 (R Z1142 u85 85) 86)⟩,(R u44 (R u36 Z2234 36) 44),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z434 65),Z5033,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,(R (R Z7180 u40 40) u104 104),Z1354,Z1354⟩,Z2429,Z3272⟩,⟨⟨Z732,Z5583,Z732,Z732⟩,⟨(R (R Z1526 u14 14) u22 22),(R (R Z7600 u35 35) u85 85),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,(R Z2694 u100 100),Z3470⟩,⟨⟨(R u86 Z910 86),(R Z6277 u52 52),(R u86 Z910 86),(R u86 Z910 86)⟩,(R (R Z1814 u97 97) u100 100),Z2890,Z3743⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4796 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1164,(R (R (R Z6831 u4 4) u40 40) u104 104),Z1164,Z1164⟩,(R u37 Z2291 37),Z3174⟩,⟨⟨Z501,(R (R Z5118 u14 14) u78 78),Z501,Z501⟩,⟨(R u91 Z1385 91),(R (R Z7271 u40 40) u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u44 Z2454 44),Z3297⟩,⟨⟨Z761,Z5747,Z761,Z761⟩,⟨(R u27 Z1566 27),(R (R Z7664 u40 40) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2740 101),Z3521⟩,⟨⟨(R u91 Z967 91),(R (R (R Z6419 u40 40) u85 85) u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1941 101),(R u121 Z2931 121),Z3814⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4852 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1206,(R Z6937 u35 35),Z1206,Z1206⟩,(R (R Z2351 u14 14) u38 38),Z3203⟩,⟨⟨(R u91 Z558 91),(R (R Z5174 u14 14) u78 78),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),(R (R Z7375 u40 40) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2541,Z3315⟩,⟨⟨Z796,(R Z5965 u4 4),Z796,Z796⟩,⟨Z1615,(R (R (R Z7775 u35 35) u40 40) u104 104),Z1615,Z1615⟩,(R u86 Z2798 86),Z3574⟩,⟨⟨Z1018,(R (R Z6504 u40 40) u104 104),Z1018,Z1018⟩,(R u121 Z2102 121),(R u57 Z2950 57),Z3859⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4898 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7060 u40 40) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2388,Z3246⟩,⟨⟨(R Z617 u108 108),Z5351,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1477,(R (R Z7504 u40 40) u104 104),Z1477,Z1477⟩,(R Z2593 u98 98),Z3388⟩,⟨⟨Z830,(R (R Z6139 u40 40) u104 104),Z830,Z830⟩,⟨Z1648,(R (R Z7817 u40 40) u104 104),Z1648,Z1648⟩,Z2850,Z3632⟩,⟨⟨Z1040,(R (R (R Z6616 u40 40) u52 52) u104 104),Z1040,Z1040⟩,(R (R Z2169 u98 98) u108 108),(R u57 (R u27 Z3014 27) 57),(R (R (R (R Z4733 u8 8) u14 14) u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4773 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 (R Z1146 u85 85) 86),(R (R (R Z6756 u4 4) u40 40) u104 104),(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,(R u44 (R u36 Z2240 36) 44),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z5076 u14 14) u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1358,(R (R Z7218 u35 35) u85 85),Z1358,Z1358⟩,Z2433,Z3277⟩,⟨⟨Z739,Z5623,Z739,Z739⟩,⟨Z1533,(R (R (R Z7607 u40 40) u85 85) u104 104),Z1533,Z1533⟩,(R Z2698 u100 100),Z3475⟩,⟨⟨(R u86 Z916 86),(R (R Z6319 u40 40) u104 104),(R u86 Z916 86),(R u86 Z916 86)⟩,(R u37 Z1880 37),Z2898,Z3749⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4822 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,(R (R (R Z6858 u4 4) u40 40) u104 104),Z1182,Z1182⟩,(R u101 Z2307 101),Z3180⟩,⟨⟨Z509,(R (R Z5126 u14 14) u78 78),Z509,Z509⟩,⟨(R u91 Z1390 91),(R (R Z7312 u40 40) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2477,Z3301⟩,⟨⟨Z766,Z5751,Z766,Z766⟩,⟨(R u91 Z1584 91),(R (R (R Z7697 u35 35) u40 40) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2774 u38 38),Z3536⟩,⟨⟨(R u91 Z977 91),(R Z6457 u35 35),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u37 Z1973 37),(R u121 Z2935 121),Z3820⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4858 u8 8) u72 72),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z6973 u35 35),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,Z2356,Z3207⟩,⟨⟨(R u44 Z578 44),(R (R Z5187 u14 14) u78 78),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1425 91),(R (R (R Z7415 u40 40) u85 85) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u34 Z2558 34),Z3321⟩,⟨⟨(R Z802 u8 8),(R (R Z5993 u4 4) u35 35),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1626,(R (R Z7805 u40 40) u104 104),Z1626,Z1626⟩,Z2828,Z3589⟩,⟨⟨Z1025,(R (R (R Z6571 u35 35) u40 40) u104 104),Z1025,Z1025⟩,Z2117,(R u121 Z2973 121),Z3868⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z4902 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7099 u40 40) u85 85) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2401,Z3259⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z5364,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R Z1495 u85 85),(R (R Z7540 u40 40) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2623,Z3415⟩,⟨⟨(R u65 Z866 65),(R (R Z6201 u40 40) u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1652,Z2855,Z3639⟩,⟨⟨(R (R Z1067 u5 5) u22 22),(R (R Z6622 u40 40) u104 104),(R (R Z1067 u5 5) u22 22),(R (R Z1067 u5 5) u22 22)⟩,Z2214,(R u121 (R u91 Z3041 91) 121),(R (R Z4742 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4782 u8 8) u72 72),Z35,Z35⟩,⟨Z1151,(R (R (R Z6785 u4 4) u40 40) u104 104),Z1151,Z1151⟩,(R u44 Z2246 44),(R u121 Z3144 121)⟩,⟨⟨(R Z481 u14 14),(R (R Z5087 u14 14) u78 78),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u27 Z1377 27),Z7232,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2438,Z3282⟩,⟨⟨Z752,Z5662,Z752,Z752⟩,⟨(R u86 Z1544 86),(R (R (R Z7611 u40 40) u85 85) u104 104),(R u86 Z1544 86),(R u86 Z1544 86)⟩,(R u37 Z2710 37),Z3496⟩,⟨⟨(R u86 Z922 86),(R (R Z6370 u40 40) u104 104),(R u86 Z922 86),(R u86 Z922 86)⟩,(R u101 Z1891 101),(R Z2908 u104 104),Z3757⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4827 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1194,(R (R (R Z6862 u4 4) u40 40) u104 104),Z1194,Z1194⟩,(R u101 Z2316 101),Z3194⟩,⟨⟨(R u91 Z541 91),(R (R Z5139 u14 14) u78 78),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1394,(R (R Z7335 u40 40) u104 104),Z1394,Z1394⟩,(R (R Z2486 u104 104) u108 108),Z3307⟩,⟨⟨Z772,Z5848,Z772,Z772⟩,⟨(R u91 Z1591 91),(R (R Z7709 u40 40) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2779 u22 22) u38 38),Z3548⟩,⟨⟨Z985,(R (R Z6464 u40 40) u104 104),Z985,Z985⟩,(R u101 Z1997 101),(R u121 Z2939 121),Z3830⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R Z4874 u8 8) u72 72),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z7008 u35 35),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,Z2372,Z3211⟩,⟨⟨Z602,Z5264,Z602,Z602⟩,⟨(R u91 Z1429 91),(R Z7458 u35 35),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2571,Z3373⟩,⟨⟨Z813,(R (R (R Z6000 u4 4) u40 40) u104 104),Z813,Z813⟩,⟨Z1635,(R (R Z7809 u40 40) u104 104),Z1635,Z1635⟩,Z2832,Z3602⟩,⟨⟨Z1030,(R (R Z6606 u40 40) u104 104),Z1030,Z1030⟩,(R u44 (R u34 Z2132 34) 44),(R u121 Z2977 121),Z3876⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4910 u14 14) u78 78),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1324,(R (R (R Z7137 u35 35) u40 40) u104 104),Z1324,Z1324⟩,Z2414,Z3264⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z5416,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨Z1500,(R (R Z7544 u40 40) u104 104),Z1500,Z1500⟩,Z2632,Z3427⟩,⟨⟨Z887,(R Z6241 u85 85),Z887,Z887⟩,Z1656,Z2859,Z3665⟩,⟨⟨(R u86 Z1134 86),(R (R Z6626 u40 40) u104 104),(R u86 Z1134 86),(R u86 Z1134 86)⟩,(R u44 Z2224 44),Z3091,(R (R (R (R Z4755 u8 8) u14 14) u72 72) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z4761 u8 8) u14 14) u72 72) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1139 86),(R Z6728 u4 4),(R u86 Z1139 86),(R u86 Z1139 86)⟩,(R u44 Z2230 44),(R Z3102 u108 108)⟩,⟨⟨(R u1 Z411 1),Z5003,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1347,(R (R Z7149 u40 40) u104 104),Z1347,Z1347⟩,Z2421,Z3269⟩,⟨⟨Z724,Z5555,Z724,Z724⟩,⟨(R (R Z1521 u14 14) u22 22),(R (R (R Z7580 u40 40) u85 85) u104 104),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,Z2680,Z3449⟩,⟨⟨(R Z906 u22 22),(R (R Z6263 u40 40) u104 104),(R Z906 u22 22),(R Z906 u22 22)⟩,Z1811,Z2886,Z3706⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R Z4788 u8 8) u72 72),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1161,(R (R Z6817 u4 4) u85 85),Z1161,Z1161⟩,(R u37 Z2285 37),Z3166⟩,⟨⟨Z488,(R (R Z5111 u14 14) u78 78),Z488,Z488⟩,⟨(R u91 Z1382 91),(R (R (R Z7268 u40 40) u52 52) u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u44 Z2447 44),Z3292⟩,⟨⟨Z758,Z5735,Z758,Z758⟩,⟨(R u27 Z1560 27),(R (R Z7661 u40 40) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 Z2732 101),Z3515⟩,⟨⟨(R u27 Z941 27),(R (R Z6413 u35 35) u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z2925 57),Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4842 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1199,(R (R Z6924 u40 40) u104 104),Z1199,Z1199⟩,Z2329,Z3199⟩,⟨⟨(R u91 Z554 91),(R (R Z5162 u14 14) u78 78),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),(R (R Z7372 u40 40) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 Z2525 121),Z3312⟩,⟨⟨Z783,Z5870,Z783,Z783⟩,⟨Z1603,(R (R (R (R Z7772 u35 35) u40 40) u52 52) u104 104),Z1603,Z1603⟩,(R u86 Z2794 86),Z3566⟩,⟨⟨(R (R Z1013 u4 4) u52 52),(R (R Z6501 u40 40) u104 104),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,(R u121 Z2093 121),(R u121 Z2944 121),Z3841⟩⟩,⟨⟨⟨Z300,(R (R Z4887 u8 8) u72 72),Z300,Z300⟩,⟨(R u86 Z1238 86),(R (R Z7014 u40 40) u104 104),(R u86 Z1238 86),(R u86 Z1238 86)⟩,(R Z2380 u78 78),Z3240⟩,⟨⟨(R Z613 u108 108),Z5340,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1469,(R (R Z7466 u40 40) u104 104),Z1469,Z1469⟩,(R Z2590 u98 98),Z3382⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z6072 u40 40) u104 104),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1643,(R (R (R Z7814 u40 40) u52 52) u104 104),Z1643,Z1643⟩,Z2839,Z3616⟩,⟨⟨Z1035,(R (R (R Z6613 u40 40) u52 52) u104 104),Z1035,Z1035⟩,(R (R Z2165 u98 98) u108 108),Z2998,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4766 u8 8) u14 14) u72 72) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 (R Z1143 u85 85) 86),(R (R (R Z6740 u4 4) u40 40) u104 104),(R u86 (R Z1143 u85 85) 86),(R u86 (R Z1143 u85 85) 86)⟩,(R u44 Z2236 44),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z437 65),Z5039,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R (R Z7194 u40 40) u104 104),Z1355,Z1355⟩,Z2430,Z3273⟩,⟨⟨Z733,Z5604,Z733,Z733⟩,⟨Z1527,(R (R Z7602 u35 35) u85 85),Z1527,Z1527⟩,Z2695,Z3471⟩,⟨⟨Z911,Z6285,Z911,Z911⟩,(R (R Z1815 u97 97) u100 100),Z2892,Z3745⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4815 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1173,(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),Z1173,Z1173⟩,(R u37 Z2294 37),Z3175⟩,⟨⟨(R Z506 u78 78),(R (R Z5123 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1387 91),Z7280,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2464,Z3298⟩,⟨⟨Z763,Z5748,Z763,Z763⟩,⟨(R u27 Z1571 27),(R (R Z7665 u40 40) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2748 u85 85),Z3522⟩,⟨⟨(R u91 Z970 91),(R (R (R Z6420 u40 40) u85 85) u104 104),(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R Z1957 u98 98) u104 104),(R u121 Z2932 121),Z3816⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4855 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1208,(R (R Z6938 u40 40) u104 104),Z1208,Z1208⟩,(R (R Z2353 u14 14) u38 38),Z3204⟩,⟨⟨Z560,(R (R Z5175 u14 14) u78 78),Z560,Z560⟩,⟨(R u91 Z1422 91),(R (R Z7376 u40 40) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u34 Z2547 34),Z3316⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z5973 u4 4),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1620,(R Z7796 u35 35),Z1620,Z1620⟩,Z2800,Z3575⟩,⟨⟨Z1019,Z6509,Z1019,Z1019⟩,(R u121 Z2106 121),(R u57 Z2952 57),Z3860⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4899 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7073 u35 35),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2389,Z3247⟩,⟨⟨Z618,Z5352,Z618,Z618⟩,⟨Z1483,Z7506,Z1483,Z1483⟩,Z2594,Z3390⟩,⟨⟨(R u1 Z836 1),(R (R Z6140 u40 40) u104 104),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1649,(R Z7845 u52 52),Z1649,Z1649⟩,Z2851,Z3633⟩,⟨⟨(R (R Z1063 u5 5) u22 22),(R (R Z6618 u40 40) u104 104),(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,Z2170,(R u121 (R u91 Z3029 91) 121),(R (R Z4734 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4776 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1147 86),(R (R Z6770 u4 4) u35 35),(R u86 Z1147 86),(R u86 Z1147 86)⟩,(R u44 (R u36 Z2241 36) 44),(R u121 Z3138 121)⟩,⟨⟨Z455,(R (R Z5077 u14 14) u78 78),Z455,Z455⟩,⟨(R u27 Z1364 27),(R (R (R Z7219 u40 40) u85 85) u104 104),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2434,Z3278⟩,⟨⟨Z742,Z5624,Z742,Z742⟩,⟨(R u86 Z1535 86),(R (R (R (R Z7608 u40 40) u52 52) u85 85) u104 104),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R Z2699 u100 100),Z3488⟩,⟨⟨Z918,(R (R Z6320 u40 40) u104 104),Z918,Z918⟩,(R u37 Z1885 37),Z2900,Z3750⟩⟩,⟨⟨⟨Z88,(R (R Z4823 u8 8) u72 72),Z88,Z88⟩,⟨Z1183,(R (R (R (R Z6859 u4 4) u40 40) u52 52) u104 104),Z1183,Z1183⟩,(R u101 Z2310 101),Z3181⟩,⟨⟨(R Z510 u78 78),(R (R Z5127 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1391 91),(R (R Z7323 u35 35) u85 85),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R (R Z2482 u104 104) u108 108),Z3303⟩,⟨⟨Z768,Z5800,Z768,Z768⟩,⟨(R u91 Z1585 91),(R (R Z7706 u40 40) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2776 u22 22) u38 38),Z3538⟩,⟨⟨(R u91 Z979 91),(R (R Z6461 u40 40) u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u37 Z1974 37),(R u121 Z2936 121),Z3823⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z4869 u8 8) u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1223 u22 22),(R (R Z6974 u40 40) u104 104),(R Z1223 u22 22),(R Z1223 u22 22)⟩,Z2358,Z3208⟩,⟨⟨Z592,(R (R Z5188 u14 14) u78 78),Z592,Z592⟩,⟨(R u91 Z1426 91),(R (R Z7426 u40 40) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u34 Z2560 34),Z3326⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R (R Z5997 u4 4) u40 40) u104 104),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1628,(R (R Z7806 u40 40) u104 104),Z1628,Z1628⟩,Z2829,Z3593⟩,⟨⟨Z1027,(R (R (R Z6572 u35 35) u40 40) u104 104),Z1027,Z1027⟩,(R u44 (R u34 Z2119 34) 44),(R u121 Z2974 121),Z3873⟩⟩,⟨⟨⟨Z346,(R (R Z4903 u8 8) u72 72),Z346,Z346⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7109 u35 35),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2404,Z3260⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z5366,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨Z1496,(R (R Z7541 u40 40) u104 104),Z1496,Z1496⟩,Z2626,Z3417⟩,⟨⟨(R u65 Z872 65),(R (R Z6202 u40 40) u104 104),(R u65 Z872 65),(R u65 Z872 65)⟩,Z1653,Z2856,Z3641⟩,⟨⟨(R Z1068 u5 5),(R (R Z6623 u40 40) u104 104),(R Z1068 u5 5),(R Z1068 u5 5)⟩,(R Z2219 u108 108),Z3052,(R (R (R (R Z4751 u8 8) u14 14) u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4783 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1152,(R (R (R Z6798 u4 4) u40 40) u104 104),Z1152,Z1152⟩,Z2276,(R u121 Z3149 121)⟩,⟨⟨(R Z482 u14 14),(R (R Z5103 u14 14) u78 78),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u91 Z1378 91),(R (R Z7240 u40 40) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2439,Z3283⟩,⟨⟨Z753,Z5692,Z753,Z753⟩,⟨(R Z1549 u78 78),(R Z7620 u85 85),(R Z1549 u78 78),(R Z1549 u78 78)⟩,(R u37 Z2714 37),Z3508⟩,⟨⟨Z924,(R (R Z6371 u40 40) u104 104),Z924,Z924⟩,(R u101 Z1892 101),(R Z2909 u104 104),Z3786⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4831 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u85 85),(R (R Z6893 u40 40) u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u101 Z2317 101),Z3195⟩,⟨⟨(R u91 Z544 91),(R (R Z5141 u14 14) u78 78),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),(R (R Z7345 u40 40) u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2487 u104 104) u108 108),Z3308⟩,⟨⟨Z773,Z5849,Z773,Z773⟩,⟨(R u91 Z1592 91),(R (R Z7710 u40 40) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u86 Z2783 86),Z3550⟩,⟨⟨Z989,Z6469,Z989,Z989⟩,(R u101 Z1998 101),(R u121 Z2940 121),Z3833⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z4876 u8 8) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u86 Z1228 86),(R (R Z7010 u40 40) u104 104),(R u86 Z1228 86),(R u86 Z1228 86)⟩,Z2376,Z3219⟩,⟨⟨Z603,Z5297,Z603,Z603⟩,⟨(R u91 Z1430 91),(R (R Z7462 u40 40) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2574,Z3375⟩,⟨⟨Z822,(R Z6005 u4 4),Z822,Z822⟩,⟨Z1636,(R (R Z7810 u40 40) u104 104),Z1636,Z1636⟩,Z2833,Z3603⟩,⟨⟨Z1031,(R (R Z6607 u40 40) u104 104),Z1031,Z1031⟩,(R u34 Z2135 34),(R u121 Z2978 121),Z3879⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4912 u14 14) u78 78),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1329,(R Z7144 u35 35),Z1329,Z1329⟩,Z2415,Z3265⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z5512,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨Z1501,(R (R Z7545 u40 40) u104 104),Z1501,Z1501⟩,Z2639,Z3441⟩,⟨⟨Z892,Z6245,Z892,Z892⟩,Z1657,Z2861,Z3666⟩,⟨⟨(R u86 Z1135 86),(R (R Z6627 u40 40) u104 104),(R u86 Z1135 86),(R u86 Z1135 86)⟩,(R u44 (R u36 Z2225 36) 44),Z3096,(R (R (R (R Z4756 u8 8) u14 14) u72 72) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31286 ok31286)
