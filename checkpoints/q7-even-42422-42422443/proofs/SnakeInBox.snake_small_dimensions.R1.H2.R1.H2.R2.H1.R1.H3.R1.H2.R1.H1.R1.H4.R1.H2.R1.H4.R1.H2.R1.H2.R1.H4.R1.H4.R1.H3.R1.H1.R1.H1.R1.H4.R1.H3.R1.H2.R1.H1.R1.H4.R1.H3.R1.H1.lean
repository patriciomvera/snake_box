import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s27249 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 1135032460087623780) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 1144052859924365436) (lf 1630279) (lf 1630279)) (lf 140203773452463)) (node (node (lf 7379454317793297612932) (lf 878294296783290396) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403519221927) (lf 9150341751067296202780) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 130849870561360) (lf 14430134419) (lf 14430134419)) (lf 1693423836756623416)) (node (node (lf 1677910025) (lf 954870335869190202) (lf 1677910025) (lf 1677910025)) (node (lf 1515671) (lf 9150620974244193681436) (lf 1515671) (lf 1515671)) (node (lf 1576329145255313438) (lf 108863462883376) (lf 1576329145255313438) (lf 1576329145255313438)) (lf 3211535)) (node (node (lf 10625756950164884652056) (lf 1144052856904466556) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16980025517) (lf 8486340042399976734772) (lf 16980025517) (lf 16980025517)) (lf 16711999657) (lf 3195205))) (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218145800) (lf 1080949682676662296) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512069) (lf 9530433550) (lf 13490512069) (lf 13490512069)) (lf 111830139851395718072385586)) (node (node (lf 927837191354318991) (lf 1008913529518686238) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 35737416605737) (lf 1080959578549895196) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104419007622332438) (lf 7231817306008113594376) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9372081034554964132026)) (node (node (lf 10404224882845128286218) (lf 954873085252239432) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4362543145) (lf 9297969753449839362088) (lf 4362543145) (lf 4362543145)) (node (lf 6913024035) (lf 1048656) (lf 6913024035) (lf 6913024035)) (lf 3195163)) (node (node (lf 106113677893777) (lf 1144000076923781148) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228243487) (lf 9298185936127558189114) (lf 4228243487) (lf 4228243487)) (lf 1925227) (lf 3178833))) (node (node (node (lf 107763146489989) (lf 102264245534731) (lf 107763146489989) (lf 107763146489989)) (node (lf 128654538801314) (lf 9297996766251510611992) (lf 128654538801314) (lf 128654538801314)) (node (lf 1695939) (lf 13288128563) (lf 1695939) (lf 1695939)) (lf 8389599349)) (node (node (lf 14161240211) (lf 1116999921246863400) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607913) (lf 8486340029205837201436) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101239449) (lf 96766553096206) (lf 15101239449) (lf 15101239449)) (lf 140204578824383)) (node (node (lf 10805813403) (lf 1135023667417153620) (lf 10805813403) (lf 10805813403)) (node (lf 16711622809) (lf 9372062974519473537064) (lf 16711622809) (lf 16711622809)) (node (lf 15369789637) (lf 8781442900588476366880) (lf 15369789637) (lf 15369789637)) (lf 3408169)) (node (node (lf 1368227) (lf 1135001673762045996) (lf 1368227) (lf 1368227)) (node (lf 70922862534705) (lf 9372062987713613070400) (lf 70922862534705) (lf 70922862534705)) (lf 1941613) (lf 3342685))) (node (node (node (lf 7305658333200028598407) (lf 878287699444989976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906218149) (lf 7084261378811794538524) (lf 15906218149) (lf 15906218149)) (node (lf 909391) (lf 1048627) (lf 909391) (lf 909391)) (lf 16980549813)) (node (node (lf 2080579607) (lf 1008913530592428078) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 9371846795140289593372) (lf 1466515) (lf 1466515)) (node (lf 137453652033690) (lf 90170691190816) (lf 137453652033690) (lf 137453652033690)) (lf 14167680482238421270592)) (node (node (lf 88521357582479) (lf 1035953271707844708) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953542829) (lf 1144046258291195948) (lf 12953542829) (lf 12953542829)) (node (lf 13208400238163494748198) (lf 130850474541136) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408183)) (node (node (lf 99517413531813) (lf 1135017066924834888) (lf 99517413531813) (lf 99517413531813)) (node (lf 811075) (lf 1080987070099095636) (lf 811075) (lf 811075)) (lf 9298240007368015970476) (lf 3506535)))) (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 139654084034686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 9127780360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9372026984762365821102)) (node (node (lf 221195) (lf 900827138327379996) (lf 221195) (lf 221195)) (node (lf 11745419407) (lf 7822194192156302082076) (lf 11745419407) (lf 11745419407)) (node (lf 696403) (lf 87970057289736) (lf 696403) (lf 696403)) (lf 8523849851)) (node (node (lf 10330428900450345598984) (lf 1116999922454822970) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466519) (lf 9298275991627431346204) (lf 1466519) (lf 1466519)) (node (lf 1056865) (lf 11812208688) (lf 1056865) (lf 1056865)) (lf 3326223)) (node (node (lf 88521357631633) (lf 756690508969213980) (lf 88521357631633) (lf 88521357631633)) (node (lf 1135012671697354924) (lf 8265042163909842763828) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 16711983305) (lf 3342661))) (node (node (node (lf 1597587) (lf 3277185) (lf 1597587) (lf 1597587)) (node (lf 11342766217) (lf 8264852997332330070040) (lf 11342766217) (lf 11342766217)) (node (lf 13490512009) (lf 10737836064) (lf 13490512009) (lf 13490512009)) (lf 2007251)) (node (node (lf 97317584773263) (lf 1135014319085289502) (lf 97317584773263) (lf 97317584773263)) (node (lf 1369129474381430824) (lf 6862999529118679597084) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1108003719927611542) (lf 7305649318299359805448) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8658067565)) (node (node (lf 102815008776339) (lf 1035937878545055816) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639529) (lf 9371810772940340330536) (lf 8120639529) (lf 8120639529)) (node (lf 1876069) (lf 8707583856803861233678) (lf 1876069) (lf 1876069)) (lf 3326235)) (node (node (lf 123705863905425) (lf 131951999713310) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114341567) (lf 9371846814931498893376) (lf 17114341567) (lf 17114341567)) (lf 7449960547) (lf 3293521))) (node (node (node (lf 2617368583) (lf 109964250185800) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 1080973871932833816) (lf 1417261) (lf 1417261)) (node (lf 1925315) (lf 655411) (lf 1925315) (lf 1925315)) (lf 8389566565)) (node (node (lf 5704491027) (lf 878307491996762156) (lf 5704491027) (lf 5704491027)) (node (lf 8855301943827497320616) (lf 7822284264148849655836) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711950537) (lf 129751902421006) (lf 16711950537) (lf 16711950537)) (lf 140204243271870)) (node (node (lf 34636831121435) (lf 131955758227542) (lf 34636831121435) (lf 34636831121435)) (node (lf 1414197357364863026) (lf 8264979109117012951084) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 16443613413) (lf 8781713116566119088160) (lf 16443613413) (lf 16443613413)) (lf 3408175)) (node (node (lf 55528357404707) (lf 1144013271063314484) (lf 55528357404707) (lf 55528357404707)) (node (lf 11806492703664705568800) (lf 8412724213885960978504) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1639378441399517228) (lf 3293535))) (node (node (node (lf 9740205143286557491204) (lf 878300893584719896) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637904994319) (lf 8486213928416270598172) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165199) (lf 1112496870838009888) (lf 13893165199) (lf 13893165199)) (lf 991351)) (node (node (lf 10268893331) (lf 1116999921649516590) (lf 10268893331) (lf 10268893331)) (node (lf 11363716797751741530148) (lf 9150539909450900865052) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8389304349) (lf 10738073632) (lf 8389304349) (lf 8389304349)) (lf 3227907)) (node (node (lf 7010483411371519295630) (lf 1144039662764933220) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12550840477) (lf 9150395804158429397038) (lf 12550840477) (lf 12550840477)) (lf 16040911047) (lf 3522871)) (node (node (lf 6641602578041397330052) (lf 1135023663994601556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1859779) (lf 9298167937122211463254) (lf 1859779) (lf 1859779)) (lf 61030076833839) (lf 3195245)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 5829873772398985314328) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466154191170060422) (lf 1112496869227397128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507192107185)) (node (node (lf 9961593105864873598986) (lf 131954482839580) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16040452239) (lf 9297933718055750565916) (lf 16040452239) (lf 16040452239)) (node (lf 958549) (lf 108860778528776) (lf 958549) (lf 958549)) (lf 17114833147)) (node (node (lf 101715631349897) (lf 963877535526600768) (lf 101715631349897) (lf 101715631349897)) (node (lf 1368215) (lf 8264952079822667284510) (lf 1368215) (lf 1368215)) (node (lf 8657838113) (lf 130855037943876) (lf 8657838113) (lf 8657838113)) (lf 3277077)) (node (node (lf 106113677910169) (lf 954848892573876252) (lf 106113677910169) (lf 106113677910169)) (node (lf 1135012671294636188) (lf 1080987067951611956) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 16174882985) (lf 3375433))) (node (node (node (lf 2483101701) (lf 107212853870620) (lf 2483101701) (lf 2483101701)) (node (lf 12416524453) (lf 6862999526919656341528) (lf 12416524453) (lf 12416524453)) (node (lf 13490495625) (lf 11006271524) (lf 13490495625) (lf 13490495625)) (lf 2056419)) (node (node (lf 96767761850510) (lf 878307491728326696) (lf 96767761850510) (lf 96767761850510)) (node (lf 97318524493969) (lf 8486313007608072929308) (lf 97318524493969) (lf 97318524493969)) (node (lf 15101255881) (lf 882780302345797640) (lf 15101255881) (lf 15101255881)) (lf 16980549869)) (node (node (lf 981886983952629915) (lf 1135017070347386952) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622761) (lf 1080987067146305576) (lf 12416622761) (lf 12416622761)) (node (lf 64328745918501) (lf 8781541969884674048014) (lf 64328745918501) (lf 64328745918501)) (lf 3277089)) (node (node (lf 8265006124671624773784) (lf 864783497096069160) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819226783) (lf 9150593972437638709312) (lf 12819226783) (lf 12819226783)) (lf 15906726115) (lf 3424599))) (node (node (node (lf 10134560903) (lf 126456924602470) (lf 10134560903) (lf 10134560903)) (node (lf 1450157) (lf 9371954879332323426328) (lf 1450157) (lf 1450157)) (node (lf 15839371460) (lf 15838576691) (lf 15839371460) (lf 15839371460)) (lf 7852564533)) (node (node (lf 5704687641) (lf 1026927928967725100) (lf 5704687641) (lf 5704687641)) (node (lf 8855301943827363070096) (lf 9150449837458353291292) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1117015867253227720) (lf 90170288537626) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023808609)) (node (node (lf 2214846479) (lf 1026943873429831776) (lf 2214846479) (lf 2214846479)) (node (lf 12819325083) (lf 1080973873275011116) (lf 12819325083) (lf 12819325083)) (node (lf 16443547813) (lf 8707746005082144538672) (lf 16443547813) (lf 16443547813)) (lf 3178801)) (node (node (lf 55528894341157) (lf 900825488254632000) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953526433) (lf 9371972920119112007752) (lf 12953526433) (lf 12953526433)) (lf 132507057823917) (lf 3375461))) (node (node (node (lf 84122371432583) (lf 954870333587488792) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142112670088899641358) (lf 6641584557038233780252) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1513262256791076936) (lf 882803945067020336) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2040055)) (node (node (lf 10671546515) (lf 1008913530995081268) (lf 10671546515) (lf 10671546515)) (node (lf 466983) (lf 8486511165991677591580) (lf 466983) (lf 466983)) (node (lf 191323345420316) (lf 96768029491236) (lf 191323345420316) (lf 191323345420316)) (lf 3547567)) (node (node (lf 855771900802154638) (lf 1144040762276560998) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16980074653) (lf 9298113871936450363438) (lf 16980074653) (lf 16980074653)) (lf 9076870067985174806694) (lf 3440955)) (node (node (lf 8412526040113556504708) (lf 1135024763506229334) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 1117024664016584800) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13503516619794991923246) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 7084252369413516525592) (lf 31339370061833) (lf 31339370061833)) (node (lf 40136939708425) (lf 98415418146824) (lf 40136939708425) (lf 40136939708425)) (lf 1007733)) (node (node (lf 113811198713999) (lf 878294296917508126) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450033) (lf 7379481341585722294300) (lf 1450033) (lf 1450033)) (node (lf 134154714497220) (lf 9127854088) (lf 134154714497220) (lf 134154714497220)) (lf 17114816747)) (node (node (lf 828750302635278472) (lf 131954483134528) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543157) (lf 8412670147600688250910) (lf 4362543157) (lf 4362543157)) (node (lf 70925010214945) (lf 130855172161606) (lf 70925010214945) (lf 70925010214945)) (lf 3473689)) (node (node (lf 123708011454623) (lf 1035913685866692636) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592287) (lf 9150620987438333214772) (lf 4362592287) (lf 4362592287)) (lf 1080990369708572840) (lf 3244363))) (node (node (node (lf 4630814725) (lf 95667175669771) (lf 4630814725) (lf 4630814725)) (node (lf 12416524425) (lf 7896044216647034552344) (lf 12416524425) (lf 12416524425)) (node (lf 1695949) (lf 12013928496) (lf 1695949) (lf 1695949)) (lf 1859763)) (node (node (lf 188435) (lf 1008898681950724136) (lf 188435) (lf 188435)) (node (lf 106114751766673) (lf 7379535384781250838556) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430052505) (lf 74775381278728) (lf 14430052505) (lf 14430052505)) (lf 70927023726655)) (node (node (lf 2214830107) (lf 1026937276360065108) (lf 2214830107) (lf 2214830107)) (node (lf 12953526425) (lf 9371972902526925963304) (lf 12953526425) (lf 12953526425)) (node (lf 13134568224772871192612) (lf 84670985928730) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3522851)) (node (node (lf 10699552943005363372067) (lf 1144006673993547816) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 35738356162593) (lf 1117024661869101120) (lf 35738356162593) (lf 35738356162593)) (lf 16846282987) (lf 3195229))) (node (node (node (lf 11208351879) (lf 136349106503691) (lf 11208351879) (lf 11208351879)) (node (lf 1941677) (lf 9372062965723380514840) (lf 1941677) (lf 1941677)) (node (lf 5436465167) (lf 15972810803) (lf 5436465167) (lf 5436465167)) (lf 16712114389)) (node (node (lf 10182981046451145162756) (lf 1144021519279570988) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 417811) (lf 8486403079600620503068) (lf 417811) (lf 417811)) (node (lf 1117015867253129368) (lf 10335420442) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70926889590849)) (node (node (lf 4228112399) (lf 131956429316192) (lf 4228112399) (lf 4228112399)) (node (lf 16845856923) (lf 1080987067414741036) (lf 16845856923) (lf 16845856923)) (node (lf 134705543946405) (lf 1062958370958999622) (lf 134705543946405) (lf 134705543946405)) (lf 3391797)) (node (node (lf 88255274414894044026257412) (lf 1135012668878323776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 9298276015816687157320) (lf 1597507) (lf 1597507)) (lf 139104127590573) (lf 3539301))) (node (node (node (lf 110512261177481) (lf 1116999920173121560) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702695) (lf 8264898035527627112476) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1112519962998456388) (lf 5839167571) (lf 5839167571)) (lf 2039929)) (node (node (lf 14429642887) (lf 1135014320561684532) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123072213014) (lf 9371954881531346681884) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8523620383) (lf 129753378816036) (lf 8523620383) (lf 8523620383)) (lf 3227913)) (node (node (lf 35736342749209) (lf 139654083887115) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953428125) (lf 9298276001523035996206) (lf 12953428125) (lf 12953428125)) (lf 16712081639) (lf 3375425)) (node (node (lf 6912548903) (lf 131956428898400) (lf 6912548903) (lf 6912548903)) (node (lf 8412670172896167502018) (lf 9372063005305799114848) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 140203907735783) (lf 3309935))))) (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 15503532199) (lf 1144039659342381156) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 9372081032898448162936) (lf 56630687899719) (lf 56630687899719)) (lf 9372026984762366017742)) (node (node (lf 7379454317793767399558) (lf 878296495806578716) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 105015240155279) (lf 9297915703657241051164) (lf 105015240155279) (lf 105015240155279)) (node (lf 8043744303020015894674) (lf 135805658841168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040053)) (node (node (lf 2214797321) (lf 1008913531397734458) (lf 2214797321) (lf 2214797321)) (node (lf 2023609) (lf 1117024659453181980) (lf 2023609) (lf 2023609)) (node (lf 12913288357932064948254) (lf 11811815472) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3244303)) (node (node (lf 10625756967207516225564) (lf 864774701003046936) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16980025501) (lf 9150422829054728552500) (lf 16980025501) (lf 16980025501)) (lf 16712081637) (lf 3227973))) (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 9150287705672744402968) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512069) (lf 16577052686) (lf 13490512069) (lf 13490512069)) (lf 2023669)) (node (node (lf 927837191354310790) (lf 1026927928028200990) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11215908654132681343016) (lf 9150368772665060474908) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134471) (lf 693629114774667272) (lf 14430134471) (lf 14430134471)) (lf 2072701)) (node (node (lf 10404224881745549475850) (lf 963880284506996808) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4362543129) (lf 9371756729744811786280) (lf 4362543129) (lf 4362543129)) (node (lf 15504023779) (lf 130857722298476) (lf 15504023779) (lf 15504023779)) (lf 3244315)) (node (node (lf 123705863938193) (lf 837756401773658142) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575611) (lf 1135039059975962682) (lf 12953575611) (lf 12953575611)) (lf 7449976939) (lf 3211601))) (node (node (node (lf 1105927) (lf 107214867136570) (lf 1105927) (lf 1105927)) (node (lf 128655344124076) (lf 8265006119719660945432) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794255) (lf 13289021510) (lf 1794255) (lf 1794255)) (lf 8121131109)) (node (node (lf 945853788618670227) (lf 1135014319756378152) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132503030800529) (lf 9150422815860589019164) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711852233) (lf 107761669537806) (lf 16711852233) (lf 16711852233)) (lf 140204511772910)) (node (node (lf 10738704538) (lf 1144030866671910996) (lf 10738704538) (lf 10738704538)) (node (lf 9150449853405299277976) (lf 9372080988917983051816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15369789605) (lf 891800692518862880) (lf 15369789605) (lf 15369789605)) (lf 3457321)) (node (node (lf 1859747) (lf 900815592649981998) (lf 1859747) (lf 1859747)) (node (lf 70922862534689) (lf 9372081002112122585152) (lf 70922862534689) (lf 70922862534689)) (lf 68726792429613) (lf 3162463))) (node (node (node (lf 1122313) (lf 878294296514854936) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 7822131141761518780444) (lf 1433647) (lf 1433647)) (node (lf 647183) (lf 1466496) (lf 647183) (lf 647183)) (lf 16443547861)) (node (node (lf 5838675991) (lf 1026927929101942830) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 8265096193911231774748) (lf 1482805) (lf 1482805)) (node (lf 8389402709) (lf 96767761055776) (lf 8389402709) (lf 8389402709)) (lf 14167680482238152835136)) (node (node (lf 105014166282383) (lf 131956697751652) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953542813) (lf 9298276000423524368428) (lf 12953542813) (lf 12953542813)) (lf 13208400242012120989734) (lf 3424567)) (node (node (lf 99517145063557) (lf 1144024266179592264) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 9298185950421209350228) (lf 1614019) (lf 1614019)) (lf 9298226494919463764140) (lf 3539303)))) (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 1135043455203901560) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093634) (lf 16577003528) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9372026984762097385646)) (node (node (lf 1171471) (lf 954870333855924252) (lf 1171471) (lf 1171471)) (node (lf 16040452263) (lf 8264916049926136627228) (lf 16040452263) (lf 16040452263)) (node (lf 5704933445) (lf 90169080578056) (lf 5704933445) (lf 5704933445)) (lf 8389615723)) (node (node (lf 88520954929289) (lf 1135014320964337722) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564839) (lf 9372062967922403770396) (lf 1564839) (lf 1564839)) (node (lf 794657) (lf 108864805060676) (lf 794657) (lf 794657)) (lf 3178773)) (node (node (lf 106113677910173) (lf 774704907478728732) (lf 106113677910173) (lf 106113677910173)) (node (lf 1135012671697354908) (lf 1080973873811882036) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 16711983273) (lf 3162439))) (node (node (node (lf 1597603) (lf 3309953) (lf 1597603) (lf 1597603)) (node (lf 97318121808009) (lf 9297870665461944008728) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512009) (lf 12013797408) (lf 13490512009) (lf 13490512009)) (lf 2007219)) (node (node (lf 97317584773257) (lf 1144021518340046878) (lf 97317584773257) (lf 97317584773257)) (node (lf 1369129474381414440) (lf 7822230220953321111580) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101255893) (lf 738665111048454152) (lf 15101255893) (lf 15101255893)) (lf 8389566573)) (node (node (lf 120409073901723) (lf 131954817695755) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639513) (lf 9371846801737359360040) (lf 8120639513) (lf 8120639513)) (node (lf 59930162520133) (lf 738668409583337486) (lf 59930162520133) (lf 59930162520133)) (lf 3178785)) (node (node (lf 123708011454617) (lf 1134993977180651550) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325103) (lf 9298113881832055013440) (lf 12819325103) (lf 12819325103)) (lf 8255299691) (lf 3342673))) (node (node (node (lf 4764852231) (lf 116561319952468) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416805) (lf 9371846792941266337816) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925339) (lf 1466448) (lf 1925339) (lf 1925339)) (lf 8389566549)) (node (node (lf 5704687635) (lf 900827139401121836) (lf 5704687635) (lf 5704687635)) (node (lf 8855234388183685070992) (lf 7896071240443822080028) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101141145) (lf 130851414065166) (lf 15101141145) (lf 15101141145)) (lf 70927023841401)) (node (node (lf 2214846491) (lf 1117010368419266646) (lf 2214846491) (lf 2214846491)) (node (lf 11585104751532957909018) (lf 9150449846254446313516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906676933) (lf 1062937481580478496) (lf 15906676933) (lf 15906676933)) (lf 3440943)) (node (node (lf 29140078370853) (lf 963872584503050298) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575601) (lf 1080987069293789256) (lf 12953575601) (lf 12953575601)) (lf 1639378441399468076) (lf 3318163))) (node (node (node (lf 9740205152082650513412) (lf 878304192119652376) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61027123601455) (lf 1080950782456741916) (lf 61027123601455) (lf 61027123601455)) (node (lf 16040714383) (lf 98417028759584) (lf 16040714383) (lf 16040714383)) (lf 1040503)) (node (node (lf 10671562903) (lf 1135014320159031342) (lf 10671562903) (lf 10671562903)) (node (lf 12416622757) (lf 9298113862040845713436) (lf 12416622757) (lf 12416622757)) (node (lf 191323345518676) (lf 129753110380576) (lf 191323345518676) (lf 191323345518676)) (lf 3260675)) (node (node (lf 720663361889681550) (lf 131956831969382) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 16980074677) (lf 9297969756748374245422) (lf 16980074677) (lf 16980074677)) (lf 16040911015) (lf 3227961)) (node (node (lf 8412526040113757855906) (lf 1008923973939626070) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 9150621006130030886998) (lf 1613893) (lf 1613893)) (lf 69826438324271) (lf 3244397)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 31339370061861) (lf 6420169582758764707864) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486466157489704943750) (lf 891787497708085256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194289)) (node (node (lf 87420906365063) (lf 1116999920441557020) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384938639) (lf 9371720694350722990108) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433477) (lf 9127460872) (lf 7852433477) (lf 7852433477)) (lf 16980599019)) (node (node (lf 10805780617) (lf 1008913531800387648) (lf 10805780617) (lf 10805780617)) (node (lf 2023591) (lf 9150395795362336374814) (lf 2023591) (lf 2023591)) (node (lf 8657838161) (lf 13154385988) (lf 8657838161) (lf 8657838161)) (lf 3326229)) (node (node (lf 123705863954585) (lf 963856091828633628) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564735) (lf 9298167918430513791028) (lf 1564735) (lf 1564735)) (lf 16711753897) (lf 3539273))) (node (node (node (lf 4630585349) (lf 107212988088350) (lf 4630585349) (lf 4630585349)) (node (lf 11342749833) (lf 8264952076524132401176) (lf 11342749833) (lf 11342749833)) (node (lf 1646729) (lf 12013830180) (lf 1646729) (lf 1646729)) (lf 2056403)) (node (node (lf 792721505079378056) (lf 900827139132686376) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 106114751783057) (lf 1080962877084827676) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711950551) (lf 891787498379329544) (lf 16711950551) (lf 16711950551)) (lf 139105000128748)) (node (node (lf 981886983818403986) (lf 1144024269602144328) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622745) (lf 9150593959243499175976) (lf 12416622745) (lf 12416622745)) (node (lf 59930162274341) (lf 738675006653104154) (lf 59930162274341) (lf 59930162274341)) (lf 3326241)) (node (node (lf 8265006124671624741008) (lf 963862688898400296) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114325167) (lf 9298167925027583557696) (lf 17114325167) (lf 17114325167)) (lf 16846266603) (lf 3473751))) (node (node (node (lf 11208302727) (lf 16107307019) (lf 11208302727) (lf 11208302727)) (node (lf 15906250925) (lf 1135039057694261272) (lf 15906250925) (lf 15906250925)) (node (lf 5436465223) (lf 15839158380) (lf 5436465223) (lf 5436465223)) (lf 7852433461)) (node (node (lf 5704491013) (lf 131954482970668) (lf 5704491013) (lf 5704491013)) (node (lf 434227) (lf 9298023790048298139676) (lf 434227) (lf 434227)) (node (lf 1008923978503880856) (lf 96767358402586) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023808577)) (node (node (lf 4228128799) (lf 1035951072684589152) (lf 4228128799) (lf 4228128799)) (node (lf 16845889723) (lf 9371846803936382615596) (lf 16845889723) (lf 16845889723)) (node (lf 15369543845) (lf 891809488611885104) (lf 15369543845) (lf 15369543845)) (lf 3211569)) (node (node (lf 88253503491431971867082756) (lf 1008911879311720512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953460897) (lf 9371981927318366765128) (lf 12953460897) (lf 12953460897)) (lf 139104396091597) (lf 3391845))) (node (node (node (lf 84122371432581) (lf 1008913529116033048) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142328850567662002214) (lf 6862945485923151052828) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184723389923400) (lf 1112496871911751728) (lf 184723389923400) (lf 184723389923400)) (lf 2089207)) (node (node (lf 14429642899) (lf 1026927929504596020) (lf 14429642899) (lf 14429642899)) (node (lf 466967) (lf 1080987066340999196) (lf 466967) (lf 466967)) (node (lf 1567320846488993820) (lf 107763145932836) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 3383707)) (node (node (lf 1318945) (lf 136355549569144) (lf 1318945) (lf 1318945)) (node (lf 12953493677) (lf 9150593962542034059310) (lf 12953493677) (lf 12953493677)) (lf 16175128805) (lf 3473723)) (node (node (lf 8412526040113757855876) (lf 1144031962760986710) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940565910645915652) (lf 1135039062526099552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13503584176538449985582) (lf 3211631)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 89462576903014139050622984) (lf 7822122132363240767512) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535120453641) (lf 135798813491208) (lf 44535120453641) (lf 44535120453641)) (lf 958563)) (node (node (lf 783713206245908614) (lf 878307491057238046) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 26941189365801) (lf 8264925057125391384604) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 8707502788712033533960) (lf 1761367) (lf 1761367)) (lf 17114816731)) (node (node (lf 1269787) (lf 1116999922857476160) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 1080987066475216926) (lf 3825639465) (lf 3825639465)) (node (lf 1843360) (lf 13288603718) (lf 1843360) (lf 1843360)) (lf 3490073)) (node (node (lf 88521223381137) (lf 131951865495580) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228341807) (lf 1135039059573309492) (lf 4228341807) (lf 4228341807)) (lf 1117019166727536808) (lf 3260747))) (node (node (node (lf 11074084997) (lf 95667175841838) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 8264979098121896673304) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679555) (lf 16577331248) (lf 1679555) (lf 1679555)) (lf 1728691)) (node (node (lf 221203) (lf 1008913530189774888) (lf 221203) (lf 221203)) (node (lf 132504104607917) (lf 7822257242551085383708) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711868569) (lf 84671925010446) (lf 16711868569) (lf 16711868569)) (lf 8658083903)) (node (node (lf 2214830107) (lf 1035944475614822484) (lf 2214830107) (lf 2214830107)) (node (lf 16711688377) (lf 1135039058768003112) (lf 16711688377) (lf 16711688377)) (node (lf 13134604253569890156580) (lf 7231862355198526914592) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3195173)) (node (node (lf 11208532131) (lf 954857688666898476) (lf 11208532131) (lf 11208532131)) (node (lf 70922862583857) (lf 1135039060378615872) (lf 70922862583857) (lf 70922862583857)) (lf 1958123) (lf 3244381))) (node (node (node (lf 13355835527) (lf 136352529252472) (lf 13355835527) (lf 13355835527)) (node (lf 11879686309) (lf 9372080980121890029592) (lf 11879686309) (lf 11879686309)) (node (lf 647239) (lf 15973376110) (lf 647239) (lf 647239)) (lf 16712114357)) (node (node (lf 10182981059645553131524) (lf 878307492130979886) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1482931) (lf 1080973872201269276) (lf 1482931) (lf 1482931)) (node (lf 1117015867118911640) (lf 129752707727386) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70926889394241)) (node (node (lf 88521357615255) (lf 1117015865977405536) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325083) (lf 9298167914032467279916) (lf 12819325083) (lf 12819325083)) (node (lf 9003074083391570215076) (lf 1071965570347958342) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473717)) (node (node (lf 88255274414894044227608580) (lf 1144019868133081152) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 565315) (lf 9372062992111659581512) (lf 565315) (lf 565315)) (lf 9298240007368016167116) (lf 3359079))) (node (node (node (lf 6198790635083801870468) (lf 1135014318682636312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819243183) (lf 8412471988117571960860) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 108863664291910) (lf 14430150867) (lf 14430150867)) (lf 1693423836756623476)) (node (node (lf 7895918115861830975622) (lf 1144021519816441908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515699) (lf 8486529180390187106332) (lf 1515699) (lf 1515699)) (node (lf 8523538463) (lf 130852890460196) (lf 8523538463) (lf 8523538463)) (lf 3260681)) (node (node (lf 53328528793625) (lf 139654084452478) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980123821) (lf 7379535397975390371892) (lf 16980123821) (lf 16980123821)) (lf 16175128777) (lf 3408193)) (node (node (lf 6912532515) (lf 1117015862554853472) (lf 6912532515) (lf 6912532515)) (node (lf 7822338331541218279556) (lf 9372081019704308629600) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507192058031) (lf 3342703))))) (node (node (node (node (node (lf 286725) (lf 3473779) (lf 286725) (lf 286725)) (node (lf 11745419399) (lf 136355549151352) (lf 11745419399) (lf 11745419399)) (node (lf 98530627489893313900199942) (lf 9127223304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9372026984762366017710)) (node (node (lf 7379454317793767399556) (lf 878300893853155356) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131404458762415) (lf 9371702679952213475356) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 78074452492296) (lf 1744981) (lf 1744981)) (lf 2039993)) (node (node (lf 3825410057) (lf 1026927929907249210) (lf 3825410057) (lf 3825410057)) (node (lf 1564851) (lf 1135039057962696732) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 129754184122416) (lf 1843297) (lf 1843297)) (lf 3260687)) (node (node (lf 10625756967207516225560) (lf 131951597060120) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 16979959965) (lf 9297996781644673400884) (lf 16979959965) (lf 16979959965)) (lf 16175112393) (lf 3260741))) (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 9297861658262689251352) (lf 11342766245) (lf 11342766245)) (node (lf 110514274869385) (lf 12013748250) (lf 110514274869385) (lf 110514274869385)) (lf 2056437)) (node (node (lf 88520417992841) (lf 131954482855966) (lf 88520417992841) (lf 88520417992841)) (node (lf 1369121227842879528) (lf 9297942725255005323292) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430134423) (lf 7231844327605877866504) (lf 14430134423) (lf 14430134423)) (lf 70926889607277)) (node (node (lf 10404224882845061103626) (lf 1008916280780783688) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8120705081) (lf 8265006128515753967656) (lf 8120705081) (lf 8120705081)) (node (lf 15772475619) (lf 15838740588) (lf 15772475619) (lf 15772475619)) (lf 3277083)) (node (node (lf 123708011454621) (lf 963857191340261406) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575599) (lf 8265042170506912530496) (lf 12953575599) (lf 12953575599)) (lf 7315742819) (lf 3244369))) (node (node (node (lf 1006706695) (lf 107215269789760) (lf 1006706695) (lf 1006706695)) (node (lf 128655344107682) (lf 9298023787849274884120) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925327) (lf 13288529990) (lf 1925327) (lf 1925327)) (lf 8121131093)) (node (node (lf 1946361875) (lf 1144021519011135528) (lf 1946361875) (lf 1946361875)) (node (lf 132504104607889) (lf 9297996768450533867548) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295834777) (lf 108861181181966) (lf 14295834777) (lf 14295834777)) (lf 1148555360443678910)) (node (node (lf 1302559) (lf 1008923977362178134) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 9297942734051098345516) (lf 1531963) (lf 1531963)) (node (lf 130307497681093) (lf 1071944679627030560) (lf 130307497681093) (lf 130307497681093)) (lf 3522857)) (node (node (lf 1351717) (lf 131953073455150) (lf 1351717) (lf 1351717)) (node (lf 70922862469153) (lf 9371900862525073948744) (lf 70922862469153) (lf 70922862469153)) (lf 1639378441399517284) (lf 3211615))) (node (node (node (lf 40134926082057) (lf 878296495538143256) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189316623) (lf 7895918118056491204636) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449731087) (lf 2023552) (lf 7449731087) (lf 7449731087)) (lf 16443547829)) (node (node (lf 5838725143) (lf 1035935128356700206) (lf 5838725143) (lf 5838725143)) (node (lf 3825639461) (lf 8412670146501176623132) (lf 3825639461) (lf 3825639461)) (node (lf 6510256157) (lf 107762877497376) (lf 6510256157) (lf 6510256157)) (lf 3162371)) (node (node (lf 87421577519247) (lf 1117018065000661092) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980123835) (lf 9372062976718496792620) (lf 16980123835) (lf 16980123835)) (lf 16040911075) (lf 3473719)) (node (node (lf 125906229469349) (lf 1008922874427998292) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 9298276022413756923988) (lf 1630403) (lf 1630403)) (lf 9298240007367613317292) (lf 3441003)))) (node (node (node (node (lf 286727) (lf 3408249) (lf 286727) (lf 286727)) (node (lf 26940786663461) (lf 1144050654458658936) (lf 26940786663461) (lf 26940786663461)) (node (lf 7896134315035445444742) (lf 882780298319126536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9372022478413690945710)) (node (node (lf 9961593097067773902854) (lf 1008913529384468508) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12819226767) (lf 1080958479038251036) (lf 12819226767) (lf 12819226767)) (node (lf 7852433477) (lf 96766150443016) (lf 7852433477) (lf 7852433477)) (lf 8389615675)) (node (node (lf 10805780631) (lf 900827140743299136) (lf 10805780631) (lf 10805780631)) (node (lf 1564823) (lf 9372080982320913285148) (lf 1564823) (lf 1564823)) (node (lf 8657838161) (lf 13153992772) (lf 8657838161) (lf 8657838161)) (lf 3195157)) (node (node (lf 123705863954589) (lf 783712106733486108) (lf 123705863954589) (lf 123705863954589)) (node (lf 1135012671697289372) (lf 9371846808334429126708) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 16712081609) (lf 3211591))) (node (node (node (lf 873787397950718084) (lf 13087408139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879653541) (lf 6862945483724127797272) (lf 11879653541) (lf 11879653541)) (node (lf 1646789) (lf 10738393120) (lf 1646789) (lf 1646789)) (lf 2056439)) (node (node (lf 87970662170760) (lf 878296496611885096) (lf 87970662170760) (lf 87970662170760)) (node (lf 106114751783085) (lf 8264952078723155656732) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711868629) (lf 792708306576998408) (lf 16711868629) (lf 16711868629)) (lf 14020102025499227619436)) (node (node (lf 837756402579759250) (lf 131954818703432) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 94300641436780481642561560) (lf 8265096200508301541416) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 59930162520101) (lf 882783597659455502) (lf 59930162520101) (lf 59930162520101)) (lf 3211553)) (node (node (lf 123708011454609) (lf 1144001176435408926) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819325087) (lf 9298122889031309770816) (lf 12819325087) (lf 12819325087)) (lf 13355992209000642732130) (lf 3359063))) (node (node (node (lf 4764917767) (lf 123158389719136) (lf 4764917767) (lf 4764917767)) (node (lf 164929965760548) (lf 1080987066072563736) (lf 164929965760548) (lf 164929965760548)) (node (lf 1053962173398220994) (lf 974928) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 8389566517)) (node (node (lf 3557007385) (lf 954870334929666092) (lf 3557007385) (lf 3557007385)) (node (lf 8855301943827497320592) (lf 8265006121918684200988) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711950489) (lf 9530507278) (lf 16711950489) (lf 16711950489)) (lf 70927023841377)) (node (node (lf 18144022421519) (lf 1135024766928781398) (lf 18144022421519) (lf 18144022421519)) (node (lf 1414197357163462682) (lf 9298023798844391161900) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 15906676901) (lf 7305793448880598712356) (lf 15906676901) (lf 15906676901)) (lf 3457327)) (node (node (lf 55528357437477) (lf 1008908580776837178) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575585) (lf 9298167929425630068808) (lf 12953575585) (lf 12953575585)) (lf 139104396091627) (lf 3342687))) (node (node (node (lf 9740205152083657170950) (lf 878307490654584856) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 61026184060943) (lf 9371657643955939688476) (lf 61026184060943) (lf 61026184060943)) (node (lf 130855776862350) (lf 882803944261713956) (lf 130855776862350) (lf 130855776862350)) (lf 974951)) (node (node (lf 10268893319) (lf 900827139937992756) (lf 10268893319) (lf 10268893319)) (node (lf 16443154597) (lf 8265105201110486532124) (lf 16443154597) (lf 16443154597)) (node (lf 191321466372124) (lf 130852622024736) (lf 191321466372124) (lf 191321466372124)) (lf 3326211)) (node (node (lf 855771900802187414) (lf 1117019164512288870) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12550774941) (lf 9150422825756193669166) (lf 12550774941) (lf 12550774941)) (lf 15503777959) (lf 3359035)) (node (node (lf 8412490009117514285188) (lf 131955757809750) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 9298185957018279116896) (lf 55531042054213) (lf 55531042054213)) (lf 69826438291503) (lf 3260781)))) (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 6641530511643681980440) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 891811141637423112) (lf 1646665) (lf 1646665)) (lf 16175177905)) (node (node (lf 96216999387271) (lf 1135014318951071772) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458745999) (lf 6641611578635998052380) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916741) (lf 129751499767816) (lf 14295916741) (lf 14295916741)) (lf 16980599003)) (node (node (lf 12416458905) (lf 1026927930309902400) (lf 12416458905) (lf 12416458905)) (node (lf 2023575) (lf 9297969747952281223198) (lf 2023575) (lf 2023575)) (node (lf 6510223393) (lf 13288210502) (lf 6510223393) (lf 6510223393)) (lf 3227927)) (node (node (lf 106113677910161) (lf 1008892088102420508) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592315) (lf 9150611980239078457396) (lf 4362592315) (lf 4362592315)) (lf 1117024664420122824) (lf 3162443))) (node (node (node (lf 303109) (lf 107213659177000) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 9297969744653746339864) (lf 12416589993) (lf 12416589993)) (node (lf 876623) (lf 11006828580) (lf 876623) (lf 876623)) (lf 2056371)) (node (node (lf 96767761850504) (lf 954870334661230632) (lf 96767761850504) (lf 96767761850504)) (node (lf 132504104607919) (lf 9150395794262824747036) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101255833) (lf 891787501600555016) (lf 15101255833) (lf 15101255833)) (lf 2089087)) (node (node (lf 981886983952621714) (lf 963886881576763476) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622837) (lf 9298167911833444024360) (lf 16711622837) (lf 16711622837)) (node (lf 13134604257418382426180) (lf 792718202181648410) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391779)) (node (node (lf 8265006124671490523280) (lf 1008898685172187176) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325151) (lf 9371954901322555981888) (lf 17114325151) (lf 17114325151)) (lf 1941739) (lf 3490135))) (node (node (node (lf 13355786375) (lf 16107307075) (lf 13355786375) (lf 13355786375)) (node (lf 1417381) (lf 1144046256949018648) (lf 1417381) (lf 1417381)) (node (lf 663631) (lf 15838666860) (lf 663631) (lf 663631)) (lf 16980582645)) (node (node (lf 5704687645) (lf 1116999921515298860) (lf 5704687645) (lf 5704687645)) (node (lf 483379) (lf 9371810766343270563868) (lf 483379) (lf 483379)) (node (lf 1117015867253227672) (lf 107762474844186) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023611969)) (node (node (lf 2080595983) (lf 131956428505099) (lf 2080595983) (lf 2080595983)) (node (lf 1532059) (lf 8265096202707324796972) (lf 1532059) (lf 1532059)) (node (lf 134706081079493) (lf 891820486949388356) (lf 134706081079493) (lf 134706081079493)) (lf 3309873)) (node (node (lf 88255274414894044227608610) (lf 131954281414720) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115288670369) (lf 1135039060915486792) (lf 106115288670369) (lf 106115288670369)) (lf 139104396091565) (lf 3424613))) (node (node (node (lf 92919001391241) (lf 1026927927625547800) (lf 92919001391241) (lf 92919001391241)) (node (lf 91277957943850287122137102) (lf 7084306414808068325404) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 184724396580942) (lf 1112497972765573188) (lf 184724396580942) (lf 184724396580942)) (lf 2023655)) (node (node (lf 10671546503) (lf 131954483036212) (lf 10671546503) (lf 10671546503)) (node (lf 516119) (lf 9150593952646429409308) (lf 516119) (lf 516119)) (node (lf 8523620439) (lf 108862657576996) (lf 8523620439) (lf 8523620439)) (lf 3178761)) (node (node (lf 18144022470681) (lf 138554572243011) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953493661) (lf 9298167915131978907694) (lf 12953493661) (lf 12953493661)) (lf 16711999717) (lf 3522875)) (node (node (lf 1368103) (lf 1026943870007279712) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1144046261780856928) (lf 125908377247941) (lf 125908377247941)) (lf 13503584176538181550126) (lf 3260783)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218145828) (lf 8264843990133075312664) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535120437257) (lf 9529876494) (lf 44535120437257) (lf 44535120437257)) (lf 1007667)) (node (node (lf 927828394321764486) (lf 954870333990141982) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416622125) (lf 8412499009715336232988) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839151175) (lf 8781289765007005958152) (lf 5839151175) (lf 5839151175)) (lf 17114816699)) (node (node (lf 32437673631771) (lf 1135014321366990912) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639449) (lf 9371720700947792756776) (lf 3825639449) (lf 3825639449)) (node (lf 6913040483) (lf 15838576720) (lf 6913040483) (lf 6913040483)) (lf 3522841)) (node (node (lf 106113677893785) (lf 1116978479159509020) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341791) (lf 9298276004821570879540) (lf 4228341791) (lf 4228341791)) (lf 1117024664419893416) (lf 3293515))) (node (node (node (lf 13221568645) (lf 107214061830190) (lf 13221568645) (lf 13221568645)) (node (lf 12550791341) (lf 8412553050711841521688) (lf 12550791341) (lf 12550791341)) (node (lf 1794253) (lf 13154803780) (lf 1794253) (lf 1794253)) (lf 9224480056518695862450)) (node (node (lf 10403111059) (lf 1026927928699289640) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 8264979100320919928860) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101239497) (lf 87970459942926) (lf 15101239497) (lf 15101239497)) (lf 8523833455)) (node (node (lf 237595) (lf 131955624009812) (lf 237595) (lf 237595)) (node (lf 12416524441) (lf 1144046258022760488) (lf 12416524441) (lf 12416524441)) (node (lf 13134604257418382180388) (lf 792721500716531744) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3309861)) (node (node (lf 1351843) (lf 1008900884195442732) (lf 1351843) (lf 1351843)) (node (lf 70922862583841) (lf 1144046259633373248) (lf 70922862583841) (lf 70922862583841)) (lf 1925347) (lf 3277149))) (node (node (node (lf 13355901063) (lf 138551552508028) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577765) (lf 6641539521041959993372) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 15972884590) (lf 7449731143) (lf 7449731143)) (lf 16980549861)) (node (node (lf 10182981059645553180676) (lf 900827139535339566) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1532083) (lf 9150485866255372320796) (lf 1532083) (lf 1532083)) (node (lf 14698569883) (lf 130852219371546) (lf 14698569883) (lf 14698569883)) (lf 70926620958785)) (node (node (lf 88521357615247) (lf 1135030264486920288) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 9371954890327439704108) (lf 16845856923) (lf 16845856923)) (node (lf 1892455) (lf 108860241739846) (lf 1892455) (lf 1892455)) (lf 3522869)) (node (node (lf 99517145063587) (lf 1008916277358231624) (lf 99517145063587) (lf 99517145063587)) (node (lf 581699) (lf 9372081006510169096264) (lf 581699) (lf 581699)) (lf 9298240007368016167084) (lf 3408231))) (node (node (node (lf 7379382255801213173892) (lf 1144021517937393688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702671) (lf 8486258964412544385052) (lf 11879702671) (lf 11879702671)) (node (lf 14698586323) (lf 135802974240838) (lf 14698586323) (lf 14698586323)) (lf 13872528070710259515448)) (node (node (lf 1253401) (lf 878307492936286266) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 9150611967044938924060) (lf 1564857) (lf 1564857)) (node (lf 1576329145255379022) (lf 11006902308) (lf 1576329145255379022) (lf 1576329145255379022)) (lf 3326217)) (node (node (lf 53330676293657) (lf 1135043458626453624) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980123805) (lf 7822257255745224917044) (lf 16980123805) (lf 16980123805)) (lf 16175128745) (lf 3547567)) (node (node (lf 6912598055) (lf 1135030261064368224) (lf 6912598055) (lf 6912598055)) (node (lf 8412634141899923931268) (lf 1135043461646352504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140203907735759) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3539315) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 138554572406908) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 12013600776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8855513644349823500462)) (node (node (lf 122891) (lf 878307490923020316) (lf 122891) (lf 122891)) (node (lf 131403519221903) (lf 6420241642551826022428) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933445) (lf 84671522357256) (lf 5704933445) (lf 5704933445)) (lf 2056315)) (node (node (lf 31338296188937) (lf 131954483085370) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466535) (lf 1144046257217454108) (lf 1466535) (lf 1466535)) (node (lf 794705) (lf 130853695766576) (lf 794705) (lf 794705)) (lf 3293455)) (node (node (lf 10625756967207516209176) (lf 711654512695427100) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 864793395117523100) (lf 9298023803242437673012) (lf 864793395117523100) (lf 864793395117523100)) (lf 16175112361) (lf 3293509))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 6862900447727854010392) (lf 11879653543) (lf 11879653543)) (node (lf 1646791) (lf 16577151002) (lf 1646791) (lf 1646791)) (lf 2007267)) (node (node (lf 97316511015049) (lf 1116999920575774750) (lf 97316511015049) (lf 97316511015049)) (node (lf 1369129474381430828) (lf 9371729701549977747484) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430036119) (lf 7305631303900850290696) (lf 14430036119) (lf 14430036119)) (lf 8389615725)) (node (node (lf 102815008792731) (lf 1026930679290298440) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 9298023796645367906344) (lf 3825541145) (lf 3825541145)) (node (lf 8634112179769926238370) (lf 15972958318) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293467)) (node (node (lf 106113677861009) (lf 1008893187614048286) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575583) (lf 9298059838636526469184) (lf 12953575583) (lf 12953575583)) (lf 8255283307) (lf 3260753))) (node (node (node (lf 4764803079) (lf 109960827043851) (lf 4764803079) (lf 4764803079)) (node (lf 128655344124066) (lf 9371810764144247308312) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794243) (lf 16577511494) (lf 1794243) (lf 1794243)) (lf 8121131061)) (node (node (lf 5704458259) (lf 878300894926897196) (lf 5704458259) (lf 5704458259)) (node (lf 7084346957107568115856) (lf 7379562406379015110684) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711852185) (lf 9530114062) (lf 16711852185) (lf 16711852185)) (lf 140204511772862)) (node (node (lf 18144022454287) (lf 1026938375871692886) (lf 18144022454287) (lf 18144022454287)) (node (lf 1414164371814629402) (lf 1080962878158569516) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 125909316706469) (lf 87969520812064) (lf 125909316706469) (lf 125909316706469)) (lf 3440941)) (node (node (lf 55528088969251) (lf 131953476108340) (lf 55528088969251) (lf 55528088969251)) (node (lf 11806208975238511067168) (lf 9371909869724328706120) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1639370194860933164) (lf 3277151))) (node (node (node (lf 9740061028098481635332) (lf 878297595049787416) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026184060967) (lf 8264852999531353325596) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040714439) (lf 882803943993278496) (lf 16040714439) (lf 16040714439)) (lf 16443416757)) (node (node (lf 84023517438318590189256710) (lf 131954482987054) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64325255864357) (lf 1080980469271134236) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389402653) (lf 108862389141536) (lf 8389402653) (lf 8389402653)) (lf 3195139)) (node (node (lf 105014032031887) (lf 1135032463510175844) (lf 105014032031887) (lf 105014032031887)) (node (lf 12550840493) (lf 9372080991117006307372) (lf 12550840493) (lf 12550840493)) (lf 15504007367) (lf 3506487)) (node (node (lf 125906229436549) (lf 131955623592020) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 1080987070233313366) (lf 1728707) (lf 1728707)) (lf 1957999) (lf 3178861)))) (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 22542605918217) (lf 1144052853481914492) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 882803942382665736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175194349)) (node (node (lf 9961593105863866925062) (lf 1026927927893983260) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16040583343) (lf 9150359765465805717532) (lf 16040583343) (lf 16040583343)) (node (lf 696389) (lf 107761266884616) (lf 696389) (lf 696389)) (lf 8523833403)) (node (node (lf 10268893321) (lf 954870336271843392) (lf 10268893321) (lf 10268893321)) (node (lf 2023615) (lf 6862999530218191224862) (lf 2023615) (lf 2023615)) (node (lf 6510223393) (lf 129755526299716) (lf 6510223393) (lf 6510223393)) (lf 3227925)) (node (node (lf 88521357598865) (lf 837755302262030364) (lf 88521357598865) (lf 88521357598865)) (node (lf 1135009372759752860) (lf 8265096207105371308084) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 16712081577) (lf 3227975))) (node (node (node (lf 73733) (lf 107212585435160) (lf 73733) (lf 73733)) (node (lf 101716168319113) (lf 1080958478769815576) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490495625) (lf 16577200160) (lf 13490495625) (lf 13490495625)) (lf 2023635)) (node (node (lf 96766755192968) (lf 878300894658461736) (lf 96766755192968) (lf 96766755192968)) (node (lf 106114751783081) (lf 8412526031313100505116) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150809) (lf 882780299124572168) (lf 14430150809) (lf 14430150809)) (lf 16980599021)) (node (node (lf 981871590655615122) (lf 1117002671837872200) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526453) (lf 9298113868637915480104) (lf 12953526453) (lf 12953526453)) (node (lf 64328745918533) (lf 8707754993589701623822) (lf 64328745918533) (lf 64328745918533)) (lf 3244321)) (node (node (lf 7084274890716363292816) (lf 774711504548495400) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114325179) (lf 1080987068756918336) (lf 17114325179) (lf 17114325179)) (lf 16040960235) (lf 3408215))) (node (node (node (lf 9597689991) (lf 125357412974692) (lf 9597689991) (lf 9597689991)) (node (lf 11879686309) (lf 9298167903037351002136) (lf 11879686309) (lf 11879686309)) (node (lf 15906480325) (lf 2023504) (lf 15906480325) (lf 15906480325)) (lf 7852564565)) (node (node (lf 5704491033) (lf 1008913530458210348) (lf 5704491033) (lf 5704491033)) (node (lf 8855301943827497287824) (lf 1080969474154692636) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711753881) (lf 87971265249306) (lf 16711753881) (lf 16711753881)) (lf 70927023841345)) (node (node (lf 2214846487) (lf 1144031966183538774) (lf 2214846487) (lf 2214846487)) (node (lf 1564859) (lf 9371810775139363586092) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 882795692287361060) (lf 16443547845) (lf 16443547845)) (lf 3522863)) (node (node (lf 55528894308389) (lf 131953878761530) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 9371954905720602493000) (lf 106115691323553) (lf 106115691323553)) (lf 139104396091621) (lf 3514795))) (node (node (node (lf 9740205152083657170948) (lf 900827138058944536) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61026049777679) (lf 6420223628153316507676) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791076936) (lf 1112496871106445348) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 974935)) (node (node (lf 14429659287) (lf 954870335466537012) (lf 14429659287) (lf 14429659287)) (node (lf 1098979476296319140) (lf 9371909845535072895004) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 191323345518620) (lf 10738466848) (lf 191323345518620) (lf 191323345518620)) (lf 3514795)) (node (node (lf 855771900802187406) (lf 1135033563021803622) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 16980074669) (lf 9371846805035894243374) (lf 16980074669) (lf 16980074669)) (lf 131407143297191) (lf 3391803)) (node (node (lf 8412526037914533249156) (lf 1117010364996714582) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953868501719538221060) (lf 9298194964217533874272) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13503584176538450182222) (lf 3309933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 6862891440528599253016) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 1112497968739041288) (lf 44535120453701) (lf 44535120453701)) (lf 132507124990128)) (node (node (lf 96217938927759) (lf 1144021518205829148) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 6862972507520915324956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443416773) (lf 130851011411976) (lf 16443416773) (lf 16443416773)) (lf 16980598971)) (node (node (lf 12416393353) (lf 1035935129564659776) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 9371846796239801221150) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838113) (lf 129755660517446) (lf 8657838113) (lf 8657838113)) (lf 3375385)) (node (node (lf 123705863954577) (lf 1026906486611935260) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592303) (lf 9298185932829023305780) (lf 4362592303) (lf 4362592303)) (lf 1117024664420122792) (lf 3195211))) (node (node (node (lf 565253) (lf 107213927612460) (lf 565253) (lf 565253)) (node (lf 11879653513) (lf 7822257240352062128152) (lf 11879653513) (lf 11879653513)) (node (lf 1486246156383567882) (lf 16577232932) (lf 1486246156383567882) (lf 1486246156383567882)) (lf 1859795)) (node (node (lf 1204243) (lf 963877533915988008) (lf 1204243) (lf 1204243)) (node (lf 132503030849681) (lf 7084387479601361141788) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711868617) (lf 1062924286098538504) (lf 16711868617) (lf 16711868617)) (lf 8658083951)) (node (node (lf 1286173) (lf 1008922877850550356) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 9371954888128416448552) (lf 12953526441) (lf 12953526441)) (node (lf 13134604257418382426148) (lf 882790194729222170) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457315)) (node (node (lf 1335331) (lf 131952670801960) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 9298194946625347829824) (lf 1581121) (lf 1581121)) (lf 16040943843) (lf 3178845))) (node (node (node (lf 10134610055) (lf 16107724944) (lf 10134610055) (lf 10134610055)) (node (lf 15906218149) (lf 9298275989428408090648) (lf 15906218149) (lf 15906218149)) (node (lf 7449747535) (lf 16577822828) (lf 7449747535) (lf 7449747535)) (lf 16712114405)) (node (node (lf 10182836931263069306884) (lf 1135014320024813612) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 417827) (lf 8265042150715703230492) (lf 417827) (lf 417827)) (node (lf 1117010369560772760) (lf 108861986488346) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70926889590881)) (node (node (lf 2080563215) (lf 131956428505155) (lf 2080563215) (lf 2080563215)) (node (lf 2056379) (lf 9298113870836938735660) (lf 2056379) (lf 2056379)) (node (lf 130307497435301) (lf 1071964470836330564) (lf 130307497435301) (lf 130307497435301)) (lf 3326257)) (node (node (lf 88255274378863047984037892) (lf 1116998270368809024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 869299194036617376) (lf 1144046260170244168) (lf 869299194036617376) (lf 869299194036617376)) (lf 132507057627309) (lf 3457381))) (node (node (node (lf 110511187435657) (lf 131954482806808) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142328850567594819598) (lf 7822176177757792567324) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 184724396580936) (lf 107764152664132) (lf 184724396580936) (lf 184724396580936)) (lf 2023639)) (node (node (lf 14429708439) (lf 1116999922052169780) (lf 14429708439) (lf 14429708439)) (node (lf 319511) (lf 9298167905236374257692) (lf 319511) (lf 319511)) (node (lf 6510272543) (lf 11006509092) (lf 6510272543) (lf 6510272543)) (lf 3211529)) (node (node (lf 35736342749213) (lf 138554572824700) (lf 35736342749213) (lf 35736342749213)) (node (lf 16980123829) (lf 9150611976940543574062) (lf 16980123829) (lf 16980123829)) (lf 15504023721) (lf 3350935)) (node (node (lf 3154452519) (lf 1035951069262037088) (lf 3154452519) (lf 3154452519)) (node (lf 125908377182341) (lf 9298276029010826690656) (lf 125908377182341) (lf 125908377182341)) (lf 140203907735787) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 10920724715757726105608) (lf 8486204919017992585240) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1477224663142137864) (lf 12013649934) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 679987)) (node (node (lf 927837190414786694) (lf 963877533244899358) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 35737416622121) (lf 8486285986010308657180) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839052823) (lf 639585922467348488) (lf 5839052823) (lf 5839052823)) (lf 16846250171)) (node (node (lf 10404098780955983101962) (lf 1144021520621748288) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8120639541) (lf 6862999535715749363752) (lf 8120639541) (lf 8120639541)) (node (lf 7181492323) (lf 15972810832) (lf 7181492323) (lf 7181492323)) (lf 3162395)) (node (node (lf 123705863938201) (lf 1134992877669023772) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341883) (lf 1080987068354265146) (lf 8523341883) (lf 8523341883)) (lf 1117024664285675688) (lf 3342667))) (node (node (node (lf 13221798021) (lf 107214464483380) (lf 13221798021) (lf 13221798021)) (node (lf 102266259734690) (lf 9150422813661565763608) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925325) (lf 16577495108) (lf 1925325) (lf 1925325)) (lf 2007157)) (node (node (lf 14161207443) (lf 131954482937896) (lf 14161207443) (lf 14161207443)) (node (lf 106114751733905) (lf 8412553052910864777244) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711950549) (lf 90169483231246) (lf 16711950549) (lf 16711950549)) (lf 115457138711704186634747966)) (node (node (lf 270365) (lf 1117009268907638868) (lf 270365) (lf 270365)) (node (lf 16711622825) (lf 9298275998224501112872) (lf 16711622825) (lf 16711622825)) (node (lf 15906676963) (lf 8707655924293503942688) (lf 15906676963) (lf 15906676963)) (lf 3375401)) (node (node (lf 15235063971) (lf 131952939237420) (lf 15235063971) (lf 15235063971)) (node (lf 35737953509409) (lf 9298276011418640646208) (lf 35737953509409) (lf 35737953509409)) (lf 2056427) (lf 3293533))) (node (node (node (lf 13356032135) (lf 139651064135806) (lf 13356032135) (lf 13356032135)) (node (lf 15906250925) (lf 6862900449926877265948) (lf 15906250925) (lf 15906250925)) (node (lf 5302181903) (lf 16577839214) (lf 5302181903) (lf 5302181903)) (lf 16980549845)) (node (node (lf 1237015) (lf 954870335063883822) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 9298059818845317169180) (lf 1466531) (lf 1466531)) (node (lf 16846119067) (lf 10335813658) (lf 16846119067) (lf 16846119067)) (lf 14167680482238421467232)) (node (node (lf 105014166282395) (lf 1144037463741677664) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953542837) (lf 1135039059036438572) (lf 12953542837) (lf 12953542837)) (node (lf 13208400242012121219110) (lf 1071986461069115472) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359031)) (node (node (lf 125906229436579) (lf 131954818285640) (lf 125906229436579) (lf 125906229436579)) (node (lf 680003) (lf 8412724220483030745172) (lf 680003) (lf 680003)) (lf 8855504637150434525356) (lf 3424615))) (node (node (node (lf 7379454313395251101828) (lf 878288799225069596) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040468655) (lf 1080956280014962716) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 130849266335795) (lf 14295916691) (lf 14295916691)) (lf 1693419988264583224)) (node (node (lf 2214797335) (lf 900827140340645946) (lf 2214797335) (lf 2214797335)) (node (lf 1515687) (lf 9298185919634883772444) (lf 1515687) (lf 1515687)) (node (lf 1576312651909808158) (lf 107763951239216) (lf 1576312651909808158) (lf 1576312651909808158)) (lf 3162383)) (node (node (lf 10625612834976808796184) (lf 1144050657881211000) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12148121757) (lf 8264979113515059462196) (lf 12148121757) (lf 12148121757)) (lf 16711999689) (lf 3178821)) (node (node (lf 11342766243) (lf 1144037460319125600) (lf 11342766243) (lf 11342766243)) (node (lf 8412670170696942895236) (lf 1144050660901109880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203907735727) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p27249 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f4a3b7c8210edd1e763e5882a8f371fdc414432d90120cb2073c80901cd1ba640486e88f1f20243c7476190321d82372c8190dc91e6640c87f08f2f20643e14621900e18823cac8030c411dae40286208b5b1f942d644378f3610da3b3c799086d1d963cb84368ec71e7421b47618f2a10da196c76b06590be63b382f88e731d9417c47378ec60be239ac76105f106e639b81b88e2b1ce40dc46eb8e6a06e2073c71501cd005e37580168dcf1b9c00b46ed8dda005a374c6e9002d1b9637280169b07117c0438d829d3700f41fe4df387c637ca6d7c6731b5d37de1f18df69b4319cc6d0441387ca104a205c3e508151b1633986c489070f9c24143fb87c60fea364c6730d91030e17080c29ad719d46b545718cea15c26b4c6511ad110461f28410881b0f94206452787d2149a1fcc3e307f10ffe1f183fe87fb0f8c1fe4d8788ce361a254c677095139d62358e749b57095c6d54beb8cd22faa74cc0a904fa057405084451b513a5e0548d9180b611a46c84e958fea1f1e3fb87c69d27093c6d446f78f021bda748c24f03d93a3e11681ec9d1b119c2264e19807638623fcc7cb0ff13a2e2a0854f0c793a2635b85f29d0f11ac14386069c2f11ac70b4e85815639e62198e789d07014402983169d03168c2f9474b85f21d8c408874b04e536c66d8821c9cff367c2e346fd8eee1bf273ec41b08e539ee28684749cf3044c042c2370107020c00c80849cef16ec13f824083e708c418b41eb83e600740f54e7580b20a4c04f4e7382ca0c5a738c239062d1da617c877d0ed11c8640d87209c7716f471d4dc9862e016414480a28f7313bc0c38dc90f71148e2cf859d0a4615c2737c03b046607ca736c3e3007e0ff2735c10300d139a6489891f0da2246a3dec7bd0fee1e12733c5ff1c55399634d8d72967f2cfc59a86d11685398e14683169cc30a446b74e5f93b6274c36889d69cbb145c277471f852216ec120470b8e3e036440c870a9cb716fc31e4e59837a09123efc8110fbd395e2dd82428eaf1ddc3ab4e5588f618f2729c5bb1c29200640086209ca3008c0f64e45852216ec72247e989da1c3671787a280df1fa440d87a280db206c386400180de0004036470f90121c3a727c0371a15393638f88190efd1ec640887b09c9716fc2de863c9c930a4471647338eee1cca723c5b90b6e18f2722c2470046028a721c345048d39061f1803d085e0ff271fc023048d38f6014844c9c77070c123487f90fe06544434e3987d218f271bc1bd047d38d628484ee9c6712142784e318046027a398c7f70e6138be40d87b89c5b16ec3044e2b8b76091c015844c9c5316ec2264e278142028c712c04f0169388e14885bb1b51388602780a50139387e2dd82469c3b1d543d44e1b887e0a240e082409c3306f40164e17850e027a392c7f70e4938560de82469c2700f40404e1180aa10942074e0f8c7a0d5c3504e0d84aa06f40f64e0b8fde1efa704c2e105be00b2703cdfb1add3816088807c9c0715a4211840e9c030a4404f47558f961d526ffc15d025d37f63e084ec9bf705840b183169ac707e46b14df98a2a11da3f7c7cb0fdd37de01f83fe8d8719cc3614df58bfa17dc2264dc58ce60ebc6e24df3807a10bc1ff46ff8dfe206437a479f8f3e10da6f8c7810f451be640486f89bdf206c3f44ded8b1e13621a5c2d5023a0d2a6f5c2d5069537a60aa811e9bcf0c341eb478190361e026f2c78f10121c0a6f1c7c310321e82412c66d1ac51db6412876c9bc31dec1e3453f8a7e18f26efc0e508f21282363c6730d8e0c342544ddd822601f26edc65d0b9e1aca6eac3a707ad3736334831f1b991eb61d986068ebb37543d646f18de21d726ecc6730d221b0a6ebcce719ca105c674475f85f219fc3af8dd5904a202a6e9c3290cd2374a3a1c7fd0e85203e408880e9ba7088433f8dd18e861ff44094dcf865219a416986470396373633f82e902df1d64406416b82d60c340b74dcb827a333a6e4c81b0e59371e31886b28fff0ea41eb46f38de61ffc310475990421d626e2c69d0d8d370e379875f05f11f6e41287da9b130be46c487168e330c9c11081090e861ff438c4dc18cca0bba3bcc779078d36fe33983b30d8e1b2431a8281062d36f62198dbb8226020260ac41718291c6e0f4855a8ddf1bbc38d4db985ba19cc34e863c85df0b6c1774db7873636d634683489b67073410e4db18fb6209439f4daf8d221b126d6cc93191e105c6484dab8b6a36a60de82409b4f06ec10447118fee1c426d2c2f91b121de26d1cbb917fa1b3c5ff4da187521b1a6cfc7eb0f0720243c1440f87ca103a3a6c7fd0e9935c604e809f00fe01f407b83b1067a35c26cec27f0c0d366e3fb87bc9b330f6c299803907e11cf63c387cb0e790d461a8815f0259365e136808e9b2b00e410a84191b27011c035408f810e023a6c8c27d013d363e011801d1b1b08dc03f4d8b86720f5a3c5c8190f153626412875e9b0f00ac0118569081d361608181809b07012c0474d81846601fa6bfc3b51afb1a446b94d7b90321bfa085c10b062d35e640c871e9aef1c8440d87009aeb0e541a4c2d5069135ce33986c69ae319d410183169adf11ac0514d6d8ce618046b5c2070ae135a618c8d6785a607441744d65846a089c18b4beb8cda19bc5f54b6d872a0e5c5b64d638a3a157a33dc6690cf5) (q (ReplayFast.packedGroup 6 0x3f3601382449f97011c2024fc99be20fba7e3c35502653f160fc821e9f87160c0f645e58c8619ea2eec5dd087e179234ac6930d2a11327e0c29502c602827dfc42b00aa3ba27dec41708e13eee2dd8e929f731a443594fb78c8e19fa7dac05b08d2027a7d9c055081a12d403e4daf876617fc6d74fb18bf21b227d7c46f1bc613f27d6c4351f571e942394fa988b211cc7c6808e9f4f021c0aa879f01193a3e01f81bd0aa63a3a7d2c78f10013e8e35b8bf49f43144c2374f9f8b421a8c2f04f9d8ec21f9c2e44f9b8e861d6a7cbc21d1f2e14da1eac61307a93e6622585de9f2f1f0c3a04f95805e39aa7c9cf8708e13e4608a810d062d3e3e6cd84ea9e1717942ef86931e153e3638487aa9f171d843d04f898a2a11c27c3c6fd0f551e3e3c787a49f0b1c342794ed581763b527c1c46302a202423bac7750fc53e0601080808f3f1c243cf4f7f8b763c0a7b2cd7b1ec90036006806a8e7b1cf40eb4f7d807214cc1f94f7b8096117c0464f79894e10327bbc76d06913dd621980829dcf10c47734f7384da0242401c46900aa103c401840c9b2f11946cb4f71891e3b1c3de8f4a9edf1aa428b84f29edb0c7c33e4f6b822e398a388c7850f121c4437e8f679ece0362798c037008e10647984f69884e3ba27b3c00b00d11bc637882e89ecb051470142cf876e0b3a798ce6b0def1bdc763c0371d8d15560a8850b1e6115162a285550c793d8e7a58f1f0e121f027b0c5f10ff21c1a7afc4610be13d762998f229eb7123c7a54f49807a0f8c2278e9b07f615142d98f49022139c61148e709eb3045c08783169e7b10cc027807d00fe045c08782291cc60c5c0b3809a9d473cf42858d791d453d5e23087609eab0fb448a4f538c2e167a7a8c0bb1e793d3e0a28e6301453d361498295062d398e1448e629e97142c2764f4989be11327a3c1df00593d162a98df69e87168c2f84f418eea188279fc2fd02d93cf60a5811e9e770a547134f3980ae016418b4e7382ce39ca792cd7b1e493cde01181ee9e6b370c39f82209e6718242b9860c9e633c7c0c08f2f8e621c12796c54b07f13cae02f83169e5335ec78fc4631e3d3c9e2da82530c2a177a792c04b08be3c7a791c5a30b8d3a460de8e909e43168c2e24f1f82a2023205bc0b702693c7602280689e3714242754f198ad2166278bc1c30a4d021605580849d8b00ec7624f1588c605540484f139b861c5c0844f11814a11ac73a8dfb1c413c3e052804f1e1b11ac7004f0b8b6218f2784c1cb14ed3c1e20382630aba181a782c6a309d516ce2d985b102213c0e14882469e031d943e24eff87c6113c2264efd89be0d740994efb84a6177a2abc44f0aad38662d784670c1e3862775c4631dd506fe0df85670a4d3be601381ec8aaf155c7364ecb9af63b2c6c14de5880e37946c14ef784ae07b277ac5b504a60902779c15d01453bc626e863c87ab02a46e682871cea058c0b08dfb1aca0f541674eef852236aa776c7dd0f8614da775c15501193ba6233881a9d9f095c0de82331d9d3b9e227854b1d353b262da82531d913b0e01e8ec29dcb027c0c480a29dc70ebc34e86c48a7f152429f476b8a6e1f5c3b54ee1887211142ef4edf813a015c18b4edd8d4613c2750c4651d413b6e05d8ed98e021c843f24ed78b5e183c2ef4ed58f3e1ca408f4111892a125c31e410b8222042a769c4151bb93b460e683f09d9f00ec766c54d03d93b2e1318daa9d93113c30a854b0bbd3b1e24783ee9d733ae407a4ec5846601ea6cfc0371b3d3b0e212805500f903d605d813d023d03c618b80f101ea00b2760c7251d7f1c140464ebd84160b3a75dc6a90b953ae67268e9c9d6f37143064eb58ad2102a759c3fd07f6125433185410c793ac60478eaf8e0e1d541524ead886201f2755c05500593aa635485c89d4f12bc2064e43836e390a752c41907dd1bbe37781089d471edc2764d9f8b8e367c74e4ea1808a365a6efc1bf1bbd3a7e234805b1b4b098c05148278eea209a2acc01d0481151e2a385590c790f266d283c89d3b123c1f940159af2005408f4e999af2048c00ac0150ec139f605d81229c9310c40414e4588ce38662b486069c0701140464de988ce10326efc5430aca149a6e6c0a9050e11ac0504d7188d2016c05142098ad608226b1cdc50ad2183239cc233010106e60dc8738905709b46c1482982aa1f94410c00b0119207e213840e903715a4207481980b61df2408c46900b60272404cd7b011d201e02a83e51c3120162358e449007013c6b8480188a639f23fec6471b991fde1278e988fe319bc6ef47e5811237a23eac66d1ac5158633685608ac719b42b1455f8cda157a1f7c3db07dd0fce1ed83f287e30f6c1f8434785aa0d1a340c6690d0119f6334867c8cff19a433f44a18cde128235fc66b0d7d10261ee8408869b0b541a6412581120492091c089024504860448120880f0f74203411f8112047a048c08701210ba616982e8811b021c046440587ba10123e7c46b1c911df62338e028e2b1df438a47758efa1dd23a7c77d0e9d1d163be87448e3b1df438e479590221e5239bc8110e6d1dde40887d48ddb1ddc37647298eee1ca2389c7770e251c263bb87088ecb206c3b246e790361b9a39dc81b0e751ed63e787b483731ff40dc47d78ffa1f5a3e9c82110011bae41086ea8f97208440f47c39042) (ReplayFast.packedGroup 6 0x123c7ea8ec69c9b3b1c72680f49df716d477d4ca7883a105c65351318cea104a886c439221944be22e8fcaa25b37c46fc512b88aa1d82894c6152061449e2da827d048544962da827d2079448e16d82dd071d448620b84729ff7105c7fd511f828a1ad42804ef189be3bc2827c50f209d43fe2da90fea23b009c096511b887a112c2f15119894618f288bc01f005607a288ac439088a178a76fcdfb1dbd444e33b80f7062d049e1c48127072144466e287cea1bb1e643d04e8988c23a222f5d0dd07e110d621a85ea8e7b00e439e4fa788c63e9a759c42d1d653ae601b8eb89d33022474c401581120052863cdd9218d40be817816a9fa7114c7e94fb388523eca7d0c4571f413a8e09d8ea282df0c7c0b750e78c8619fa38ac2d70e291bae16b86ea9d3b00dc74e47fd85a61ff281cc25921cd3f8e22f8fe2a013095481c45bd8b7a4022747c24f1d1d3ede18f8fb69f8311ac7e0510f827a39f273fce7f07e140ee2da903a9e2f16f478b50038666400a6efc5b71bbd443622285e0a2171fcc2f951098c7a0bb40f84a0f941a276c36c8a0ea20f11cc6f8cdf107e144161e282a6a2070e9414b51018466020a87fc3551f9a04b22f5c5070bd641446f18500a1fb14247ef50fb84fe40f2091c2d905aa048a3d6c7ad0c0543e6131903ca1ef00f482584af010143d63d3908aa1e7123c7be50f1884a3a6a877cfeb1f1143b6229841b206d3d761258f5c9ee304fc7b8435182820d42875c36506e206ba874c251069e09ec11f50e78b6a0d3c12150e59eb202026eec04f014a3772871c1631ce1363601e84311b193ca679487a0a1c300ac12050df882e366286ec7830f4a41327fecffd1d8d182e3058500a1b7016c7b44f67808a3c7a71cc3e71c713d463988d849bfb04e47a847138a2a1074019848f020604fc6fe86fd0e263d9a86cc03121af085483050d59c5e13b2869c5bb0c263672868c7a320a1433e10a89aea19b12ac20550cb808e3e5280fc4ed08aa366c80f50c9889e108479650bd8b6a0902833c03d084a0fea39ec73d07e13db612482409d830544231850b20cd209e22c8f888d7f118c046468f9d8203d2305c39f0d1e0d2441386be8c0b182c222860482df42f40b78f6ca18f1b246e283a907193eee13f8fbaa187192486150c5865219f2861c5c30d1a1ab2860c065044142fe0fb821ca17b191c17450bb87661b2285cc75905d142de3e5880ca16b3e3478a50b38f5211d2858c3b31af90796198866503ca0bba857c0e102113c1e22f8f06a15b21340164fe187623f82855c207052d3a562fa8e9509f9419e83384fea1531c243e650a780760bac11781e8a14b360c851c513204942861528321054d01ee03e859100f5427e112856d1b4d427618b8e63069e08fa84dc15d02820d54096501ba03614d284cc05b0059425e0f8858703d1425613185bb1b513abe750826d1d5d424e6bd90918f42414275bceb71c3d40562319014a11f1c04846c72101e9422e28a8474a11311243065087808e106c7ca50858f4e4142841c5ff0c2d361609f8d84a1030cf411d5061808e106c830507f88d2016c408840d20fb051424d84fea0f70c4411d5061a0c2200283cc031042a418a83bc7a3209941d62dd860ca0e708e404150558d6e11d4735c05b20a91c3638684ee8dff011470186ff1cd541c6224802ca0df3e2c237506d87521b22728c0191ca141ae01d8e90a0d3015420750678f9a1c240465065804e04ca831c459008a11cc830cf8700d5417e3d286f91f29417609a8027047d36a612a8da8a0b7016c774505984c216d481c505786d607aa82ac4690f521e843fc87970a0213f40a2849b0146104c131855d0be9414e0518197013d4146283904f88aa11d2826c45508e53e6621e8f98a09700f41ff504984fa02842228242a08f115c7638df11f41411616a839d0ed1410e0fc90418a3a158281fc45708e940f61aa82429c7b137c1ac8e3ca077095c72c476b8b4616ac3b54f07809635ec3c58f07011d047e09d811ea07306f41aa8244a06f011c203503587de40ce3de84eaa06315342ee4e6d884639b2817c027017a40040b84f2b80ba3caa816c3b5026940ae03a833d023140a635b85ee9f57011422c80690df23eaa813c8170cfd3e4e7c98068a04b3e3423a5023808e10640345021843a374433f501f8f4e11c2746c3e51d19407602d846908193ad62338eb4a03719fc3e1880c9c7b38f40995019883a11c279bc0191e6d405e22b8472880b117c202501582aa380a809c65f0d6540461da86c8a01f19a419580e10e6d40366128155183d03b63a787e281d303b4074802ca017116404750098a82159478b48299af235ec2318828a00f1c943d34f779eee202a802c0f30059400e33382eea0030ec41d68e1e9fff11640484d2d82aa34b27fecdf108e53db63238f6c903b1db440e4ffb88a611ca7fcc6750ce6180a7fbc04500d53fd602e840e9db33b6478a4ff39d0602027f8c5a308ae1d827f7c52907fd3f460a08fd09fdb3f4c20b8feb8f463fa63c08ec69fcf11543b24fe588b2380a7f1c04b080d04ae225812b048d3f8603e807f04023d627efc6b70a013f7613e8fdb87a60b32202c04b0809200e01e842510053f662da82449faf11ac71044f18f7a13c2394c7290f813f563de84ec9fa7105c7c44fd1887e10f41aa8fcf8266))) (q (q (ReplayFast.packedGroup 6 0x202c33f40d781ae313c06b82f5024e0f6c62b8c4708a644843d187a90f421e043fc8d99186e1e1c62f85a32296309c17982631d1231923c3c46b0ce619d4117c29120e9035e11780d71a0509de35a860c81af4004117812701ae33dc6cc87870fde3d7468f82771f7e345213bc22f01ae33dc80081271b321e1c3f78f5d1a3e16ec3bf8d7918960f6c22d84331e76389c8a58cd881af08bc62582770076013c06b84331b01035e1178d15189633a4800804f08b61ce403b8117021e035c8a28cd8a1bb0dfc0f74739807610cc39c5001845e347276ac0891da93a7e2998e9e9cff02f40164dd19ba219f2727c0390a66092c73f43bf8c2e277a1dcce1d054908be72783bf1a2e33ac229812721dd088e0278e6082a737f466d40ff8772054c0c180cf0309039e1178223062d013605c804d01fe127c0734e4f877e049c7278d01200233c46cc87830f4a3fea800ce4f200243742d182911a0d437680083bf1c9e049c86e82331a02114c68391210f461e0413187a90ff217c42ae803707e214a42199138a1bb0a44800ce4f046610cc01b83bf1a02114c09383db22421e8c3d087810f160fc42949001227a341a800c7a30f0208cc02790009c9f049c7278453225644fc67090dd1b3144fe0938e4f08a643ba89ed1390aba101c0048ff0a257393c119803b024e06f422991210f461e0401b912aa273185c2cc50019ade4534119803b009e10cc040803707e214a40de81ef05b640047ac4e4f877e049c7278fad19e944d621990e49c9f0efc0938c171a32405c0de87a30f0208cc01d83eb1c9e44ae1f8852904aa07b2879d12b0f4143763c187a52241305e12a8e22877f049c1df8c531a0a3efc2158d23202e1e8c3c0913e877f305c09383bf19e236647df91389f5b366401c853304961e0c7d68e7e9d3f168c73f43bf88560efc7df8c17227244fa653c1451d3d306e3d0904e982f0f9489b8277885244f2093c12704ee0bd460b8c1b083231f260bc41d082e305a17ac469226909de0938c4f0cee19d420a804f0822105c623412784ee329c2458c4b024d09de65390dd1a2a312c6818d1d04ee1dfc6bc87870fde10541ed845b05ea33dc7ae8d1f1e76452c66c85bb1c4d3cee6258ce90b42389c6fe8cd89c4f11ac1488e27009e059c0b28e7106aa091c00e81c11e750bd622d8c4b1a0633a4027841505ea035c66c50dd882a329c13b87870fde34746818c4b20b6347c7ae913d19ed329e13b87830f4a43cc86e904f194d4376879841d082a11a402d840f0aba416c86e50f3a1e609dc3c187a507d6413c6eb50f384ee1e0c3d290f3209e33aa879c41504ee43cc82d91398f061e9489c904f19c544e63c187a50f0e1fbc8278ced1eba3382879c41521e644f213bc277189643ce20a841d082e301c62183bf87ca44dc6298c39185630cc82d85330496316c89c8f2284ef450c13b83bf09153e762d18f9c9efb00cc1ed81030a16123c09f84ed0f6e1eec7ab870f00220362391c13b09d9124e739856b1ef9122e64984191a2908260e08208877f10548a182771a2a340c68e8ce9009e116c8a98cd901ae43ca0bfc3c50a22060a06bc14b0112312462683db038a00ec119808101fa00dc09c80bb1bfa1c8c3928d790e1e10dc39580d901ae16942d3817f0926122c31083bf0de1454e13b8d1d05ea43ce8798cf6a2a3007470f4f3b9e76020217ac04f082a0bd28a2ce6305e706f41794f7d9ce6025c6d34b778112422c7f887a083e708940f947af8f52422a3a7c0bd02690bde23a85191a3509de20e914307d636b420b9143082a0fac6eb8d17209e1e8c39082771bfa335a13bcd01209e1e843cb87a31bde143c22a8277088a11ac68c8f5d201233d213bcd01009e09dc7ae8cf505eb00ec11981bd0102043c08b8e6305e70d5412a823e84ef34046228c410116346414885bb1c4e05140b281671ce2454467a8f7d0a664514249848b0b4a169c31086f30fa613fc280874f10161ebc25086b505ea0bdc17987cf0c1a3ccc13b867f0af22dda8a8c04f00760204119804f1e760a4c8a6c56b1b4d3cee08b8f591ce63cea8a1d143229a049a8a7c7211bf91c2e0818dfd027202ec3855147891e13b27adc14b09fd1fee3b787348eaf04fc7ad42318d6e2ef2093c469082a016c20785670aba103482d80b51a3a340c68f88111f6a168c07b8263051a398c251816d08c217c43f987fb1bde1d5c7ae8cf70462049c124900905d616fc8a381ea824f172415386a3076e09541758126a29b450c68e841520b611a468f85a31a06016c207855d227a33dc2308f5d0fce1e642f7c5ef0d6e34828a5c0890ec1450e234841500b6103c2ae905b083a450c86e514986aa0e328a3c5510c794516299824b0b8d437605a8c97192a32247da84570b46098c86e5143882a416c89f8d0719c645062878457209e39ac35b8d08a27f416c89f8ceb1a46115c287904f1cd61adc692513fa27a44fc2d1845708d2016c207855d22823d743f387ef0f321ea42f786b7209e33ba8a0c45719c2143c8278e6b0d6e33f289fd05b227a43cc67d513d80b611a420684a3094e103c2b6803b0466201c04080c3022e39cc7318e26a27737bc7ae513980de413a86ec5f121ba413a89bc04f007638227a3c1e71e8d0b460f5837705a13be600d8ef8a26b19d433b805b082544ce0ae81309fab) (ReplayFast.packedGroup 6 0x46be28c8474a35b00f421791ac8597094c16551ad9eb201f2463c8c7039e23428d5c03519e546a60378f22a27b44f46cc4e9f80723a7a8d3cc27184a0c5a8d2c27d1de9468e39087c50a0145c613e91709b1f37041c440a7886609f4053804f1b1e027c2228820a343073c3fe482184a2090208fc1471042047a168c25d05a13ef62298fbca33f030409942d18c2a08b42a682d12251466630a9198a33b094c2f04f0b84be17743588f0aa33707041234e91845a3a428ccc5291df5465e215840ca32b3e6426e853ea3271854770519188ca05547ef518b880a13dc7bd42818502462a8c7c1450259463633a86710b3936762dd8d9ca3170a1418b506586aa40f411f844b20c914ae16d852aa31309fc70f4e2d84fe38b28c3c27d1ae1453602c914c9cbf1ad472f86d30daa27ea65accb51aba106465c4cb5882e107465a4c7b85ba0b7c1234c1998f6106460c502186524082163c0a907a609f41634de18eb237828c2c4630ec1460e13f8251059146061288e76a2ff1aa42e4517d8046007403e517b80aa10428bcc26305e545de31986b2a2eb0dac122506b8ace3c5a115c22b20d545ce3398604a2e309441634f8b8b46115c7c590169e33109c78c516f9de204d28b6cfc908e5455e12782c8a297119c2b490d2a25f15442a1863c9cbb016c2064e5b8d52397271dc2471c76396a879c50b09dd426e21f90089ceb013c0528e74a0eb10cc24543438d0a0d0a6c0cd8109b541ce83a8068a0031e0c74e4fc19ce635c27a9c2331c193d0e28883c5030d3ae628883c50309381e2d587609b3f19742ad4d8188f612a240dc469082a016c40d476388ae3d0a2f8d0f308e5000606780008bdf0574897452b865e0c5a23bc51908ed122e01d8d8081af126426b400d801a3ae406b8d1d1c0e340c68f852b19b205742d184150bde122c02d915b1ae2157413184610be21fcc6f78f5d225e33da2f7ce4f1b3e33da295c5a307b617bc67b8f5d0a561f9a2f7c0890b4610541ed8e4f0916016c8ad855d08c21d8c3fc85ee9c9f00ec6ee4e079d72003406b8f0f21b6122a297c5a30a5711848a5400d9d72035c68e8d03001a14ac131852f1c0e347c2d18e4f19ee3f048ab4e07852214aa297c52b04c6057466c852f1f82347a297c52b012e41ca295c019003614bc051809b088614ac800452f828a05747268cd88a570294649852f1a3e45b42958d148a5f0294703400d9d72347406b800d1a3e3d4c1318fc119b214bc010909a8a5f3ae406b8d1d1a06003468f85a31c9e33dc2978f5304c63f0466c815d013a11148044fc188c2168c1ed80890eca1fcc7448d209ea7035c75c8d1d001a347c2978f530142026c22180211f82400666c8141025d3f0623085a307b6452c8af4f539d72340c68e80d71f82324c019800d1a3e14bc2308fb51a2a168c7278cf7189e312c1ed816302c205740f98cd90112452c388877f0f1a0fc481b85290aba3d4c02c8da69ea740046fd452f9d723474681800d1a3e168c7278cf701ae3f046498033189e312c297805b08d245b41318461084e456c206855d094e17c43f9878107e214a41468e6303e61a147a9516d88d2016c2d1803318960f6c6b8905302c605740c78cd908c2452c3bf83ef090a109c8ad84db09a615b434291128a5f3ae468e8d03001a347c2d18e4f19ee035c7e08c931a2a14bc04b852b22af3364897d00906aa1bd60a0844b02611a961aa91328a5f3ae468e8d0301ae34540068d1f0b46393c67b852f05e63362297cfc1192614ae22e80470b4600cc6248c4d07b602248a587110dea1dfc3c687f300d60fc48978219042214bc295849d093e3484744826b05361da47ce86a50c41003675c80d71a3a340c7e08c93001a455a703cc93001a33dc1488c4f189635bc0b18161032a063c0f98e070d0a0bac1a1516b8bfe18042cb5169a2c21ca407a4e0b9c16172a8b3cd9b0f4e41328b2cec70f0a366c8b0c48f027a13b28afc77f1d8d41ce00c8f0c9f8310cc6ee4eb981ae36c420a841d082e457c22a8eb9187630e46468fc11a013ae620e841720e610548b08eb9192e141c82891639cd61adc64c4eb988d2016c20684a705ea02940898e210e72020c0a2816302ba39c46198c250a663ae28b0c3eb1b5a346402781130b461ce467a8d9f8a66092c6cf5073882a0fac82d84151b5a311c62180a5022641ca8afcc5718a6325468b8fc1814a044c04188111f6a08e47e05073a0e63c428aec51308ed24ae30b892aa2b711a440f476b8b521daa8a9c5bb1d6d3f060b08e629c0f4534703423d872208f41c54ec58ce2136273acfc11cea042c7624e01814a013c0898ec48e7b168c22e87608e23168c22e8764801b00cc6cc8533049608543c4873d0dfa0032093c03302063b1c247813f0e21035e8a980d7016a33a40938e00a2b3109c83f4e019a06347c6908617078a1adc4ea906d14110efe21383be824f454c06b8c9319d202d40938e0122a634740938d9922af305c67b51558b764022700c7890dfa3e5423580431c01454e0938db188aa3ff2237cfeb08dd041e3ea81f9020e36c28a2c03320c1450e1318d71028a13fa88fc46b05221f3c88f80a2a27f1574207513d8f061e9480b513981123fc2895c569082517262d185c8a0eb031c3724eed8a3a3bb42af50018d0a185c2cb4f3b8fa61f743ea4e278fb6)) (q (ReplayFast.packedGroup 6 0x1c12847d01502aa423a90ac15d015220426c6c0ab1b1946de22991b71055462e2a98df29bcb35ec3c5918a8f5f1ebc03546098c12180c131855d1bc9484e23180871af61d840078f1e9ebf168c7af4e05809e3c440528e04a423109402a82330aa6384c753d0f1209610e4753520f80aa122a906c4332201047e3d1811f0f41482e018821500d53ff62dc8eb29fef107422c8ffc9da300cc37c87831da23fda74fc41d1d3d42ce3f790b2a4131df400c8c529f27114c20d8f92a40f180c3d68e64a40b12ac80e4f7388ca3dca87dc25121f53ab601e8eac9cb3095472c50dda1ba07b2901c5ff07661b12900c01b004201fa8ffc3a5076206ca8fed1f91b4547ee6d191fb23f31b4c8fc51fb8d962eea8fcc6d9180147de36586d1176547d6685804b198547ce6878cff23e3092c6794d7782aa03d46bb8f7a89db141c27690859b3642128f7c4a909a947b605d8ea29e0b121478251eba15213f28f4c00d015d479e054845c823f1c846bd811ea3cb0154207857700fd478e1a2910ea3c3411481351df85d23e6c10f4f3b8cda147479d49d98d9627622d8c5b10a4d477619f8f2a81e70a4470c40c3890203cc06146bf808a1afa63bc09118ed3e967d290eca3b7098c127c2df05ba093c11f51d98d660e228eac05b08d2103a8e9c25d045a472e2a681ea9b2b109c8e546f78dee36528e5c5690b39426620e90171f1a3a82170c2df05c20f9484c51c58a26318a7f4cfe90e0144fe7428090a20b029c006475185ba0b843a84c53889e314a867c42d0aad3ed621683fc98a7152c21183fc98573aac62949bf852e31ea4d7c2dd05c205743a8c141025918e62a591c4812318e414c8eab012200346298c3d220a316c8e38c071856098c7da89af186600c410a82a520c21d44621879900b611a4211913f0ec526be31c8eab053202440068c3d238e02d412a8c531f6a301c16f82db137e433c4d78c33007e07c24d7c299060e0bec0e28215047626ba867c5530b0e433c6194fb585be0b6c124824b186600fc2a981f09857024431c82991d56003461e91c70c720a640488c2b016a301c7da905f18854416048851985be0b747bf40918c720b7c16e809104c6307c1368e1f18b502466158c1f08b2474c0488d7b0f42146423a4e2588d638946b74e1d9c3a44128d8c0d1030d389671280a09fdb00cc8e54fad889e152c2ed4eab84b239be16f82dd1fb12c66130854d1cdd1cb620b8fac8c77114c7f646398e5a30ac8ea8c1f23a611648db8c5308b218e431583050c760c247bd808d1c06310c0218c071d5646c401d8c3d093230cc2ad8533091e05c458c51d78f4240fa8c4c2df05ba462228cc51918c5306e6bd8c1aa3ab361461c51d382a2307a8e8c171025946d62ba84d6a34f10747fe4d8585be0b741298fd8984b098c70f472d8e5a30aa60ac41d18291cb661c91b5014e301c28791a70e5a36140a58c24a34f0c1c18282fb06121c846fe91a6a39f0a1c23585af0c22181a8e6c51b09a546d661c82df23693aae16f82e107ca3aaa82fc4530836011c82f8f88a38f013c8d851bb811a46de6bd91638f42422a8a1c05523610026004800f1fe143be28d84da8e571f9c3db85c709da14a424283fe8e271c4c22e872b1cbb413c3d18e2f027e396c68d47138e561c4c210850f207e016c234840f0aba397424d84570f521e843fc879722861d8a395c0a7192604fc081871308ba345423484231cba3df424d846121de060427f87970e5543be0a291869efb144469047139efa117438980a71922115c287904f014e458a389cf7d08ba43bc3898d0aa1df1c4c22b850f209e46ec7354f7d814e324c2d18f7d1a1941ce89c87a09f2b3b2464a42cf84160b3a23bcfe720ed117622e80a7192633a423b8f311a1911de747847688bb46dc20b845d014e3e548778c889f2b46dc8398047082e3e52839d073236d46e607a8c86a36f11dc8db91b8a37b366c87a51b9814e3a3c64751b7a36e11dc20d8e8f237946de23b8e8f19c911de23b83eb236e46e48e38476a397011c20b87a30f421e943c0878b0df20fc4876806b0a5215741058596a38f105c22e90eea37311dc839c417208e33ba3d7c1c720e511de23b8cf7014e322c20d80471f2a338223bc4770f5e46e48e191cb238e33ac67785a3083600c47d086a90f4637bc2e281cd20c1472e8e1841b238e33ac67791c99f4201bc8bf51c7985e30ac78551c5885a16628e1c41b008e3e528dccce90f5e00c423b8c4f1896040c216813f1e1634748e1824904fa348472d87bf0f761fbc38791b30a5207448dc855987f20ffc21f8558a387312c6278f0b1a3a04fc690917f0d521fb46cd90f2a36b09f41288355047d468e0a591a31bf91cf61ee873c8f5f11dc8da8ec908ba0f740538c0b1912325460387af049209f45bb8c8723830d5481e91bf847e10fc2df801d1d6538c61aa903d047e111471847af88ba029c8df87ae96b30e145ac51bf8fde45fc64c51ab8f46422a785c44f0a96185479684951e153cb6227842d1e5902de0a280b688ef46ac8df8047236e106c672810300d21be43d284771a2546fe0538c8ea37b011c6868f959f2a3e1c80b51bb8d6e344a8dcc48501b946de68691b51e6233a28dac0a71925449612f9124a3671aa479042c7849e0b1a6eec03d085e37728d8c3e3007a3822893c253224d) (ReplayFast.packedGroup 6 0x13340208583034e064403940dd827a3352039c9a913f213dc4f6404181ba131c06e9003038a01041b9837506be0ddc1998073043e046426084af032212e2271cd090d52341225cc4b909c627f44d584f713e1138e27389f5134e26f44f589cd13f6190c2e1811d073a19bc07282d50d1a20746f58dd10ee207d43bb87370a6e0ca428e89b5040627da25cc9971316267c4ce89950b861b5c692421f86e603740398667098a2692039c0dd20060ccc0d3902b023201cc70640dd843e0dd41b98377137612e419984e3043e0dd492580dd06ee1cbc4f086c5133d1cbe2e186a919de04fc4cb45e5827e372a271c21f09c5139609e8cd281bb087c06e84e38356207a06ec041066603f4171924b19d6343c01b848f027e037438787bb0ead087e19981a706ea0dcc020924b043e138c6758d0f091e04fc54444e38666069c08c80732056138c10f8333034e492c020837506be0ddc1db80fd05c633ac687848f006e04fc57280dd0bca1c3c282872f030d087e19981a7023201cc815821f09c7196c70682ee843f0ccc0d3811900c6492c81584b900820dcc1ba835f06ee166c2cf8207058a1ffc54589ad043e29b427185c3039a13943218a87140113965fb84e517c9087e53d8bdf0b862bdc5848b0d15061b440e6821e94f729ec57e8aff153a19040fb829b1ba526b61b9837506ee26b2545c1a70a35270605a9105016126ee4e0898b09d226ea53bc3a7074a026a40fc37506ee207a2f2caeb15762ba457190c3216e17924f9c1a702312696199926105dd12e626784b908660f4c4f944b98666495425c84cb14ee37449298191134929de199830b07ae0dd41b984cb097206441858333134a35cc863862505de08942b5916b1ca2369a500cb7509ca2dc24d6ca8b135a28045ad49ad89d2139c5aa44e3965e26b427384e314ed2cbe5978b3509ca2a0a4d6c9ad14f128062728b5693d3111c01649e193d228041f689e0a113167c2cd85650c2d010616d837706e601046e883752112493c9329268903b20744d3839d139949a688a85dd066618541eb83a7074a499c21992612006207a933c0b100e2028a40ec9a713fa27ec4e689ff023a1904365881ca4cb0b6c0208dd12112493c28d526382aa45a2930c23324bf3944245524f8356069c0c883cd20f6042a844c0411ba227cc0d581a703220f34295907b8cee26924f9c333023101061bb8373008217741af82b503b5010618583330082069c1eb481f93e641ea362c13f19c906ee21d84490bc501061b98377222a010402f856d103d01061bb83730bba0c2c84480410376183c19983d70322354417786290c4a1b1425489a480830d7c81d833306160f5c80181131e5a0102844c373040207fc1af823e9aa306ac1eb434b873a0d2a5f6c88f00592f8e220908893232644322899c8137013c04d4ae395c61b5c5744bdf8c86193c5744add8c8a192c5844a8f865236ca543c29b20411f2e36b86cd1615087e10f8add15d22bf45848aa3151e0fb42e1829b1aa1087e33d8329102620343a187cb043e07dc54e8a97154a430c5434b2d804e091a548c50b0a0e34f2536ca6d09ca139c5f14a6d97be13a45f649f3826e29b454849ad965a13a459a49a5a49e27cc4d684f5134927ce27b84f913e508161d282050a5505a60c88168a4bb1b44586525b95ea2bdc3658af8a4b32c143658b06a4af1b5c58241bb837607b292ac1a700ee0462929c33308660462810c1f720414946676845d19cd493e4ff89eb09f6269a926c54d0b3d05a61d381689ba319cc1d4852a84370ca46e8821a840f0e9433a82070a5505a68e88168a49737cc08c52498d962cda577c02b048d2bb627484e7126d29b627484e713c929965328a6d15da13ec57c4a6d89f213dc5774a6594ce299427a8a6ca0f72a444ca84e313212a464cf89e909ca27f2545ca8b1522138c544433d867a40ac03a907a8e931dbc3a44e49822639227bac1131ee93d460a8850b1ea23d9a923ce71010549160258c1aa487121409f8f4aa48304fc7b14e358d5238d291fc0451d811bfe23186fea47b10647f58fbca4771eb46be46098096117c30451bb88b2051c8dd523982a23dca91bc4590efe1e0c6bd878b0f4a3dec20284f708e148d613f8e56a4671a64361523184020a5a917c66703e11bb616b82d90dd93e1628a8f851f11076e2da824283ab00c4033400583b600140ea44e18c6e18c4270522d8c4a18c42ad522b81d605b2413c459023e209a8ebcf7b1f1a3ef27f8cff123ad1a3e022845902aa1a3a8d4d1a9207d3e4e0238f92a45339f43949160a44f009c09a45239eb2148c3428ff28107020c03f80531eb13ff621f8ffca36b46d41ff4295852a35ba912c4df09ba3a2a911c47f08fa04ca910c14501e9207634686ad103a37aa6d9c1f7053636ca8fcc39d1b69456e22184450d41368e8ad8da323f22ef28fdc055084a00f4761807f095e15dc8bd4df99e5237e260dcc1b1e3d364e01882151b2547de01e842500aa02028adc6b523f5453636991f6841308948a6414f85160822026c14f00991c2e017870aa1ff096487f4803a38e200a894c05b22b543ee2dd90fa84bb09748944c6b812231aa74ac4611d2939ae2308e6aa43f1a6422646ff82a21bfa90ec04524373c7c38092199c5e1d5a76cc0bb027a3b6290bc515008a054478f8f519ea2)))) (q (q (q (ReplayFast.packedGroup 6 0x48b451b861707ea37d2320c641019a2c3a320c17501c2033458f8b850c821bbc38e90268ddf0424067806516fa12f45bd467d9552285c5608a5f14e607e432382d30cd219fc3fe880b039e079455f8a970ba2420a0b7c37b06f20d8416283a906e619f41eb83371b4e290450b8a5f02f605ba33ec36106f20dec1628373076e19f455e820b0d3604c41248a41158a1b5c68482ab0ea61c8473e8cde8cfb05cc0b7c37b06f20d841628373184a369c5208aa9158a285c53986470dae0384684867d02de205410a86ee948336c42738a409b6303342738b849b4f0de41b08373157b2dfc55e80cd14752b0e0668ac29b0b03848224b11819a2c42612cb0f14be03345134bfb807245b25fcc0cd15812f9622783fa97bf42a4280411f88b2047c23a4bb5872e07dc1908f3496e316bc3078602965f3a8413684651ec114f60a791348a7314e430d853c95fb2cbc57e4b678cee3b125b2c51321663aea5b1d0b520a12d6e5f88bf30db22eba5abc1a901012d567ba8b4f82c2438a3b0cd7b0b461d840078d96969b19dc33a840a96972fe45fd86d917692cbe5978b4d0d962d2a597c6d30d9e2d8a57ecb67169e1b645b24af9874a091a57bcae90bc10da6224802b06d2091257ac9f10c79154624c8551245d2bae2ea891895d31abc3588e3895cb1aa478d4ae383820a2485e4add86e240ea566c45308363e2255dc1fd0bda2092553c1f7053e0872545c14121fd2a1635b85f50aba13f424d917a94f738bc3b28f9f09dd29de3548e0b1c6929b6283901e94cb01542158080900702944014a018d1a0d2a2a3c03f0a8e44224fdc553085a37da3f4c7e908e927de76d901493eb090412181c306ae04424f9c0c122dd27c62df83571cb127be41487b693db446480e49eb93d62b4456a86d1159927ae4f58b0b0daa2bd24f5c6d30dba2be24e6c46304da1adc2fa456f80be15bc20747ed9d761aa42848f8f0fd9272e2838474841f418c7d484731f56083c10b87a11af602341d080e10e9526f67f0809c9377021c8c249b5875239924d9d267016926b632284790fa526ae13e800c81e30ec407849a781c604224d1c65b066a0bba07cc0f92009267e22c84571995093e1278c2a9327106481b424f989630e44d38c39133e264c4cf8c390122266410d8c07049e30cc74f82491fb9093e61c824f133f30e44cc8c1f180e011420e913d1f52476c6194999989644fc61c498d882e36c23a8c4851be50c260308c3885bf30e41e98c2b0b82267a030cc4b00c202446218e9700c2310c8a18c07238a307c16f900d008a1164812808c85bf011422c850705be05140468d7b0f4240fc4d342df8ea20242030c06105be00f42009189131a316a030c06105bf029c603841b18560b7c16e918904fa316c11f82491331018620083070612268c89f8060934f462462d424f84fa093a4d1c3e31c1118ae21689de8a33066404e421b8a32361410d82490c6a18ac16f82dd05b608fc15a91d8933f09444cec6350c560b7416d91d893334724631499381521c4c635421b8436312a4c7c5132351086e10d851918c6263c3d189918a1a40fa4c7cc2b01220b7416d8def0b921a8c1e98251071126366158c07183e310c400808707ba1c443d1421b8436316a4c5c6cb123d26260fc91de930f09b42328eb0903f1754365891c8d031074831451984363aac30b44c590be0f2e369885a8437086c1e5447b88aa143423a8de309fd0f2e28c8c4b18c6307c6038459008a428c16f82dd184a402a10dcfbf05be0b7470f851904c6312c6318c43183e114c85242078f4239ea102c3b501ee35cc31984a883cf1df400c84231d6a10fc2dc83fb07fa11ec74541e5874203846e14169883a3eaa020c33302d227cc0b48333008204620c8c9fb13fa1b2c4ff4071887e16fc759404193760104257881e808301041998dc1038a07940c889bb00e20dcc1ba835f06ee079c4cf899d131e26244c9898713161904334832905aa03941ce867f150e202c4c68dc3040e07e44cc41e783ce27344e584f71345079e0f389a709ce26aa0f3c20509ee079c4fe420593e2079e346834b0ee2203c0f389fb13fa26d419486410cfd079e27b89b313de27c419486d70d0105a608989ad137a0dcc1af89eb066626441ba89bd02d20d7c2f291d1004241d20b4c333137a01040f3820513760dcc1ba835f05b6086c26289ad132201fc900816900a637444f683cb20f6020a4f6c3d713d70e9471b49ad866626b44de49e987ce0f8c24c49ad86be0dcc4d644d195e6495c581421b866626f41b9835f135a086a0efc1e703be199416d8f4720e227a44f0421b937a01040f38205137601c416d821b074a10cc26886770105086e4de81c5040a018c4dd807106e60dd41bb821a9323029c53b83d6843726344c4899f132226744ca898b053607dc36b821a93c31a8471c49bd8666370402049bb8356146a4d6c72f1c6d269630a855a932f1b2c553481d95ba1904575477795061b2c542472f874a0acc1eb44b9874a0ad41eb421f865219fa102c1e5008101ce1cd834880e30ccc03980411b82079426784cd097604641028071043e0dd425c87ff1b820f5c1d385530d8a299225cc041066637040f284cf00e604641028071043e15344e0421f8ce20f2c159852b0aea369a102c1e703ca19c41b9835f00fe081471b40738976) (ReplayFast.packedGroup 6 0x21ea51fc337055d28e6015801f004a00a485643d987ca346c1ec8a3919de18ec6904a3d86e2091251acf55121d28562248a148fab051473046ed806e441a08fc515023d0f661f28a39146a1bb43ea802b003e33340068a3d0a9a0f641058ef687b328e41f283d9146a1bb46668d1b1a4202948a28c98947b28e41ec83e5146a1bb466680a5193200cc3ea8d211a36342486b8cfc946b348420b8d1a8ddb0f9468d804b0dda349c6908459088e10ec22084731f521e84131878b1c56101c2ae8dc517c51bb623287d51a1228e4376882b1af61e848908d208fab28e41ec843b003e0f9405580a91a4232d464c8ccd0faa00cc1f88529146a3c9c6924a359b323a4467e41e583ca1cfc10e4a3381a221d24d6c0d10932222a416c4490876097c57b47d587ca48dc68d43439f220d0a1eccd2107b232645198a348ddb0f9468d43d987ca346c51c80331466212441683d908a6011c42b9107100241847d2916d0b1a1e843d5866d0a3a193c42d878b0dda43147e5880b101a1f6c4d68e070fa928e61f18d1294670f8c1f28a33196a355420d8cb0946b10cc4244a33803e00947694a2b8602379a514c055232d288e09e8cd8943f05145454a178b6a0d5412c922704892856015824494270504508c15d21fd278e1aa82591f9d17ae019841d0bd526d64158f8d202d056e0ad874e9313142481a486b89e23a7240acb2d0265203e14785bb069e091a041c03d085e020a3bac4231d691d4e71785130d5213aa38bc33705821ffa33ec1bd04aa429a329c8eb0db223a22fec0511cfd175e1d383a5014114de322867e85d303841cc8dc281df0ba40778a4b06f20dcc2fe42e98cfa0ba2157c3a5055e0f5a174c33b0bae2d4c0778a4b16560c9c5eb8583097215e45e88b6f17a607346d986530a3a1d045ee87c30c92170c29b429b8c9a072c14d82e88ca70df41bb85fd8bfa2b8214dcf9b053517f60668b8c8baf03bc52589e3032a2c5c0d68bcf03422b8427b80cf178e12b45e240ef8bae13345e78653171a010407580ef0bf9194e26386528bfb17f45e346538676194c18d8b2b13c60afc6f3902a8ca7194c5e8858317ad194e5e28653165619f62c78bd68ca7194c33e8063142e07e45e9857917ad19f619d84bb023213345e380eb179e17f627b8b168baf069c4f1429b853642fa1cdc42f1c2505be4da80df90d60b1440a875307a2037c05783a90ce6086c08485fd20d9037e40a867307520f4410d80df0cfa0b141b0837b02de1d4c51c864107361c5c2c7858d1fe6297c2eb91510c2d1c5e38b84e7019a295a38bc0cd0e2e139c51547178e2e0d2c3438d728e2f1dc44078fb687370ea41b9836106f60f44339821b1d0610cc52f85d70c2e45442f385f90102163c2c38d730d0e0e6c38b84e716291c5e1a58771101e139c51a8b970bef0cac873439b96d22e745cc8b13172a47e40fe87751049042679c80a281bf0b141d4837306f205bc3a9906d0bfe17e42f386411b421a1c06f8a5d142a2a54558810906560c9c55a858f14e1042633681fd1b0a1f8c2af88250c362abc08485831569037e1628da10d0e17fc2fc875302de0ea4320837b06f228a406f8a69153e287c18e81091602160c2c7858d15f629f456c81f700ca289a084c39d1eee19fa06fc37906f628a41628da10d0e17dc2ff85f9102a0f440b9875302de0ea432083610ce6086c12388052336008c00e80af062e018c06f91350b1e284418e81090e2e1c743b68817069219fc1cd8988942319b416a8a251426284451191f9073607f418f87fa93132a8c2c1858f0b1a0c7454e8a6f15322a7c0e78065131128a6328864d0c8e2bfc2c18b088cfb0b141d4837306f205bc3a98815035a05cc16a8641145228745338aad10d6038418e8a9b1466018c08487170cfa3ec45784a33858a0d843a9906d100a02ba514c815035a0dcc5198a29147e03345c74a2982de28a408e82c507520d841bc837b0ea6205451c8131035a19045278a5f147a290252fcdf520d929062eb8cda947f0dcc1bc837b02de20540d6875306c204c4514811d019a2e4c6d0906d0c66189434c85fd09323bfc66d8a3d8d52337a514c2c507520dcc3a98815035a19045888a2894670b141d48373102a06b432080cf01aa28ca51cca3920d928ee068888a947310ec2208e66946f03540678868902b0b143a980b1102a17fc7124753a0da06541d482c507ae0c041bc83610ea635ca09cc13919c928c643c8a2d819a224a513c651142f073c8ef4139827233523a9c5ff0d361d4a0b7c3a9058a05bc0ca83d705fe285c2ff8097052d285e0b7819507520b141eb830106f20d846b9869b20da1d4e0b681330ddf009c70f416f86f20d841b9816f0dde1d4c5618b8290d70b142ff881584b2185a33ec66d0cf91d4e377837b06f20d841b98753067616342c78583058a1ffc0d6881515522e142738b7e902b21ac50b88150ca219345d04a17819a2ae2435c0cd14e5205618e81f900ca477c0e780cd157d1d4e2bc8bf917011bbe1b082c5075219040b78a3f06761ffc0d68a3b06e628c45138379142e13dc51c84ad01aa28da0b7c2c5075219040b78d728cfb07f40f24641834e362a0b7c36106e605bc18f832b146105be1bd837906c20b141d4837302de06b41eb83371f6219f43208a2d146221ac34d87fd038a073c51e80d50ba2)) (q (ReplayFast.packedGroup 6 0x12e4224802b156a0f5a326c8cf0b1a163c326801f004a01fc0d380808c9b20dc0dd88cf05760d84224802b0b06007c2c7837303de091c1bd85790b1a185c3268291015e20d2326c1bb0c2e0a44057864d109d20de0dd88cf0b1a163c1f1801f004a0f4c58088ad119620dc0d388650102019464748cf83762ae41e98b01119e06b441b4b0187c61124015801f23e639641af9096919f0f341ec88d5119e1b4436b88d91afa235a560c44921c12ae615d81bb07b20dcc1bc8617157206b40d58b0095730d841bd844900562bac52ec5ff048d234e44a88930dae223239ac3e3027220c22a4c3e301b90ad615d844900560ad412045198e5e0902178c3d9089200ac12082450e5e17fc1b2833b15d506ee39a8a5d07ce234c10d860f05e2146455c83a5052e09645898313162a06ea28cc2f11582234c10d873514ba0f641f483e716260d841d181bb0a9236e4575851907ae0c0c58ac3570a7d2c4e224802b04b20912575caeb1626257c365895c96271b4436b898095d725f44bf86cd12b514660128441035a146256cc35f04890bc6469821b0e6a0bc410583e30baa173c5758377118e2b62560c8d3043619c45748ac08c9b217441f884910a207e43264ac19582234a580c83f105e033441848d3889210ec46982590bc12bfe47a8877019a2242556c1391121234e178820b155a2bac39a837705e20f8c46988f5039631b456c4aad86f61cd24c5c65f0931232643b80d1127919361f183e5063619340e78d4d1a9e106c8ef473584b21cd417883d91192246410d820b08920f8c0158aeb048a262c48a8aad039a31ba4c5c3e907ce160c2e78549123624746dc898a95d700ac00f8ecc956329c4520c3b30bfe1b2248bc3e907ca17ec6b548c7918e072c0e688f2916322c45388589125922c62c2858315291cd61f18a5d0e6a33fa3e8ca4112611cd63e883b705e2082c52e83d907d20f8c00f83e7004a0f1415087351162245c558854d0a9234ec6dc8215194a2bac53889770b121b6c04084cd12b12bae2a4854d003e00942c285d101020e2419982ee95630f8c6338aac922f0f141f18c671496245c58b858315591cd617882a10fa217041ec8ab11496245c58b858d0af2160c39a8ae195c2260436a895c95c31b6c367895e8e6b2b840cb873495c32174367885e8e6b0eec1e2832104160f8c00f80250e6a21744c0893112de22a40d4866b03f221ec040806501c23034789473587760c8410583e3003e0094367885f126625c44b488ab035219b40fc86490a3a21f4040853500ca03843e18c0d0e692ac617887d1076e082c1ec8449088e10ec1f483e3003e0f9c01280291562176c538897710ae15242c486db1b7224b44ac89070346065c0d48891025e229443b8081023a01946504ab18fa20bc43078ab11583160c12c81ba95630f6414f83b714cf42ec329496d8db61b744be4881958225f436e895c8fa322043e849178da62c4c46c4881889200ac40fc38122e91f46178820b14ba0f641f187d1103e22044588ae918e20f1463348b198e60f1463448818416220240fc3e3103e2ba46398c11042a31ba440c01f004a36f240fcc71181e085463647d18056007c2a681ee85e3207c17885d98ce212d67558ae885e3207c55c90b1096a0bc440f8ab90b820f641f483e50bb2086c3078d6b0fa223044b68591125e2ba41f183e50cee31d4201894a8fa30c94369896912e2190c28e901a8bb3112421d85df162625ca25ac2f1103e0f642e78a67103e17642a4844907d200ac1f38db904890bc640f8ab911020f64224843b07ce22c45588ae105e219cc6d786910bbe39bc29f42f19236170448f89190da2173c2c8857d1226245448689170c86147429a87d10f861f6c40686430cfe0bc4195904110da100c25a891095632204575881f957222041ec8ab115fe2c04538860f162a42ec40f4b1587b22ac45808aff162a2c4c58bc97f0d9e25f258acab915620f644408b01162a29c2558cab911020f644588ab1117e2c5630790ba903f246c48f881f12312c4e36c86d3130217544bd4b1187b21b64367901112fd2c3e1ec891d12361b2c808891e9603112421d858f0b16176a440c88115f6096457fc449087617842c381ba95f711240158af786ca2bc61bd824495c3112421d858f0b16177a440c3e30056007c44088bf043617542e788ad117a07b41bb88af03a22b666378ae891030f6446188bf0c1e220446086cb20da2312440c8bf1186112421d85830bc60de444084e709d222ec25f88b4958b22fc19b89189587068c42d4ac18db21b6c4ad4abf90f21b644364abd813e06540514ab9889200ac12c8240956b0e8c1234ab191861b3c4624aaf8ce61a4471c4aad889210ec5748aa984b2178a54fc44908822a7638b83370972183254dc71703420e3a46dc92f12621b2c49946538ca6236a54cca99118507a62c581e8952f2a5c4b74a9991621b644604a9792da1b6448b4a95921a24bc36c893094fb25ec4b986d31231297630a83d908920f8c2208a5d0ce63fe463c86b712f529ce15c885694e325dc4b986d9123129a6534895894bb1854224843b14ba4672537c85d03462572534c9770dae25ca52ec3e30532297c52e4a6792f61b4c4b94a5f85be31da52eca5d089200ac129824494bb185421d83e70d2e14fc77d4a4b92f61b3c4bb4a4180ca) (ReplayFast.packedGroup 6 0x22ec14f83d916022b841f483e70af216344a989250cda2dfc263865910e636e40708065120607d616a8bb482e32bb403981f50b1e2bb403984bf03ea05c42c184c9027215e4138893911c6228c49388bd12c212cc14e832103ee251c07284790806128426687b310ea1d0c86042718c92170c13883ed04e909c645988dd04e224a213ac8df116a24ec138c29d064207dc0e6851d1f2d07d603983d907d20f9c52588e7114a12fc2598397127a252433781f512c6162c32b88bf099a36e419081f7053e21dc483817905aa0ba43bc41f582720fb40c9c4c9125905c65768073027200ac00f8025005213240b888890b062fb41f684bf111505c657680730992009422080a302e2064c2c781f48327232c0c9884883eb12fc09c81f510960fb42c1884e83eb132409c81f5057a160c25f88d107da23320fac01f004a2e04059419f91460fb444e4171834620f40d1883315da01cc264819f034605cc424882f01c2163c41a806503ee0a7c38c414d925215f4459407387b21b641db80250882224c5388881158205c403989090d3a480c051814d11aa2b0c42d8193857a02c20a6c44900563db2039c17107b20edc36c844900560d143468193157e01cc18c88f706fe0912039c3d90e920edc560827521761d24440819f05aa229c1cc83b714e20fa422083e50ca6216c4d988d5053a01cc3b887730ede1d343bd83c7029a07d40fe8571152d053639b814d04e11d26440819f114e0e6456083b714e211042f385f90bfe2a5c32981fd10b626cc46a829d00e61d2413949b3857a26ca0c9c2d5076e0f6436c8ac104ea05c4453839914e20c8c07081930e6e29be53385f90bfe2a5c0fe865294cf07d41ec83e907ca15c454b81fd14cd09d61ec8a7107d20f943368a970bf215c418586c883270f6436c8171114e0e643b88db482e30f645608881076e29c436c83e5076a06345888dc5040a3ec42f385ff1212252c54b8beb0ca62db416a868d03fa2e141ec83b714e2220456083b51f622a5c0fe819301d6046c0b88deb011629bc3b9902b0e9a2a6414f8274970b21e419180e30e6e1dc46db4193876a064c9154b83876a35ca5c0c4cd01012dfe09c83d9160224dc2c18b7d87da25425b7c1390b16163c5a9c96307da24f2576cb5316de0bfc5768b7b887604dc22484410ce20b6c32d8e391c7a268c09c83e3004a0f9426684c90e72288c5bd80cf124210746d64b7b891e21c25b7c13707b21b641db8ac114e62da449f80cf157e22042f281a910b52da61f183e70cce12625a9c3d90db62d4c17f8a37099a23c406a893696a71b641db888111ee033406a8abf098224fa51bca3711de03344384b2d927a035447a4b2b95c2247c48e86cd12252c7e4678918962f2abc58ac3051af92c4e06a8940960325dc36d895895f31984557496d92da39a2436c4c110d92976224802b14b929ce223802914e52b0658b86d90da6260255cc6730d22086c71c4a739b8a04ca09cc13907c6037409c8137088e00a47e34a33819e21e24bfc44900560e0412241e98056007c0f481f092e7256436e897292db25b44af86d312b525b636e86d512fd233e4bd86d512b11f6637887d886d303442668876837728cc49c4139919e0da42248139037625b448e4a3d8056007c2c1858f21b90da61b481bb83760f641f186a91a1d0da62248369119e25b61c2802b14790da61b488cf07b225f43698981027229c4224802b12da29cc1204ab587d20f8c0e581cd11f2259c332855a94e7112401592030d3a0912537c0250882027404f85ff202125b61ec813914e206ec224802b12da217415e80b10c2e0db4781496d92da29ba51dc2bd10b90da64678a3b06d20dfc47c8a7307b21334556c50912b929ce1f183e714e6196424c4a7390f603444a0475b87d20f8c3ad47d781a221ea1b4ca3b0056007c1b4853b03da163c4bb453b8b0625da1b4c8cf03760fa41f183690a761d6e32b855a8a7728ec4b388d7089200ac47c86511ad207443ad87d712ee090448b896f0a3a14ea51dc8cf0376112401586550d661a5c1c2824491b30fa41f1855b0b16445a467c13903760f6444388cf1126236436d86d5112a225c4d6c6551f71236646c8885119e224c33882db0cb638e44f889a291b32234467889307c60f9c46c88611476225432a89ac94770b8c46788930272221c1ec83e907ce1a8c3678897071636e432c8a3a91b3233c2668892919f04e444381bb07b21b6436e86d3112a223444b8fb90cbe1984445888501a2218428d888d035220c2441c97312f61b2c4bb45498da225ca17fc65913d104e617f81390a92068442b4549888e00a42a4812f032a215a2a4c54911210bfe224802b1106090409c82ff0566215a441c2ff027229ca41bc1d10ff91cd60158e768c9b0ae428c42ff82720bfc1bc837306c219341eb833915fd1936224802b15f10bfe09c844907c600ac122836306aa2ab209cc8370c9a0f8c1ec844700520bfc1bc836106f604cc09c889511261b2c44b816f0e690bfe32682ff037620dc15a83d91602235444188d70d96420c46c488387c6220a17fc64d056a009422088cf013e028c1d383d706060bfc19b8ab491070df43628882956b086c00f8025226a02d2467c64d056a111c0148ac106f20d8409980b10e6920de326844900560cec25c88370576090241bc64d0676))) (q (q (ReplayFast.packedGroup 6 0x676015801f004a00a444681a1215905f603984490056246c0be837315b105f6039891b11ee07bc0ce817d10f106764ad807312360674273889283771124015869d06c2064e901824082fb216c0d08a2c808301cc1ec86b502fa2bac44180410d96246c0c981bb03df06b442d41bb87b21b2c0dd81ef074623dc1eb8363067228c20f7c3d90d9623dc344866b0892111c015802912120e7c0dd8a1506f2224c09981ef11820cdc25c824683df0b4c18d822111d207dc0f783d7074e229c1a5811d0ee2333c39b817501aa039443c893f095e252a110c4b903df0ce40668878832705f403983d900821b2c48d86b511062bac224802b065e064c25c835f048d06ee162885a83270f643658199034a229c44984fb129613a4255893e80830f640be86b515d601cc48e81bb12820104265887b032606940efc0cf1129064e1ec817d0d6a146c575404183762504039891d03260cbc1ec817d0d6a220c10d8aeb02720fa41f180250052236c1f689670cca07bc1ba821f0082354418a89a506be077a10fc8951282033c43d41bb82fa01cc48e83d90d6a220c0dd82c510b906ee35a83d902fa220c10d8073123a064c33381ef15d60cbc0dd83d683df1124223830f074627820ddc1ad10b9064e0be897d00e624741ec86b511062bac47c831f03260cdc160857d12de161c4b390e710161f6c55d88eb074a0abc6a881a510f6033444a4193918605f447c81931186259c0e7897d0c8e0c7c87390b91019064e0c9894102fa25f447c8647063e0b4c1ec86b511062bac2b9858512de236c0fc866b098212ac33f887b129a202c07184030fb6370c35c8562832705f44be88f90c8e0c7c039891d07b21ad44418aeb027206ec4b7867f10161f6c0f788c303f2087c2c288db032610643e8885d0ac60ce40d5872f0bda23aa10fc59b09961f5a0f7c3d902fa1ad444181390b0e16444b383ed11b506ee0be83d90d6a220c09c85730375072e0d683d68377259c1f6857b1261064e0be897d0c8e087c4098743063e3f140e588d700e6247406a8379112905f635a817d03260b6c110419387b2064c0dd84bf127a0da447a41bb92ee1b344ac41938b1a160c0c98967027224c41f6894103de12b44ae84f51299064e2c1821b02fa1ad41ec86cd0326254411084cd0b0623cc25f81ba832716341ec86cd0cd6007c01283e5032609c40f78937098e12b4439858f128a15e445d808101c6254c0328327080607e48218c130fc61aec3b441ef843605f435a8221099a12fc47781ef039e0ba20f7c4bf096624d42c181ef05d3163c45a41ef90e200ac00f802507ca082c03281ef010232a42018579127509c649284bf1241064e1ec86cd043605f435a813907da24942bc858f125222cc11088ed032612cc4914193839e0c6c09c83ed0c921a2423c86f1032508863388449088e196c0face3906be1a820c9c51d0cd6188416982d511da0d7c47f417d8d6a01cc09c83d9165612fc48c890f0b06132448a83ed121901ce09c83d9076e01cc35a86cf16562b0452584c9097e160c0b8c93101c325041f6896680e701cc4c083d901c20edc4be832502e2259c32181931c4e05f20c9c07313020f640708881076e25f4192817112ce07d454a84b1129a190c33490111dc622a4485839905aa03943af83d914e2064c2c88a9883eb25f409c83d907da2504873880b102e1f6c0be901111523b8c48581f5095625320fac66901ca299c822417d94e2179c2ff85f90ca62a5c0fe882482e305c41ec83b701c201cc558898082e30f641db80e100e626045388573152e25f4192817102fa2a640c98a950272194c14f827111ae0ba411082f90bce07d217cc745102e1cfc3ed855f0c3619fa174c3e5083a106442e82bd1aa509c614f832507ca09c41108aa7083a10640e28ab50c2a354a138c3250e7e1d143b688170cfe0fa41f386190c7e35d46dc890a83eb174451d8616832729c40fc81f7152e245c329417d87b2161c538417181c20f641db858514e10386039853b00e604e41ec896701c205c458040e180e6259c09c80e112ba05c6264893107da12fc4a040e180e626042bc896f12ce04e41f483e70b1e1634461893107da2504263865910f636e40be890b03f219b41ca82d5098e21ec1918065095a25340718d89134d01ce1ec83e907ca1b6c576807301c205c44468ae1160235b4901858312a618944a8858f11760c840fc858d124a2dfc263887300ca289c4788335147a0bba0b8c0e115da01cc09c84bf02e2064c2648a410409064e0b8813916a6064a0b8c3d9076e0fa41f3858b0cae15d42668583149624f445f887712d612cc6dc83210cda07e44a4890708f2038c16a839505f21ed4250840311610386576807307b204e40708171097e09c40fa8a4b0992160c10241f58272112422084b31b8a40445c18687099a13240fa85750b06181a0fac5e703ea24b44598921124e248c47f85f90c9611e416a82759e7624a20facb530bf209d41f688e3117a258443a894703ea241213ac8df116a24ec4388935120207d614f866d00ca038c0fa42718992163c5b7892c840b24cc4b483ed128505c61ec86db07ca2b8458088e1040a25142c783d9160222ec19081f7053e15e42c1858d12a625444928b7f0806131c82088730fc61d1486040e195da01cc1ec86db02e22c0447088a10b1e) (ReplayFast.packedGroup 6 0x249c321867f10261d0c13a83cb0baa185c2cd85f912661b4c1bd890c879724bc459892711962a3c46e89170b3509d60ba82b7057a23746d988ca84e322cc0ba821b0a0a0fa400f83e7004a19c42668583096609c4077886f0102249c491864f12620c9c071866f08f21954557863d12661a1c34b88ff05aa0e7c1e5890d04ea0adc46e81f70ff635d213ac0ef126219c410d8ae901de24c4338821b07d20f9c32a863d0d2e23fc16a86870b06249c30b85e70af209d21e5c175058a06b405a414d829a163c497414d8afa05d4161821b01de24c41ba8927029a24340d68337153e0f5c30b830f15d1053632180ef12620f64105814d02ea0b0c10d83250da619fc499880b101a36bc55787db0eb2237433081fd11da20946b485e71196175430b437582ea086c32e85cf07b22abc49986d3121a0b140d689c083770f2c49f417590ae124c1ba81bb1096215c10d81750cbe2abc2a184c507b10dd625f8374879724bc1f689648377121409c8575092614dc26683cb037514de2ba84930b8612cc29b83cb090a150c09c83d9109e08141f686d3125d14de0ba83e707ca1a4436343cb8a860f641e5885702ea197429b45c38aea121442b849306ea135a2c4c86f07da21d22bac54309261324265857506460c9443c457582ea15d42c4865d109d16262a1885707b21624369858512c9162642b821b02ea2abc2c289688af7197433088f28aeb193c2a181750aea0354068886110f20e1433f8865101a1d646b4457582ea15d447b8879019e0e0c44945758a860f64369857510ae086c0ba886915f221f22bac175019e20c41c1883e8adf100c659456385b6198431e453b8dba0f62249c49307b113a61f483e30b9e156a249c4930a762114274884c8a9325cc48c453b82ea195429d884c8a87124c422453b892621140ba86d510ae14de55c885e89d31b7442d44e7801a343225cc91109ea247a1b4c3691189124e57d8174879f15244ac43c78caa2aba1d2c65f13d10e7632f8aae86eb04e42c184c903750da61b484f911310da627a88b701ef0f9c1f280f70951027e4de809e80e701cc077891c808303bc020898086bf071455a434b8cae236219cc5b513c50c860199022863f19e440e431d876e47f20dfc543037d0c6e19585368633154c736429386761ffa104c29304110be602f909e85e3093c52f42e988ce15ba077c6a301dd024e049849285a710bc7a442b588ae46ba0d5c1730e2505f61ee871082eb2174077c17507b203bc15a8a6915d606ac0be844900560b4c1788ee304890b4e1ec80ef056a00ac00f80250052216c36b90ac82eb06ac1ec80ef056a05f4223802906f2234c1b081330bc904760ba811d199d0b06224802b05770ae412042b582fa146a14dc625093107a646388bd115e074445641bb909e21241f6884a81df0bfc07781bb125a05f40d5833b008225ec3ff867102720a64127882d05361d6c12d81e90cae111c1f483e7005236e41ba81330bca224214dcb53027107d65be89368377133c0d584c301de00ac00f81bb11ea0dcc2c9858903da268a0ddc8c901df06ac0be8041037607d414d80ef099e130c43e80d112850a6e19d87ff058a163442441f583560cec14d858d03e906ee0d5833b082a06ec14d81f58b06086c33881ab008204e42248447040a23ec32c81f4853706ac0be84b9089200ac41087fe837710540d5833b02fa12e42c18041027206ec24283ed040a238c3ff8717057622f414d88d0837710540d5833b02fa12e42c18041027206ec263820511be1ffc38b82bb116a233414dc31b053506ee0d5833b02fa12e4020858f037621f443388630ffe0c6c14d82bb10c906ee18e81ab067605f425c85830082163c2bc82b5037625a447187ff05360aec46842b5918a1ffc162883483770c740328a2703ee07e447241ab80e606ec0d542af8eba19fa0d5c3d900e605f40d5891a855b055466741ab8dae146c489417d80e605f40d581bb9232160c48a813905fe243c1f6858d121906ae0be81bb035a0ab40d586351b410ab6020885e83570f340d28029097e007c0d581ad03320cec338802b004a12cc07d831704420dcc4d182251f86215a110c22110d2221406788ee844328dc44580d110c107be27b894e837708840dd817d05fe0d842c181ef00821124015824704b2163409c9083040906ee0208449005609141b181bb112e139c4af4221889200ac110824506c611240158ad9008225ec6e2838e844305f41bc837305fe2cb444841ef80820ad44bd83cf0d92112439a82ad15de010415a8dc512f505f61ec8221055e0b040be86d7008207bc51c42c1858a06b453442af84420f640398a71055e184c58742af80e605f41ec86d712260abc02080731b8a247a110c04100e6088448f8dc507b205f436b80730442244c160819710890b06039822107b205f436b8913055f0abc0d18844855f01cc44d88fd0d1a0f6436b8913110e0d2c3b884e9121e21b41ce82d5008201cc48f83d914e229bc807422187b205f436b80410056007c0128029033a07bc5758a69215a0ea40ca8641114221cc0dd890305aa0e745008771201e41b47d885ff12a607f447041ef87b21b5c0ce8199035a06ac42b883310be20bc0f781bb108507be1d4885705aa1a341ce834b0ee2403c8368fb10bfe21440fe883c833b06740d281ad1061)) (q (ReplayFast.packedGroup 6 0x5d40d18142833b068c28d407981c207d42c9817500f2067c0a6819d057e0cf20fac14d0d2205dc03b86730d220cac0a6911703ea067c22483e900560f94120859683eb0fa41f18d9e833f0b0c03bc14d02ea01dc15e861706de297203bc14d0d2201dc0bbc6550d6501de0a686730d220cac070817502ee01dc1c28891202628da0bbc14d02ee067600680af02e905de1ec86730d220cac070817505320ae41278549073a132c1c2838e829b19cc25a40f788660382071c48f1d8e144c81940e1843e0214070814d02ea038c26684bf032e12cc07b8583033e08141cc84fb065103de0bb8085112212fc5bd8a3681c7021432a867104b638e434b83e5029a09d40bb8cb501c205d40718b1f119e069c0ca81ef095a0ddc51b817510fe067427c889681c705341f28cb502ee038404281750b1e160c2bc80e3032a07bc256819f040a13e40fa40e381c606c425d81ee81c705cc0ba818f01ee0b6c43989451206254c45d895f00ca0c9c33780e3134e0b541cf81f91b110b6e1f2850d06d212e436a887d129e25c4032856e84eb021400f802504ea02042c7858b05b60dd404242db810a007c01282750102163c22484410b02180c0ba80e10156029432a867104b638e434b802b07ce08a41ec8b1f220638ea13ac11301c1096e0708085029a05d41f2824f08f20294089829904360c1c1828449003e009422080810b02180c4df421f82ee02140b7865501c219c40a683e50d222abc19584790226086c57f4177810a05bc32a80e1029a05d400f802507ca06840cd81a307b205dc2c5858301022c7c23c8aae82ef0f640708175034606240cd81a1010a05bc32a814d003e00941f2821f010211e455781ef095a07d40bb8a34843f0f6404286550b1e2c5c58f416f80e603840ba81a1034e02141f183e701de05bc32d849901de087a0b7c895010a23e417f8b1281c302140ba80ef01c201040398293058a25da070c0e1010a05d4224802b070a05bc19d851882df03841c280850caa112421d816f04b61a4413a85df0d65096e0b780e1074a146c12d416f81c20e140428671070605bc7378ae884b701041ec814d040a07d436a837d146903861ec80e10436093c1388c6b078a2462070c3a7010a038432a82db0ce2111c1f483e7005218f434b813305c605be3ad834b04b605ba1bac4bf06e90b8e0428655029a27a417143a7810a1764070438f946e2242070c0850ce205d4070804100e60a4c13882c510590bee224843b088238f42f240e185b602140a6817507d20f9c077804100e60a4c15c834b071e038432c8db885b702140ba844900560cd416d804100e6193414942db810a19c416d83e907ce196c31e869712fd05de36a820482df27040ba408582ee05bc0ba83e907c6009422083d9008219740428a7d037606b413882fb057e28fc19b81cb061e0e9c57480a3016608cc2ad42fb82de0f640428a7d037605d40d6827102ee0f6453e8041231a19741f483e30056007c1bd837715d21c6a138c2fb060a09c2042c17702de010432e83d9029a05d4224843b07c611041f285cf09d2161c6ed83cf12da124c71e83ed098a17940d480851b5a107451144c582ea007c01289c116ae47a2249c3850706445a1f6c89711261b4c44343cf86f60ddc88b43c782ea0f640dd82c5016906ee1e7897a82ef05dc1d281ba83df0f1c4af81ef11550f1e1e388a109ea227a1e3c4f909f625121ccc969128e13ec451432987da24d20ddc16f008105de0b78041029a05bc10281bb089200ac0bb8af7146905de36983d882df0f1c0bb816f0652167c0ba807307320ea415f81ca88f3305460c43c782de0ca40c9439980e60cdc2cf437596a6053219ec54907b10cae1f483e70ac50ca60bb816f029a2c541ce8b5285c717941ba417782ee2c541e5407580ea4202120cd6d048104760778175035a0ea415c837906c21904515889514e6242c43d811d02da22a20c9ca6907b105de077897702df05d410d8177058a0f640778329079625f40b788f9065e1ffc0d68aac82df05d410d83cb02de112401582e30d3a064a171c2e302ea05bc07788d71536373c461432982ee03bc0ba82c5075219040b7832911ae21ec4be8967065617dc321880d0eb20cf46b388f8867b05d40b7844900562b62194c17502ee05bc161c449005636bc1204177843605340ba832900e636bc557839d079635fc31f8661033e06ec51a832507320b0c477893911be0cf44458177078e233415e85d50c2e179c2fc893b03fa389c41243c7853a37846b4433d870a20dc46642c3829a19840ba83ed0af61ff406881c50b1206a406a8375070a07a4161833c86eb222c1f6888e8653086c19483cb00e50ca6194814d043624541f68375121d0ca610d814d06520f1c1ec88810797197455743c7843625441f6893706eb0e74039432984360f6444086dd155e197c32e81ba84eb086c1e3414d925a086c13a814d06520dd41e3c3c700e50dd60a68275121a249429d892e8653243449289330daa0f6213ac14d02ea09d4160832907521904496821b155e197c32a84da865309d40a6892507d20f9c499892d04360f64368892f0ce2195431e8697089200ac57842c1858205d215dc2b305750b0615982c102e905360a6892c84eb03bc4984271849e0a641eb414d829a22cc138892f06520f64077893106ea) (ReplayFast.packedGroup 6 0xd3c01182c484570d5c122408384560b8c0288c2f086208dc01e809105aa09ec15b808285ab08ac1718ee719d633b41ee82d504920c9a15bc237056e09e413d8522864f3b9c67585a319de264435487a30f4237bc89c85c5199e14a481e843f1c810bfe2d1808705f7114c1ee85f085c705a464442d78cea19c42cd401f803e17f2078c01f01e103e600f80f881d3007c0744271803e44da120c01f1c51074e00f86948197007c226402d803e00b2028c22b02d202446448c2f04820b5c17d8cbd0162014421885531bbe08cc17191011c82412c92f8f37087a10fc1b3833307023a0c03fc1110d821a82028c431007a30bc048807f00460144407924680ff338c67084310096021c01e8c2f08a60f74048807f041608a48d6880f036e032c3d18270819700d4125873b0dce074c065875319dd0bee115816919120b5c027803d185e0244730814505fe08a411c8e7305f50c8684687a285ff013c7308145185e024429e816705f7333c07a900720a10b8e218848a85af05a464482d704560b6e01e85531ea50b5e1208ce305ae338216cc20b045208e41528e731b490b5e1258ced05ab01bc67742bf869e0a34121406fa2fe01bc4c84271842e11d2120cceb02d23224773822b857e05a46448dd704e209042298ce5045614a4376424199ca17048828cbd04823382138cce50b82441465e804b19c609c43968fa919da425467042c5846e39dc161c01d0a790b061309030857f33ac6eb816919120afc7678ce0857f3394229819c8083144c02042bda0e6405a15dcfeb1ff50ace1368fa8840f20a410342939ce214f213acecb0f4109c64158f8d1ff5096e28384ee841f385c011918083bf48ec5b8416982d2077c673820f04b6179c14c841b185a30a40ba8cbc84b7339c0ef820f08d6106c10e915d19dd087610e87a08483339491b90de843b1e2c10e420f99ce083c65e8ced0443106c0fa901683cb00c402383dd0f4204e43d081e50f1619b4876421f8cea45ca10ed0ed0aba434a10bc51319dd083e92881de840b00c43d187a10f4a1e0437c83f10f5e0fba0fcc4f71f9507d604383dd0f4235ec3c58d8321da17a47ab41e5810e00c4023845308360f743d187a10f4a35ec3c586f91b063dec8768fcb00d607f41d080e5042e1da43f1855f0a3e3f9a0b4c16903be3a3c67041bb9f4a07f420d90611f560c9c0f2416999ca06ec0ef829919ce114c20d81f908ba32f4043916d02d2031c0fa41f999c2077c7dd8cec83eb011c20d83dd10023e948308fab0f4607e419386e7043a1484375874083e3114c20d910722da3fec7d290610a3a193c3d281f90df23e5c193832083df134c2c684d483db441c8b6864f1dd9077e67381df10021e8c3c08ce103da00bc01f90610416154c70641ed88363b1c67241e98d521b7a0efd0d919c506ee0198ce4833f3934667419d891e2fea0c9c03308a6106c247916c82eb011422c8031041d04ce26d813309b105c60a086a482df057426f8d2102e2345422d81751a3e1b0c35b816f1516098c68f8d1d1d021fcc0be897904fa185a0b7c15d0886388426f843d1896313c05180a1003202a40b7417582ba110c71084df087a312c6278dcd0522028c050801902df284c8f4816e82e33484284815d1ae2098c86d84272252347c80e855d0d6e126c74a416f9d6634320a6c0a5013504e616b82d90dc90496333833105dd002e092800b1dd504ce3318e54823b121482540f78d9e1b4c50540ef8b462cba071cf8d2471038600f8e65243e35ca06fc41b1b25021602a8467232d01e6212901c80ef0d540a08073a23a091a012c41b1b59007e09c801f004a01ca020c4531f7a1e3c203402b88a63fb4238402980963b02012c0ef004a007c014897d0986007c0b74029804a19e404280290b2216145b4801f1186259c8d088f8805319e403b8025097e12f40424025876e007c0ba8025075200a401582c1008204740e580ef11ae0cbc562897d1b9e23e203bc01f03250106015801f0052064a015c025003e05d4224802b057603bc4a083a902ea0a4c32081a103be21ea014c025003e05d422380df058a03bc01485830b1a05c2014c0ef003e112421d808512fa16442c285e30c2e17fc461894111d6235c1af8645150d0096020801f81c20094014801f00ee0f6200fc37d00f2007c014802507b206ec58f86710caa09c471c82fb112101e6070858d00f2007c014802502ea0f644b682c5138101e603c80e1003e00a401283d912da10cc1e3407981c216342ec8029004a06ec1ec401f80520094070817507b2007c0d384cf12d9007e1ec8029004a038403c801f037612dc0f7401f81c203dc014802500f206c41ec84150d4605d4015801f0b22161416291e90baa07b41bb81e901c633da03cc3d902ea065403bcb1f0b1a25b2014c0e1004a01e40a68029099612f41bb84c907b20fb403b81330da628ca099c0cf10f900a603c814d01c20ddc012891f096224441bb888702ea111c014836b026613ec2f28197113505360ce817480f305d40ce80e1099612f41104077928624fc369890e804b05d4015801f004a11041f286730d220cac0a6807700f214146bf819f035a0df41388a73079627040f882bf056607a40518cf719ea32fc6688ce1028e475a0cfc69100ee19cc195819f1b8a0e1a0cfc0791afe111c0148371026a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87668881d7192d00ae0e28cc300563b3c64241078026114c1ee805101220904083905f043a2ddc01f85531ea60b9601f8c0b190e01c4804421d8a2a325c2a98431209612141c741078b82114c1ee8091020e087461f905f16ee323c66a82c3807606f433e801f85e6007c731424180260904172803f0aa6433c7a98c9484f7348c13d8c9684830144009824105ca18ec16142418482343a172d05f00a10b8e019912c820f14540e28d111fa6003488287a30f421e9414c8c970f021e2c37c810685873b3c64742b7828a1ad4281427b9dce3442120cd23043b117400641d98d9e28220ebc033056d04ae24d813f0255073635481cd1e41060e6438c0b04a247020a9c5290ea104d6128835520b9004e165801280530cac014412b9ec60ca42aa40ff9322349206fcf7b1b06051413186ef0269013672b8245051e0a2c1ba40138026013422980510a2a11d43d18e2f027e396c666404d81be013c053812b007a0144009809102a630ec026818301fe341a0c1c0a7187610c401e85150b4640fc3d18e2f1bde060a026c0a7187610c401e80510a2a114c1ee809119a62ddc683846b1ffa01320a9c0df009e04ac01e801300a202440a981d70f0e03fa0ebc51508a611d43d587330f521d543d18def1c5e10c404881d7049607648d485292486412a0ecc04f086200f462f813f1e9612141fd8439013e384c07e810f022e3d3c0c041d7886200f467d8c370b46060e79e813f1e96121482583fb0a52489421f85c704920e7a0a9c0510a2a004c22984750f461c8406f804f02a617940c192211cc1060e28a845308ea1eac399804f1cc205140c183c519bd054e28a845308ea1e8c6f78e2f07ba054c09d8b771cb6349a0a9ccdd19a2168c1258ea919bd04ae0098051025632fc19e8cc2825709ec22880df00a2004c88281d71a2211ac120851519e6114c0538cff009e39840a2829108d611d43d48755049630fc04881d902a6027c09581670585076628a8453064211d20ebc01304f6037c88280a719fe33cc090c24b00de344a06fc0510a2a037c64282e3197d037e028801301be04840ec81d704390b66021911e843b014409081d9043a43ec643421d80a2114c8d5813b1c5e396c64c41d98a2a32341718cf082431454229829908ea02d43d1872120be16ec1488f0d1c4a008c0a28247068a0d54643813b0241075e235821d1599054e66a833d19a1037e28a80df08ba325c1718cfa81bf037c64691c31a0d037e05a851508a611d43d18def1c5e1e841ee81530496037c6028c09192e2ddc2d191a90b92321c29685310d4e0d5409f8f571e9621042448f410699054e82f8c8a813f013c16c401384f601440488cc918ae33e431d8d0f07323254027803d0026348c04f80ff9cc2059c0b28292813f11ac0288cf907323254218803d0a2a114c66d85bb009b0a4405d91a31d461ad42428f3307fd004e67c863b1a1e0e6464a80a71a0a10c401e804f0a2a31546288c57012240fc3d187a90f5638bc3ce873302a60e7421c843d087e027c1cf813f04923d2c8798485091212441ff8529002616ac2d487950de6208c40586ad078a3d0c35b831b0dc5004e09f8515207e1e8c7178f4b09221eac39980ff0f4a013487980350f521fe439d845307ba3f9c00981d903ae0ccc172820d053e0f1439b85f310461af4356439f86aa40f41228097244d0e76218803d24860fea0a9c515207e1e8c390815287331454171438f88ea1e8c09f90d486eb3d648be433d8a660cf21b4c485027e13b21afc14510090b2e9228050843f0a1c10f42a9a3c6090a083c417008e00cc7c990ed00d6041c1f8427b855209ec05380511dce18ec8fa863b08a60b2c845434b80363e02165cee7014e3ca466142c59322344a13dc2a900a209ec04882cb0696185420d8047159a1e843d2878b0df243b4162855d0062473c035820b0c7237e466142cb81220b2c1a5cc0b1e16323a165c6150836011c56687a10f4a35ec3c586f921da0b142ae803100d6082c31c8d1108ba02b46618d8304c60b2a19ec4171fa600e46f8432f828a088a193c5650b610aa613d82a900a20c9c773832f198647d460d432f80a20c9c7738cff08a6013c362832f1a250cce3d187ab1c5e1cec3998f4b23620762197c515078a422c3d587330faa060a195c5551ec6126c194c48501fa4732193c60f0b5e114c1938cff191a3cb47d6841b027e12143518f84864f145430785af08a60c9c7968fad090a1a8c09f91bd09e50c9e64780df19e50b8e01882b782063e4a06fcacd1f0e037a154c27b08a6014404882b71dce10cc67f8c3f1a2214548db847519861e8c3d4804f0e421d542da8259057e2b8c7ac82d503b60914131801d0102082c15483c51a250b561a28355221e335215bc27b08a6014484580b50f4a1be415b908719190ade3d18e2f056e106c64792431e590ade3d286f90a2a0b1406f8c8f085a0ada162d0cb191500ae0198fd30f461e8428a802a856f146c4ee427b8c7601420f8c0890ec900ae20b878107de121c246848507e214a43c585c108a60f7402381f120c23e947c98fcb041608442ae866d01fa126c0f6827b00561664264895502721dac3b2427b8a3607ba0b4d179199d01460288ce681070d648ad405182d232240488083185e0144309827b21f609442f28143151909ee12492351cee) (ReplayFast.packedGroup 6 0x164c6800480d3105c2298ffb0f4235ec3c58d831fc609940f64005880200140348105002633c40908c8d1a0e05346828f2d090a106c8268a6d03ea04dc2728a1119810536018841b1a0e405c83087a31bde34240e691c88243341c7738d050b460f746ee8cc1022b021c086cfe721a104160348cfe818f04540868dc880d301a42008013000a031c68890d9191e30fc61e8113086604146878121014a3dd48be9051041608e411487a30f5237ec3908755029a16d413182a504920b541224121998620ac6bd87a1058904160908d10818f031c03484010026001408290d91856377464a8c0b1e5a113c2a584850b66141c82887a31c5e09ee27586a315510416200801321b2041407f41bb851a058c0a64105849601bc86c84010026377464c40ff9bba325a063c069000a0414034840100260014063806304d23b9c13d882b1af61e8407f40c7818e436464240c78096031c41582b31af6106c3d089911931031e063827a820b041422984310496047466684530862092c08e83dd010e012c69385a30f3e365a082d0d90496325c0378c9880d333cc216800519f6100400982b7197e3774645841b008e3e94400855d0f4a1be40dd85c11e5a152c017806920c20414105859b19fa12fc4d1851317922e2429c86510fb106ee67984010026001467d82b7197e3774645841b1f4a15742168c3718660f7467c82bd19a20b441248fd102e2489426f8f1703750b466798ddd1916106c8e48cfc856f424c41542418f9e0adc73040c98f2e447a060c5bd022100162008013000a03246618cf3187a33fc61f80c101a7029478882391ee90326200801301a6032466040d584820442064cddd191a106c2298507209a1e843c58797206e157406440d38802004c069826901a9090600e832681ab10b412080d484d33b9c6ee8cc8848310b412085af0c1e141c84283208483436464a40d599f216bc773860f0a0e322c190841b22cd034e21684010026114c069824b21b203546ee811d1999035621684010026114c6058c07190a414428387a30f421c843c58797052216f4064855d0ad60354011804300ae203c70f8409062e3e441ab849b0d0a044426b40d5852211ac7308ef3028a46e2064c5bb052211ac06440d388a632fc828850708d637743d08c8b0f161e5c20d9037052216ec2ae80c98c1a1ad46e2835f0a0103162868d1281834364647407389be0b42002c0c5000a33fc7738431007a30ec61c804b08a63ff4271905103ca1e8409b8d7b011e3dec77585bd04c605140608cd2800b03140398c2b0802004c02580870bce114c1ee8005082a41443d187a11fce35ec2d0808f1ef63bac13181450192343c5458cd481933b9c62b833319b50016283804b010e114c1ee847105f61e8c3d487a10f4a38bc39d879d1af61e2c0478f7b1fc61014132826902ae0904336851f09f6186430e868b0abe13ac27787dd0fc61f6c3e18769101614d406980cf01aa032437286eb0426001414e86e10cf60cb2039c4010026031403982e6823b144c23a87a316ca1d4c294811c80e71054025808708a60f7482887a30f4238bc7f38d7b0b42023c7bd8eeb04c6051419e8ae51c6a121409b834d04962d94294904b19aa0d54039434d986630dc6798cd10b7a030219ed0510f4235ec7bd814508a6012c04782631dd60f7404387a31fce168420a8d1318c6319466f83338b7a0504060c07306ba044401e83fb209610f40608e8a85cf031428384010026114c23987a31c5e1ea43ce87a11af63dec3c5840506660b9c08984330652344a173c43108a611cc3d08d7b1ef61e2c20280e51fc619b43d4879d0f461cec717804b1f5209a413284010026021c2f382fb093a16942d3855f0fba1f8c1738c6102260ca2173c24b0fa61da4173853104260012199ccf30862044c67e832b8a260ca6354849b15ca13ec24286df0cf2135a190c44f0a963eb478283f885e70fe41fe8495092e007419386af0c79075e0888f2c818f106c0eb40c5818e0314200801302820c6a063c0c7191e33cc86c8cfe818f0314063841505e60c6e6bb8c8685e716f46038c0b06aa41443d08d7b01be10f426f9225037704441fc41b9887a3aca063c04b08a635dc2398fa90b76321c3d0826306aa35ec1238f7b004e463a062c41b010e179c06290d903750316017841b19e206e47d580c7018906e6229804b08e61e846bd808d0f1610140728fe30f4a1be43d18fa904ca09a41ee90d90cda021c0178f1d02721b9c082852103710306060812e83cb141c3869050837707940dd42d186ba037a062c0c514d907ee86c802f008e02ec04483dd10021e8c3d08fa50dce14840fd83dd0e2a1f8c297855e8597145402842419af61e2c6c18fe304ca147c2af87df0b5903b6076855e843b48dc76341d7810e114c0f284728377457468441078066011c20d845308e63ea40dd87a11bca475a015c013020e0b6c02880130056114c845821d182e075a083c2cb020d087679287a0820f0144229908b00a21e9437c81070026305c01541f18b4207c2083d087190900ae0098051020e00ac922821d08a60f746658b770aa632ec8e18c852136390210ed24503af18ec661402b820e004c0158051219e348c66491b71d1e3412015c051005618ec687402b8026041c028802b1d9e1454056821d236e0b4464681d719fd)) (q (ReplayFast.packedGroup 6 0x457a0f8c021025907a64f88546838b141c7f841078466044c07f834b06a1024e7a680931c4903fe119803b0866044c39c8ff300a60f441758342808316ec119803b0cfa39646d4834f1d060a2c89a402b8466183c9268ddf0a9a0b5c01d826116320b047288ef91f320bb435780810c7a12ec2638482800b00140b9840100550096360860c800b01040028fbb004901a628384ea808303fc020841b0096009400290951f5101060f480ff0082009400284530b76041c20b8d131cf61e846bd80691b05041e083843308020144089845308e61e8c3d487a11c5e1e043ce8d7b0f163dec202832b1d8e344a083c0250b76012c00284011b5a3ea4034c2631b5101060f480ff0096009400280691a0a323467f854d0c1e08cc21984170b3201046844069820e343c01285e7000a07140344107800a100476781fd020d07a607f81e904c6424c6c141e9800a00fc2a9842d07fa10fc6d44193853a1b82083c00508a609d423940ff804a00146ef80ff0836041c6118c1f0576330c4fd811593e2044207fc40100a200142298107190a00ec11981130866020407f8115131a330a08ac4330466154c7288ccd0492047207fc005190a00ec219840100a2044c11980810086009407f8cc91986153430784170b323334020c55d0081041e0128c17000903fe86782691929009601283dd08a60014200805101fe3a1464b841b022a332c14c8c5d18b207140838e8f1a21045608a907681ff009400280ff0836105c64b82db1a2103fe01281e90802014407f8ccb0096001422984731f521e8c131878103263b1c688419398be316c01f80711b5103fe6918d07000a003468880ff03f617bc66e41158fee09f466e81f11d250096200805103d20454110819308020144742822d004a405c3d1878105fe0a520c9c22d1a1e10040288e8503263252116ce8f00090886002822d058d04560f48401022a0142012c4010049045611083dd04e6105c16485a3057a045466142bd844209cc20d82c9000a154c15e823305a2044c39c8e51049201bc68442d1844209cc20d82c9057a168c22983dd05a2021c3cf882a85a300142a9823302261ce4728824900de333215ec5a3000a0f7415e42c988a63414664882b1af61e8473d8d2484e70884164827305a20bfc66042d1a02e1e846bd87a30f0220ac14acec7198509ce1108005007e154c1398f5305290b26664804b059109ce110804704e60b2668282b319910a5664289b519190886006800507ba08842d18295082a106c7278c8f057b301c086808905c90a56110800d000a0f7414a82bd0bde335215bc14106b204c214ac22104e70f7421685a312560432110c00d000a343c1108c950862393a110cfa50aba00142a98c57185627ec24a84971e2e2bd20f4c1e9044234441398193192d09ce767800483d307a4002825d04cb474c10ec36b207507a610e8265008e106c11081e90566064c67f41e983d2330a132c221000a10047678c8f190a07f40028dab04c63fa46c14221a19e001210ec21d03260014867841b209a1e8c39082d5207508762008051000a380464b8005080207f480b87a30f02433c7638c8e83fb10542ab8dac83f316d40fac2592079060e2278e4082733c5c0884105992e029c66540ed82ba3f5a009c3b505290016002813901da060c0098cbf186230d414c8106802704e40c1841b01da00cc61b80050532100400982df08a60f7405483d519f604142838cf91fe2211c8b6906110a626ac2c6848d1072408442c40ed827230dc0c1841b000a0a64200801305be114c0fa8cfb07aa32fc043904d05f61e846bd878b1b063dec81b815903fa147c076827283eb04e40c18401002600140fa80a9044232fa0fac13919e6060c20d800507ba10b476488471f1633e20f4d23d0a26333209cc1f503d2060c0028299027105d66bd878b03f23dea09cc0870062011c20d83dd1f4a200433687a1027205d20fac1e90442060a0f4c1830326060c2008013000a07a40fa841b043a099405486150c55099614c82df04c9087601880a90c2a3b242f38d130d6e282483090bb20da3af20facec9198507a60c1841b000a0a64200801305be114c0f48d0f1992315c05483d51a4641343d0878b085a40dc13e8847138617a417d41e9830600c420d80050532100400982df03ea08740f480a913be10b4132cc3f07aa34420f4c21d008e106c2298cc31996413428387a90f421e94216879d0f161be481b806b04fe157410586050b3a1ad4666867903d1087630988011a4e1e8c28386a91c5e3e4c0f280cf09d507d60c184010026001420d90170f4637bc018906103ea02a42d190170f4637bc10e81cd839a45fa10ecd13085a211c17d41f5999a073403741838802004c00281831d0a322a0c1c1830802004c00281f5082e099464a8105043a3212082c61504a60412132cc0b082e0a6416f8d99227a48dc64b83d5190907d620082650025060e00284010026060c7428f95191d060e002840100260f740fa80a705320b7c60583d5192e168c647810d011209f40c141f5800a094420080131d0a32142e081f5063500a6025817300510996742800483eb0f4c87d8fd102820d54236838d070e074c33086b283db141c190414d8f0e0f52090c2370c2a094c13f8ef5246a0b24011801d074614f2082c27d01523f6a034c03700d1) (ReplayFast.packedGroup 6 0x330c80a86bf143e3352132cd2b24c634ca0f6c1ed04ca1b7436a8bfe84cb07b45de86d11771095e1328001058240ec6d583ab2462095c81d854d20ad0b1e2138205058d0bfe0a0919e85db128c2054131828204c2132c265058107ee58181fb159d0a564db89d5053e271205fd2591605000614a8000805302fc7c883208003000401482ed05fd0c2617a8fc085c7110c903421d883a0b8a07cc01b01f108262df820883fb118454241eb810e1d820efcc7b13e9073e22b8b7680530004767860f000200a418481cf015e077c68d81fd0575077e3078001058215341308ee103be16040f541df8c1e16bc0ef41eb8c1e00042a68261058208740f5432d9b8a0eac30241b396ce03c40d9432b8a263452193c0511a850c8625280fa863704f466b40f9890203e4254430985fe183c23385af0ad2077a17fc60f0582000217dc6b122350bce02a84291b750b9628482e485d3119c02a820508520ba487242f18d5e0d4c1c442bd97e20af45f942ed86ca40ea175cb4d058d0b9e59f86cd0dae2d02172c5070a16351a16cc13d19bd0b465028a090d96281a164cbf517e61b3c5d742c79e563de418b42bd8d962fd215dc9d5140a1b4c50442ad940e281436c89d485472b5456986cb15a10a765678a7f053e2a8207bca0f01ee27644eb429b967e492459942959dde000213ad25b0f964974584425b969645345fb86cf1761081633b913083eb2e1c590829f16d507b65fa8bf10da62eba0e7cfbb000103ce09f8252809b01345924001800200a468a80011896183c23385af0ad21eb47fc8f69084e008c7958eb50d0a128c2ca82090a7d03b654186db14f1013659a86cf166d00060268001191600040148cf501da32fc7fb920919e503b6014800119ea141c22a805b08ce15a482d8b710826105435a849b1f5d000607680f3000103b600084670b8230ac2d781cf03da183c904856901da1eb42b48c230bd614a47b484271e3247742ca41eda412035430780ec839f01340008467190a116470c856904c62dc435a8f69084e010c75a85072016126c8f54121803a0fea040cf6900ba0202076ccc3008a116423385af0a0e39142b4826316e2023c35a87051af61f1c3d084fd209a126c20a8eb481033cac6b286851b29000607681f5009a00a46488d0108aa141c0008d0b083a40643d087a50c1e1e5c37c82d92415000602680291922340410a8c4708d6170461585af089e183c7d6854b0d46074c0408507209a1e8c3d28e2f0df213ac000825a81db01340148121198a324410a803101da1a0468540ed81da335c30785af03d903b607681cf1a1507b680a90790e02105471781ec839f16bc3078fad08b2311c2e08c2b20f210540f687b71eca073a090c04d005233146808c911d92342c076c04508b2021c20e83db1a36144c102901881ab10741ed8045010e0814826404d9f7e03b47df8121009a014406a802919ae143c139c14b22d104860148ee71a150136787804c81ab0354026cfbf009a03b60148d14809b00a466280ed086600a402885c11856311c09080b1009a047c66b42699c3a39ea0a3c14722d103b67df80ec84a73a743de9146845b123c435420788b2081a076c0291a2a00a47738cc51a16116468d85131cf61e8c71780ed22c2335a076cc470b8230ac076422b807a10bc24a8be4802f366c00b420984b208aa0fdc6d3160d00ae26f91948053001401581fb000a0824674802b04be00a409d90fb19b100a6285815108be012c78f87050f8e140435a8701010e00ac30883dd0b5e29ec0148439082a1822104c02b07a6097c308827f246a460c6e28e2d0c0a15dc8c941fb998e07d63088253222248d20e7c54b089e3cb421683fd0036007419381758cbe044434b916e82df0c24178415b82a20ab206ac5af052207d2064ce712269020620a83fd01aa0fe2015c02b0102001468180051926312c627860f0b5e0324686844f0a963eb421682f2819300bc22f860f0b5e001424780c9083233dc76381fb0a9a1dfc21c85db02ea1a8c81a4081805600140408d7719b102060028c4b189e0204076c0ed04b2036c76b84dd09be14fa076c43d01b7050419c40938a123482040c00500563b9c686848f00964904674404d8b5e09641aa804c8057024c040802b0c1e16bc0028cc7189e340c6258cf7192611ac0648d0d089e3eb477f81d31e5a13840884093800a00ac0408cc7189e312c67b8cd91446034c77380051a1a123c05d80351a0633a469083c50a2e45848b487bf0f7605143aa870f0f06389406d8e9d04c6073c0e882a2810300ac04085af000a331c6818cf7192611ac049816f1dfe3434064c4190ded024e0028c93008e33dc01a8d03042a33a409f810300ce1bec3988f431a4102060028081198e3b9c3078005009e3434674845b0eae142c06487b6810303b4663402b8c1e0014663802b192602045118093091e106476387850582366c76e4081800a0204049d0cf1a1902060178047041211ac0028c4b189e153430785af0832049c7638ce90efe1e240b7878b0dfa01ac105845b080e15742cb8b710f5a1a146e2815b062d00ae0028c4b189e3b9c73a8d0d19d2020466c8093082a00aa049cf7d22c902060028ee7189e312c73a8ce91a1a00ec119804f0c1e3dc420a848b249a0204342810f01250886319829a83fb371481d41fb9e0e))) (q (q (ReplayFast.packedGroup 6 0x41d200fc19d1a42115400f90510f4205ac66181eb1f7e34420b5d0510f421e5c283805508aa11a488f8d11085628a40b591d4833b348400f8451033a47a442983db021a16842838ff11a4e15a41718e8c833b007c689416b8aba126c1a5401f803e3492003cceb192a3d9c66440038006001c086401f9a42115416c835f033a0144287904f000a1e846bd8797003e02c46628151247226a40b583550c16273a00fc04f00a2001400f8cf50496413c3d087970a1e115488f8d19235214a41b48df2803f014482787a11af6001401e801f016233140a88c1b247226a40218d19037a40bc016401f80a2413c3d18721000a0244623803d037a19f46fe801f19ad06761af82d91a420904058819d1d8509066908507071e0b64212805506be024422a807923aa126c2ae90510f521e843aa879706960d641a6824b048233ea1a6c079094e098c17a82a504163dac8fb419d816200f410b835703390cce1a691fb095e0ccc878438fa4220b621afcd2105b20d7c1bac0051a350d7e908850706be092c67e435f807a115423a87a90eaa0bcc1058803054a3efc693826d19990cce21c840c842f143c10b42d99a420b640028d1b0842326467e82150496001468d84550a0e41443d487a10eaa1e5c152826306b202bc666885510a60ccc4dd835f1a4d0b6669080051a3627ec18c8485087e13b480482d886bf16847224359a03a41f46b8435789823ecc21c906686a703345c5434da0ce10e401e842523ca0ffa1a5c4610f2e1e6427f8ca71ebd0cce2d188551ead0bc61c2899a81f3009c07c42d1849633da15dc1111bed097e215920e845711fc2a84199807608cc1794175897e0b420acc509000203741788fa302b203741a6822b0a363b9c0008dd906961704615800502ea1adc50481a3032e02bc58380dd0a96113c796842d066612ac1fe85df203a006c1b7812d063505d600280dd069a08ac28d854b1dce00046ec86a3069617046158d191e5a10b462984ab097e165412f801b203a19d42b38175015e066415d422b8a1a0374773834b13f202d4000834d1bb203741a580010a1a2fd435b89f9000a3b9c05783531e5a10b468c84ad2039060e115854503050d4e0f6837d06ee069c5798b91019a29321a6c34d01b90b466d181ad05a10d362da8fac86973b2406e43338a963cb421684bf0b6619d42ca42f1a46637647d6425f83ca097609e8cdc81bb037412f80490a3600040ac86b70a22097212fc04901ba146c17280011a8a1adc12ec20717e908768278179a4321e8a065d2330d861a6c065414b8f521e843fc879703f903760a582990a1a0124000851b033a097c82780dd0f461adc71787571a21037628680dc8297143402480010a3605e412e821d05e2052c68342f180020bc46a0421d8a1a097c0a5821c84bf1154286805120aa33b212ec50d19ca34440a5c6b701bb2fd406e86c91dc641b43618dd9077a0ed45cf868716b6052c58d41798a1a097c35b8bf501ba1b24771906d0d8637641c983b5173e1a1c5ad8b1b02960974671414b829605e46f58005149a1dc425d84c70f622f9c3f88be084bf341c67684550a1a11d43d08d7b12ae2554665811f021a05447ff825f19ba168487c421d99da0244045810504be087429485dd0d621abc0028c5f1a3244a4213856713d90bc622a850d20aa014212ec25d0c4a0bf412f82ef05e1067605889f880930ccc0ce80491896313c01580930d6e00042da8259057e1b245fa834b14462c1a1a5c1a314110ce628686b71cd50cce00082070696067428686b700920ce419986b70a1a0d341a8c00519210d36735903e86731184019841d067245b21a5c19d0092143435b8005207e39ac685433d800a340219ccbf517ae282426581a314aa033c5834163814a058a199c0a51411058e36490bb02c6026a0cec1590b8230ac02480010666344422a803918be067464b80a51eea2d3c24788111a32105c7e4915c833b10740ce4333800201246888cfb04ae325c72784151fd6457212bc455234d03565aa88108093012406a8cc6840f1b2485d903881ab035410380490126313c12b8c4b0056336212bc15523221f343848f7281ab03540248d02840f01240acc0011a3d03765fa906d175d012628684550b8230ac06e8049184611d43d18e2f0056458465d404984ae037401c82070d6e1154286833304da001423a87a30f521e8471787810eaa1fe46bd8797139a3a247b98d970cda147c0ac8157009213f42b087e10fc61ed400287f1094201a41f9861f0d4614a43b485dd04924282199c0dd01aa081c61d84550a1a170461584750f421e5c8c8802b19a5095e12b8cbf01aa1704615825701ba081c22a850d19e209b423a87a11af63c5461b802b19a1081e00085c11856317c24784ed027a00ac66e40dd8b8230ac61f802b01ba33541038cc28057096401542659a9e142413240d59d0a03520edcee32176076a16fcfe72215035606a829905be000412f8c930126331c68f8c4f06663364015c14100550cce80a8321a1524642015c02b06710356190825704be035422b8333067a141c64284750d6e1e843cb91910a020d0e50f8c86867b00e422b8001083a441c29485dd1bb2107480b87a5000a1adc5eb8b611da2109c66243339916107482340d584ae000467d8ccb01aa325a190c4550a1a11d43d08d7b191e) (ReplayFast.packedGroup 6 0x3aea039c0df00e606e206bc9a3072102e62dd807680f700dc01e802b05e615f42c38e11087243c2038d0cf19e901a60028d1b00e2345a029c80706b6030a01bc0b9006e0cf40298069006e33fa034c03700f602e42198d0900020f6c0028d011982021c683899f0126043421a815500d2334a03dc0b907b600dc6608d05010e001403d8d00817300dc681407b9f7e071468340419f9a3bf201cc2d11a3900de01b802b04360dd40208037009e029401c802b043630fc68584550a0e02e40008d111a261adc0dd85b504b22b8c085807b003a42f4122826305aa1c9c39287210ff21e9c3e285f51f42100c27e40b980563c3c30b4041806e014c01b800d007200ac052821b02263dd4219917d0b0e141c22a846f082e311c12c81bb0b6a01041224037807200dc0028cc31a16116405c8d1104da10ac0498d1281a7116482881eb0f4102e601c8037000a0d7a049c50d072500de01c80370002267c049842b0172332c66685131cf61e8c717814b22c2098c0fc8cba817310ac82887a30f521e8471787f90f2e02e4136850722c207f40348cde817310ac283926300d23372049c039006e00044cf8005198a346468d85131cf61e8c3d08e2f1af645847b98a1f19ad00de0158617007200ac0498fbf000a086c6238cc5006e123c22c916d082a041c68d4093800a3efc68b8cc506e6346a01ccd0d005600e400685b50376029410d811308663dd48be858f0b0e096412280410cee188c31780d6808308e411480a5169e3b7c8759114807300e476780390056185c627821b008100e66908cc701a6000468f826d19ee10cc05c80db198e000468f84650072021c1ed804b10561c0438187050f021f1c74e81c90dd202ec66c8a8b012605147ef40b98866331c06980011a3e09b405c80db9a2a024c0348cd906423c5205cc0011a3e09b467b8039010e312462683db009620ac4c387010e0e1c0c105820d04261e043aa8f75054e0eec12c8e9d038e1ba405d80b919b21cdc54583550ee2024c0cb83471691034e67b8d1d05a20e3a04dcebb20021faa034ca8b01b607e40af8443215641a2029c02b04360dd2015c0531dce014c024802a80a701a40298d0480d300ac034809b02c6014c21288030a1a3efc22a80d31991058e0348053023b001468b40699a3a014e04d82db0136014c212802b023a00f4179850908aa1aa423a87a31c5e01a42428df320ce10e42bb906880a70474029833c823b014c68140cd800a33d2038c03d000a310c623806f00e2381468c405380a600ac04d8ddd085e033465f800519ea3efc1cc40cd813610bc029802b0496115408e4071800a047422c8cc480a70b44015809b022610bc0298a4916a210bc3548bd5070a0e041a98ada80a7026c6ee81130056014c8fb820b00aa1aa41688cc7010e118c3be8d1f1f3a003c4c3405380560b4404d86a91bba01c40298505019a04dc0a084ef198e27bc66c40cd8136044c1a58e4880a7044c066809b1c9208e40898ead00a610bc8be803d140e0e141b8837d133a06cc11f40cd84ca06d2038c02b05a2026c3548ddd02260fac031841f0f221e4c3b6871d0126033403881a316b101c63548ddd022600f4031826502c604f46258c4f198e34545118071010e117c1ee83551f3a347c116819700ee04b4145828f004202f4064422d975e2e7c1dd834682c705cc5798a21159e065c1e090af14d503365298b5f06d203346638d151736012c1a4409b8136341404d8cff220a0f6c116802b0136330404380051a023efc683850d1fe1026e04d8d0f013608b40159105000a332468b845908523efc28680d3872a348a04dc32b187e30f4116802b06ee330c052845506ea034c7ba8d0b1a22058c5a783dd0b461adc4bc809b04c60b7a1bbc459000a342c214850d08ea3efc688826d02950cae116802b02260cac02a8fbf0e7244141bb8cbf1996092c299898e86ef021c1bb439988aa33ec286839584da0e4e0a5847486ef11541ed83770496071467d437780de2d942998cfa865710cc882822d00560ddc119918d000a33146218459020f041c002832b0636123c3f44377845a00ac8828005198a0dce67a8459049614cc5b2422d845a340a1a5c9851336033406789c7024a279a116c22d09ce331a132c26506f60ddc517834b151909965298b5f160a03341b98b9a845b34741168113005648341ca422d8116044c0158d1d0d520e64511839303460624132803b073a08b429487390466008c86e439d8a1234dc6968b1a84cb022c13282d114ee14cc6864399805634742198395046646346258106872b0b446868cf7071f123c1c74393960a0e4c573848f1a190e4e4c5865f22ed0d264ba837306ce2eec5d18395068e0d242d38fa6871f14cc3f64369960a068c5f941e9837a09540f440d587a20f3418b402b86d2007c0008d211a4e319463180d51a12318c6328ccd04da2d8c0158cde86eb0bd406ac0a501a90da61ba8d20803f007c68443339d860154212833285d319d420840e781ce0ba21afcfbf1a150d5e28780e2869b0014662434b819a2d1a171c23314c90b667508f8d207d038e071903e803f007c6924241884e0d620cec467225506660218ee882d70014685401f9a420dd40b5801f001a0674690845520a21e8c3d08def03323efc69341999eba07ac65f416b833a007c02a81991382)) (q (ReplayFast.packedGroup 6 0x38c20e823921320a6400280b5001a0efc662404981c6012414c91e9001a053464a80d3190905360028299001a4264662841d0532179c1df40e381c6001412b8c9081c7000412b8c9704ae053464480ff0532115c84587a10f2e145405a80e322b232120a6c00104ae325c07f8257038a053464241c5a0a21e846bd826d1ee62d8c1a14027a0b2009a0a6c25720a20ce464c40ff8092090411c800b07b605bc0e28c890a0e11540a68c85010e097464380ff039d0536045814d103609320e2c0011912325c22a82770002325c644821319310126024823906a1066604385a31e024642024c2410472002c0b7819900f6012490a83db190a325c64a808703890666120914b04823a5c11c8c87190a066464b404987d618540248c98839f321c6448c97039e325213bcc8500e6458a132c77f1d39097664a83db000a3fc4648807b192d093664a84710f461e046cc8fbb191506ee02181ba8483323411cc2570015028622280a0846b0ce467742338c2a0374666422d8426007a012c4670efa108c3ba81e70ad2154c6ef8f4500ba12ac25684af0222166c0f991ff004905360a68c848453185406e40678cee0ba2005c00b00ce3232113c42d1d160fe2033c00b00ce0cf2109c339056907362dd81cc80cf019c0058cfe80cf002c03388191a124144106c3391a0d07f63138dc680cf002c03341cd88b2141c0dc909080cf019c660868f19a5019e0338cc120a21e84022850708aa119c2dd87750ad206ee24d81b99af61e5c04780ad89fa098c13b4067815e019c2838cc11a0e34140438ff10c2e2152033d0cf004d002e033800b06a101ce6bd80ac801701cc03381b91032002a0dcc07300ce002c74b8ec9029b325c64a81ab1911002e0a68c97190a41443d187a10e4235ec12890fb246a321c1a28155001502b60a880ad242501060a083d304a20d540af83870cc201020ccc1550a0e03d439087c523223262020c6b30b7e01020a6cc851d9232542d18087021a414400787a1183635ec6448eeb2016321c131807e815b10d47ff406780e602b4033814d08ae108480e849b230e05140a989ca830f153c74592251c960d7440a41538f421e5c0a9408d884643242a584ad0b3d019e0a6808d030e019c65e845721160944666842301bd019e90b8e8f19c2019c6774187811a061c7648cc8830f01147648c1b19d5057e0a09148811b061c0a68423011a09448288ccd01bf1ea43fc87a31bde38bc2d18ae523663a24242852904c61562046c5a30802115c022808d00de2644033824d0f461ea43d087471bde1fe46bd87df2366023c13790412051023602290510f4235ec046808f028a098c06f815e80cf00c4022842308ae144c4c887a30f521e843d28e2f1bde1e746bd87970df20734046806701fa1adc19484fc830f115c7648cc9008a414412887a11af640540478cdb04c60504832414d83fa106c0cc91e708ba0f740b7814d0b46061c0dc8c27037507f60cc814d02de06ac0288c47037709f421680a907a609448b882cd046a089c2be85871bf63c5c2ac904902221a7c0ef414d829a11741e9841b23ce0f7422b842d1d92315c283827d04a245c471882cd19b6161c044906f0ab216840ef419982de06640028cc508ae06ec028908b0f42168c90941bb800a3314022800508ae311c12881bb0f461e843908d7b011a402c0a2826301be335c8878345237e090a0ddc0051322346a0ccc005029b3b2468b40ad80e602b40a681bb033233b4693813f038d07960e38d268393001468c41bb80e602b440c8073015a05340dd8051000a39720e3c6a903c906ee40c8005036b000468b414d829a3a5c0da8d188373022423b41b583663374044841b07ba141c22a827d04a2413483787a30b421c8415441b38152061e13e82511c61054e22a850709fd05360b7814c815b01cc0568153030e01140d98cdd04ba27da0d9c50708b211d43d08d7b20160234131814501bd06667648d22830f02b40b78005008a1164283813504fe16ec23a87a11af6023480a8163828a01dc66b415fa02a337a0a9c15300e502b60a980ad1ea233b2056c153015a05bc22c8005005e04d402882cb020604fc30982f7008a1e843d287ab1af61be4399900b00ce061c13182ce82a7332c0028cc502de04d62338421169a184c2b481e70f5a0202089c13f1979042e69880011a5d041e2d18457207e3fc43d187a107c20f7c7178e9909de36d435586a71e8103fe41391bb082a066203dc46700f6109c5a6407b8c2615a42338f6901020084142832d0f5a1814225902c80e7323c039807b19860b143d08d7b008a115c0478263011a051478f901519ca335406fc135089601da03fc14104a2419203dc0051a16115c28382c50f421e5c13e824080e73444002914b1a15009e75582590b6a07e41aa8245004e07040e1829722060c3c17e83b1142e45bc21e86b11b1e178a034c5cb0a5238cc1ff4039800a01a2015c03708623b9c015821b022600e411987390aa63d1416b8e511e6e390407f838106ce10f421f86171bbe01fa034ccc51a2e034c68c4039807201ec19e80371dce01ec01c8431000a345c67a824b00d100e601b8ee70056185c01b8ddd00f63b9c015821b1a42340c6278d1d1a2a331c01c80db0e0201cc66c8a23017638d439487e480e700f41aa807281b738bc6f78ae502a6) (ReplayFast.packedGroup 6 0x335a004c251069e48d2003c0050012001c68c4009800a0024003805f00e2000c053802b059601448e38c47188a345c67a903f0f461e8439082c319ae179400d405f84ae001c00480030862029c01582cb00a2471c0278d01188e345c81f824b23521e8c3d487ab0a5238bc03687550e6639048258439087a12143918cd7013e0d5470980fd027e00d406c80b7030100e60c182d30d5e020a004c0090006001c028800b9d0a00aa004c009000e0722004c0070a2a40fc3d080730699001e00180091dce00e40038cea8013000c7738039000e348c02f800b001208b2005c0390016017e0018039000e017c7738d2280bf000c01c800700be3b9c675405f800600e40038ee70006029c664804980e6424201cc00300aa36340154007800e002c01c8ced0a2a1154001842500aa018c11b8e13020a03f40a8813f03021cc487a40398072000c02a8425046e384c01890510a521e8c6f791b319dd00e6003845521161e8c3d08def0b46000c02a8425046e384c01885292366484c666403180aa10947534007800e170400180a708aa00245488475041a007a003c0070532002e00180b10665001e22a80068013000c21291d500f201542be800a800f000c21291d50aba01e424d809100aa019c28384750f521e843fc87970062092c00480ff19f63d6c00340318006141c14c842523aa01e42e08055006201bc8d4801f0a5215f487b40318532000c212850708ea1e843cb87a90eaa475403c85c100aa33b41ac826304d20a9400f820b001715cc87b4009884a01540338ce1100e0b0c061400785863372001c049000e000c6474007800e000c1a840078012000c22a804900163214283800701a6325c82887a10b76009623387750ad206ec3be401b88ae168c0448123020e052400a4009884220640018c9708aa47542ae800720a2141c3d487a10ff21e5c05c40038012115400180050036331468d8045183639ec02887a11af616ec8058fe5202a098c0b1401b806210b400484550092002c14c80af000615a4233877d0eea3fd45a680430036154c18c8f45087e433425685950b36086c0f98025018a1b0410b8a9d13fe183423a8e5f04c61e844048ccc8037000c018801b0eea126c3be804308ce15a40e6401b806210b40018467169a1dd424d856900121154024800b000e307c65f81e70a0e414412582150f521e843aa8797015a0a92004c0070092002c00280030062206468d845500b641443d1875316ca071c2428529026e10b41ff83f90636006c21e8fc68007012400580070b82000c01c804900160a6400180af08aa00c4003842300120c647a28439087e2d340df806b0b46037c0438ea101de0b6413687010aba141410b8765081e102c41d805f095e47fc14b40df983e0452035c03100120c6421f81bf084610e45a68f4518b60452004c00300d60124005800701a6141c8288c21183a32fc3d487a10f4a092c10a875500121be4037824105560754133826b020101ae00380490016000c14c80af199633ec022824b042a41440e287a90f421e943aa8d7b0df20aac7f281d5076e051407e81af026e0792001c005029a34640188005033a33d42a9803f000e168c82880030f421e9400486f904aa3834105806b082a037c68d419d8092002c10a8007049600146208c450a0e414403782410f521e843d2826704d61d5400486f905560754080c3230202040c1e4414d80620534211803f05c247542b382f504b905362838031084647542ae84550092002c00384750f521e843aa87f90f2e053405cc0b90ec5053667d824b042a08e207fc0b91ebd03164fd8ddf0221016e124824b1c4633d2018c049000a342c01880490016016c6618045029a105407f80c51a2103fe22c8d130a1a03fa062ccc3018a0b620a6c2b31f52344413184670299016e126804921b63442018c049000a342c13b80490016001c8f8805b19e600c410a8d111986119c2b48459008a418c758841504c6361c8a9405b80b609dc0248d11033a126c1488d71028a11ec68942778092001468580070092002c8f8824d19e608547578cc2849b01240e74007800e047412682578a96113c2da850720a21e8c7178f2d090a09ea126c007009205aa003c24d000e3252126c0070092002c126800104ae4324242850704ee1e8464b8c851af609b47ff8ed909da0514643813721fd09de23a903f08b23272126cc2b000e325412b842123aa0bd462990c90ace007412642578092323a120c3b9207d08e615280b984c60d62003c049001608e40458459008a09048498ea11c06402c00390151a46051413180b919b5090661582570002011468890931b2d08e602482390002343c40c8cc8847330ac1208cc91856090411c8d2284bb27c42a982ba8483090412bc42318a6152c8648019003a41ac033824d84120442120c0491986012468881cf8a0e073c81f4239a0a20ce469241cf8672344a07fc4750f4235ec23385bb1ed215a46c380432016098c75b40e382f2422a024c0e3000a012422c82570a0e11d43d085bb1922119c2b48f69084e06ec75a404984ae012464b40e381c6095c07f8299001a326c64f90510f4638bc2478ae481ff095c07f8350838b306c676414d8b76358c729410d8b460f6c0864049829a012407181c505320034642835719110716002814d01fe32420a6c0490bce)))) (q (q (q (ReplayFast.packedGroup 6 0x1c403c85a301b60094013c0b11d9208a2012c0250116009a03cc07108ca021c05886b70a1201e406d86a90be61fcc3fa8e2f02fa1d943e3879b15ca0f7c87e84fd0dbe1b84322815709420c941574079816201c435b84650be61fd43e38a1f21f901be1368ea11ee63c54037802b02b501c601280de80db098c7c140618176443c72186e880ab0d5437a807680a700741fb82090271014612c85b5089e42f40ef8120809703bc22e80aa809302e406d81ab01bd011606f845d00d1005623080148087118c0a880491ecd01064cd8385140d00960288041004a02dc015908f018901060218061026a009405b8d7700d1009600080db0082002402880430056031402280550b76012c034842108c602c428480251ed2014c3f38019090a3fbc75d404b8002036c020804300120154216804a80ab092c8aa80368097010400480510056031402585bb00860144071800708be455401b82151d6205041aa82630216061c40a8e1f087a00741fe404180a20004020405180a23d4405c405180a23efc0624051818a01a402580b9008610bc0958ec08087000402140498a162f7a021c01b01b60124021846307b6011402a848f1d8e01443bf87851af626ec6cd8e03011e1684572814504c601dc0384055808a106420a848f0b76014e03480b108ce15a475a850915ca126c08987b680a3055472640498116010c0318051053202cc28d82e500a6105420c804908ce15a475a82ed093648fc039848f0d5227944c589fc80a700cc37f8073091e0472028c24f00c601440ad806d082a106402a807b00a601e203dc4670ad23fd41768b4d0c26020417e87ad0a3604642dc85b71c8e1a0c083859480db00cc37f819e80a3093c02884150832015475a807b093648fc03c4055a43a0c9a028c0330dfe43ec03c4049864e017c08181511ece3cbc75c4043818a006c021804900a1014e285806c80a300ac03480b90096486a024cfbb01b600dc2998e9d0f0a366c2478e85017204fc7b780b08087014c7df80ad0126010c299914b0092092c04d805080a703142338055040a038c01d8085094e039c2dd828f00a6385208fcef105ba04b208ec6a91311045e314917680db051c0364115827602da089c463037100a618a8028821b09c4161410b89ba0bfa083cb67026502063098080820b074c359410189be0ada001c003144503fe0018c8081df000c6af40e38006312a06fc0031a3d036e0018d1c81a7000c6a240cd800631fa062c003192502e60018ce8816f000c66c40b180063482057c003190502b60018cb68157000c6ac4093800632ba048c0031aad020e0018d6080f3000c69e40738006351a038c0031a7101be0018ca280db000c69a406b8006356a034c0031a29019e0018c7c80bf000c6ae4051800632e2024c0031959010e0018caa806f000c67b401b80063432004c0031a05001e0018c4e800b331c001c003043a0012001c0030012006c00080431995001602f80038092000c00284570532001c015821708ea1e8c717805104261d5c01b40518006001422b80490532001c015823520a1001e001802b0012001c66180e3197900160018049053200ac0288005000e342c1658179207d01260018049014e00ac671800522823402024c01b0012001c1198cc08087000c053802b008500de0038d1280130024024850f08b200dc02fc01b0002001c6884049809200260048051000610a402f8459003600046768ce304da019c677405f8012006c003861501ba33ba02dc62505dd006e034800300be0a64015801b00b601448828d29085611647df8d4904da019c6a5405f80be01a610e805a80cf024c001405f8036017c0018e8519d5017e00d8003005634fa02dc01b000e343a01bc17908e9006e001801b220a00dc01589c1000a016c65e8cc1198a413c7df825f0f46332c89d8cbe80b7006c01b8003005601a410e8043800601447df8cec806f000c00d9105006e017c00180431846016c1a64043800601ac219804300aa019a021c005188e346430981510a1e000c14c8999046e306c82780430f561ce439980fd021e045c0c28281076e455a035c0870a1e0f6c7f8406780ce016a02fc0370006006c882805f197e14cc28781730226094a02fc0370a1e006c035805f0a6603ca035c01b00d3021c086405f800603347df8cfa80b700ec1718299133206f48748f5904f20be201bc0030036441422a83db006e014465e8fbf085633b402d821719de11d40cc81690295016e01b800300a23efc67685a30036441465e808707b633842998f5704c9006e003800308aa0024672801b19fe413c00287a11a163efc68881eb039e330a00dc007001233942878003014e330c00d8fbf1a2240fc03987a0806f3a14001401b800e05aa004c003000e00dc0558003000e39e401b40078006001c00d804f001210946f4849b065e016a004c0070002002408e401b800a002400d80070bce017c085405b82a64142004c05f0006002401580510036001c0348005198a016c68d904f01b61e8a034c0090679006e02f801b000a06d4003401b80be01ac002845900060024003803d1a0210bc00d908b0f4638bc6f79155027e33d412580690d52346a035c003001200ac02f80508013001c8c081c1004600240018061007a10c411b8613231a44d202fc0031f7e001a00dc11f000a) (ReplayFast.packedGroup 6 0x5430b408585120012041c2910009020600a83d680ff0a34002407d802a08ea03dc0a5000901ce04e800480e30574002406f82c20012035c0970009002600a800880cf11a400240618132001202fc98313a201944d84049845e0012022c06f008a296c36d8a46808b1b3436a8a44806b1c7c002402784b6009c36b86d10dba2f0a013c0270daa1b6c6014027977e1b345e040258f0e001200ac005004e00540248067004900563098067002a00960348005014e031401780a908b6011c1ee802701b6009413e820f01be168c00280b70112000c21b87671daa1c940308145014100560028067008a0a1c23580b900d2116c01280b7053205bc05380c51b3a38b400a855d004600740e080a30026017c0b6911301d601ac81b8993082a006c01a91b480d7009405c80b7229e1e32033c005004e01c405490db0091017e1808f3e808b0114002404b800a12f49024025800a06cc012402b96b600ac36d86d7177100ae5dd86dd17f90096002851b005618540ac802500e500ae0028049000a00ac30987cf1b8a012c15c92348097083c002402b800a021400280670a360a640b7802b21b644a4213901d094e15b402586c9062e1a140f680b08097001414c816f05fa0a0c184402b800a00ac02f845d010500ae033807f05ca146c14c816f02b200ac0f68b5b1bb2045c6be869101020c3432f91ee8057001428d815900ce0a640b786830056371402586c31ae602040b3863713e5012e4d68dc50d0a019c31984df0d3201f46df84a900f6001402592510532021c0d5806a80f7001434c829902de11ac74386c10ad601ea043c0050afe3a1c024402b800a1a0c28d815905ca021c5e5842d08a20b24082846b0055021e002851b05ca01fc5268159014e03140328b3113f216041588605009101fe002827d00fd02163098615009101fe03f86130c2a0124002407f800a146c05380b1010a01fc0ac8048810b0b9428d8b5b03da35f418682fd0231020e87d808280d7001480e82e50a36034c07780cd01fe020c3548b7517662fa45e6806b07860e5c201849f0e962fbc0fb8581166901fe00280a70682019c14c816f08d601fc08c4081800a18f472385651d0d01fe0028301061a0594084407d800a05943a7407b800a39cc0844067800a019c22e821f015d012e025800480e33644002406f94a2293c3678a4280db0014235915280a304f4914404f8e3e0dbc7bf4033806613c4752403180621b6c36a8b42807b154c01f8fb480731424058402b8056494201ac4850e1500c659486cd164d00465108adb00ca29fa007c071018a001400380e300f6006c01c806f006e0314007807b003600d4036850b027e10bc01e80e3000a029c004800701be01c4242804f01b6168c1258f4b0e561efc3dd87ef0eaa1c3c79185291d3610e404f839b01fa00c406c806900221cf201cc42f009e00e4169805104b22b8c1d98099235901ee07180c5000a001c038817307d6441421981f906aa16d412c8ae3051a09147ac917d005610f41cf4071816e0314007848523d901be03780c5000a441416d801a80df3b3c062406d818a0014036813f0446003c24281451e961f04399817f0161019e17a80668057001400d807100fa142c23087571ee21edc20a87970056031405a841920fe01a2015c01b00de01c409f850b04a614a403d800f0b6a09641aa802b0bc6488c4c5407d80e2006c03d813f0a164664129407b801a06ac06d4071803601c406f8005000244140628f3100d101c606f801b0002001488280c51036049a037c0b70036142c139403b845600b200ac5bb1041003e0078015003600ae00291050b6a096415f8ae3000e029c01580b901c6013c0a18f5906aa091400e81c31ee2142c20a80f300fa14a41cf82fb1de1003e00a8005014e00ac071801b0172001c882825915c601bc038800f006e00ec0de867d021a40ec6d580f1213a03a405b834514c6286c0bd922880e30014053802b027e02e2037c015091e006a007c005002a006c88285b504b20afc5718007014e00ac071806f062e003c5158ac8801f0014053802b001e02e2037ca89000a001c053802b017201bc0078ac880df0c0429583371e122aaa036c005014e002200ad18b00da00f421883fb07fe10e421f8037000a029c015803d238e14a4773804f0172001c00480db049601c406f806f1e46168c05187e7028a35e403d8167022a005405b407b828a0014003806f009e03240e0919b005a04a407a80b680e300148e3803d000e013c1488f3300260a4a037c04f051a0a24064406d800a029c015804f1be610bc087839b0b1643ba007c06d001100160078004804b44940b9806f234a0704893829902de01a42349187075a00940b6406f8002029c062817308ba3cc4764809080db0f14058405d80463dfa021c6db179d0096180830d00ba0b1a007c04300e2036c2d1802502aa046c232800301ea3b54392800f1d7d010e0128155023601c42328027001201bc38287c721fa02c2012c0250172142c0a8807108ca021c058851b0d6e43f402187c50f921f340628e2f1bde1fe43ce87092472002403680db0b461aa403c8ae5236608dc3b286df04de193c6e988b880db01c401280b90162054423290fd0f9a1c2403681f9016d01b603680b880f3168c7444025816e01c4012826304da01fc0044025816e)) (q (ReplayFast.packedGroup 6 0x12a40f7404580c600540028045035a068413a404580c600540028ad10087068c0134031800a018c03d8009042a00541db82a1053e011401886b50d9e1b4c01381a3161100c61db800500c60024022806f0002005401886d90ffa010c85d802703462c32021cb45154a0dfc0fa4031876e0054018804321761b6c5bc4045800a01bc09b80770005010e0318015000a00c485d8aa303462dca018c063002a001401381a3161500a601480650062296c36b8a5880631b343688a56805300a436686d717b500a65ec86d117b9005600280290062065400a4031800a00a4035800900c601ec0c78197031201c4001829d0b1a00c4021806501da29d2021ca2514321b6c50e403195be2b1c36d8ad6805300c40148001040d00a60188dc5012e0014031806f00f600c4043906d085a00a40cd813300a5010606e806e806300c401ac09b0af20122018c005012a00d403180290336068c0958031008a1634021402980f200240208029053a021c6d5825901ad00a6338800500c201fc0478085047a031c4d18335036227c402f8255096600a407d912f1df101e609b8003019201544d1823c80c7018c04a40358102001401c8443088a018403c8035013e0de41b18242810300140d6851a806b111412c8035014501e607e806280730cec338800500f200e40d08081000603341aa80f1017a04b2040c671067600e40408085000a023c0d080f3008203c4014809f0b6a096405185830af21a0c78b911b1c1d028e06e844f0bc1027e0438af3160a1b345834041808230aa040c0e900aa30ac001804080f319c4186830506160354031c0630009005619d801480870194021405f837a0954051404380862e9c0948ba88087010c5e686d517b9010e367804280a7294c5ea8065167500e619d8080801f0b9c14d400b8c4618b4359400580f2017c007800100f21424039803900160014053809f00d2026400d90cf089e0024000800b00e6001c01b81db042a2d8458e85870b2215f4796805307f9029e8088a93031a2d7204cc4191fa900e603c805f001e000401c809900e6268204cc00f00020014863403980f2003c01c809907a2003c00082fd0d9200244ed80a7023a28242c38331140607444e440a78012276c504811d0b1e03dc50683830ffa272201cc0790072003c000800b000a002407581db0132276c504811d0b1e01f456e80f681330004039c6b701bd00e603c800f000241b40d2818b000a0df41b1803900e6008c7ec4039801e001401c910d222a160c0c84079801e000400280090172145c1e2813f0a3626544e9837d20da064419d80e713f200d62c19114801f003c0028035010e03bc35b8a091b8a42ec9198242801f1aa403c80090a1202e409f800f078a040c3dc4079800a017c01a8041808238d201ac035004602aa02fc13700be000a020c5090d5200243df87ef0ff21e7406f917f00f21adc0c94005813201044cd8259010e02ac041800500460d841b7806d1b8a15e407b40998082000c09f80b900bf01c41aa81f100bd010612c804106da001600280aa808302540378137010e0de40208098812b002c04a405f814e01c4221807280830bc415680090a36132425f84cd01a20a5402f80832176076402040d1867e162c1ff83f91bee006421c807d010a028204cc9d500821b6c4fc401f826204bc227801f087a026407a8003160a1b3c36d86d9160e2bcc5818dc5099213341c6838b002207844d14099826204bc21e80d1013203f607a80028133113c00f8009087e2a3415080fd013229fc6be81fb026a0cfc03e40d1826204bc227801f001210f41b78381022a000c5598255027242c458381fb0daa2bcc26684bf144203445734139887e043421c8247053a008c03e809101420cfc6bf81ec826b2c1c0fd86d515e6132425f8f4482671aa406d4131887a10e407a8003159e04c4041809b013a37140024131825e113c00f843f026203f4364823101bd04c621e80f500062b3c097844f003e0e141b689d5087e10e40c481a3025642ec71f8090825f114406e80b0825704ac16486db0daa3002095c2c9177a1b345dd41298d9a2e92093c56701a5048e6e2809682430cc403e411f8342009a073c0e70101047615089b8818b018c04ac00f0171018e031809480fb018c03e400b8016031203dc07b0189014e755805280df003400d402980de00a208dc11f025d019e03382ea8233022c799405580e2015208ac0710261044e02c814e81f7015c07d410f8116180a024c08b009104060388100821b02148cd410b8106395a03bd0ff00d607e202ec5b504b2177a026c07100ed00c6018804c800b0174002404f809e001200ac0151ba904265098004803f005400f41079bfe0012009c0130009041655e8004818f031c00240ff982e001207ec2bf000903d60b8800480eb005403a40f3802a072a078cdc9000903ae571800481d3042400240e78bae001206cc0152111034e8ea8004819b26bc00240c98bde001205ad01d000900360028015001902ce17a8004815f44a400240ada1b60012055cf0d000902a66b88004814f44cc00240a5a0b60012051d09d000902868298004813f2044002409d9dca001204dc7cf0009026670d8004812f20140024095802a02d2049cd6f000902460518004811f0254002405980b2001202bc0570009022e2358004810f) (ReplayFast.packedGroup 5 0xe440758120803309640064017800e161c2c78591001a0004002844f1e5a433c1fe80cb024a006401381a3047a028200ac00d000e1114009858704b24452009c00d00233eb406e400d801a00440098007002a162c2c3831d005614140028133018a0da40078002802b003400380050266006c062807b0a1200545f983690346000c00f800f02ea0fe200ac005018a01ec01780db010e15f4052806907ba011c04185bb009a01b405b8003036e022405d80171c69004e00981330a122eca009c005000e004c2c88087014a15f40998ba7176e01a40628403034606a45d68ad3148a12ac0678baa802704cc5dd4011885a006a007c071028204040084007800a018c00a8031000e003c10d842d0026000c0808021035a069c26d8b67092a0444745859b01b2149422785e28043018c0098003000e057a009c031000a018c007842d002a00f4043808b015a004c0d0819b0346009c26d84d90bfe125425480570139004e003800500c6002400a801300c209d402f81ad05422bf2009c00f007a021c0038dc50215003e0038031000a018c0048015001e01940d181ad085a02fc14e859d0c02431a007c031000a018c03d8015026e000c03881010022368c0d681a7001e0af42168028802337143618d73025a0084009400784b200c40318015085a010c00880250436021c003808b0092012c2fc86c10b360fd4070404b80c60054002811f04e901260028063010e002400a81a3032e048c030805f053e01242cd85fb1546265c55240498ae60122012c031085a00140318009002a16742cf80650a82068c0d6804b017e35b414e4011802a018c0188259008610b4002807b004a01940d181a9002101960318015000a00ac0d084d0804b00c4216800500c6005410d80870226009403284db03363e440c78275075e025a032c5bb0106022c00281970142025c00c8dc502320ffa021c42d0006040406680fd00aa137404180870085001e21684950086021c00380c080874634745859e807b00c4227800500c601ec004804300c2085401e80368087000401880152176404436486c301520c2c3188571085a152c2cd403180de00c412c80630002076c021806180c6001400a800f03461ddc5404045826e041c001403180c601bc01880438212000a018c03100c60054002804500be0684021405f80c6005400282a3035a09d2022c031008a19a4002806300f60024108821900de000400a8ee3217641b480886c90d8602a41868633044212a40298ab71596298418f80e523c1014e0cd81a309a901160028063008201bc0008015008a42ec83690110d921b0c0548ad1061a18cc110819b0346))) (q (q (ReplayFast.packedGroup 4 0x163c2c5858100fa010418381ff1e5a16c4088400d800a018c03d80070002021c0068177067e1a4c34b810d00f90036002806f0002002c08b807b03da068c0fd801f000604040669013044d001e031800106ca0dec19b800500f601f40ff8201047d00060028007001a0cdc031807b032a06b40d08001001e01f402c82010122024c221906d01fa027a007c063000a00340d081ad0022003c13a80c90005003e031800d079a00140d081ad032a001c19b867320da3684007808b0c6a000c07485ff09a10046000806f0aa6001c01f800d0b26163c2c083fd087210fc00880ff20d90046031800d000a065403d810f00710006000800500c600340d381ad00f6001c19b807d0622080c05780110b22163c6c08dec8023001c0068337000a018c03d807d0402065402c8091088a0042000c007044a001400680630342098489183cd000241b40d381ad000e0cdc160854d0b22163c6f6911b00ce09d407c8044801b018c00a800d000203740098f2d2466368c25f812a802b00540068001000e00142c8857d0b1e034c00b801904c2008401381a903460e440f181dd021236ac047803b005a030c26b4021800a1b2436190c7061a18cc11084a900a50066003858f001a000400c80211dc61b24361838905fa016a010c00500f6003400380270346) (ReplayFast.packedGroup 3 0x1a4001809880230004227854b085a0ff400e80110b9a175401b8073001200340038001042a2c7459c81d1103e2c8a00ac427024e02d4251863d04360234020400f83fa0002006cdd90001001e0008dd90002001c031800d0d5e005410d8ddb0b9a16442be85d50ba603ac002807b002e034c00086af001e01f403a8301003218dc29384a9003a135c759898a8033001403d807d066201d400b80010d5e003c358863d03ae006400d84db09ae14140d1819701f20e1c08d834500a202da00cc00500f60004351848508fe11f402280690066006a00bc303062601f200ac00d00270104008c44f0a960172007c671067e)) (q (ReplayFast.packedGroup 2 0x34c002807b00021a8c284801b00d200bc24784192069001e00182610002472c1b58e588007001c031808b0002013c0418023020a015404880a1013a000c6bf803513d5001e04a8007001a0044043800900e62cf410a80368023004400a80b3002d005600086b10d5e001c00a8011002f018c08485090036) (ReplayFast.packedGroup 1 0x2c40008003000a045c005800f00de038c0f440058006000486780130b9a018c00385910afa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27249 : (runProg 6 (evenMask 217) (s27249,get4 s27249 0) p27249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h38 h46 h47 h56 h70 h74 h85 h94 h104 h108 h116 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27249 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),(R Z4892 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,(R Z5871 u56 56),Z1765,Z1765⟩,Z2850⟩,⟨⟨Z191,Z4128,Z191,Z191⟩,⟨Z1181,Z5085,Z1181,Z1181⟩,⟨(R u121 Z2106 121),(R Z6623 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u10 Z567 10),Z4480,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1381 91),Z5184,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 (R Z2406 u45 45) 47),(R (R Z6973 u6 6) u70 70),(R u47 (R Z2406 u45 45) 47),(R u47 (R Z2406 u45 45) 47)⟩,Z3384⟩,⟨⟨(R Z799 u8 8),Z4732,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1544 94),Z5593,(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R u116 Z2682 116),Z3633⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1014 u52 52),(R Z4917 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z1846 108),(R (R Z6031 u6 6) u70 70),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z350 u69 69),Z4228,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1212,(R Z5111 u56 56),Z1212,Z1212⟩,⟨(R Z2194 u44 44),Z6769,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3155⟩,⟨⟨(R Z642 u45 45),Z4556,(R Z642 u45 45),(R Z642 u45 45)⟩,⟨(R u27 Z1399 27),Z5350,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u57 Z2503 57),(R (R (R (R Z7015 u6 6) u70 70) u104 104) u128 128),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3443⟩,⟨⟨Z817,(R Z4767 u8 8),Z817,Z817⟩,⟨(R u27 Z1570 27),Z5696,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2700,Z3689⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),(R Z4001 u8 8),(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5000,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1894 101),(R (R Z6065 u6 6) u70 70),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z450 65),Z4304,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1245,Z5133,Z1245,Z1245⟩,⟨(R u108 Z2262 108),(R (R Z6889 u6 6) u70 70),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3252⟩,⟨⟨(R u94 Z700 94),Z4616,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1430 91),Z5416,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u116 Z2570 116),Z7432,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3509⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4811 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1624,Z5751,Z1624,Z1624⟩,Z2753,Z3749⟩⟩,⟨⟨⟨Z139,Z4052,Z139,Z139⟩,⟨(R u94 Z1139 94),Z5062,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R (R Z6097 u6 6) u70 70) u128 128),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u27 Z518 27),Z4396,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5156,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2325 u110 110) u111 111),(R (R Z6932 u6 6) u70 70),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,(R Z3288 u56 56)⟩,⟨⟨Z755,Z4676,Z755,Z755⟩,⟨(R u94 Z1528 94),(R Z5505 u56 56),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2618 u52 52),(R (R Z7817 u104 104) u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3574⟩,⟨⟨Z920,(R Z4866 u8 8),Z920,Z920⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5798 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2803,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z985,(R (R Z4900 u8 8) u56 56),Z985,Z985⟩,⟨Z1791,(R (R Z5955 u6 6) u70 70),Z1791,Z1791⟩,Z2856⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4152,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1186 85),Z5093,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u46 (R u10 Z2124 10) 46),(R (R Z6716 u6 6) u70 70),(R u46 (R u10 Z2124 10) 46),(R u46 (R u10 Z2124 10) 46)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z590 u44 44),Z4504,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1385 91),Z5190,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 (R u46 Z2438 46) 47),(R (R (R Z6981 u6 6) u70 70) u128 128),(R u47 (R u46 Z2438 46) 47),(R u47 (R u46 Z2438 46) 47)⟩,Z3390⟩,⟨⟨Z805,(R Z4752 u8 8),Z805,Z805⟩,⟨(R u94 Z1548 94),Z5610,(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R u116 Z2687 116),Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3890,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1025 116),Z4930,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z1853 108),(R (R Z6041 u6 6) u70 70),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2933 121)⟩,⟨⟨Z387,Z4248,Z387,Z387⟩,⟨(R (R Z1226 u8 8) u56 56),Z5115,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2222 u111 111),Z6797,(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R u46 Z3172 46)⟩,⟨⟨Z656,Z4572,Z656,Z656⟩,⟨(R u27 Z1403 27),Z5372,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2541,Z7079,Z2541,Z2541⟩,Z3449⟩,⟨⟨Z821,(R (R Z4780 u8 8) u56 56),Z821,Z821⟩,⟨(R u91 Z1586 91),Z5716,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2712 37),Z3694⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4012 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R Z5017 u56 56),Z1095,Z1095⟩,⟨(R u101 Z1899 101),(R (R (R Z6069 u6 6) u70 70) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u10 Z466 10),Z4328,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1249,Z5139,Z1249,Z1249⟩,⟨(R u108 Z2266 108),(R (R Z6898 u6 6) u70 70),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨Z727,(R Z4636 u56 56),Z727,Z727⟩,⟨(R (R Z1469 u21 21) u30 30),Z5447,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u116 Z2578 116),Z7486,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3538⟩,⟨⟨Z890,(R Z4837 u8 8),Z890,Z890⟩,⟨(R Z1629 u30 30),Z5768,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R (R Z2777 u38 38) u56 56),Z3755⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4072,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1156,Z5068,Z1156,Z1156⟩,⟨(R u101 Z1997 101),Z6312,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z541 91),Z4412,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1329 u30 30),Z5162,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u46 Z2348 46),(R (R (R Z6938 u6 6) u70 70) u104 104),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3321⟩,⟨⟨Z771,Z4692,Z771,Z771⟩,⟨(R u94 Z1532 94),Z5518,(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u116 Z2626 116),Z3579⟩,⟨⟨Z930,(R Z4874 u8 8),Z930,Z930⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5821,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2819,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z995,Z4904,Z995,Z995⟩,⟨Z1815,Z5992,Z1815,Z1815⟩,Z2889⟩,⟨⟨(R Z324 u8 8),(R Z4176 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1190 85),Z5100,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u46 (R u10 Z2136 10) 46),(R (R Z6722 u6 6) u70 70),(R u46 (R u10 Z2136 10) 46),(R u46 (R u10 Z2136 10) 46)⟩,(R u121 Z3132 121)⟩,⟨⟨Z608,Z4524,Z608,Z608⟩,⟨(R u91 Z1390 91),Z5240,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2445 47),(R (R Z6999 u6 6) u70 70),(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3417⟩,⟨⟨Z809,(R Z4759 u8 8),Z809,Z809⟩,⟨(R u94 Z1552 94),(R Z5634 u56 56),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u116 Z2692 116),Z3652⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3980 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1030 116),Z4979,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1860 116),(R (R Z6045 u6 6) u70 70),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z4272,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1233,Z5122,Z1233,Z1233⟩,⟨(R u108 Z2254 108),(R Z6847 u128 128),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u94 Z3202 94)⟩,⟨⟨(R Z668 u69 69),Z4584,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1422 91),(R Z5399 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2559,Z7143,Z2559,Z2559⟩,Z3472⟩,⟨⟨Z826,(R Z4788 u8 8),Z826,Z826⟩,⟨(R u91 Z1596 91),Z5735,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2732 101),Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4032 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z5041,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R (R (R Z1957 u70 70) u104 104) u110 110),(R (R Z6089 u6 6) u70 70),(R (R (R Z1957 u70 70) u104 104) u110 110),(R (R (R Z1957 u70 70) u104 104) u110 110)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u10 Z475 10),Z4348,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1253,Z5145,Z1253,Z1253⟩,⟨(R u108 Z2270 108),(R (R Z6918 u6 6) u70 70),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3270⟩,⟨⟨(R u47 Z733 47),Z4652,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u94 Z1476 94),(R Z5469 u56 56),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u116 Z2582 116),Z7649,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3545⟩,⟨⟨Z901,(R Z4849 u8 8),Z901,Z901⟩,⟨(R u94 Z1644 94),Z5778,(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2792,Z3775⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,⟨(R Z1169 u21 21),Z5075,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6454,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z550 91),Z4444,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1364 27),Z5173,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),(R (R Z6947 u6 6) u70 70),(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3339⟩,⟨⟨(R Z775 u111 111),Z4708,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u94 Z1536 94),Z5557,(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2646,Z3593⟩,⟨⟨Z934,(R Z4881 u8 8),Z934,Z934⟩,⟨(R Z1735 u38 38),(R Z5847 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2829 u56 56),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,Z4910,Z1006,Z1006⟩,⟨Z1822,(R Z5998 u104 104),Z1822,Z1822⟩,(R u57 Z2915 57)⟩,⟨⟨Z336,Z4192,Z336,Z336⟩,⟨Z1201,Z5105,Z1201,Z1201⟩,⟨(R (R Z2168 u74 74) u110 110),(R (R (R Z6730 u6 6) u70 70) u128 128),(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z612 u74 74),(R Z4540 u56 56),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1395 27),Z5279,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2455,(R (R Z7007 u6 6) u70 70),Z2455,Z2455⟩,Z3436⟩,⟨⟨Z813,(R Z4763 u8 8),Z813,Z813⟩,⟨(R u27 Z1559 27),Z5644,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2696 116),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3993 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1035 116),Z4994,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1889 101),(R (R Z6054 u6 6) u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4287,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1241,Z5128,Z1241,Z1241⟩,⟨(R u108 Z2258 108),(R (R Z6862 u104 104) u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3220⟩,⟨⟨(R u10 Z672 10),Z4600,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1426 91),Z5407,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2564 u52 52),(R (R Z7376 u104 104) u128 128),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3486⟩,⟨⟨(R Z852 u21 21),(R Z4798 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1614,(R Z5747 u56 56),Z1614,Z1614⟩,(R u101 Z2740 101),Z3743⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4037 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z5055,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u37 Z1962 37),(R (R Z6093 u6 6) u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u10 Z481 10),Z4368,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5152,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2274 108),(R (R (R Z6924 u6 6) u70 70) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3277⟩,⟨⟨(R u47 Z744 47),(R Z4660 u56 56),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u94 Z1483 94),(R Z5490 u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2587,(R Z7773 u104 104),Z2587,Z2587⟩,Z3564⟩,⟨⟨Z908,(R Z4857 u8 8),Z908,Z908⟩,⟨Z1659,Z5786,Z1659,Z1659⟩,Z2797,Z3783⟩⟩,⟨⟨⟨Z186,Z4112,Z186,Z186⟩,⟨(R u85 Z1175 85),Z5081,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u57 Z2067 57),Z6564,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3052⟩,⟨⟨(R u91 Z558 91),Z4464,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1377 27),Z5177,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u47 Z2392 47),(R (R Z6956 u6 6) u70 70),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3353⟩,⟨⟨Z783,(R Z4717 u56 56),Z783,Z783⟩,⟨(R u94 Z1540 94),Z5584,(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R u116 Z2678 116),Z3614⟩,⟨⟨(R u27 Z945 27),(R (R Z4885 u8 8) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1759,Z5851,Z1759,Z1759⟩,Z2837,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z971 91),(R Z4893 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1773,Z5872,Z1773,Z1773⟩,Z2853⟩,⟨⟨Z192,Z4132,Z192,Z192⟩,⟨Z1182,Z5086,Z1182,Z1182⟩,⟨Z2112,(R Z6624 u104 104),Z2112,Z2112⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u10 Z576 10),Z4488,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1382 91),(R Z5187 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u47 Z2407 47),(R (R (R Z6974 u6 6) u70 70) u104 104),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3385⟩,⟨⟨(R Z801 u8 8),(R Z4740 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1545 94),Z5595,(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R u116 Z2684 116),Z3635⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,Z4918,Z1018,Z1018⟩,⟨(R u116 Z1847 116),(R (R Z6032 u6 6) u70 70),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z352 u69 69),Z4232,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1222 u8 8),Z5112,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2198 108),(R Z6771 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3158⟩,⟨⟨(R Z643 u45 45),Z4560,(R Z643 u45 45),(R Z643 u45 45)⟩,⟨(R u27 Z1400 27),Z5351,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2516 121),(R (R Z7034 u6 6) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3445⟩,⟨⟨Z818,(R Z4772 u8 8),Z818,Z818⟩,⟨(R u91 Z1580 91),(R Z5703 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2703 37),Z3690⟩⟩,⟨⟨⟨Z88,(R Z4004 u8 8),Z88,Z88⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5005,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1895 101),(R (R Z6066 u6 6) u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z455 u74 74),Z4308,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1246,Z5135,Z1246,Z1246⟩,⟨(R u108 Z2263 108),(R (R Z6891 u6 6) u70 70),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),Z4620,(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,⟨Z1446,Z5417,Z1446,Z1446⟩,⟨(R u116 Z2571 116),(R Z7453 u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3512⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4816 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1625,Z5752,Z1625,Z1625⟩,Z2771,Z3750⟩⟩,⟨⟨⟨Z141,Z4060,Z141,Z141⟩,⟨Z1148,Z5064,Z1148,Z1148⟩,⟨(R u47 (R u37 Z1973 37) 47),(R (R (R Z6098 u6 6) u70 70) u128 128),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u27 Z522 27),Z4400,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,Z5158,Z1307,Z1307⟩,⟨(R u46 Z2341 46),(R (R Z6934 u6 6) u70 70),(R u46 Z2341 46),(R u46 Z2341 46)⟩,(R Z3289 u56 56)⟩,⟨⟨Z758,(R Z4680 u56 56),Z758,Z758⟩,⟨(R u94 Z1529 94),Z5506,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R Z2619 u52 52),Z3575⟩,⟨⟨Z923,(R Z4867 u8 8),Z923,Z923⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5805,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2804,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,(R Z4901 u8 8),Z989,Z989⟩,⟨Z1812,(R (R Z5956 u6 6) u70 70),Z1812,Z1812⟩,Z2857⟩,⟨⟨Z300,Z4156,Z300,Z300⟩,⟨(R u85 Z1187 85),Z5095,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u10 Z2126 10),(R (R Z6717 u6 6) u70 70),(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u57 Z3110 57)⟩,⟨⟨Z596,Z4508,Z596,Z596⟩,⟨(R u91 Z1387 91),Z5191,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 (R u46 Z2439 46) 47),(R (R Z6992 u6 6) u70 70),(R u47 (R u46 Z2439 46) 47),(R u47 (R u46 Z2439 46) 47)⟩,Z3412⟩,⟨⟨Z806,(R Z4753 u8 8),Z806,Z806⟩,⟨(R u94 Z1549 94),(R Z5613 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u116 Z2688 116),Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3891,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1027,Z4935,Z1027,Z1027⟩,⟨(R u116 Z1854 116),(R (R Z6042 u6 6) u70 70),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2934 121)⟩,⟨⟨Z396,Z4252,Z396,Z396⟩,⟨(R (R Z1227 u8 8) u56 56),Z5118,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2250 108),(R Z6798 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u46 Z3175 46)⟩,⟨⟨Z660,(R Z4573 u56 56),Z660,Z660⟩,⟨(R u27 Z1404 27),Z5381,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2547,(R Z7087 u104 104),Z2547,Z2547⟩,Z3469⟩,⟨⟨Z822,(R Z4782 u8 8),Z822,Z822⟩,⟨(R u91 Z1590 91),Z5723,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 Z2714 37),Z3696⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4016 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1108,Z5020,Z1108,Z1108⟩,⟨(R u101 Z1901 101),(R (R (R Z6070 u6 6) u70 70) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u10 Z469 10),Z4332,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1250,Z5140,Z1250,Z1250⟩,⟨(R u108 Z2267 108),(R (R Z6899 u6 6) u70 70),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3265⟩,⟨⟨(R u47 Z728 47),Z4640,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R Z1470 u30 30),Z5461,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2579 116),(R Z7487 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3539⟩,⟨⟨Z894,(R Z4841 u8 8),Z894,Z894⟩,⟨(R u94 Z1634 94),(R Z5770 u56 56),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R (R Z2779 u38 38) u56 56),Z3756⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4076,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1157,(R Z5069 u56 56),Z1157,Z1157⟩,⟨(R u101 Z2000 101),(R Z6318 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z544 91),Z4416,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1344 94),Z5163,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),(R (R Z6943 u6 6) u70 70),(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3323⟩,⟨⟨(R Z772 u111 111),(R Z4696 u56 56),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u94 Z1533 94),Z5519,(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u116 Z2627 116),Z3583⟩,⟨⟨Z931,(R Z4876 u8 8),Z931,Z931⟩,⟨Z1712,Z5829,Z1712,Z1712⟩,Z2821,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1000,Z4907,Z1000,Z1000⟩,⟨Z1817,Z5993,Z1817,Z1817⟩,(R u116 Z2892 116)⟩,⟨⟨Z331,Z4180,Z331,Z331⟩,⟨Z1193,Z5101,Z1193,Z1193⟩,⟨(R u10 Z2137 10),(R (R (R Z6723 u6 6) u70 70) u104 104),(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z609 108),Z4528,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1391 91),Z5244,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2449 46),(R (R (R Z7000 u6 6) u70 70) u128 128),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3420⟩,⟨⟨Z810,(R Z4760 u8 8),Z810,Z810⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,(R u116 Z2693 116),Z3660⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3984 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1031 116),Z4984,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6046 u6 6) u70 70),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z404 u104 104),Z4276,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1235,(R Z5123 u56 56),Z1235,Z1235⟩,⟨(R u108 Z2255 108),(R Z6848 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4588,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1423 91),Z5400,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2560,(R Z7312 u104 104),Z2560,Z2560⟩,Z3475⟩,⟨⟨Z828,(R Z4791 u8 8),Z828,Z828⟩,⟨(R u91 Z1597 91),Z5736,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2734 101),Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4033 u8 8) u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1125 85),(R Z5052 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1959 37),(R (R Z6090 u6 6) u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u10 Z477 10),(R Z4356 u56 56),(R u10 Z477 10),(R u10 Z477 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5146,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2271 108),(R (R Z6920 u6 6) u70 70),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3271⟩,⟨⟨(R u47 Z734 47),Z4656,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u94 Z1477 94),Z5472,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u116 Z2583 116),(R Z7652 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3546⟩,⟨⟨Z904,(R Z4852 u8 8),Z904,Z904⟩,⟨(R u94 Z1646 94),Z5782,(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2793,Z3776⟩⟩,⟨⟨⟨Z178,Z4096,Z178,Z178⟩,⟨(R Z1170 u21 21),Z5076,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6456,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z554 91),Z4448,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1365 27),(R Z5174 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z6949 u6 6) u70 70),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3341⟩,⟨⟨Z777,(R Z4712 u56 56),Z777,Z777⟩,⟨(R u94 Z1537 94),Z5569,(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R u116 Z2674 116),Z3594⟩,⟨⟨Z935,(R Z4882 u8 8),Z935,Z935⟩,⟨(R Z1737 u38 38),(R Z5848 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2830 u56 56),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1010,Z4912,Z1010,Z1010⟩,⟨Z1825,(R Z6000 u104 104),Z1825,Z1825⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z347 u69 69),Z4212,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1202,Z5108,Z1202,Z1202⟩,⟨Z2170,Z6745,Z2170,Z2170⟩,(R u121 Z3143 121)⟩,⟨⟨Z618,Z4544,Z618,Z618⟩,⟨(R u27 Z1396 27),(R Z5294 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),(R (R (R Z7008 u6 6) u70 70) u128 128),(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128)⟩,Z3437⟩,⟨⟨Z814,(R (R Z4764 u8 8) u56 56),Z814,Z814⟩,⟨(R u27 Z1564 27),(R Z5648 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u116 Z2697 116),Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3995 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z4995,Z1036,Z1036⟩,⟨(R u101 Z1890 101),(R (R Z6056 u6 6) u70 70),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4288,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1242,Z5129,Z1242,Z1242⟩,⟨(R u108 Z2259 108),(R (R Z6885 u6 6) u70 70),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u47 Z3221 47)⟩,⟨⟨(R u46 Z675 46),Z4604,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1427 91),(R Z5413 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2565 u52 52),Z7401,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3489⟩,⟨⟨(R u65 Z859 65),(R Z4804 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1615,(R Z5748 u56 56),Z1615,Z1615⟩,(R u101 (R u85 Z2742 85) 101),Z3745⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4040 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1132 94),Z5056,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u47 (R u37 Z1969 37) 47),(R (R Z6094 u6 6) u70 70),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u10 Z484 10),Z4380,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5153 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2275 108),(R (R Z6929 u6 6) u70 70),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3280⟩,⟨⟨Z751,Z4664,Z751,Z751⟩,⟨(R u85 Z1487 85),Z5492,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2592,(R Z7774 u104 104),Z2592,Z2592⟩,Z3568⟩,⟨⟨Z909,(R Z4858 u8 8),Z909,Z909⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5787,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2800,Z3784⟩⟩,⟨⟨⟨Z188,Z4116,Z188,Z188⟩,⟨(R u85 Z1176 85),Z5082,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2093 121),(R Z6570 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z560,Z4468,Z560,Z560⟩,⟨(R u91 Z1378 91),Z5178,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u47 Z2401 47),(R (R Z6957 u6 6) u70 70),(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3355⟩,⟨⟨Z784,(R Z4720 u56 56),Z784,Z784⟩,⟨(R u94 Z1541 94),Z5588,(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u116 Z2679 116),Z3615⟩,⟨⟨(R u27 Z951 27),(R Z4886 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1760,Z5852,Z1760,Z1760⟩,Z2839,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3839,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z979 91),(R (R Z4898 u8 8) u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1787,(R (R Z5953 u6 6) u70 70),Z1787,Z1787⟩,Z2854⟩,⟨⟨Z193,Z4140,Z193,Z193⟩,⟨Z1183,Z5087,Z1183,Z1183⟩,⟨Z2117,(R (R Z6713 u6 6) u70 70),Z2117,Z2117⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u10 Z579 10),Z4492,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1383 91),(R Z5188 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2435,(R (R Z6979 u6 6) u70 70),Z2435,Z2435⟩,Z3386⟩,⟨⟨(R Z802 u8 8),(R (R Z4747 u8 8) u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u94 Z1546 94),Z5596,(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u116 Z2685 116),Z3637⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1019 116),Z4919,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1848,(R (R Z6038 u6 6) u70 70),Z1848,Z1848⟩,(R u121 Z2931 121)⟩,⟨⟨Z384,(R Z4240 u56 56),Z384,Z384⟩,⟨(R (R Z1224 u8 8) u56 56),Z5113,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2200 108),Z6783,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3160⟩,⟨⟨(R Z644 u45 45),Z4564,(R Z644 u45 45),(R Z644 u45 45)⟩,⟨(R u27 Z1401 27),Z5366,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2525 121),(R (R (R Z7035 u6 6) u70 70) u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3446⟩,⟨⟨Z819,(R Z4776 u8 8),Z819,Z819⟩,⟨(R u91 Z1584 91),Z5710,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2706 37),Z3691⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4008 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5010,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1896 101),(R (R Z6067 u6 6) u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u10 Z460 10),Z4312,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1247,Z5136,Z1247,Z1247⟩,⟨(R u108 Z2264 108),(R (R Z6892 u6 6) u70 70),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3259 u128 128)⟩,⟨⟨Z724,Z4624,Z724,Z724⟩,⟨Z1447,Z5429,Z1447,Z1447⟩,⟨Z2573,(R Z7466 u104 104),Z2573,Z2573⟩,Z3515⟩,⟨⟨Z883,(R (R Z4822 u8 8) u56 56),Z883,Z883⟩,⟨Z1626,Z5760,Z1626,Z1626⟩,(R (R Z2774 u38 38) u56 56),Z3752⟩⟩,⟨⟨⟨Z161,Z4064,Z161,Z161⟩,⟨Z1154,Z5065,Z1154,Z1154⟩,⟨(R u37 Z1974 37),(R (R (R Z6100 u6 6) u70 70) u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u27 Z531 27),Z4404,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u10 Z1321 10),Z5159,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u46 Z2342 46),(R (R Z6936 u6 6) u70 70),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3317⟩,⟨⟨Z761,Z4684,Z761,Z761⟩,⟨(R u94 Z1530 94),Z5507,(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u116 Z2621 116),Z3577⟩,⟨⟨Z924,(R Z4869 u8 8),Z924,Z924⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5814,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2805,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z990,(R Z4902 u8 8),Z990,Z990⟩,⟨Z1813,Z5989,Z1813,Z1813⟩,Z2858⟩,⟨⟨(R Z322 u8 8),Z4164,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1188 85),(R Z5098 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u46 Z2134 46),(R (R Z6719 u6 6) u70 70),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z598 108),Z4516,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1388 91),Z5192,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2443 47),(R (R (R Z6993 u6 6) u70 70) u104 104),(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3413⟩,⟨⟨Z807,(R Z4754 u8 8),Z807,Z807⟩,⟨(R u94 Z1550 94),Z5616,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u116 Z2690 116),Z3644⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3894 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 Z1028 116),Z4940,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6043 u6 6) u70 70),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4256,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1229,Z5120,Z1229,Z1229⟩,⟨(R u108 Z2252 108),(R Z6821 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3180 u30 30)⟩,⟨⟨(R Z665 u69 69),(R Z4576 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1420,Z5383,Z1420,Z1420⟩,⟨Z2548,(R Z7129 u104 104),Z2548,Z2548⟩,Z3470⟩,⟨⟨Z823,(R Z4783 u8 8),Z823,Z823⟩,⟨(R u91 Z1591 91),Z5730,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2722 u21 21),Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4024 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1116 u6 6) u21 21) u30 30),(R Z5038 u56 56),(R (R (R Z1116 u6 6) u21 21) u30 30),(R (R (R Z1116 u6 6) u21 21) u30 30)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R (R Z6071 u6 6) u70 70) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u10 Z471 10),Z4336,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1251,Z5141,Z1251,Z1251⟩,⟨(R u108 Z2268 108),(R (R (R Z6900 u6 6) u70 70) u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3267⟩,⟨⟨Z729,Z4644,Z729,Z729⟩,⟨(R (R Z1472 u21 21) u30 30),Z5462,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u116 Z2580 116),Z7522,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3540⟩,⟨⟨Z896,(R Z4842 u8 8),Z896,Z896⟩,⟨(R u94 Z1635 94),Z5772,(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2781,Z3757⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4080,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1158,Z5072,Z1158,Z1158⟩,⟨(R (R Z2009 u104 104) u111 111),Z6362,(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z546 91),Z4432,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1351 94),Z5165,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),(R (R Z6944 u6 6) u70 70),(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3327⟩,⟨⟨(R Z773 u111 111),Z4700,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u94 Z1534 94),Z5529,(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R u116 Z2630 116),Z3589⟩,⟨⟨Z932,(R (R Z4879 u8 8) u56 56),Z932,Z932⟩,⟨Z1726,Z5841,Z1726,Z1726⟩,Z2824,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1001,Z4908,Z1001,Z1001⟩,⟨Z1818,Z5994,Z1818,Z1818⟩,(R u116 Z2898 116)⟩,⟨⟨Z332,Z4184,Z332,Z332⟩,⟨Z1194,Z5102,Z1194,Z1194⟩,⟨(R u108 Z2145 108),(R (R Z6728 u6 6) u70 70),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u108 Z610 108),Z4532,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1392 91),Z5245,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2450 46),(R (R (R Z7001 u6 6) u70 70) u104 104),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3425⟩,⟨⟨Z811,(R Z4761 u8 8),Z811,Z811⟩,⟨(R u27 Z1554 27),Z5640,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2694 116),Z3661⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z3988 u8 8),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u116 Z1033 116),Z4989,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1880 37),(R (R Z6047 u6 6) u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z4280,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1236,Z5124,Z1236,Z1236⟩,⟨(R u108 Z2256 108),(R Z6855 u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3211⟩,⟨⟨(R Z670 u69 69),Z4592,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1424 91),Z5401,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2562 u52 52),(R Z7335 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3479⟩,⟨⟨Z829,(R Z4792 u8 8),Z829,Z829⟩,⟨(R u91 Z1598 91),Z5737,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 (R u85 Z2736 85) 101),Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4035 u8 8) u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 (R u85 Z1126 85) 94),(R Z5053 u56 56),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R (R Z6091 u6 6) u70 70),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u10 Z478 10),Z4360,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5147,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2272 108),(R (R Z6922 u6 6) u70 70),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3274⟩,⟨⟨(R u47 Z739 47),(R Z4657 u56 56),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5474,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2584,(R Z7740 u128 128),Z2584,Z2584⟩,Z3550⟩,⟨⟨Z905,(R (R Z4855 u8 8) u56 56),Z905,Z905⟩,⟨Z1649,(R Z5784 u56 56),Z1649,Z1649⟩,Z2794,Z3778⟩⟩,⟨⟨⟨Z184,Z4100,Z184,Z184⟩,⟨Z1173,Z5077,Z1173,Z1173⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6536,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z555 91),(R Z4456 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1372 27),Z5175,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u47 Z2388 47),(R (R Z6950 u6 6) u70 70),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3351⟩,⟨⟨Z778,(R Z4715 u56 56),Z778,Z778⟩,⟨(R u94 Z1538 94),Z5570,(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u116 Z2675 116),Z3596⟩,⟨⟨Z936,(R Z4883 u8 8),Z936,Z936⟩,⟨Z1755,(R Z5849 u56 56),Z1755,Z1755⟩,(R Z2831 u56 56),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1011 u52 52),Z4914,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1831,(R (R Z6029 u6 6) u70 70),Z1831,Z1831⟩,(R u57 Z2925 57)⟩,⟨⟨(R Z348 u69 69),Z4220,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1203,Z5109,Z1203,Z1203⟩,⟨(R u47 Z2181 47),Z6746,(R u47 Z2181 47),(R u47 Z2181 47)⟩,(R u121 Z3144 121)⟩,⟨⟨Z621,Z4548,Z621,Z621⟩,⟨(R u27 Z1397 27),Z5326,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u57 Z2490 57),(R (R (R Z7013 u6 6) u70 70) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3439⟩,⟨⟨Z815,(R Z4765 u8 8),Z815,Z815⟩,⟨(R u27 Z1565 27),Z5650,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2698 116),Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3996 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1070 85),Z4996,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1891 101),(R (R Z6062 u6 6) u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z443 65),Z4292,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1243,Z5131,Z1243,Z1243⟩,⟨(R u108 Z2260 108),(R (R Z6886 u6 6) u70 70),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u47 Z3225 47)⟩,⟨⟨(R u46 (R u10 Z678 10) 46),(R Z4608 u56 56),(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,⟨(R u91 Z1428 91),(R Z5414 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2567 u52 52),(R Z7426 u104 104),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3495⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4806 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1616,(R Z5749 u56 56),Z1616,Z1616⟩,(R u101 (R u85 Z2745 85) 101),Z3746⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4044 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1134,Z5060,Z1134,Z1134⟩,⟨(R u37 Z1970 37),(R (R Z6095 u6 6) u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z485 10),Z4384,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5154,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2320 101),(R (R Z6930 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3283⟩,⟨⟨Z752,Z4668,Z752,Z752⟩,⟨(R u85 Z1493 85),Z5493,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2594,(R (R Z7775 u104 104) u128 128),Z2594,Z2594⟩,Z3570⟩,⟨⟨Z911,(R Z4861 u8 8),Z911,Z911⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5788,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2801,Z3786⟩⟩,⟨⟨⟨Z189,Z4120,Z189,Z189⟩,⟨(R u85 Z1177 85),Z5083,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2096 121),(R Z6572 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z3074 u52 52)⟩,⟨⟨Z565,Z4472,Z565,Z565⟩,⟨(R u91 Z1379 91),Z5180,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 (R Z2403 u45 45) 47),(R (R (R Z6958 u6 6) u70 70) u128 128),(R u47 (R Z2403 u45 45) 47),(R u47 (R Z2403 u45 45) 47)⟩,Z3359⟩,⟨⟨Z796,Z4724,Z796,Z796⟩,⟨(R u94 Z1542 94),Z5589,(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u116 Z2680 116),Z3620⟩,⟨⟨(R u27 Z954 27),(R Z4887 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1761,(R Z5869 u56 56),Z1761,Z1761⟩,Z2840,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z980 91),(R (R Z4899 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1788,(R (R Z5954 u6 6) u70 70),Z1788,Z1788⟩,Z2855⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4148,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1184,Z5088,Z1184,Z1184⟩,⟨(R u46 Z2122 46),(R (R Z6715 u6 6) u70 70),(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3105⟩,⟨⟨Z582,(R Z4500 u56 56),Z582,Z582⟩,⟨(R u91 Z1384 91),(R Z5189 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 (R u46 Z2437 46) 47),(R (R Z6980 u6 6) u70 70),(R u47 (R u46 Z2437 46) 47),(R u47 (R u46 Z2437 46) 47)⟩,Z3388⟩,⟨⟨(R Z803 u8 8),(R Z4751 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1547 94),Z5606,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u116 Z2686 116),Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1022 116),Z4925,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6040 u6 6) u70 70),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2932 121)⟩,⟨⟨Z385,Z4244,Z385,Z385⟩,⟨(R (R Z1225 u8 8) u56 56),Z5114,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2205 108),Z6784,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u46 Z3166 46)⟩,⟨⟨Z647,Z4568,Z647,Z647⟩,⟨(R u27 Z1402 27),Z5371,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2537,(R (R (R Z7036 u6 6) u70 70) u128 128),Z2537,Z2537⟩,Z3447⟩,⟨⟨Z820,(R Z4777 u8 8),Z820,Z820⟩,⟨(R u91 Z1585 91),Z5715,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 Z2708 37),Z3692⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4009 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5011,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1898 101),(R (R Z6068 u6 6) u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 Z463 10),Z4320,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1248,Z5138,Z1248,Z1248⟩,⟨(R u108 Z2265 108),(R (R (R Z6893 u6 6) u70 70) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z726,Z4628,Z726,Z726⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z5439 u56 56),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2577,(R (R Z7467 u104 104) u128 128),Z2577,Z2577⟩,Z3530⟩,⟨⟨Z887,(R (R Z4834 u8 8) u56 56),Z887,Z887⟩,⟨(R Z1627 u30 30),Z5767,(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R (R Z2776 u38 38) u56 56),Z3754⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4068,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1155,Z5066,Z1155,Z1155⟩,⟨(R u101 Z1996 101),Z6310,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z534,(R Z4408 u56 56),Z534,Z534⟩,⟨Z1322,(R Z5161 u56 56),Z1322,Z1322⟩,⟨(R u46 Z2345 46),(R (R Z6937 u6 6) u70 70),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3319⟩,⟨⟨Z764,Z4688,Z764,Z764⟩,⟨(R u94 Z1531 94),Z5508,(R u94 Z1531 94),(R u94 Z1531 94)⟩,(R u116 Z2623 116),Z3578⟩,⟨⟨Z929,(R (R Z4872 u8 8) u56 56),Z929,Z929⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5819 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2806,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z992,(R Z4903 u8 8),Z992,Z992⟩,⟨Z1814,Z5990,Z1814,Z1814⟩,(R u116 Z2886 116)⟩,⟨⟨(R Z323 u8 8),Z4168,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1189 85),Z5099,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u46 (R u10 Z2135 10) 46),(R (R Z6721 u6 6) u70 70),(R u46 (R u10 Z2135 10) 46),(R u46 (R u10 Z2135 10) 46)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z600 108),Z4520,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1389 91),Z5235,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2444 47),(R (R Z6998 u6 6) u70 70),(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3415⟩,⟨⟨Z808,(R Z4756 u8 8),Z808,Z808⟩,⟨(R u94 Z1551 94),Z5618,(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R u116 Z2691 116),Z3645⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z3976 u8 8),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1029,(R Z4962 u56 56),Z1029,Z1029⟩,⟨(R u108 Z1859 108),(R (R Z6044 u6 6) u70 70),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z4264,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1232,Z5121,Z1232,Z1232⟩,⟨(R u108 Z2253 108),(R Z6840 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u94 Z3193 94)⟩,⟨⟨(R Z666 u69 69),Z4580,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1421 91),Z5388,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2558,Z7142,Z2558,Z2558⟩,Z3471⟩,⟨⟨Z824,(R Z4784 u8 8),Z824,Z824⟩,⟨(R u91 Z1592 91),(R Z5734 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2729 101),Z3718⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4028 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1122 85),Z5040,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1937 101),(R (R (R Z6072 u6 6) u70 70) u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u10 Z472 10),Z4344,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1252,(R Z5144 u56 56),Z1252,Z1252⟩,⟨(R u108 Z2269 108),(R (R Z6917 u6 6) u70 70),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3268⟩,⟨⟨(R u47 Z731 47),Z4648,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5463,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u116 Z2581 116),(R Z7523 u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3543⟩,⟨⟨Z898,(R (R Z4845 u8 8) u56 56),Z898,Z898⟩,⟨Z1640,Z5773,Z1640,Z1640⟩,Z2790,Z3763⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4084,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1167,Z5074,Z1167,Z1167⟩,⟨(R (R Z2032 u38 38) u56 56),Z6364,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z548 91),Z4436,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1357 u74 74),Z5171,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),(R (R (R Z6945 u6 6) u70 70) u128 128),(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3337⟩,⟨⟨(R Z774 u111 111),Z4704,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u94 Z1535 94),Z5550,(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2639,Z3591⟩,⟨⟨Z933,(R Z4880 u8 8),Z933,Z933⟩,⟨(R Z1734 u38 38),Z5845,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2827 u56 56),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,Z4909,Z1003,Z1003⟩,⟨Z1819,Z5996,Z1819,Z1819⟩,(R (R Z2909 u104 104) u128 128)⟩,⟨⟨Z334,Z4188,Z334,Z334⟩,⟨Z1199,Z5103,Z1199,Z1199⟩,⟨(R u108 Z2157 108),(R (R Z6729 u6 6) u70 70),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u108 Z611 108),Z4536,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1393 91),Z5276,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 Z2451 46),(R (R Z7006 u6 6) u70 70),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3432⟩,⟨⟨Z812,(R Z4762 u8 8),Z812,Z812⟩,⟨(R u27 Z1558 27),Z5641,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2695 116),Z3663⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z3992 u8 8),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u116 Z1034 116),Z4993,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u45 45),(R (R Z6048 u6 6) u70 70),(R (R (R u37 Z1888 37) u38 38) u45 45),(R (R (R u37 Z1888 37) u38 38) u45 45)⟩,(R u121 Z2942 121)⟩,⟨⟨Z406,Z4284,Z406,Z406⟩,⟨Z1237,Z5127,Z1237,Z1237⟩,⟨(R u108 Z2257 108),(R Z6860 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u47 Z3219 47)⟩,⟨⟨Z671,Z4596,Z671,Z671⟩,⟨(R u91 Z1425 91),Z5402,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2563 u52 52),(R Z7354 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3483⟩,⟨⟨Z830,(R (R Z4795 u8 8) u56 56),Z830,Z830⟩,⟨Z1606,Z5745,Z1606,Z1606⟩,(R u101 Z2738 101),Z3742⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4036 u8 8) u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1128 85),Z5054,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1961 37),(R (R Z6092 u6 6) u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u10 Z480 10),Z4364,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5150,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2273 108),(R (R Z6923 u6 6) u70 70),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3276⟩,⟨⟨(R u47 Z742 47),(R Z4659 u56 56),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5479,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2586,(R Z7746 u104 104),Z2586,Z2586⟩,Z3551⟩,⟨⟨Z906,(R Z4856 u8 8),Z906,Z906⟩,⟨(R Z1657 u128 128),(R Z5785 u56 56),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2795,Z3780⟩⟩,⟨⟨⟨Z185,(R Z4108 u56 56),Z185,Z185⟩,⟨(R Z1174 u21 21),Z5079,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6538 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z557 91),Z4460,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1374 27),Z5176,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u47 Z2389 47),(R (R (R Z6951 u6 6) u70 70) u104 104),(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3352⟩,⟨⟨Z780,(R Z4716 u56 56),Z780,Z780⟩,⟨(R u94 Z1539 94),Z5574,(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u116 Z2677 116),Z3613⟩,⟨⟨(R u27 Z941 27),(R Z4884 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1758,Z5850,Z1758,Z1758⟩,Z2834,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1013 u52 52),Z4916,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6030 u6 6) u70 70),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z349 u69 69),Z4224,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1206,Z5110,Z1206,Z1206⟩,⟨(R u47 Z2188 47),(R Z6747 u128 128),(R u47 Z2188 47),(R u47 Z2188 47)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z640 u45 45),Z4552,(R Z640 u45 45),(R Z640 u45 45)⟩,⟨(R u27 Z1398 27),Z5340,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u57 Z2499 57),(R (R (R Z7014 u6 6) u70 70) u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3441⟩,⟨⟨Z816,(R Z4766 u8 8),Z816,Z816⟩,⟨(R u27 Z1566 27),(R Z5689 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2699 116),Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4000 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4999,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1892 101),(R (R Z6064 u6 6) u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2946⟩,⟨⟨(R u65 Z447 65),(R Z4300 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1244,Z5132,Z1244,Z1244⟩,⟨(R u108 Z2261 108),(R (R Z6887 u6 6) u70 70),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3233⟩,⟨⟨(R u46 (R u10 Z684 10) 46),Z4612,(R u46 (R u10 Z684 10) 46),(R u46 (R u10 Z684 10) 46)⟩,⟨(R u91 Z1429 91),Z5415,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u116 Z2568 116),Z7431,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3508⟩,⟨⟨(R u65 Z866 65),(R (R Z4809 u8 8) u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1623,Z5750,Z1623,Z1623⟩,(R u101 (R u85 Z2746 85) 101),Z3747⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4048 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1136 94),Z5061,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1971 37),(R (R Z6096 u6 6) u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z512,Z4388,Z512,Z512⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5155,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2322 101),(R (R (R Z6931 u6 6) u70 70) u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3285 u56 56)⟩,⟨⟨Z753,Z4672,Z753,Z753⟩,⟨(R u94 Z1527 94),(R Z5504 u56 56),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2616 u52 52),(R Z7815 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3572⟩,⟨⟨Z918,(R (R Z4864 u8 8) u56 56),Z918,Z918⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5796,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2802,Z3787⟩⟩,⟨⟨⟨Z190,Z4124,Z190,Z190⟩,⟨(R u85 Z1178 85),(R Z5084 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2100 121),(R Z6621 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u10 Z566 10),Z4476,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u91 Z1380 91),Z5181,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u47 (R Z2404 u45 45) 47),(R (R Z6972 u6 6) u70 70),(R u47 (R Z2404 u45 45) 47),(R u47 (R Z2404 u45 45) 47)⟩,Z3382⟩,⟨⟨(R Z798 u8 8),Z4728,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1543 94),Z5591,(R u94 Z1543 94),(R u94 Z1543 94)⟩,(R u116 Z2681 116),Z3632⟩,⟨⟨(R u91 Z964 91),(R Z4888 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1762,(R Z5870 u56 56),Z1762,Z1762⟩,Z2841,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27249 ok27249)
