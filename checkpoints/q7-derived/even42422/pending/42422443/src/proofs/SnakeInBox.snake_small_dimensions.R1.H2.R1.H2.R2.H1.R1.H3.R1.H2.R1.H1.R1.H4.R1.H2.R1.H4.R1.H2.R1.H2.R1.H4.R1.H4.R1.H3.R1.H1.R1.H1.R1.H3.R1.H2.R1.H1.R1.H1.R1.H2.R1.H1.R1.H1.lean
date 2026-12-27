import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s21909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139651400097918) (lf 57349) (lf 57349)) (node (lf 7046766601) (lf 1117024661869101120) (lf 7046766601) (lf 7046766601)) (lf 69825498701855) (lf 14093889002893577273406)) (node (node (lf 10738606220) (lf 109963243552820) (lf 10738606220) (lf 10738606220)) (node (lf 8120639513) (lf 8781650052977196253192) (lf 8120639513) (lf 8120639513)) (lf 61029942616135) (lf 3457321)) (node (node (lf 828750302635278472) (lf 1080950782456741916) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 54980212441092) (lf 129752305074196) (lf 54980212441092) (lf 54980212441092)) (lf 132507057823917) (lf 3506559)) (node (node (lf 8191210140627843104918) (lf 6862999530218191224862) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 121510330785941) (lf 120959433146436) (lf 121510330785941) (lf 121510330785941)) (lf 16712114405) (lf 878307491728326696))) (node (node (node (lf 73735) (lf 131956429316192) (lf 73735) (lf 73735)) (node (lf 15704998062) (lf 1135039061720793172) (lf 15704998062) (lf 15704998062)) (lf 9371950412022486253726) (lf 70927023841377)) (node (node (lf 46732801187861) (lf 16107765904) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325083) (lf 107761535320076) (lf 12819325083) (lf 12819325083)) (lf 1908841) (lf 3506491)) (node (node (lf 981886983952621714) (lf 6862999529118679597084) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8486466157489704943750) (lf 8781541976481743814682) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69276682502190) (lf 126456924602470)) (node (node (lf 106113677910173) (lf 1117024659587399710) (lf 106113677910173) (lf 106113677910173)) (node (lf 122609976631495) (lf 8781641079862801956934) (lf 122609976631495) (lf 122609976631495)) (lf 141303956283625) (lf 878300895061114926))) (node (node (node (lf 92918464454791) (lf 1144050657881211000) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362461225) (lf 8559919828922833928200) (lf 4362461225) (lf 4362461225)) (lf 123709958095008) (lf 141304358904033)) (node (node (lf 2080579607) (lf 1135032460087623780) (lf 2080579607) (lf 2080579607)) (node (lf 12953575611) (lf 8560181039900245147660) (lf 12953575611) (lf 12953575611)) (lf 136904835899593) (lf 3440993)) (node (node (lf 88521223397517) (lf 131954818383900) (lf 88521223397517) (lf 88521223397517)) (node (lf 1925325) (lf 129753110380576) (lf 1925325) (lf 1925325)) (lf 9372022478413690945710) (lf 131954482806808)) (node (node (lf 123708011454617) (lf 1144024268058640428) (lf 123708011454617) (lf 123708011454617)) (node (lf 16846135515) (lf 9445732885811436437596) (lf 16846135515) (lf 16846135515)) (lf 16980599003) (lf 1035935128759353396))) (node (node (node (lf 2952896516) (lf 837756401773658142) (lf 2952896516) (lf 2952896516)) (node (lf 1564857) (lf 130851011411976) (lf 1564857) (lf 1564857)) (lf 15638241507) (lf 9482770506746634698944)) (node (node (lf 18143619751945) (lf 9150395792063801491480) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115624272032) (lf 8781343814799604269076) (lf 106115624272032) (lf 106115624272032)) (lf 16846266603) (lf 3375481)) (node (node (lf 2214846487) (lf 9150611967044938924060) (lf 2214846487) (lf 2214846487)) (node (lf 16040714439) (lf 120959567364166) (lf 16040714439) (lf 16040714439)) (lf 2056419) (lf 1144021518205829148)) (node (node (lf 15302295720) (lf 1144024268595511348) (lf 15302295720) (lf 15302295720)) (lf 558499136593887260) (lf 141304224768237) (lf 1008913531800387648)))) (node (node (node (node (lf 297256268312133636) (lf 131955624009812) (lf 297256268312133636) (lf 297256268312133636)) (node (lf 128104447402121) (lf 131956429357152) (lf 128104447402121) (lf 128104447402121)) (lf 140202833862875) (lf 141304358887647)) (node (node (lf 1812111379) (lf 1116994971833925690) (lf 1812111379) (lf 1812111379)) (node (lf 16711622837) (lf 81373255860236) (lf 16711622837) (lf 16711622837)) (lf 128108608643271) (lf 3424565)) (node (node (lf 405355854314037266) (lf 6420223628153316507676) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 1026932878649893058) (lf 8781641052375011262484) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 139104127590605) (lf 107212988088350)) (node (node (lf 1318945) (lf 9297969747952281223198) (lf 1318945) (lf 1318945)) (node (lf 134705007206549) (lf 140750642741316) (lf 134705007206549) (lf 134705007206549)) (lf 16980549845) (lf 1035935127954047016))) (node (node (node (lf 10134560903) (lf 131956697751652) (lf 10134560903) (lf 10134560903)) (node (lf 1941677) (lf 1144046261780856928) (lf 1941677) (lf 1941677)) (lf 8657838175) (lf 70927023611969)) (node (node (lf 117108525670547) (lf 1008922874427998292) (lf 117108525670547) (lf 117108525670547)) (node (lf 137451705688218) (lf 127552744914956) (lf 137451705688218) (lf 137451705688218)) (lf 66527500738601) (lf 3440961)) (node (node (lf 51129505521691) (lf 9150395794262824747036) (lf 51129505521691) (lf 51129505521691)) (node (lf 128106595131529) (lf 8781641055673546145818) (lf 128106595131529) (lf 128106595131529)) (lf 132507192058031) (lf 138551552508028)) (node (node (lf 123705863954585) (lf 6641611585233067819048) (lf 123705863954585) (lf 123705863954585)) (node (lf 122060220809414) (lf 8781695123058330501190) (lf 122060220809414) (lf 122060220809414)) (lf 140754200461496) (lf 1008913530592428078))) (node (node (node (lf 110512261111943) (lf 756690508969213980) (lf 110512261111943) (lf 110512261111943)) (node (lf 4295344172) (lf 8117233999950018412552) (lf 4295344172) (lf 4295344172)) (lf 6913040483) (lf 141304224751841)) (node (node (lf 10268893331) (lf 1135043455203901560) (lf 10268893331) (lf 10268893331)) (node (lf 12819325103) (lf 122055186694156) (lf 12819325103) (lf 12819325103)) (lf 136905372803241) (lf 3391845)) (node (node (lf 121506572230797) (lf 8412670146501176623132) (lf 121506572230797) (lf 121506572230797)) (node (lf 1794243) (lf 8707854082677108604960) (lf 1794243) (lf 1794243)) (lf 141303419347177) (lf 878288799225069596)) (node (node (lf 8265006124671624773784) (lf 1117024660526923820) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 14967070875) (lf 17114816699) (lf 1144021519816441908))) (node (node (node (lf 112711552868493) (lf 131951999713310) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564823) (lf 8707745983091911983112) (lf 1564823) (lf 1564823)) (lf 130307766132933) (lf 3547567)) (node (node (lf 10330428896601853558792) (lf 9150422813661565763608) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140750441873568) (lf 1212436) (lf 140750441873568) (lf 140750441873568)) (lf 1958123) (lf 3473785)) (node (node (lf 6375596059) (lf 9298194926834138529820) (lf 6375596059) (lf 6375596059)) (node (lf 14430150867) (lf 1818718) (lf 14430150867) (lf 14430150867)) (lf 2007157) (lf 878307491057238046)) (node (node (lf 6912548903) (lf 8486457139288823463994) (lf 6912548903) (lf 6912548903)) (lf 123709890928797) (lf 141304224719069) (lf 131954483134528)))) (node (node (node (node (lf 13020315782) (lf 1008923977362178134) (lf 13020315782) (lf 13020315782)) (node (lf 128105521160329) (lf 131956697792612) (lf 128105521160329) (lf 128105521160329)) (lf 140202699612375) (lf 140203773386943)) (node (node (lf 10403111059) (lf 1008911879311720512) (lf 10403111059) (lf 10403111059)) (node (lf 12416524441) (lf 7231817308207136849932) (lf 12416524441) (lf 12416524441)) (lf 131407143526599) (lf 3359031)) (node (node (lf 120409073885339) (lf 8412471988117571960860) (lf 120409073885339) (lf 120409073885339)) (node (lf 47283765264390) (lf 108861986488346) (lf 47283765264390) (lf 47283765264390)) (lf 9298240007368016167084) (lf 107214464483380)) (node (node (lf 53328528793625) (lf 131954818400286) (lf 53328528793625) (lf 53328528793625)) (node (lf 1098999269653364884) (lf 8781695121958818873412) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443416757) (lf 109964250415148))) (node (node (node (lf 13356032135) (lf 131956831969382) (lf 13356032135) (lf 13356032135)) (node (lf 385063) (lf 1135043461646352504) (lf 385063) (lf 385063)) (lf 6510321697) (lf 70926620958785)) (node (node (lf 117110136316053) (lf 131955757809750) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592287) (lf 8117450174931155845132) (lf 4362592287) (lf 4362592287)) (lf 128108608659625) (lf 3391829)) (node (node (lf 18143888187405) (lf 1080966175619760156) (lf 18143888187405) (lf 18143888187405)) (node (lf 1044945627757707400) (lf 120957017227296) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140203773485231) (lf 878300893584719896)) (node (node (lf 88521223381137) (lf 9150422822457658785832) (lf 88521223381137) (lf 88521223381137)) (node (lf 999917328870719638) (lf 129757136912476) (lf 999917328870719638) (lf 999917328870719638)) (lf 8523849851) (lf 1116999921649516590))) (node (node (node (lf 110512261243017) (lf 963856091828633628) (lf 110512261243017) (lf 110512261243017)) (node (lf 1387172460663054356) (lf 84671522357256) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 1053968771944571074) (lf 141304224555201)) (node (node (lf 10671546515) (lf 6862891440528599253016) (lf 10671546515) (lf 10671546515)) (node (lf 17114325167) (lf 140746884644876) (lf 17114325167) (lf 17114325167)) (lf 9150666052579048063144) (lf 3408231)) (node (node (lf 121506572181645) (lf 9371909845535072895004) (lf 121506572181645) (lf 121506572181645)) (node (lf 14832738501) (lf 9445732852826087604256) (lf 14832738501) (lf 14832738501)) (lf 140753663525096) (lf 109964250284060)) (node (node (lf 159435763007523) (lf 131954818531374) (lf 159435763007523) (lf 159435763007523)) (lf 1810525) (lf 2072701) (lf 1008913531397734458))) (node (node (node (lf 918828892453732493) (lf 837761899331797032) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4362543157) (lf 9445624753240890982408) (lf 4362543157) (lf 4362543157)) (lf 15638241477) (lf 3490073)) (node (node (lf 88520954929289) (lf 8486511163792654336024) (lf 88520954929289) (lf 88520954929289)) (node (lf 1614019) (lf 107762072190996) (lf 1614019) (lf 1614019)) (lf 68726792478765) (lf 3391869)) (node (node (lf 105014166282395) (lf 9298275991627431346204) (lf 105014166282395) (lf 105014166282395)) (node (lf 14698569875) (lf 2097280) (lf 14698569875) (lf 14698569875)) (lf 8121131061) (lf 1008913529518686238)) (node (node (lf 15503532199) (lf 9298276008120105762874) (lf 15503532199) (lf 15503532199)) (lf 8265136760400524181660) (lf 1153060609606975708) (lf 116561655914580)))) (node (node (node (node (lf 1409392645) (lf 1144031966183538774) (lf 1409392645) (lf 1409392645)) (node (lf 12483674284) (lf 136355549610104) (lf 12483674284) (lf 12483674284)) (lf 8265145767599913156766) (lf 1153061708313116862)) (node (node (lf 1220629) (lf 1144019868133081152) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 8559982881516640485388) (lf 1531963) (lf 1531963)) (lf 1071984270166999238) (lf 3506487)) (node (node (lf 837756402579759250) (lf 900814493943431196) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 127007083520135) (lf 130852219371546) (lf 127007083520135) (lf 127007083520135)) (lf 9298240007367613317292) (lf 116561319952468)) (node (node (lf 53330676293657) (lf 8486511167091189219358) (lf 53330676293657) (lf 53330676293657)) (node (lf 1761367) (lf 129755660517446) (lf 1761367) (lf 1761367)) (lf 13872528070710125199416) (lf 131954482970668))) (node (node (node (lf 21990836584452) (lf 136355549569144) (lf 21990836584452) (lf 21990836584452)) (node (lf 16040583343) (lf 7231754255613330292744) (lf 16040583343) (lf 16040583343)) (lf 123710025212065) (lf 141304359002305)) (node (node (lf 954862087250813074) (lf 1117015862554853472) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8523341883) (lf 8781532961585907662860) (lf 8523341883) (lf 8523341883)) (lf 136904835915945) (lf 3473751)) (node (node (lf 10478164982626875818004) (lf 954873082634993692) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7114276930) (lf 9445624766435030515744) (lf 7114276930) (lf 7114276930)) (lf 9372026984762366017710) (lf 954870333587488792)) (node (node (lf 123705863938193) (lf 8486511172588747358248) (lf 123705863938193) (lf 123705863938193)) (node (lf 6376087579) (lf 130857722298476) (lf 6376087579) (lf 6376087579)) (lf 8523833435) (lf 109964250480692))) (node (node (node (lf 900812294652502150) (lf 1116978479159509020) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 516153) (lf 8707583853505326350344) (lf 516153) (lf 516153)) (lf 64328745918533) (lf 141303419248833)) (node (node (lf 14429642887) (lf 9150296712871999160344) (lf 14429642887) (lf 14429642887)) (node (lf 8657575969) (lf 8781650055176219508748) (lf 8657575969) (lf 8657575969)) (lf 1925227) (lf 3482023)) (node (node (lf 990879889489035404) (lf 9298167905236374257692) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14832738445) (lf 120959433146436) (lf 14832738445) (lf 14832738445)) (lf 1666398940121808978) (lf 1035935127148740636)) (node (node (lf 15369412781) (lf 8264979113515059462196) (lf 15369412781) (lf 15369412781)) (lf 68725718556701) (lf 68727329366109) (lf 1144021520219095098))) (node (node (node (lf 376862) (lf 1134999474738790440) (lf 376862) (lf 376862)) (node (lf 4362543129) (lf 8191345235418162102280) (lf 4362543129) (lf 4362543129)) (lf 16443547845) (lf 3440927)) (node (node (lf 101715631349897) (lf 6862900449926877265948) (lf 101715631349897) (lf 101715631349897)) (node (lf 1613893) (lf 108861583835156) (lf 1613893) (lf 1613893)) (lf 68177036607532) (lf 3359103)) (node (node (lf 122606218076311) (lf 7822176178857304195102) (lf 122606218076311) (lf 122606218076311)) (node (lf 51132995510293) (lf 108864805060676) (lf 51132995510293) (lf 51132995510293)) (lf 7852564565) (lf 1116999920575774750)) (node (node (lf 1035923583082487942) (lf 1080987068756918336) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9298167940976408625308) (lf 2089087) (lf 126457260564582))))) (node (node (node (node (node (lf 548869) (lf 1008922877850550356) (lf 548869) (lf 548869)) (node (lf 10920940896786378440712) (lf 1135039060378615872) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 69825364418591) (lf 14093889002892771967038)) (node (node (lf 10738606216) (lf 954865385248292922) (lf 10738606216) (lf 10738606216)) (node (lf 12953526453) (lf 5682263784414951669772) (lf 12953526453) (lf 12953526453)) (lf 13208364209916567371814) (lf 3522857)) (node (node (lf 32437673631771) (lf 9150296715071022415900) (lf 32437673631771) (lf 32437673631771)) (node (lf 125907840344261) (lf 130851816718356) (lf 125907840344261) (lf 125907840344261)) (lf 139104396091597) (lf 3539327)) (node (node (lf 999903581619609754) (lf 8264952079822667284510) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 117112149942421) (lf 122058944790596) (lf 117112149942421) (lf 117112149942421)) (lf 16712114389) (lf 109964250382376))) (node (node (node (lf 4764803079) (lf 1117015865977405536) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 9150621006130030886998) (lf 1417261) (lf 1417261)) (lf 1843297) (lf 70927023841345)) (node (node (lf 99516071190675) (lf 136352864796792) (lf 99516071190675) (lf 99516071190675)) (node (lf 16845889723) (lf 108861046964236) (lf 16845889723) (lf 16845889723)) (lf 66527500755045) (lf 3522875)) (node (node (lf 1286173) (lf 8264952078723155656732) (lf 1286173) (lf 1286173)) (node (lf 128106595147973) (lf 120956614574106) (lf 128106595147973) (lf 128106595147973)) (lf 69276682469422) (lf 16107307075)) (node (node (lf 123705863954589) (lf 1135039058096914462) (lf 123705863954589) (lf 123705863954589)) (node (lf 122609976631447) (lf 9445723866517553774662) (lf 122609976631447) (lf 122609976631447)) (lf 141303956185273) (lf 878307492130979886))) (node (node (node (lf 110510650499207) (lf 1144052856904466556) (lf 110510650499207) (lf 110510650499207)) (node (lf 4362444841) (lf 8707493781512778776584) (lf 4362444841) (lf 4362444841)) (lf 1153045214564941984) (lf 141304358904001)) (node (node (lf 5838675991) (lf 136355549151352) (lf 5838675991) (lf 5838675991)) (node (lf 12953575599) (lf 8781541968785162420236) (lf 12953575599) (lf 12953575599)) (lf 136904835899561) (lf 3490145)) (node (node (lf 121506840682651) (lf 1117002669220626460) (lf 121506840682651) (lf 121506840682651)) (node (lf 1695939) (lf 130852622024736) (lf 1695939) (lf 1695939)) (lf 132507192107241) (lf 1116999920173121560)) (node (node (lf 123708011454609) (lf 1080980470344876076) (lf 123708011454609) (lf 123708011454609)) (node (lf 14832853147) (lf 8707908158857985982556) (lf 14832853147) (lf 14832853147)) (lf 16980598971) (lf 131954483036212))) (node (node (node (lf 2953019405) (lf 954849992085504030) (lf 2953019405) (lf 2953019405)) (node (lf 1515687) (lf 7305793433487435923464) (lf 1515687) (lf 1515687)) (lf 130307497681093) (lf 9482770504547611443392)) (node (node (lf 31338296188937) (lf 9371756720948718764056) (lf 31338296188937) (lf 31338296188937)) (node (lf 140750441922744) (lf 87970862596116) (lf 140750441922744) (lf 140750441922744)) (lf 1941739) (lf 3408249)) (node (node (lf 4228128799) (lf 9371972895929856196636) (lf 4228128799) (lf 4228128799)) (node (lf 16040845519) (lf 127556637229126) (lf 16040845519) (lf 16040845519)) (lf 2056403) (lf 878294296917508126)) (node (node (lf 15302295724) (lf 9150620987438333214772) (lf 15302295724) (lf 15302295724)) (lf 139103053766869) (lf 141304224768221) (lf 1026927930309902400)))) (node (node (node (node (lf 1204359) (lf 1117009268907638868) (lf 1204359) (lf 1204359)) (node (lf 12416524425) (lf 1117015866312949856) (lf 12416524425) (lf 12416524425)) (lf 140202833862871) (lf 141304358756543)) (node (node (lf 10134659219) (lf 1135009370343440442) (lf 10134659219) (lf 10134659219)) (node (lf 12953526441) (lf 8191020978444014092300) (lf 12953526441) (lf 12953526441)) (lf 131407277777095) (lf 3473717)) (node (node (lf 102815008792731) (lf 6862945485923151052828) (lf 102815008792731) (lf 102815008792731)) (node (lf 1026937276696404162) (lf 87971265249306) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 139104127590573) (lf 107213659177000)) (node (node (lf 18144022470681) (lf 8486340030305348829214) (lf 18144022470681) (lf 18144022470681)) (node (lf 134704470204565) (lf 8707854102468317904964) (lf 134704470204565) (lf 134704470204565)) (lf 16980549813) (lf 131954482937896))) (node (node (node (lf 11208302727) (lf 1117018065000661092) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 9298276029010826690656) (lf 15906218125) (lf 15906218125)) (lf 6510338081) (lf 70926889590881)) (node (node (lf 117110136283283) (lf 131955623592020) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 130851279847436) (lf 1564735) (lf 1564735)) (lf 132506789404901) (lf 3506497)) (node (node (lf 15944730714125) (lf 8264979100320919928860) (lf 15944730714125) (lf 15944730714125)) (node (lf 127556839325892) (lf 8781695098869074690074) (lf 127556839325892) (lf 127556839325892)) (lf 140203907735759) (lf 139651064135806)) (node (node (lf 106113677910161) (lf 8486313014205142695976) (lf 106113677910161) (lf 106113677910161)) (node (lf 122060220809366) (lf 9445777909713082318918) (lf 122060220809366) (lf 122060220809366)) (lf 136905574121656) (lf 1026927929101942830))) (node (node (node (lf 92919001391241) (lf 810733704497758236) (lf 92919001391241) (lf 92919001391241)) (node (lf 4295327784) (lf 8707529810309797806088) (lf 4295327784) (lf 4295327784)) (lf 6913024035) (lf 141304224751809)) (node (node (lf 10671562903) (lf 1144050654458658936) (lf 10671562903) (lf 10671562903)) (node (lf 12819325087) (lf 127552744914956) (lf 12819325087) (lf 12819325087)) (lf 132506789159081) (lf 3457381)) (node (node (lf 88521223348365) (lf 1080980469271134236) (lf 88521223348365) (lf 88521223348365)) (node (lf 1925315) (lf 8781641058972081029152) (lf 1925315) (lf 1925315)) (lf 132507124990184) (lf 878294296783290396)) (node (node (lf 8265006124671624773776) (lf 1144046258291195948) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14698569883) (lf 16846250171) (lf 878307492936286266))) (node (node (node (lf 94568470151309) (lf 1116979578671136798) (lf 94568470151309) (lf 94568470151309)) (node (lf 1368215) (lf 8781532959386884407304) (lf 1368215) (lf 1368215)) (lf 15906709733) (lf 3383707)) (node (node (lf 10330428900450345598984) (lf 9297996766251510611992) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1597507) (lf 120956211920916) (lf 1597507) (lf 1597507)) (lf 1925347) (lf 3506553)) (node (node (lf 6375596055) (lf 1117024659453181980) (lf 6375596055) (lf 6375596055)) (node (lf 14295916691) (lf 1900648) (lf 14295916691) (lf 14295916691)) (lf 8389599349) (lf 109964250300446)) (node (node (lf 6912532515) (lf 9150539925943575281722) (lf 6912532515) (lf 6912532515)) (lf 139103322218653) (lf 141304224653533) (lf 1116999922857476160)))) (node (node (node (node (lf 872488965) (lf 131955758227542) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468488) (lf 1144039663100477540) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 140202699579599) (lf 1153061709118554334)) (node (node (lf 14161207443) (lf 131954281414720) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 7305604284502109274124) (lf 16711622825) (lf 16711622825)) (lf 131407143526567) (lf 3408183)) (node (node (lf 102815008776339) (lf 8486258964412544385052) (lf 102815008776339) (lf 102815008776339)) (node (lf 56079858286598) (lf 1261594) (lf 56079858286598) (lf 56079858286598)) (lf 8855504637150434525356) (lf 107214867136570)) (node (node (lf 53330676293663) (lf 1144024267119116318) (lf 53330676293663) (lf 53330676293663)) (node (lf 1098995421161226388) (lf 120959567364166) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9298276040562678857908) (lf 954870334929666092))) (node (node (node (lf 891803995751907463) (lf 1117019164512288870) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 516143) (lf 1144050660901109880) (lf 516143) (lf 516143)) (lf 8657838113) (lf 141304359002361)) (node (node (lf 117110136348821) (lf 1144031962760986710) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523358271) (lf 8191237151226128269324) (lf 8523358271) (lf 8523358271)) (lf 132506789404873) (lf 3359063)) (node (node (lf 51129505521685) (lf 9150422815860589019164) (lf 51129505521685) (lf 51129505521685)) (node (lf 127556839325832) (lf 127554087092256) (lf 127556839325832) (lf 127556839325832)) (lf 140203773452463) (lf 878304192119652376)) (node (node (lf 106113677893785) (lf 9297996775047603634216) (lf 106113677893785) (lf 106113677893785)) (node (lf 6376104027) (lf 130856648556636) (lf 6376104027) (lf 6376104027)) (lf 8389615723) (lf 1135014320159031342))) (node (node (node (lf 756688309946753158) (lf 1008892088102420508) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12416622741) (lf 8117261021547782684680) (lf 12416622741) (lf 12416622741)) (lf 1876069) (lf 141303956250849)) (node (node (lf 14429642899) (lf 9150287705672744402968) (lf 14429642899) (lf 14429642899)) (node (lf 17114325151) (lf 8560280119092047478796) (lf 17114325151) (lf 17114325151)) (lf 8855486620552901755048) (lf 3424615)) (node (node (lf 720662262378037388) (lf 8412724189696705167388) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15906480325) (lf 8781713116566119088160) (lf 15906480325) (lf 15906480325)) (lf 958547) (lf 954870333855924252)) (node (node (lf 12148121769) (lf 1144024268192858158) (lf 12148121769) (lf 12148121769)) (lf 68725987057749) (lf 70926889607277) (lf 131954483085370))) (node (node (node (lf 112161730035853) (lf 109962438246440) (lf 112161730035853) (lf 112161730035853)) (node (lf 3825639449) (lf 120955406614536) (lf 3825639449) (lf 3825639449)) (lf 134706081079493) (lf 3522841)) (node (node (lf 88520954912905) (lf 9150593950447406153752) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630403) (lf 8560172037099036901396) (lf 1630403) (lf 1630403)) (lf 68726792429613) (lf 3416479)) (node (node (lf 122606352326811) (lf 9372062967922403770396) (lf 122606352326811) (lf 122606352326811)) (node (lf 8043744303020015894674) (lf 127558113624156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389566565) (lf 1026927928028200990)) (node (node (lf 11745419399) (lf 1008916280579457088) (lf 11745419399) (lf 11745419399)) (lf 9298167940976811344028) (lf 1153060609606910172) (lf 117661167542358)))) (node (node (node (node (lf 4630618117) (lf 1026943873429831776) (lf 4630618117) (lf 4630618117)) (node (lf 15704899756) (lf 138554572865660) (lf 15704899756) (lf 15704899756)) (lf 9371954918371161194654) (lf 1148555359906676926)) (node (node (lf 29139004497941) (lf 123158725263456) (lf 29139004497941) (lf 29139004497941)) (node (lf 172631513350203) (lf 87970325725196) (lf 172631513350203) (lf 172631513350203)) (lf 1071984270166999206) (lf 3522871)) (node (node (lf 981871590655615122) (lf 900815593455075356) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7896134315035445444742) (lf 107762474844186) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1957999) (lf 117660831580246)) (node (node (lf 432380750814494744) (lf 1080987066475216926) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 52232641470535) (lf 130855172161606) (lf 52232641470535) (lf 52232641470535)) (lf 1693423836756607032) (lf 1116999921515298860))) (node (node (node (lf 21991843241990) (lf 138554572824700) (lf 21991843241990) (lf 21991843241990)) (node (lf 130854635823270) (lf 76974940848136) (lf 130854635823270) (lf 130854635823270)) (lf 141302345490593) (lf 141304358969585)) (node (node (lf 954862087519248530) (lf 1135030261064368224) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228243487) (lf 108861046964236) (lf 4228243487) (lf 4228243487)) (lf 136905372803301) (lf 3490135)) (node (node (lf 10478164982626875817996) (lf 1008916278163537948) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1695949) (lf 120957017227296) (lf 1695949) (lf 1695949)) (lf 8855513644349823500462) (lf 1008913529116033048)) (node (node (lf 123708011454621) (lf 1080987067146305576) (lf 123708011454621) (lf 123708011454621)) (node (lf 6107586587) (lf 140753327095916) (lf 6107586587) (lf 6107586587)) (lf 8523833403) (lf 954870335466537012))) (node (node (node (lf 900812294652559497) (lf 1134992877669023772) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 516119) (lf 107761266884616) (lf 516119) (lf 516119)) (lf 13134604257418583777378) (lf 9482770506747171700960)) (node (node (lf 7895918115861830975622) (lf 9297870665461944008728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11806492703664705568800) (lf 8781695091172493295628) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7449976939) (lf 3359091)) (node (node (lf 1302559) (lf 9371954881531346681884) (lf 1302559) (lf 1302559)) (node (lf 15906480269) (lf 127556503011396) (lf 15906480269) (lf 15906480269)) (lf 2056437) (lf 131954482839580)) (node (node (lf 12081004712) (lf 8486340042399976734772) (lf 12081004712) (lf 12081004712)) (lf 558499136593936468) (lf 14020102025499227619436) (lf 109964250579008))) (node (node (node (lf 88520417976457) (lf 109962706681900) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120705081) (lf 8707854069482969071624) (lf 8120705081) (lf 8120705081)) (lf 9003074085041039229124) (lf 3490079)) (node (node (lf 6789122479188201341064) (lf 7895918118056491204636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 55531042021381) (lf 8560181044298291658772) (lf 55531042021381) (lf 55531042021381)) (lf 139104396091627) (lf 3383707)) (node (node (lf 122608365592731) (lf 1080956280149180446) (lf 122608365592731) (lf 122608365592731)) (node (lf 12544308438262509879364) (lf 8560181070686570725444) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7852564533) (lf 1135014319085289502)) (node (node (lf 1384489) (lf 9150593972437638709312) (lf 1384489) (lf 1384489)) (lf 1826911) (lf 70927023726687) (lf 16107765955))))) (node (node (node (node (node (lf 155655) (lf 1026937276360065108) (lf 155655) (lf 155655)) (node (lf 11342766217) (lf 1144046259633373248) (lf 11342766217) (lf 11342766217)) (lf 567506335982895190) (lf 141304358985967)) (node (node (lf 87970662154376) (lf 1008908580776837178) (lf 87970662154376) (lf 87970662154376)) (node (lf 12416622761) (lf 81373255860236) (lf 12416622761) (lf 12416622761)) (lf 13208337187768711561254) (lf 3375413)) (node (node (lf 405340461017030674) (lf 9297870667660967264284) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 125908377215173) (lf 140747421515796) (lf 125908377215173) (lf 125908377215173)) (lf 139104396091565) (lf 107212585435160)) (node (node (lf 999903581619609750) (lf 8486313008707584557086) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 134705007206597) (lf 129755526299716) (lf 134705007206597) (lf 134705007206597)) (lf 16712114357) (lf 954870334661230632))) (node (node (node (lf 319495) (lf 1135030264486920288) (lf 319495) (lf 319495)) (node (lf 7315234829) (lf 1117024664016584800) (lf 7315234829) (lf 7315234829)) (lf 6510338141) (lf 70927023808609)) (node (node (lf 117108257235091) (lf 138551888052348) (lf 117108257235091) (lf 117108257235091)) (node (lf 138001528610971) (lf 1146892) (lf 138001528610971) (lf 138001528610971)) (lf 57731273498665) (lf 3375425)) (node (node (lf 18143888236565) (lf 8412526031313100505116) (lf 18143888236565) (lf 18143888236565)) (node (lf 110514274869385) (lf 122056126218266) (lf 110514274869385) (lf 110514274869385)) (lf 140203907735787) (lf 16107724944)) (node (node (lf 88521357598865) (lf 1144046257351671838) (lf 88521357598865) (lf 88521357598865)) (node (lf 118211661586583) (lf 8560289158177139441734) (lf 118211661586583) (lf 118211661586583)) (lf 140754200461544) (lf 109964250431534))) (node (node (node (lf 92919001325703) (lf 702645114417414168) (lf 92919001325703) (lf 92919001325703)) (node (lf 35187459457064) (lf 81372987424776) (lf 35187459457064) (lf 35187459457064)) (lf 140752589668512) (lf 141304358772929)) (node (node (lf 2080563207) (lf 138554572406908) (lf 2080563207) (lf 2080563207)) (node (lf 12953575583) (lf 9445624755439914237964) (lf 12953575583) (lf 12953575583)) (lf 128108474212521) (lf 3514795)) (node (node (lf 86322065875085) (lf 1135017067730141212) (lf 86322065875085) (lf 86322065875085)) (node (lf 1794255) (lf 8191345248612301635616) (lf 1794255) (lf 1794255)) (lf 141303419363565) (lf 1135014318682636312)) (node (node (lf 7084274890716363292816) (lf 1080981569856520236) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14967070931) (lf 8781695135152958406748) (lf 14967070931) (lf 14967070931)) (lf 17114816747) (lf 1116999922052169780))) (node (node (node (lf 24191134965764) (lf 963857191340261406) (lf 24191134965764) (lf 24191134965764)) (node (lf 1515671) (lf 8117450172732132589576) (lf 1515671) (lf 1515671)) (lf 15906676963) (lf 9482761497348356702400)) (node (node (lf 84626873552489231146975240) (lf 8264979098121896673304) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 140750441922720) (lf 107762072190996) (lf 140750441922720) (lf 140750441922720)) (lf 16040943843) (lf 3424633)) (node (node (lf 6375612447) (lf 1080990364875931676) (lf 6375612447) (lf 6375612447)) (node (lf 5839167571) (lf 130855172161606) (lf 5839167571) (lf 5839167571)) (lf 1859795) (lf 878296495940796446)) (node (node (lf 1368103) (lf 1144024268998164538) (lf 1368103) (lf 1368103)) (lf 139103053766813) (lf 139105067180253) (lf 1035935129564659776)))) (node (node (node (node (lf 1597575) (lf 1135023667417153620) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 1135030264822464608) (lf 15637881001) (lf 15637881001)) (lf 123710025162911) (lf 140204578824415)) (node (node (lf 10403094675) (lf 1144016569598197818) (lf 10403094675) (lf 10403094675)) (node (lf 12953526425) (lf 8781316788803793485836) (lf 12953526425) (lf 12953526425)) (lf 131407277777063) (lf 3506485)) (node (node (lf 102814874558611) (lf 900812294920142876) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026937276964839618) (lf 87971265249306) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 130307497500845) (lf 107213927612460)) (node (node (lf 35736342749213) (lf 9150422816960100646942) (lf 35736342749213) (lf 35736342749213)) (node (lf 1098999269653364932) (lf 8781641078763290329156) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443547861) (lf 1116999921246863400))) (node (node (node (lf 13355786375) (lf 1135032463510175844) (lf 13355786375) (lf 13355786375)) (node (lf 15906218125) (lf 9372063005305799114848) (lf 15906218125) (lf 15906218125)) (lf 70925010329633) (lf 70926889590849)) (node (node (lf 99516339658901) (lf 1135023663994601556) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362592315) (lf 7305793435686459179020) (lf 4362592315) (lf 4362592315)) (lf 136904835916005) (lf 3522881)) (node (node (lf 51129237069845) (lf 8412553052910864777244) (lf 51129237069845) (lf 51129237069845)) (node (lf 110514207752328) (lf 107762877497376) (lf 110514207752328) (lf 110514207752328)) (lf 140203907735727) (lf 878287699444989976)) (node (node (lf 123705863954577) (lf 7822257249148155150376) (lf 123705863954577) (lf 123705863954577)) (node (lf 118211594469526) (lf 122060555403356) (lf 118211594469526) (lf 118211594469526)) (lf 140754200363192) (lf 1035935128356700206))) (node (node (node (lf 110511187435657) (lf 837755302262030364) (lf 110511187435657) (lf 110511187435657)) (node (lf 169332575764533) (lf 8781316786604770230280) (lf 169332575764533) (lf 169332575764533)) (lf 15504023779) (lf 141304224686305)) (node (node (lf 10268893319) (lf 1144052853481914492) (lf 10268893319) (lf 10268893319)) (node (lf 17114325179) (lf 129751768203276) (lf 17114325179) (lf 17114325179)) (lf 136904835670185) (lf 3539301)) (node (node (lf 121506840682645) (lf 9150539909450900865052) (lf 121506840682645) (lf 121506840682645)) (node (lf 1925339) (lf 9445723845626832846880) (lf 1925339) (lf 1925339)) (lf 140753663541484) (lf 878300893853155356)) (node (node (lf 8265006124671624741008) (lf 8486313017503677579310) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 16846119067) (lf 16846119099) (lf 109964250529850))) (node (node (node (lf 112160656195725) (lf 1134993977180651550) (lf 112160656195725) (lf 112160656195725)) (node (lf 104465954029718) (lf 108860778528776) (lf 104465954029718) (lf 104465954029718)) (lf 134705812644037) (lf 3375385)) (node (node (lf 88520954929301) (lf 131954818351128) (lf 88520954929301) (lf 88520954929301)) (node (lf 565315) (lf 127553281785876) (lf 565315) (lf 565315)) (lf 2056427) (lf 3539321)) (node (node (lf 86441664369572614550798358) (lf 1135039057962696732) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14698602707) (lf 1933420) (lf 14698602707) (lf 14698602707)) (lf 8121131109) (lf 954870333990141982)) (node (node (lf 6912598055) (lf 9150593969139103825978) (lf 6912598055) (lf 6912598055)) (lf 139103053717661) (lf 139104664527069) (lf 1135014321366990912)))) (node (node (node (node (lf 1409359877) (lf 1117010368419266646) (lf 1409359877) (lf 1409359877)) (node (lf 12550791341) (lf 131956832010342) (lf 12550791341) (lf 12550791341)) (lf 140202699579551) (lf 1153061709118554302)) (node (node (lf 14161240211) (lf 1116998270368809024) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 84671790792716) (lf 16711622809) (lf 16711622809)) (lf 127008828350631) (lf 3424567)) (node (node (lf 120407194820755) (lf 1080956280014962716) (lf 120407194820755) (lf 120407194820755)) (node (lf 127008023060679) (lf 120956614574106) (lf 127008023060679) (lf 127008023060679)) (lf 9298240007368015970476) (lf 107215269789760)) (node (node (lf 35736342732825) (lf 9150539910550412492830) (lf 35736342732825) (lf 35736342732825)) (node (lf 9003002017000365523092) (lf 122059079008326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2039929) (lf 963877534184423468))) (node (node (node (lf 1122313) (lf 1135033563021803622) (lf 1122313) (lf 1122313)) (node (lf 909359) (lf 1144052859924365436) (lf 909359) (lf 909359)) (lf 12987084341976450695200) (lf 141304359002353)) (node (node (lf 810733705035423890) (lf 1026943870007279712) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228341807) (lf 8560172032700990390284) (lf 4228341807) (lf 4228341807)) (lf 132506789404841) (lf 3408215)) (node (node (lf 51129505521677) (lf 9297996768450533867548) (lf 51129505521677) (lf 51129505521677)) (node (lf 127556839309448) (lf 130852622024736) (lf 127556839309448) (lf 127556839309448)) (lf 140203773255855) (lf 878307490654584856)) (node (node (lf 123705863938201) (lf 131954818482216) (lf 123705863938201) (lf 123705863938201)) (node (lf 6241869907) (lf 140752253354076) (lf 6241869907) (lf 6241869907)) (lf 8389615707) (lf 878304193998700596))) (node (node (node (lf 900803498022609030) (lf 1026906486611935260) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16443154581) (lf 8707556831907562078216) (lf 16443154581) (lf 16443154581)) (lf 59930162520133) (lf 141303956250817)) (node (node (lf 10671546503) (lf 6862900447727854010392) (lf 10671546503) (lf 10671546503)) (node (lf 9371810785588751483038) (lf 8781641047976964751372) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9150634525732254580904) (lf 3457383)) (node (node (lf 990879889489084564) (lf 8486511165991677591580) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13758931085) (lf 108864805060676) (lf 13758931085) (lf 13758931085)) (lf 1007715) (lf 963877533110681628)) (node (node (lf 15369347241) (lf 8486511175887282241582) (lf 15369347241) (lf 15369347241)) (lf 53332555767837) (lf 68727732019293) (lf 1116999922454822970))) (node (node (node (lf 245766) (lf 1008898685172187176) (lf 245766) (lf 245766)) (node (lf 8120639541) (lf 129751499767816) (lf 8120639541) (lf 8120639541)) (lf 16443613413) (lf 3391773)) (node (node (lf 101715631349909) (lf 9150620972045170425880) (lf 101715631349909) (lf 101715631349909)) (node (lf 1728707) (lf 8781532965983954173972) (lf 1728707) (lf 1728707)) (lf 68177036656740) (lf 3441021)) (node (node (lf 122606352326807) (lf 9372080982320913285148) (lf 122606352326807) (lf 122606352326807)) (node (lf 1744981) (lf 130856648556636) (lf 1744981) (lf 1744981)) (lf 8389566549) (lf 1035935127282958366)) (node (node (lf 15503581351) (lf 131954818678848) (lf 15503581351) (lf 15503581351)) (lf 9298167940976811278492) (lf 1139548161054703836) (lf 123158725681248)))) (node (node (node (node (lf 4630683653) (lf 1035951072684589152) (lf 4630683653) (lf 4630683653)) (node (lf 128655344124076) (lf 139654084493438) (lf 128655344124076) (lf 128655344124076)) (lf 9371954918371161129118) (lf 2105473)) (node (node (lf 46731190542357) (lf 125357748519012) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414197357364863002) (lf 87970325725196) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 1044962122311188646) (lf 3359035)) (node (node (lf 981886983952629915) (lf 8264925057125391384604) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8486430125394151096454) (lf 8560172040397571784730) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69826438291503) (lf 123158389719136)) (node (node (lf 88521357631641) (lf 9150593953745941037086) (lf 88521357631641) (lf 88521357631641)) (node (lf 1540282755446358038) (lf 140750776959046) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 1693419988130267192) (lf 1135014320024813612))) (node (node (node (lf 21991843241988) (lf 139654084452478) (lf 21991843241988) (lf 21991843241988)) (node (lf 3154485289) (lf 8117197971152999383048) (lf 3154485289) (lf 3154485289)) (lf 141302345474209) (lf 141304358969569)) (node (node (lf 954862087519273109) (lf 1144037460319125600) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8523341871) (lf 8117459182130410602508) (lf 8523341871) (lf 8523341871)) (lf 132506789388489) (lf 3539287)) (node (node (lf 10478164982626875768844) (lf 1026930676673052700) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1679555) (lf 122056528871456) (lf 1679555) (lf 1679555)) (lf 9372026984762365821102) (lf 1026927927625547800)) (node (node (lf 106113677861009) (lf 1117024660258488360) (lf 106113677861009) (lf 106113677861009)) (node (lf 14967087323) (lf 8707863122861712195676) (lf 14967087323) (lf 14967087323)) (lf 17114833147) (lf 1008913530995081268))) (node (node (node (lf 1155085) (lf 1144000076923781148) (lf 1155085) (lf 1155085)) (node (lf 319511) (lf 1114120) (lf 319511) (lf 319511)) (lf 13134604255219359170628) (lf 9482770506747171700928)) (node (node (lf 1253401) (lf 1080958478769815576) (lf 1253401) (lf 1253401)) (node (lf 141300197744801) (lf 84672327663636) (lf 141300197744801) (lf 141300197744801)) (lf 16040960235) (lf 3391859)) (node (node (lf 2214846491) (lf 8486529180390187106332) (lf 2214846491) (lf 2214846491)) (node (lf 1062970472097415308) (lf 130855037943876) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007267) (lf 1116999920441557020)) (node (node (lf 125356406571176) (lf 9150422829054728552500) (lf 125356406571176) (lf 125356406571176)) (lf 432396697558745116) (lf 14020102025499227619420) (lf 954870336271843392))) (node (node (node (lf 87970662154376) (lf 131952939237420) (lf 87970662154376) (lf 87970662154376)) (node (lf 3825541145) (lf 8781641045777941495816) (lf 3825541145) (lf 3825541145)) (lf 1892455) (lf 3457315)) (node (node (lf 828750302635278484) (lf 8264852999531353325596) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 54981219098690) (lf 120956211920916) (lf 54981219098690) (lf 54981219098690)) (lf 139104396091621) (lf 3408255)) (node (node (lf 855771900802187414) (lf 1080958479172468766) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12544308434414017740820) (lf 8781541999571487998020) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 7852433461) (lf 1144021518340046878)) (node (node (lf 2751782921) (lf 9298167925027583557696) (lf 2751782921) (lf 2751782921)) (lf 69825498701911) (lf 14093889002893577404510) (lf 136352865214584))))) (node (node (node (node (node (lf 548871) (lf 1035944475614822484) (lf 548871) (lf 548871)) (node (lf 15637749927) (lf 1144030867007455316) (lf 15637749927) (lf 15637749927)) (lf 567506335982895134) (lf 141304358985951)) (node (node (lf 1204243) (lf 131953878761530) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 7305577262904345001996) (lf 12416622745) (lf 12416622745)) (lf 131407277777123) (lf 3391797)) (node (node (lf 405355854179819538) (lf 9371657643955939688476) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 954875284611965122) (lf 8707854076080038838292) (lf 954875284611965122) (lf 954875284611965122)) (lf 132507057627309) (lf 107212853870620)) (node (node (lf 999903581552459926) (lf 9150395795362336374814) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 121510330671253) (lf 130855037943876) (lf 121510330671253) (lf 121510330671253)) (lf 16980549861) (lf 1026927928699289640))) (node (node (node (lf 581639) (lf 1144037463741677664) (lf 581639) (lf 581639)) (node (lf 1417357) (lf 1135039062526099552) (lf 1417357) (lf 1417357)) (lf 53332690051105) (lf 70927023808577)) (node (node (lf 99516339626131) (lf 139651399680126) (lf 99516339626131) (lf 99516339626131)) (node (lf 16845856923) (lf 120955675049996) (lf 16845856923) (lf 16845856923)) (lf 66527500754985) (lf 3408193)) (node (node (lf 18143888236557) (lf 8486313007608072929308) (lf 18143888236557) (lf 18143888236557)) (node (lf 128106595147913) (lf 129752707727386) (lf 128106595147913) (lf 128106595147913)) (lf 140203907735783) (lf 136352529252472)) (node (node (lf 106113677910169) (lf 9298275992726942973982) (lf 106113677910169) (lf 106113677910169)) (node (lf 122609976533143) (lf 9445732873716808532038) (lf 122609976533143) (lf 122609976533143)) (lf 1153058410180968632) (lf 954870335063883822))) (node (node (node (lf 110511187370119) (lf 711654512695427100) (lf 110511187370119) (lf 110511187370119)) (node (lf 3087368232) (lf 81372987424776) (lf 3087368232) (lf 3087368232)) (lf 140752589652128) (lf 141304224751857)) (node (node (lf 5838725143) (lf 139654084034686) (lf 5838725143) (lf 5838725143)) (node (lf 17114341567) (lf 120955675049996) (lf 17114341567) (lf 17114341567)) (lf 136905372803273) (lf 3375461)) (node (node (lf 121506572230805) (lf 1144024266984898588) (lf 121506572230805) (lf 121506572230805)) (node (lf 1925327) (lf 8560280130087163756576) (lf 1925327) (lf 1925327)) (lf 141303419363561) (lf 1144021517937393688)) (node (node (lf 8264866511433774596240) (lf 1080987067414741036) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 16846151899) (lf 8781713149551467921500) (lf 16846151899) (lf 16846151899)) (lf 17114816731) (lf 1135014320561684532))) (node (node (node (lf 95118293082253) (lf 1008893187614048286) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564839) (lf 8191237149027105013768) (lf 1564839) (lf 1564839)) (lf 15369789637) (lf 3514795)) (node (node (lf 10330428900450345598996) (lf 8486340027006813945880) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1153027620231119008) (lf 108861583835156) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16846282987) (lf 3449251)) (node (node (lf 52228882915351) (lf 9150620974244193681436) (lf 52228882915351) (lf 52228882915351)) (node (lf 6107603027) (lf 1802332) (lf 6107603027) (lf 6107603027)) (lf 137455329886418) (lf 878297595452440606)) (node (node (lf 3154452519) (lf 8412670162993851039802) (lf 3154452519) (lf 3154452519)) (lf 139103322218709) (lf 141304224719085) (lf 131954280783936)))) (node (node (node (node (lf 1597587) (lf 1144030866671910996) (lf 1597587) (lf 1597587)) (node (lf 15637749897) (lf 1144037464077221984) (lf 15637749897) (lf 15637749897)) (lf 140202833862815) (lf 140204578824383)) (node (node (lf 14161191059) (lf 109964048859200) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 84671790792716) (lf 16711688377) (lf 16711688377)) (lf 128108608413863) (lf 3522869)) (node (node (lf 120407060603027) (lf 8264898035527627112476) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 107762474844186) (lf 1630279) (lf 1630279)) (lf 9298240007368016167116) (lf 107214061830190)) (node (node (lf 35736342749209) (lf 1080969474288910366) (lf 35736342749209) (lf 35736342749209)) (node (lf 990909030104334484) (lf 8781650085962545086532) (lf 990909030104334484) (lf 990909030104334484)) (lf 16443547829) (lf 1135014319756378152))) (node (node (node (lf 13355901063) (lf 1144039662764933220) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 9372081019704308629600) (lf 1433647) (lf 1433647)) (lf 8657838173) (lf 70926889394241)) (node (node (lf 117108525703317) (lf 1008923973939626070) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362592303) (lf 107761535320076) (lf 4362592303) (lf 4362592303)) (lf 128108608659657) (lf 3547567)) (node (node (lf 51129237069837) (lf 8486340029205837201436) (lf 51129237069837) (lf 51129237069837)) (node (lf 1044945627757707400) (lf 1310752) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507191861423) (lf 878297595049787416)) (node (node (lf 123708011454623) (lf 8264979106917989695528) (lf 123708011454623) (lf 123708011454623)) (node (lf 122060220711062) (lf 127558113624156) (lf 122060220711062) (lf 122060220711062)) (lf 2056315) (lf 131954482987054))) (node (node (node (lf 110512261177481) (lf 954848892573876252) (lf 110512261177481) (lf 110512261177481)) (node (lf 1387172460663054356) (lf 7231817306008113594376) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 15772459235) (lf 141304224686273)) (node (node (lf 14429659287) (lf 6641530511643681980440) (lf 14429659287) (lf 14429659287)) (node (lf 12819226783) (lf 130851279847436) (lf 12819226783) (lf 12819226783)) (lf 9150666052579048063176) (lf 3359079)) (node (node (lf 121506840682637) (lf 8265105201110486532124) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053962173398220994) (lf 8707863089876363362336) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 140753663541480) (lf 878307490923020316)) (node (node (lf 8265006124671490523280) (lf 9150422825756193669166) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9224371956933029675162) (lf 9372081034554964132026) (lf 954870335869190202))) (node (node (node (lf 112161729937549) (lf 1144001176435408926) (lf 112161729937549) (lf 112161729937549)) (node (lf 1515577) (lf 8560181037701221892104) (lf 1515577) (lf 1515577)) (lf 16443580645) (lf 3408153)) (node (node (lf 84122774184073) (lf 1144024266716463128) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 130851816718356) (lf 581699) (lf 581699)) (lf 1941613) (lf 3375485)) (node (node (lf 88521357615255) (lf 1144046257217454108) (lf 88521357615255) (lf 88521357615255)) (node (lf 14430134419) (lf 1949806) (lf 14430134419) (lf 14430134419)) (lf 8121131093) (lf 963877533244899358)) (node (node (lf 11745435815) (lf 9150620990736868098106) (lf 11745435815) (lf 11745435815)) (lf 9298167940976811344076) (lf 1153060609606975724) (lf 1144021520621748288)))) (node (node (node (node (lf 4630585349) (lf 1135024766928781398) (lf 4630585349) (lf 4630585349)) (node (lf 15772115117) (lf 1144040762612105318) (lf 15772115117) (lf 15772115117)) (lf 9371954918371161194702) (lf 1153061709118423230)) (node (node (lf 945840594210685075) (lf 1135012668878323776) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 9150449853405299277976) (lf 8117261023746805940236) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 131407143297191) (lf 3473719)) (node (node (lf 120409073868947) (lf 9150341751067296202780) (lf 120409073868947) (lf 120409073868947)) (node (lf 118210990497927) (lf 127553684439066) (lf 118210990497927) (lf 118210990497927)) (lf 9298226494919463764140) (lf 13423370384)) (node (node (lf 53330676293661) (lf 8265105202209998159902) (lf 53330676293661) (lf 53330676293661)) (node (lf 1098999269653250196) (lf 127556637229126) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1693423836756607080) (lf 131952938606636))) (node (node (node (lf 13194743562244) (lf 1144040762276560998) (lf 13194743562244) (lf 13194743562244)) (node (lf 16040452263) (lf 5682227753418909384712) (lf 16040452263) (lf 16040452263)) (lf 141302345490653) (lf 141304359002337)) (node (node (lf 954848893111279762) (lf 131956428898400) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228341791) (lf 8707745985290935238668) (lf 4228341791) (lf 4228341791)) (lf 136904835915977) (lf 3424599)) (node (node (lf 51129237020685) (lf 9371783744745506291740) (lf 51129237020685) (lf 51129237020685)) (node (lf 876635) (lf 8117459193125526880288) (lf 876635) (lf 876635)) (lf 9372026984762366017742) (lf 109964250251288)) (node (node (lf 106113677893777) (lf 1144024267790204968) (lf 106113677893777) (lf 106113677893777)) (node (lf 6241869851) (lf 140752387571806) (lf 6241869851) (lf 6241869851)) (lf 8389615675) (lf 878307492533633076))) (node (node (node (lf 900812294115631238) (lf 131951865495580) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 134152768102548) (lf 8781343808202534502408) (lf 134152768102548) (lf 134152768102548)) (lf 59930430971973) (lf 141303956119745)) (node (node (lf 14429708439) (lf 8264852997332330070040) (lf 14429708439) (lf 14429708439)) (node (lf 1581121) (lf 8560289126291302236172) (lf 1581121) (lf 1581121)) (lf 9150666052578913616040) (lf 3539303)) (node (node (lf 990878240020267148) (lf 9150593952646429409308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906611405) (lf 1605700) (lf 15906611405) (lf 15906611405)) (lf 811091) (lf 1008913529384468508)) (node (node (lf 15369412777) (lf 1080987067548958766) (lf 15369412777) (lf 15369412777)) (lf 68725987057693) (lf 70926889492573) (lf 1135014320964337722))) (node (node (node (lf 376838) (lf 131952670801960) (lf 376838) (lf 376838)) (node (lf 4362543145) (lf 130851011411976) (lf 4362543145) (lf 4362543145)) (lf 15906676933) (lf 3490077)) (node (node (lf 101715094446217) (lf 9298194924635115274264) (lf 101715094446217) (lf 101715094446217)) (node (lf 1859779) (lf 9445615752638705991700) (lf 1859779) (lf 1859779)) (lf 59930498072620) (lf 3539325)) (node (node (lf 122608365609119) (lf 6862945487022662680606) (lf 122608365609119) (lf 122608365609119)) (node (lf 64327672045637) (lf 130857453863016) (lf 64327672045637) (lf 64327672045637)) (lf 8389566517) (lf 131954482855966)) (node (node (lf 15503515783) (lf 1144024269400817728) (lf 15503515783) (lf 15503515783)) (lf 9298154428528259072156) (lf 1153060609204256988) (lf 125357748936804)))) (node (node (node (node (lf 1105927) (lf 131956428505155) (lf 1105927) (lf 1105927)) (node (lf 15704998060) (lf 1144050658216755320) (lf 15704998060) (lf 15704998060)) (lf 9371954918370892693662) (lf 70927023841401)) (node (node (lf 46732801155093) (lf 126457260146790) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414197357364863002) (lf 8707583855704349605900) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 1071983720075411622) (lf 3440955)) (node (node (lf 981886983818403986) (lf 1080959578549895196) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8486466154191170060422) (lf 8781532969282489057306) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 61030009716782) (lf 125357412974692)) (node (node (lf 88521357631633) (lf 9150611968144450551838) (lf 88521357631633) (lf 88521357631633)) (node (lf 1540278906820018198) (lf 8560280150977884684358) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 1693423836756508728) (lf 1144021519279570988))) (node (node (node (lf 84122371432583) (lf 1135043458626453624) (lf 84122371432583) (lf 84122371432583)) (node (lf 4362461229) (lf 8190984947447971807240) (lf 4362461229) (lf 4362461229)) (lf 140752589668572) (lf 141304358969537)) (node (node (lf 1237015) (lf 131956697333860) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 8191246158425383026700) (lf 8523341855) (lf 8523341855)) (lf 132506789388457) (lf 3375457)) (node (node (lf 88521223397525) (lf 1035937875927810076) (lf 88521223397525) (lf 88521223397525)) (node (lf 1794253) (lf 127554087092256) (lf 1794253) (lf 1794253)) (lf 9372026984762097385646) (lf 1035935126880305176)) (node (node (lf 123705863905425) (lf 131954818514988) (lf 123705863905425) (lf 123705863905425)) (node (lf 14832853203) (lf 8781650099156684619868) (lf 14832853203) (lf 14832853203)) (lf 16980599019) (lf 1026927929504596020))) (node (node (node (lf 1879154692) (lf 756691608480841758) (lf 1879154692) (lf 1879154692)) (node (lf 1396149973103722518) (lf 120955406614536) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 128108474425541) (lf 9482770506747171569856)) (node (node (lf 13745439023113) (lf 8486313005409049673752) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197695649) (lf 8117261028144852451348) (lf 141300197695649) (lf 141300197695649)) (lf 15906726115) (lf 3424627)) (node (node (lf 52229017165851) (lf 1080989265364287516) (lf 52229017165851) (lf 52229017165851)) (node (lf 14966972615) (lf 1622086) (lf 14966972615) (lf 14966972615)) (lf 2007251) (lf 1135014318951071772)) (node (node (lf 15302230184) (lf 9297996781644673400884) (lf 15302230184) (lf 15302230184)) (lf 558499136593936412) (lf 14020088513050675347548) (lf 963877535526600768))) (node (node (node (lf 9731932296) (lf 109962840899630) (lf 9731932296) (lf 9731932296)) (node (lf 8120639529) (lf 8707863076682223829000) (lf 8120639529) (lf 8120639529)) (lf 61029942616163) (lf 3522851)) (node (node (lf 828746454143238280) (lf 8412426952121298173980) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46184119418884) (lf 122055723565076) (lf 46184119418884) (lf 46184119418884)) (lf 132507057823949) (lf 3441023)) (node (node (lf 999887088878043286) (lf 1080959578684112926) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 121510330785989) (lf 9445624786226239815748) (lf 121510330785989) (lf 121510330785989)) (lf 16980582645) (lf 878297596123529256)) (node (node (lf 3825541129) (lf 9371954901322555981888) (lf 3825541129) (lf 3825541129)) (lf 53332690001951) (lf 14093889002893577404478) (lf 138551888470140))))))
set_option maxRecDepth 524288 in
private def p21909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x123624681f8993f0184645c00100ed31e60b48c8b000b001403a452189b608d42904c5789160c72606c3511a1d14ae01682f3002110462958410937b00646934679831619e2379c57118ad1bc62738cd28dcf0d8c65c46df86c633a236ec59118190bfe17682fe85fb0bb417e430185da0c02189c2ef06251b6625189bc8d8b128c50c431185de0c42357c363199519fe357867e8d471abc35146838d5e1a0a339c6af0ce5156637385588cfb1b9c33e46bb8d8a1aea33bc6c50ced074636c81d08d971b6436546c98de61b7234cc6f30de11a5e37986c88ceb1bcc33a45598dbe156212fc69904bd1a5634b825e8cfb1a5412f41d18cfa074233fc67f03a131361b78c9e85270a4c63c44ad895a3132639c64318e50c86179832097970bcc5e548e184f623821b9c2f506e50c1e1788306863f0bcc18f431b85e60c6a228c2f708a10c36178830c86170bc41854ca985e2348a63bc2f1195130d63238c76985f08a461a44c3898630ba5ebc2f117ad349e09580649a4b094c05a4d2386a20e1423c830c9a430d841a74d158782345268fc1fb08a6077a236c33b068a0fc222fc45f08da159a184c35105e20ccc1844d1d8bf6148268dc5c3043d34660148d1897db01ec5f64d19805609b2614c4db0a412fb61ac8c288d27097c2ac8bed0d25345e106826c9a2b0efc2b34211842209b234dc25f0d5e1a6a689c4eb04412c2e5858a9b151e04a45534b0b9616049c09a8b1496172cc40978b0a9a230bd41a74d0f85e20c22686c2d916e1342e29e8bd9044134263f087ef0c4a1faa683c52d198534162e386169a070b2c1544d018ac2139c24e854099ff13b42b34cfd844e306267dc227043d33e60e581c7051b0a341714cf786d2159a67ac20117e51b7636e85588cf71b1433d403d99e6159a01dc03d000200ea360c6e50d811ade37386b699e70bdc275834e99e30bdc0084cef869e139c272856699db32d413685a30cc91b6e14182e08d631b6c3584ceb8792047265cc43b197133a6308841c99cf182429e4ce58e9206ac3a74ce385ee159a670c22f19bf13a466ec2270435336e14682e099b30a2c1714cd7869a088266ac22700e5334e2a386050a791b4e36986e70dfd3346274834e999f089c0ed4ccb877a18246654ccd877a332e21b841c99930bc41aa84710611331e04685f6998b0a64661c4e9044133061e4811a997f004c0304cbd8416016265dc013007132e6304841c996f00b4192831c996b0b7416f826c99672eb42188b3c99631994296865e995f006c02f4cad86b601ca655c2f317b60c7418f835f00220dbc1d54ca986a20e1c1834bff86ae2ffa653c05700aa0a4407e4ca583d22f2220fc35500e5106e20f83450835328e1a3834d083132862958525069d327e06983aa98830b346204c9d8526084a64dc0ad19330a1c12b4c9780360182633c37507dd1be663386f8992b1a9c1274c8d89923232649c0af01f93246081829c991f0994130817c8df71bec37c4c8d8526169a645c3b902d20412644c1bb05c9321e0db82e4990b133460b4c8386d20eb2344c6e70d11320604f824e8d3b1bec34e4c7f896a31f60f8849c98f7060c1274c499892093a63cc4c30b4d19e615b81030502030433c4c5784ea315a63bc2930afe13242d34c7585a214ea62cc58718b131ce1458c1b858e0b8a359c56f17be1674347cc670d6519e60b6825f183619e2334c6690d1d31c62de861298df1bcc3584c6d98ba03a2635c28318d3162c12b469184be16743488c678df61b82340c6d90d01319628285f298c71aa4372c6e70dc931862c385f098bf03ac62ec6670dd5316e141825698b313f42f74c578b3a315612681838d0e1b8a0bfc17f04d2060a56ecadd025e2baa629c58b0be11ab633486ac98a3113423d4c4f8d721b5636c86d4989b160462182630b4d312e2c282890b4d312662280e68db71bcc337466b8cd61b6c2ac4c47987219b2622c6870cdd310e226849c8d4f1a9c343c6f30d0d31062e48616987f19ac348825e8d9f1bec3674be981ce19c612f8be90cd9199e3338670987b17242b342b5856a30ee2db829a98731bec3594c378b7a185261ac4e3043517de1e1811a8be717dc2ad85f29867033c618c369075530be2c08c0e85d316242fa42e585d209841724a31940228c43118a32985b05cc615c08d023530a60a7806c984f0a441094c25829601b2611c22d06b601ba610c28b0426307e13382e2983b0a3c2d64c1b8dce1a5218ec2f3063930661aa806e982f0a4c2d64c11982209a430c44118a4a0d3c1b684110b8e0e5e1d582690c2d0e3e1c7855f072d30562ad85630719304e0688bda98230eac2b18612981f0a4c2d54c0d81620e4a605c2950b59302614a85aa980f07d4602c44d0935300e2c085a498030bb422b801706012ffe271834e97fb08ac2894bfb878a159a5fcc02717ef08d403b4bf587920d3a5f9c02300712fc62bf85a897df0a341734bed8de61b725f5c25f0d0a2fa637d869097cf009c03b4be5841e015a5eec2d30b7a2f725f1c0f104d92f861e985750bb91b0e36286c297bf0d941ce4bdd881e18dc30b4bdb83e209b25ecc2cd0b920aa25ebc35506112f5614681bd02012f4e2998bd183ea127a4dec4a513792f3e0f8849a979b033c1d549cf855a0abc4e74bcb805e0c825e4c44909052386138827911c1) (ReplayFast.packedGroup 6 0xd341228e6919860f9468a8451181e395a734c3c3078209141f28bd90552388c330865f04c2151c2d54245878609146a58e6787860ef41a48e6501a2061a35fc6fb0d7d39961678cc2979712445e54e63867e335272ac65f1a0e1992122c24507e639541c4838515d20fcc1ba8b57003a0bfa72fc1031625397602781e09bab0d3419f85450a1d2c762b88dd48cd319a437b4965894e2592579c69d0ddd26f658e8ab5137a2bca72cc01b05fd395612281c9038e0d341a483451cb239743218541046e397c72a8e63002200a465a4e63811632d272fce5f07e5398601080389cab0cfc72a4e5f877e0f041a68d1508a234c41c94e5d8392396412283c30782388c1a683450a7608dc10f8e5d08a2345272ec1c905be0b741e083bf03b209b46988e5d011602d272ec3f3077e0e4a72dc34d068a18fc32a85369cb3072416f83c30782388c1228d151986395c24385aa9caf14cc294865a848b07241a683450bd218e43278537048a124468a424583920f8c327834d068a18e429b824507860f0471185e9069a0cfc68a844d043e0c341118c9716ad2c9e58089bd164d395666a807e9ca7346402c42458392192c1f182d707860f0471185e90c9e0d341a286390a6e14f4117823705ba0b7c19f8e53048a088c10f4e53867e394c66a8aca9ca7121c68a42458942310c10f830d1ca63464195805903a60912729c4a10662084c728c9b5142212a450c424583c207ec1224e4f89b60ce2726c15b0831392e1d9833887f3009c18943f387e60cfc1fc4dcb846a372a724c22500c5035606a80cb00a9391e2e18d029bf7006c6fd4e45804e0c42721c3c902e61062720c4e3043d38fe0108ccb047a32ea71ec019026e017a71dc023062138e60978cae9c6f07a425282029c6b076c0ef84bb189513362668c0e8a3315b42cb45118a220d0428c4e3383ea126a337c0c304e6039c336866f18721a1c1ce8553049d17062df85c1069d38c60d281849c5f13fc25e830308f538b615e85fe9c57128c5e44c57864e00b462b4e2985e20d441a74e278cc619842bf8c0e9c4b15c42ce4e2385820aa2710c63505a214b461b4e1f8ade039c62e859a9c3b170c15482c9185d386e3118e1985660b6a1cbc55b0abe102c1cb4e178a4e186270ac2b105b5384e0608e11813e039a681c10b1a05383e1588e0d8c5a09ec2cd8c6398c60b6a705c4dd0a2938262de86169c0f0ef41b1834e85970b2c6154e05869a144a701c34d07e1353621b8d4c9c03054403940e1802a0382699c38b1a6537fe1e48dfd828a30aa6fdc13500bd37e61e1811e9bef18242238ca29a9b0d8c6a64c2d827e30b26fac15b0d5d37ce27084df070a0dfc2b34df182ba03d26f4cde9062537be2f583ee861311dc1844ded876e0ce26f5c01900c137a62528bf29bcf0bcc2268011063e0c741af8c4c997b03dc65e4de5886e0fd2677c2f319dd378e1af831c9bc3002c02c4ddf83b202f26eec323199137361e38dcc9bb71a6c3764dd9804e01d2234c32908d133be1b08cee9baf08d403c4dd584ea16626e9c3f507e216242df856682bf02240af4dd18b920b3430a42cb8596047a6b5c01d1ad5373e23184730acd3736276834e9b97057403c4dc986aa33526e3c32518ed37161ab85129b87035c1d74dc189b613da108c20904212ffe1de8bfe884f0dbc1d643dd884e0f720afc15f077204126dfcd31061936f6150826c9b770a8468c40e381c61a6c35e4d8385e6360a6dcc0ef04d936de018826c9b6b059403a4db3804e36c60ae80749b5f13745fa4dad850e04026d5c021006d038607080369b5313a45fa4da78436087c0f782c90475315e1b08c569b4b01ec0364da386b608ac0394d858b0a3612234c35308d2343a6d0c22303bd367e0b480789b3b02340084d9b816a164405b4d998b86340a6cbc36b0721365621e83f49b2702342954d8986ae36226c8c1db03be11d412b4d8f862608bc23e853a9b1b34542b384e1069d362e1788353069d362628985170bd6153a6c3c3cd054e047a6b6c3531ad933a626e83610a8633a26c2c2890b51360e26e8d209ab7356c5f34d818452077a6bfc3c107860aa26bec3cb0acd3446368869708b517b62f685e51a2a34442b34d7b826e32ba6bcc16900e935de11485129aeb0d6c03d822b00dd35561148d549ae7179c2b34d7186ae17ac2874d6f86a60c946b6c4771a1d35ae1bc82fe9ad30a1412b4d67850a164412b4d6588ee0c326b1c6650cc616f430d4d61859a172430d4d5f8c6617c26aec33b068e144a6abc4dd0a86144a6aac35308ee0c342718d5703c6077c1428d5487bb0ecc1ee4be381f22f8a6adc22f185d356616482a89aaf0d4c23985170b120c326aac0b304ad354e2c485f09aa3083c0294d4f864a00b402a4d4d8c12105a6a5c5cd1a05352613680d181a203540084d478bae13e26a2c00b00a92fd61b18bf49a8700b40084d4198660c6a69fcd1900a534f6113806a9a770d540364d3980422fda69bc6c90da134d609f8c2a9a670e0c2b34065826e00640324cb9827e32e2698c46708f2159a373c3c90dcd34be0b5869a9a5b18243304d2b805a0c9402b4107876e0224083448189020c4a694c351070e0c32693c4e91a470d84674c48b0a7503d6010807481db03b407a826c99a70d8418d446188c2121c2284ccb804201da65cc08d016d)) (q (ReplayFast.packedGroup 6 0x143c1a683ee91970cec4654de9804637a278fc3b906712f06215843317813c7667180109e37082c0294d7d879a35f26acc21f1ab2086a70ece1d0a2d3c6619f8f17869a145a78ac08d02413c4e19d83470a2d3c4606b826c9e1f006c18045f7827e17da76cc5731db1387e1408e1e9c2709cc7094e0f8ad6383a58ec27516393a9e21d8ea681db10f40764e31859e38c2763c2751d8d3afe1598ebe9d770ae475d4e87894a3a1a128c57104a1389613a8e248dcf05cc3734107825a041a652c4a5194938061ac8e009527138c5494f0d86aa0c32641c4eb08a123362c58c9a89cb033c641446189ca1182149c5810525232e1a385149133232c44c862d11993bee1148efa9e170f0c6904f098446114c28b4f078786050c1fa4f05858608ea781c20f00b5147e26d851e9e0303cc65c4c7598ea14da77fcd1900a92f3e22684b1179d331e21c83f0828f051c6634efd864a343a738c0231ce13bee107846b03bd3be614a85a89def08947524ef59d1a09b2779c35f069d3bc605180109b8b138c6e24eef844a325a671c2f519c5057e1ac82271c010496092815e9ddb08b428b4eeb8b061692774cce117cd139e29d853905a6139c773c40f0c2d30b61e48c2c9acb0d4c6b2453f864a0c1a29cc53f068e14e258ecec703062c72772c08d02313b8e1798031002114d606780fc8a6314c429a834e9dc316dc2ee4edf8af6093a76ec3ff1cd53b6e2c880b119313b6627985da9daf15b42548ed584fe1662769c28107c93ae615c8eb89da3030c0734ecf8d3a1a12766c58309993b2e2bb824e9d93132460b4ec78ae209325f8c64b051e2fc2762c3eb088d054e05681529b6f15c46db4ec38b6e0a72760c2d10c313afe3118ebd8b621802706c56b1c193aee2dd8600964b05945924eb98b7610043004eb58b0a3ad275bc28904ad3ad614485aa9d6716440598c5a9d6318e420e4eaf82d2057459e4ead85e60bd46f14c1b8e3a004231fc28f0c7e306a755c14902fd3aa62c18c089d4f182c0bb841c9d4b04d40314ea3854233aa750c14900e532ee010820119753a7e371859c9d3b05140364e9b8696150274cc22304353a5e01384809d2b0a6467d4e93869600422fbc08d1a6a0f2c2fb8e919b360e3405b4e8f805a0c72746c09102de046a745c20503b53a2623a84650acd381619f8e0484a309d4128469b856e1a6a743c1e9090b11242424de9802e37a41804e85984606e46d14d8f88d60d6c1168d56876f009c6c78076820b0edc09481049d07005c17f4e818652343a726c0271c8a01d41cc8e4c89f70d5c1a684fb07ed39fe01183129cfb0894030446388c611cc68a83ee9cf711ac2884e778956301a739c0cf194d39b61e483a1012a0dca6f7c3bd086e37ba191c3231a1d38461398e109cd7031c5ef45fd8b6217f26dbc2750b3500be0178db69ccb0d5418340fb80960a4407d4e638dbe127a72ac4e91a430bcc690469388921a4a6f1c0cf0759376e13482610201352e18d835f0889327634b86e2964f0ab46ed49bd86a20c32249c22700dd0f962b7859a87c7103c169861887570eb46f183aa848b0a04060867c814b02940084187869200ac00840ed869a39542f48c9d1caa17a41f189bd048a0d341a28187037a0b7c16e86390c9e14dc29e8d15092611342488b2701da309c19782571ca2228c3798880830f091472a81871cc60f941df83c3039639ac03f418787860ef46a58e65030d39ae07980f1007e025c7394e639caa0f9473141878196061a72ac245137a0f0c1e08e6b1cf6330c7368e549cdf0cb44504e6d816216447364e55937a0f0c1e08e6b048a395416e82d71cf60f8c6618237077e03b41c9858d198608bc737824887c739f41c383e31cee26f41228e8119620b7c73f80fe9d0339f44de83e307820f0c7358cc29cff0d24066c0cd0192004273ec3bf07820cfc6df4e77848a0efc1e1833f01e603c404b8e77060e011c7394e7b937a09141e083c307e639ac0d98e549cef0f8c73b4e799a32004273bc9bd048a0f041e18e6b164e330a738c017006d396e26081e09bab08dc11c826c979708a423d49bd937a091414a8e5b0b5526f61e183bd0bd2160c2c2858107e6048c0a789bc964f08dc11c8be2937b078c11180631ce1091612281231cee392473b83c3069a0f04122814d1baa26f411c82a9043e088c59349bd937a15741a2834d07860f04122814d029e0f941df8cc317b20aa45e58e6b0a8209a4133807f0b42127404b852a9cef0f0c122814f02460ef47384e7583a6087a739c349002139c65648c79152939be11181e29cd72f64711865e9bab26f412283e508ea3752734c4570601399e2a28e0a9797340c71181cc937b0d3473489bd152708a410f49bd9cd2330c122814f069a087c111822f029a048c4de807f1796018c1e183bd1cce367c5f38a929ccf2f9c55f4e5b869a32724dec34d137a32762308d14937b0d341e183c1048a05340a78e69043e330c64e8e67039a07541118239046e0efc69882df06920d1423d844d196a396c69f89bd005e0c8472bc0d3002126f61978e57137a325c5654e57913e21cc25388a2993b39a4661824507ca05347368e6b03c20d3468a823708c2114464e8e569cd739a4661824507ca05347368e6b03c139b662d8257051232c25e5c3bf07860d14295809701a62f2c68a4e6b841e) (q (ReplayFast.packedGroup 6 0x7c023900917ee2ae2804cbf7197e29aa26ac4d503ee015c07f50079db60a1c12b855b0abe36fc16081c1037a069c0d98feb19f20854114821703a634f47118f710b0a157463580ff1a32015c0fc900b00ae07e4803848d83f2123424b8f22a00f402432d8d6107f63bcc80384a10931402e18a83aca00f2a9480390098966152a458c8b11155401e72c88b190ee21a445888c3018e09fc3594feb85820a1c12b855b1c46163c7f5800f1f6a03fa7f5c1a703660a1c12b82c11ee2156c711811b030e03fa7e5c1ef1f953f067e08feaa00b13a47e35003800236d27ecc0271fb140060b28dd69fff04bc7244ffd87ce0e3a76fc09b1dbd3e9e1138fa69f170d5c1de85eb1f153abe0f7823a9c0734c46df85670b22078a592c3411c052c367578b251619370e2e68d5886630bcc1788330881b10346e141818196103c0c04ffb845638027fcc14519a93fde0ba81771e75362e26e83631b15373e6e78d0e9feb00047344ff380f60cb2352c6a50b771a742dd4ff1858a0b8a7f7c14119a93fb601180369ef30f341e5845e95e72bcc14e4f1183de3c4264ac271192a386251acf7916d928c60e182e09407280c5188a3514093fae01683251a9e015c6198bcf063d3fa671f8aa517ce34e41178cdf16dd38fe71f8cbe9fcf0c940168058826304d40988aea940717e450149fd8c4e27f278ec2791e3906860d08f2c9e6b062479a4b5188622d42228c46508a13eae03d8faa859702341654fe58afa34922ddc2b90b753a560bb8e9483a3112c0e84f3780523cda718c0cb1c6130c606b8c30884f034c2134cab805e32aa7f1c58b03c13f8630285369fbf14fc77e8fdd8b1a0e427edc3ff16d13f6629b847d0625349e1178d269e2b0ce40038db49a8b016c6a281d3016905ee0bd82a11e293c9e0978b129a830c94016820f08e2016477e830b067635025f2c02d17c933261948cc888a312442284d958bd63c9c6ca4fd786b2053e0a78cd49fab01dc7e9c22f19b9341629b8c751a090f8609183e09cef14a473b4d4385e2350a618c40d1861322e6458e689fa3175c5b84fcf9b0a02d27e6c52d05a21852501ca31146a280a7e5c2cf047528d63138a349407187c5014a358c5a28d2788c2cf1e2127f630f862513f936ae1458f5897d3008401c8be91b5536562f58d949f9305046d24fc786c6150429d86090aa13f1623e8c829de70f241798ef29f87052c6d14fc186be3efe016831d179e015a696c43b1a5937be1ab8dee9a77052c03d8d3a9f7b0a3c2c086570b513eee3168b1c9e3b063c70a4d2584e63202547c4491a4903be1c7808d01ee305468c8a8f016203bc79d81e1002216346714a8f871e023460a8d9b1e3904b65538a85025a2a3a555c23515552ede21484251769225e30f889689bf2edc2178bac88a3137c2284fb9840239822ddc5bb05353ede23b81de9f6b077c1428f3b1a3202427d9c12f00bd3ec61b780d3012d3ebe2c185a89f5b0d546124e0789ba0d5c7034fab86aa05040364fa9808a00427d3c06f068233ea7d2c08319f93e8e1ab8d829f43199433085a30c1609b27cfc47118193e7663b8d2908e20cca7b0c2871ec13e6e2eb8d12875f033c1d74f99951235ac5634f9782562c5227dc01b00be0c0417f812309f52f062188bc09f2b0de457c4a198242055a1c0c381011e02da4daca19142a129c4da410586f22ec2002c15d000a041227dc45306ea13ea7c9c01103e609b27c8c3571e4e3e2e7c583f49997346c6ac4be984fa0084665807503ce2fa2663c3bd029a331a7c7c67301cd3e361a683f697d3030415d8be89f17048c6574f89811a04fc05a4f87864e0c6a7c2c1651bb13d4623e8f509f0736142d4858103c13e06163853c9eff0d8c1db4f7d826a297a6b1c6fb0c01303e3248d848c37358c7138c0f0ab6186a7bdcc4b03c10c7e016831e9ef3175c5b34d37805e0e9c1904d1389b613d21edc3b307b516e62dc8d3699ff08846898cfe9eef083c193852b014601621e1c143078510b60a683f283a307ac0e8419b885a0b640cd4f758502167235fc6010d7e10d27b9c01b1cd113b6276821a9ee30a0c1364f6f896a152a74ac439077a1b7a083ce95020d3db6296853309a13dae0a58d3c9ed30eb42104f6784222f8c02d4c4f8046005c62780389ecb050c1f94f6381862f7a627ce3b062639c40618c4e986f18e461b4f619db6095c2c583f29ebf0bd47aec36b00213d6e07c8f1a9eb30b0c1714f578b1a0e3274ac4d91d293d5632c82e49ea70b1c30c4f51845e14e27a7c4970641313e5ef8c4f19493d361a08cdc9e9707f46884de5877a37927a4c48b06413d1e0fd8f45844e077a7a1c4d919b91bc637885669a23112468884829e831b543744f3f866a2282692c6c90da23292084c6cf0dc21672043c087021103de07b8d24812302440084f3d803a39a2045c0ef011602da79dc20b040a09b279cc0cb04d93cde077808b01b53cd62158cb2998b082c79a4109998a0422750c3591d41345e1038d169e6b094c0ed4f3386b23cc60a48cd487bb04cc1bc83dc9e5f05241e1c3c302393c561e48f149ba7374c1a74f2d858a0b82795c1451dc93c2e1ac8f0a9e530bcc19787169e4f0cfc1a685149e4b2c640978b7489f70d5c28884fb0a2d2cc6598813715c52d46212842f16a13c8e19580569b1b0d5c6c64f2186ae) (ReplayFast.packedGroup 6 0x54c48740658556059c362803f015a04a47b882c5202e085c76d88b100ca24dc43b829f12b6255a458c56d0af22532457c84d108e217642c836d921e2172032c217202e402c7b886c502ce2edc080836d00c921de43b897480cb1b1401f80ad1db6059c1f9894504463dc414380fd05ba019243bc93f12b2243c4b8406595a22c140328bb482031b1401f80ad1db60fcc0948f71050e04045ea82dd11622ed21b6cedb117a00b412a8edb06da088467f834d06e515961a9830c86db0b146f183af06da22bc20e42ab82ce0a1c4a281d90d8a00fc0568bb702523dc41629017042e3b6c2c2825703a616a465a86551d6a04042958565075e21dc1554565858a106c45e8de3008e15941b68e6309a50aae1f98bad117a011c49c4167928a1b1401f80ad02523dc4162900b202e085c0e0893d05ca187432b891f03b2257c155896d0ae625ac498890112de059c0e9891482cf16dc0b3490f8c4a243a4a2d00b1289054e2b7857512e102b60d98152807f00fc1ac894f0366326c056858f14212c9613f81e70405250e13f83e4807f04a476d803f119a368c2f9864f129600fc2c588cd1b4617d42b185f30c9e192c3288f71196a18746358129058a405c10b894312622c946d68ddb12d615bc65f4ddb87f62f3443b4dada016404480f4cbf8b2e1b8437d8ebb12dd2c9602580829287233442b403f8252405c01f82e5036606f476d884f05ca06cc0de81c110b6361442983d3176a0a7e315862112e500fe3628cb5164a00fc69e416783ce09fc76a86e10d3a1bec61f829f02ce3af201fc6c51286085c8058bb7007e32fc0084cd783a608624a1ccb51b5924fe4ac8905080225d242ac93f1285212642a885909522122592c0ad02a91b167b882c5042e0a1c362834d023a06cc05680fc94233d140e980fb00dd24f60e08f54908f214c423840110b9243e2cb88b38df23aea433d00d1279218e4ab89530952243a362d00b042e0882094cf71058a402c10b8123116604a210ec6c5142104a643181c105ca1944091900b042e3b6c433821d068204a4039421d842e402c10e81299db6085c805886303820b9432888671ee22c9414381d91db6085c80b886303820b9432c86510cae074c0948a15117a03f2592c2871db6048c1ac83f71bb603f41a4806d007e3bc2433c12316163e34110486382463dc4162900b042e3b6c43188671dca335c5928b0a99e33cd459d4cd78246253e10b900b044e408c03948bd84aa028c7788cf106920d2c75690188253394426b812890cf403c431c1231ee20b148058217037a218c43388b399ae0472433c1231ec23e9c096448d8246253c2464863842e405c8058f71058a06f416e90271b0a048c7728edb10ce106c756886f1166218c45e8e5f18a6158c2e0835f0759397e091888b091a040c59148bd87ae2dc458a862b02062222459cd85117222f4457841d078e314c80388ba915f0d1c110486f86760cfc20e486782463b945b48865179a157c2b185f110de221445488671176040c1ec8b1490df218c2008e5f1119218e431886b10de0f543128bb490cb22bc459886f07fa2192813c1231db62c96592822091670ffc20088b2a0170b0c7b84bb7850e028c80544df976e137a4adc61f12b53d3e01883611e9d40963158b70a0470d0410e4f97850e3d840e080fc95bb0cf41a483f0825b04b456e81371f2d251610b8218927724ec4a1862b1289408609b8ae49f1b0d047c64b33880639aa457c8bd115e100c4334b1795522c5c0938b32927324e44a283d3127504a65998b1702522dca80fc4a11db639444da844d08f60bc4183895106760d0480b853d0935407624b84dd06c2405c29e48fb883623ea49fc90d094e24fa50ac0471429406e1fb8446a0330dcc2e78566a02f0b1c7b85015814633c477882f309390c6602383190065404e226895106321272181c4ff06060d7250ac1c102011b163628a14a02301345ea4aab955620e2807c28701f9403648684a91285402e12b855f012d40260798334a00f187c5b84feb885e2d9a67cc967094a245a49bc92b1266189449b4cbf86960882555c4a90f1525961ec83d7100525460fb8ef0929f0f641eb88a8842f0a1c160821705c1241e48a896512d523ee5b4887790ee23ec4a7840312b523ee20083ff12a121de47e88fb07fa241a10bc1c1034e085c76d8aab16ce33e476d81c1034e085c5558255036606f41608f7110ee07cc65f848d07a60f5c4274cf99db607040d38217155609540d981bd05823dc443b81f310a622a41ec848d197f170c61785f49557051c21685c31c4522fe5af8fe914b921de0518edb1de2306c38c870709ab0f545b342178366069c0de828705823b6c16b82570ab6163c7b88e231a7a3fac11181d30452085410b833f0236002c0fc847d09aa0c2c43b8cbf1bd6291419283f915cd22c6246885307a6213a43bc47d04920fe45558497154513560d981c11ec20d72246c85b115a0f5445d4217837a069c160828704ae3dc42ad8feb042a07040d98cf90452085c0e982231a7a388c2c785850abe31ac76d8dbf200e135432d9009091a35841fd83c910ee1c9445f88c3069e12a420988b0a013002c0fb811b068a0f2429d8d6089ab06f40d382c1038206cc67c86432012002c0fb811b068a150426a500989aa123624680fe89ab152c26a84b303f2)))) (q (q (ReplayFast.packedGroup 6 0x39c62e8db68e031a7c3448ec68def18cc70446f5831a3852347c56f16661a3c2cd46ef84f615bc0c78e13188a3202360c6310d811b460ca809d0c5a383412d8e1e8d930a3c2d346c5851e195c7d746c184f6065c63183e48d7f15bc1b286c88d470b3c6a44697859e3ce2341c5770499185e2c18ef88b53030c07545658372155e0338158893b100c15f8b331d7a1aec380448d8c720b8a22ec5851d6d036606c8e5687e7192c17143af819a00fa1d5c0c1032238421cfc0c301d10da60618365013e0e7c62380e884130da41d5405580aa00ac0148f6680ab015402b820917c50dee1f3838c86db0ccc45043318ad62c9430f86830dda3b5218cc6d10d2e117218bc68904990c0e39586270e4d087620a82d301ae185c2b183b0842f0aec0608c3e83e727b4081899c8367173c67141a78ade15ac51041298cb21542051c6e90dc61b2c637845d0aae0dea032c06503e60862032ce93043d011e10281de808b3c4c4378f17083900fe10b803f008a07bc66b4045850e00fc76d80450b1631ac051826705c203cc0d382e30c9e18e40de81c10e4a0044017804716d2106c43783ad198e158c2fa8d651cdd011e1fd83af10c901160228287007e099c17081b3034e06f40e082e3042e3b6c1f980470b0a195412b8ee5091a221c58a810310d1011e143803f04ce0b840de8217008e01944458287007e099c17081bd042e22240228287007e099c17081bd042e04a4438416b8b62100415f86be82530a1c01f826705c206f40e08217110a085c143803f04ce0b8c1708189037a069c1ec88610c3a250c37586c3086a1004143803f04ce0b8c17081bd042e2234321888680cb011c143803f04ce0b8402282e30c3a069c0de806507b215d42db8ee10dea1bbc372869d02a604a4143803f04ce0b840d381bd10d5054e15b8c908253250c1f28259053a040c42f4065850e00fc13382e1037a070445d8287007e099c17081a7037a21b40228047050e00fc13382e1037a0adc43c8217050e00fc13382e1037a069c0d981c11db60fcc0328ee51cbd0196143803f04ce0b840de818905c6079412b85690b1e0f5430e88c1119212a476b812904fe1b840b58c3e808f0a1c01f826705c206f476d88ad050e00fc13382e10366070476d83f3037a22a40228287007e099c171861d05c206cc0d382171db60f5c023899513d60adc08185b7053a2c543518ee50dee095c2b48ee0808f01141eb8287007e099c171861d05c2069c10b8edb0ad6011c13f80650952129c0a98ee10dea059e372859a82a73b6c14387cf13ce27a42c7895104ad01960de8064815b100415f8ebc80cb18741eb856b1daa1b8c34c8ee11105011e4bc89ad056e040c2db8af31dc10116143803f04ce0b840d981bd1db6213c143803f04ce0b840d981c100ca011c02282e3034e06f410b80ad0c86215a094c59702031b0421a40ad90a621642e8815306d901960238045007e085c143826705c206f40d382e30366070476d885b0c72214c2d488ae808f0a1c01f826705c60b840d981bd0caa215a022c4a11d6a0114143803f04ce0b840d981bd109101162508287007e099c17182e10366085c76d858f04ae028c0798eb51dc60114321864f117a07dc1998854808b128475a8941120e0cc44a8403f80ca128475a80650d8a00fc0568bb702520114023833d002204a43628bb7007e02b4032804502ce040418c886682cf0a1c76d81290d8a2edc01f80ad00ca059c02280472016163c0ec8257043a28541f983030ac90876486891b047a2462022c4a1184e011402880858ea20042023c0650d8a00fc0568129008e219c424804d010904060808cf912c1040608089110946244a080c4a709522572023c6c5007e02b40b3821d127a04a47b882c5202e085c080849d008e00cc18b88fa893b0a1c2c782571db622f216ec3431d3502160de808482030a1c2c7825703b2087449e816700ca1284362803f015a04a476d830710aa31446028e6705ca03cc49d8100843b0194362803f015a04a48058edb050e08742c7856504ad087609486c5007e02b40328e51120e12847b882c52016405c76d8287061a087412b8f970aba126c24e8361062a14f41a6842101fa070416e84df10c508760b380650942405c10b8edb050e087450a88bc843b196c80482e482cf3b6c80581290d8a00fc05680650b1631ac0b38565108e1284613804500a2405410e48479db6402c09486c5007e02b4032858b18d6059c2b28e512022215a2b2c4a1202e075c4838c43089a126c80e8c5105e60d8429e90150682404c183416798d6019425086c5007e02b4094864f05ca059c155c4fd0aa1059e76d84a1050e03cc1098867066a15942a840658d8a00fc0568129050e01942c582ab02ce211c65a8edb010216a2423c28700ca162c15581670d8a00fc05681291db60b940de85a9909e15bc42c42ab8c9616a20b3c06505561b1401f80ad02523dc41629017042e059c4268cb50102211a426c0650556059c362803f015a04a47b882c5202e085c17281bd108f214c1b6c84706da2132155c1c1053f1944172416782521b1401f80ad12ae04a47b882c50d8a00fc0569017042e0194499890312e6100442e81bd05ca193c4b540659db6085c80b8f71058a04a4362803f015a25140ec81670556019449688ff12c625244b089530802) (q (ReplayFast.packedGroup 6 0x27842cf86ed0d5a18c413d8801050a0b6c78e82af1326274c0f786a28b3f27dc507863104f6166c2b68a130b3e075c4db459f84f6166c2b68a130b3e129c50e8a171cee09044e9463f943e283c4fb86311b6e287c4fb857104f6315207fc3ed05d1033614880cd1f5203fa2efc28b05c115ee4f282151381093613b84490af60934342868b0d9e1b2c652845b048230a22e3c3bd07e9154e0e18f548a4b0a04312841381863b44336867318721bb41ce85530b3504e676181390cee1a82017c02f064104ee09c812b027505b6081816c84df09cc765425d8206104a124c0a1013a1cc210bc09d15f907ce0de8bee818b1a1c7634069858e190c483822305ae0b94171863f18e6321c0c481c3037a06ac13780690a4a16f439f80c5042e09740f989d9125626bc472809b094e030447c41f38492248449a88d1121615c431581e9094e16640f986e084930924475425d91aa25da124c0c1049240944ef42498136211c47c862b094e26ca10bc9dd11d226c44c6893313e2026c0f48ecb0d0a07ce10b8248818b1cfc29282c70c86241c6398c8705ca06f40d5806905c609bc0e1863f018a07cc6838f5283e7171c2de85af03120fec306811d0a9a153c27785010a0e12841fa81f3122e240c4b0892911a607a4224857b0cf21b3422d41f384ba26740f988f3082703040b6425d96e21a6c2178103133e261c46c89a70af63b7c33485de818b1cfc163864318e6241c17182630a4a171c2e285bd0b5e158c64382e5037a06ac034826f04ca070c6838f5312360fec034811d03121d64209854d0a9e08ec28084a104ba19bc5b880c511ae18ac46d40c5820605b458c80c517ed1a6e5b8842f162919be37988ce84bb09743378905056e030434d8c3f0dc21674712856d12491a6e0f481ed121119e6060869a8cdf247447e892303da085c3708e2484bb097433c88df130619bc4cb48df9226244212ec25d03d207b448a89a88eb310641a782f307591cfe163864318e6241c64382e5037a06ac0348d07058e190c483863f18e6321c1728189038606f40d582e304de01a413185250ac2171c2e2891f11ce16f47a983fb0a9a141c2a784a10e7e0d3c209823b11be1d644b388f5144619be04d866e91bf261446f89aa8eb32dc43ac88f10c5623da3acc7590c56244c4b44759933226e44ea890d12a91cfe3ac88330e7e244c3e0491f8a4e385c24f82f306be0d3c48dc5070a99246662f859c91d740944754915813623e67128c5d01cd23564c0898d11f2235425389128a4b190c163890718e6321c17281bd1f9a18540d580690a4a0882482d0251209244e2b8809b18f63892488d0251311237e4e689e3124e237c486c1e70cf1239e48689db11ce27bc49780c10ae2026c62440698b9231045ec861519820f24005800f00d23282486c775131617246208bd90c2a33046d4800b00d301a428381e10aa201fc25e8058920f0a0c1714901897a0caa47fcc8f1e5907d629b81f50a7923ee1a984770a2504ce0998a84807b373401e40d5805a015c06a8caa91830d4c6e748bf89ba150c29b419b81ba066a34bc1ef0d2d22f65128a270c5a27e245dc3510a7e0dfc1c28efd005a0c941e08de70acd22c66018eeb137904ae0958b12915f136c19c800717ed22b668a8dd2915328b4517862d13fd221e132826103092176113885d1e89220e16082c3198521e61a582f705ea0d0c23784af1fc2159a438cc5303c519ee2f085e719c517ee133826104250a760f6851d179105b615b829d02da19ec3504405855e383219bc5fb1a3a148c19b847d080a0e6418f44fb89f621ac52e887116be221c6fd8b6b16ae11a477b8b6c90e304d44358a5d195e3a944418b5689f713ec438886b11122972438c4fb10d629745ab846910e22db227dc86b14ba01745b588a916ae13ec4438ae916be220c43c48a996d601746bd84fb15d121c6438888d9c7a2ba2438cb2f10e23ffc589488b880e08bc2fc853c9113325c1128efb16d921c64358a5d1e020dd44388e5916ad2216016832700b121c64358a5d011a0ca46a1887110ca2d7a43ccdeb154913ee4358a5d154a221c5af84fb16ae21e4441c225110913ee4438b5f10d6297400d84fb16ce3ecc44144fb89f62db47b9815f154913ee4358a5d1ff62a9400d8061044614ac27d84e3011a332a43cc86b14ba0c9443c8deb00c62cbc57481351b8e2d9a443c4a110d629740138be7090208bc5b78dd9062613a423e821b185e08847e3822316d2325c6f5806302d22d5c574812316260bc404680f7054239e2442cd6f16d9220e6c98b1290f321ac52e802d05e221e455283551a762fb47328f5d1fbd21e64358a5d005a0bc46b78b6d044a37ac0318ae918ee2d9c6ce8f2690d721e4597886b16ae38fc5528355004237c40708b131ff22ba243cc86b16ae38fc5528035117e21e46ee8b6a90f321ac5ab8e3f154a0d547dc801515d2052c66a487786aa053a438cd35067e3de4687486b90d621b600b830108a63d1c730486b954a005c0308223002e398468f830090d335ec5f4486799961452432c15b1bb1218e271835b069d21862db815290bf036479b485d9ad2078a21bc4371f15125e2718353152611dc70e40318062125c18e485b819a03f242ac3291f3d214e1b1854519cd2136158884997d61a0a0b5c3d3032218840b548478136) (ReplayFast.packedGroup 6 0x3b2c342869d10c21de40c0c2d303520602157cb711222242416b88d90c5a0bc417a838d182a16441cb8fcd0f8a205409982711d960abc0f68685187e031c3bc827385a63b9a050c0a10af6258c5b8862d12d209cc42487c484e72dc4484891105ae236431682f705e20bd417982711d961a14139890509ca20541c9855b1f9a04cc15782410f1a31fc148883312d607b461f427396e218b4484891105e20bd40ca8393072e2054061827292c7048c5b8862d06920cf41fb880b07b22baa2bdc0a11b0a048c4b1896905e20bcc4b7832b16e218bc3fa87b90fe2200460582711d9623e439b868d0fe60654333857a92df0284091896312d225bc1ec8809098e1fc24b7c12312c62baa050c0a11b0a048c5b882d7067a0bc417989091222257c42488df065a111c6d2812c915b16441ca484982460d2419e82f105ea22b2050c12316e218b416b8349067a0bdc17882f505e602841fa83f712c6236448887c504e2026c48284e5102a0e4c2ad8fcd02660abc120878d18fe0a4441981ed109225ae05f80c701fa06a43bc40a196e202844b4896b04920a543ddcec91f05028631682f10f8a028439cc38f1015092612487bb01361ce24b5c80901421f0a4b4c2f1071d25464a887e882572b940958aa092cf15fc47a496386920cf417882f507ee160c1c94961907618bc410495392a634224afc349001e047c498811a922324443168627108522b645683f692bb06fc38a495b8b12256617882f50719255e19688de89770bdc1788581097611ea4aac8210c6220e24a9c953104e189c41149538c6218a44204951907a18a4410494f85e20bcc263832a929b36140f048f985ea0bcc47c49498b060e324a3cb7106920cf417882f5001e1d7c1fb862d0eba185c6c28583128b02d41c9493f907220f430f883a9277189441c49398b0e3f8a49bc2c31f0124d614181da92670d2c10d4931881e310224cc2f705e61262497c82909e620ea496caab105124ae178800d05e63c8c7944929925224ac413861f104924ae312862b108524a641f88410c42208a12ec7710eae1f4412e873a924f0bc4179832c924b11ac2874923806a0cb2490c2f705e614a45e8491d8fb6247426088d8923f247446c84c10ff5247625e84bb11bd246e48d88430c52209248dc62f0c46209a484c909107e18c4412491785e22d5a48ac46b03c1244e61e821e86f716241bd49119082188c41f490d96e22424316862307c62102485c1b90e4d2426316862f104524163a1862d0e69240e2e18c5291fb0d2c7ac82e30582088224cc52709311f961318c1e8f030bdc17987e518fa1e0247cc40b075123de252878a91eb16f467148f38fd6128c3f1468384e21a0a16ecdab18e60b72473c8e70fed23c625387fc91df0f4c3ab48eb8a5a30ba474c2f105e6013c19747a38ffa1ffc30f8800826704cc3d1478d8f1a1e3a467c8cf0e15239e25187fc91cb312c14981da906720cc41a478d8f0218b43c64833906618b43f248df8fb61ff431687fe91b720f441c86270fd1236641d88390c5a1fa246bc8d7104106761a4800f033a286246bc83b0c5620e246ac83d0c4620ea469c12f161d23461d4871a919f129c393423399c201da0ffc0271fa907f60fe81ff002e0bfc18080271cfe01dc6528233189e1b5c69780f4915b16441c9461585e20bcc1968716892b1c5c22fc2f305e20caa227c56f0b2d10e617882f5001e03cc74840e58182063c072442781860a04636859a8837375c6ec8ad518ae2af20dec02d1f0d03e619f83c51a1e3f7418340d581e6035421c81b50352234c46a8341067e0cec7518fb101f2108206ac0f301e2035419d835f1a1e0c1c46a842706d6025c0b983c30836172469840d581e603c417880d51a1e0c1c46a838506d60ef47148097089e050c45640d5868203540bb886f01f30b3446740d586a60cfc00580f301f22f8c06a88d1036206940de8419084e3ec41b7831d0062123c67584950a96172461e861508be0c2c75485890cc9117e22f85870cc9234600580f111a1035619f80f910de105c0d280d5084d235668783070b1a365a469c0f1001606fc468cf3b00ad233e1688220807b0ef4178838506fe00f2423c2a715251ec61f780b307e91d6600b83008e7f0c6c1b08c048deb025474446f384c6095c74541f583ea310c29b46c98c961b22358c3c71d111aa603f88a08d372fdc0008e7c88bf160422f85aa8d2f141432385f28cf3193c1418f588aab13cc2b984a91dae1ba437186cb0d32116c2aa8ed88ceb06f466d46738b8617d2337c07b1eb504ce3d9862d0f61016e105805b050e076a098c66f026204cc553466f96622a6a048c029012119b606780cb084118fe2b7859c86fb0d941cf86b106f9167e2b5862b0b3509ce139809b0aee31222bdc0c31c2104f61f5813c862f0c5c354413d8c9a3192051c66d138218fc4f0857b050e287c2cf86e30cea27dc507866f0b1623340e98947136e3b6c0ec8257032e281c50980990ade0f5425480a3192e04f2337ca1f13ee283c318866e8cdb15ec50f863f13c2167c37686ad13ee283c318827b0cda19be32f8b708cdb0a1c4668947032e1bd416d8993055e090c4e98697136d15ee33689b7141e27dc4778199143e18fc4f0859f0dda1ab4318827b05b60abc15682430af6274a336ca0f13ee23bc0cc8a1f0c7e))) (q (ReplayFast.packedGroup 6 0x17246208dd112623f3420585270ed204cc3ef88330576031c0f6824504ba257439a425d850203ae33880ea848b0bc4179803512ad068e5b8809b0c5602840b687e1034606b438a41a3814205b45b8809b0c561f840c48103027706e438a4103801e0d2409080a10ed21f2c2db82f10e9e054c081869f0d421a2433b813b07a20f643ee81a30e6a0a643db838f04ea026476541a3856e00fc05087ef16e223640d1824482db2dc404d862b031200fc1a4800d001e0614091816d1252235c60d82c7035607cc3b8811b0e762f643e885b7056e218412e869f07f609147a98e170a5a20740f687a882db2dc43158185024606241a4800f035e070c0e0811b0e121cac382816d17b21c4a0b6c0c1058e1c942db82b702a605b434f83fb048a3d4c70b852d0e4207b43874185830a06ec0e18706830b00340078757036e306a06ec2c1120d026e01f80a10fd62104163890701421fac3e280dd030a1d0c137809b0eba06dc393418581421fac01f8841058e0a3206ec0a10fd600fc42082c701ba0a343a140dd81ba1a3433380a10fd61f14149882306920cf4178800f0e4e06ac0db877907ea02d41d58738807f02845b885f9030a24a401f861f0fd60b94149c1c30e4d079e14581da807f2dc40c285f9125202841a4833d001e1fb40f38293007e0b9c0e181af037601b408d83f70ebe0d9605b812c85cf2dc40c285f9125202843f68c8916e206142fc892905260d2419e901a807f0d241a181c1007e19b422242938bf22dc40c280a10fda079c2c881b312520a0c14982e683670d2c1a482c103650a6617882f50db90a4e0e1872883cf2dc40c285f9127e0bc417981e70ffe132c19541e796e206142fc893f05e20bcc0f089010f4506166c28b7103ce0a4c0848fbd030a1fea149c83b0c4220820f3c109051e1eea084c0a10fd2253c3ed40a196e202842fc8623122223544a787fe81430b5c5b880a110860a4c46c883f053220b408484a10946126441941098142210c5b8829305ae20fc13d8299105a15b40f38109055d079e050884316e20a4c48482d7107e09ec14c882d11be23e440b856d07c61dec15880c70d222dc446c81e70f1a0ad6265854e855f236428d852d0a4e04cc41981ed17910a665b882d705260a6446f41e791b207a40f38833124204ca14cc29316e20b5c46c82f105e62402149c0a10526079441d429381420a4c41d41b585e20bd400786170b063ebc0da828912890a4e0508293098e1ffa149c0a118961ffc0c2cc8503c104e62638eea81432dc431780a102720614149891b12c23f342ad8c8d05310a4e0c280a102720ad414982af129e248440088f91f9a156c2d785c91df232343c187f10fee1cdc3f987cd0ff209dc0f4857501860d941568692855f0a4c5b882f705e62354404882911f22f4c2ba87fb102620c4642836511ee11246c287c30d061a14345866b0d96174c22d429396e20b5c17b82f505e60a4c2c084ad1df2079446a88090f161d0441888f9187a15d413b81e910261f4c06182ad187e1a1464087c3123e312a0c2c0a102722dc40c282af056a0e2425d88d5129e200225dc34b06860bcc47c83e304e616bc27384bb095a079429d44e78686117c4a784b709cd12ee28d87fb0f061fc43fb87f30a4e15d41b28a8f0ff10e26642880104e6156c64687fa855f2dc431782ae85330e2414c4185814204e45b8862f030a0abe4b08ec909760a6614c881b03cb079415744bb96e225841c4c4c70fe90a662298f7a830b028409c82991d92061215ac2f105ea160c0da8947071906160508299030a04e44a78783047a1e92157c2931c690a6609c8b7111aa1ebc3bb88f91026031c3fd8c850f16361413b81e7109a1f0a0c2c0a10272253c3a880a10272253c0c2879103521c5a0f2c501097506d617882f507d225220c2c0a10272253c0dc871683030bdc17987f918fe1e0a09ccb710c5a0b5c3ae88d91212244409c87d50b923f340c0879b121606a4393418186963a6209cc13916e20b5c316834b053216dc0c08905030a09dc138878d1cea1f120c2cb71055e242416b89110ef20ac40da8ec108162054063829b0d3e061433e41b5921206d416b81e4855f24240da891105ae236429681e582661c9c0d4823f0f3506a6033808083030b5c5b8862d122204e43bc82b111b209e406081810cfa068e0c285270a5a20cc0f68132830b07945b882f705e6127c41981ed02660b4411d418196e218b409c877905621a7c61d413996e2244448482d711b218b417982d303462434498840f043a385c29687d5102a20cc09989cf03da04e45b889091222103c16980cb030904e63a1827901860ad2050cb710c5a0b5c0078123014202641c488d9121224444af81810e86366c05b8bd9032a1f5415681390ef20b4c2078e17055d04e617882f5020604e41e8838c8303048c5b88389121224444af82d711b2026431682f303021de42bd82b1016213943e281a9102a09c476587d5018e1a142e48c3f1f9a08c4099457b831a02644058bd907b21f54156810302710e26091800f0712185c6c280ba8713048c0078fce855f20cc157812316e22424488895f05ae236404c862d05ee0bd41e88389187a1f5415681a901621d0c13c81950272040c3bc890d186214b440a8133018607b415ac67d0d3e0ad20d4c0990246003c3e280b504e2) (q (ReplayFast.packedGroup 6 0x103a24ac1010e290e262b684a30b310d9608080c511ea254a16ec1010e2a031431488f50e55097e3188726843b0bdc17a858b0acd085e062800d001e1c1c60d895b09aa1c6209dc00f06ca1d4a080c13b018a0034007871905ba06240808edb18d60a0c10e870501321cac12f821705c61c9c3288c1b056a1494173871a84bf03140808283043a1cac1a482f506860bcc13482c51ed21c241d883890e350406062813b0e321624006800f12b20f9c60d8101092a098447e4101801e0034062813b0e32162416e895907ce306c1e887110312187431c872b056a040412f4495818a04ec38c858916e20b8c14788f50e4e189439542dd818a04ec38c858905ba1c1c19e806d05ee0bd4172840f8ace0d2400785c30bc6047c58543ed927620821bdc2f105ea0dea1f1c0af072b16240da42dd818a04ec17882f50e3216241f6838c84bf03145b88db70c961c9a0dac2f105ea0fb41ca418398722f7a09dc25f018a060c09d81b50e490a762bf8726836b146c06285bd03f60bdc17a85270ace1c842c3857f0b16233c38f87270e2232947a08e2483071cac39280c505ee0bc40c1858709fa11ec25e871683070b741f1871d07e61c9c12f82f105e61c7c38b84a903061c3c0da829d092e1c820dac3f30e4e097c38f84a90d9e1b840da893d0e09060e16e83f30e4e097c38f84a90ade03141618679081e1c443828fe503063dd21f9c94f0e2d0f8e5b880c50c4a1c9c392816d098e1c5a16ec0c50c9e1c9215ac49507c5097e385825f0e4a031432782b50e2d097e38580c505ee0bcc3928c7f0c9e0b72062c0c50e4a097c006861500ae0fcc2638726892f12cc195442385e20bcc2a4832a818b097c006861500ae1c9417882f312020cac25084b30846031430e87290ad63b54374868104fe185401a871f1c6e1c8224ac3fb07fa0adc38d448d85e20bd42c8838c8847097c385440f83822fba205c57105710fce12f892a87c7100438443ab80ae18521c4c40316d1097e12f872486470994135821285cf0d2417a834305e60ea41d680d708390ae613a8c7b1b6d0ade17a82f301ae0ec2157c2810b350a6e14082790fd50a6639a8743080a1cba149c2c915250a3628e8e2c851707bc7824273801a003c139425f84be1252139c71518360664382425f84be1ca4139809b0c861caa139c25f0e52026c2a3861d04e60b0425f84a105ee0bcc63f85b11d5e1c8438f870f053a14743698e2c84e7097c14584bf0992128417b82f318fe031430e86590c861cac1398835107e20b43eb88250a321b8436786fb053a3aec75c87b307fa1dec788881684e7128426484bf04be0a2c06286590c861cac30e85b105ee0bcc63f800d001e1c84393871f0e26306c15c85190dc21b3c37d829d0c0202b438783fd0e123c4438d426f8b6e0ab414d425f8992128412f81d30e2a1ca43888fbb0e4d097e25f84c909420bdc1798c7f0142187439487210e4e1c7c38a870d0ad609ec27984490b32327422d40a18142026c3f6403f813600fc421425d925e1e62122c3ff103106ce16381b2843b0b1c246421785120fca0ddc35b1dd902b631080ac836b0a0431f41af88e20c8a0d1c229092d062e0648bb682db15fc364403186c200c209dc2c7186d026e2e8809a8273099469b413386ae3652084c02d1eed040e1778e4e818b1ca404dc0c501360b92062c109014203145b887eb0c561f8404d8444818b02845b887eb0c561f8408187b704ea00fc3f7809b07f6102c20787df0ed2031c09987cb0b6e04e40628bdf0fba0fa422340c581421fac06286b48267031c05087eb16e2236401f87ef05ee0bd42e48c3d1ba23f3428d8527026620cc15d81ed0d2a097c36a86bb1c562f7c3f1858d0fb904e605087690fd6040c3db874f0e02054a081c03f01421fbc5b882f705ea36143f5856b0c561f8409c874f0276338c61e85af0f9605b43ef81a307f6103c3b4810302a6031c0c5869f0e6a1adc14c8bdf0fb9068e050803f0fde026c6c287eb0ad62dc431587e10272257c0d1817f0ed1068e17a82f7007e02843f7813b187a026c6c287eb0ad62dc431587e102721d3c1a4833d02b6040c0c5873505320fdc221416d85ea0bdc01f80a10fde04ec61e8d850fd615ac5b8862b0fc204e43a782f3081608745e687690206062c39a413b8142026c6c287eb0ad62dc431587e102720d2419e8591203504e60508b71007e1fbc17882f302721f7446f88f90fbe04ec2ad858f04e61f8c3b480c7065602843f58b7111b200fc3f784a109961e3413f859d0d661b841fd86cf055e184a09dc7eb11be23e43ef88d919c616bc22f84a1123a132c25987e30f1a20cc224827f0d7e3a7a09cc2f105ea02cc1f488ac813702840b6809b0fd204e462584c70fb504e6050809b02da04ec3f087e9035e068c09c41af852a1f6c26385ac82731edc3f4800f0e6a04e43ee80b907a6027c57e41a3814205b404d813b0fd20d2419e83ef027304e43ed413b814205b409d816d0142026c0da87dd06920cf43a783f707b225743a787dd001e1cd405b821682db026c1a4833d02da06d40dd83f70376003c0e080b7067a070c0368349035e046c211812d030905b601f834905ea0d0c179816d04d20b1c16288270efa10741d88fdb103105b604d828f05c5026e5b8809b0c56062401f80a102da23643f787e10346) (ReplayFast.packedGroup 6 0x16d419c40cb819601b40d280af01f505f6036800d001e06240cb8193010a1dac05780cb01f703ec3c1824304821e443d2821504de1f32085c7fd0ffe15ac3ed827b0fea18c41a4833d001a003c3f883ef07a60f9437086e30dd630e434c86c3030206240cb8193010a1dac77082d301961f34085817c83031fc43fa806d05ea0bcc21a83fb07521fcc76e8b3b034a1daa0b3c7fd0fb61fd43188b710c6a1ffc2b5806d06920cf417a800d001e0bcc39b8199055e1bac36181670fe20fbc1e986d1086a2cec04283fb033e0ea43b583ff0fe5059e3fa87fd0fb618c45b886350ffe15ac39b82af0dda1ab40cc827b05ee0bd4707840505b61dac3d282ad19621f347e58c3d042a16340ef40ad8fb61fd4400862916e202b43fe865f04f607ec39b8167033206020fdc7f510020d241a182f303f61fc427284170fe60ff45b441fb84f60acc314800d001e0f9436086e10dda02143568e1903261dac72385bb0f9906062c488010fea0bc417a82e707261fcc04c83fd0825059e39b87fd10021fd43f88ed305ce1b843f98c3907fa3d8a056c62916e2191c3ff80ad0e061ab437e86990b6200340078be10fe2059c70d8189032e064c0cc80850ed61cdc14a80cb1925059e13b82790f061cdc2648ea8815b3afc05683fb07fa1dac15b87f280d3059c0c087fb00da01a40ebc8f50b0e162c0f1418182ce03143fa88010ff6193c5b8862517e21ff20b3c7ff0136059c32187fa82cf1ffc04d861d018a01b41a4800d068620042d881810f060b9c20b87f303ae1fe40fd87fd11e215ac2cb86e10df60a340b387a50ed606ac71880590105075e17387ff0136075c0fdc6550ff5075e40087f50fe60ff43ff85b1013618743fe865b04fe24842cf87a50dc20af46b141818ffe200404d80c50fea07ec3fd865503020b9c3fe856b013618743f983fd042e1bfc37285971b6e239c0eb87b8842f16c404d861d051a059c2fe87a50ed6146c7e540c5818a1fea0b3c2bf08063af2062c0c50f06060412f87fd049a187432c864d0c821f6c3ff880104f616c40b3828d042e1e92126c0c50f06097c3fe818116e2026c3ff8251049a1fdc47387db0ada09ec313880117ba388447a876b0f4a0e5c15881ed0fe6031c348425f8ca63b220b3c09b0c3a15ac0b386fe842f0acc2d8809b0c3a0bd41798ebf0bfe0fec28d83a91f961fcc201876a818b01b406287fd04be09cc3ff864d16e2085c3138241100238843d24273818a1ff43fb856d05ea0bcc04d861d0cb2190476b87db10021b8412085b10d9e1bec3d28ebf12420fec3fc83a908923a1c3f9839b0cd5097e12887ff013619643ed824104861e943c889210ff207642538fbb0f710946036864d0b0e2dc447a88010c4e085e10b87da849b1934036821783860b92062c1fb0ca607944a6406d8e4a0fcc38b872505e20bcc19584cb092a01b43858241018a1c9447a858b1c4217e417882f3065612cc26584a1120212543d087ad0f5609343bf406d892a01b41818b70836b13f425e847a820312843f588f30fc612a43c0406d818a01b4326872480db040438a800d001e306c03680c505ba18c414e406d80da2dc20cecb710bc6338a036c0c500da178c2f48ce281ff16f42bf8d5e80db031419e819d00de01b41a482f5001a0d0c00782f318361c94282869718ca1c9c30e8635036a1c4415a8db70b86391c37080ff0e12107461c87191dba23420dac19d0e4a031419e806d00de319431a872b02021c5434b87270c3a1414007800d1836162c46681b50bea1c1438c85af04a23b4a0e6c673043d0676392825f16e209cc10b80c505ee0bcc3238635092a067463f82e9020203141a482f506860ad472381cd083a0f8c5e687270e561c2438c82b90e350ad6006800f18361c9c3958713056a1c444598db685d3040406288cd039a075c72382e8862f0acc15687d885d300340078c1b0e4e1cac38982b50e3e1c842b684a3121d06760ce80c504e6085c080834b05d223340e68e47043d0ba60ce81da857309ec347419d818a0bdc178800d033a161c5e581d5097a0eaa0cec0c5042e141424a825f16e218d4323834b033a24e40f086730bea08842d78921036a1c9c13d871d05d20ae4128872a85d320bc3c3880504a2250a0dac0b303690ae676b83890f11094615986e10df60ad4300419d818a097c5b8864705ee0bcc63f81d3033a208c40d87bd103a128c58e419d818a074c17b82f318fe085c282849504be2dc431a864704e604040ce85c31a0619cc10a82e9039a15a4393834305ea0d2420e8bcd04f6166c37086fb0e361cac13d82b307fa094430188070a3a1e9a128c3fd0d1e180c3ba851d0ecd06760c4825104f606743df882f1c321a9c76342518f8a21043ea82710d4a38620cec18904f615b40ce88370f820c5c70c419d84f606241c486e30dda1a1c35684970f6a094404c8395033a1f3c7f2873284bf040415c871504be1c721b2c9550fd10ae6062857f06c909ce15c827306cb0b7438e427396e209cc06287250c8e1c9a139c2b906ca2dc41398b2e892f0ab416d43658b2a0d92139c0c5042e040413983e3119a1c5430e827b0e321c441f2856f0dc61a1c127809902b10ae6062857f05721c9c38e8b71020218c438a42b9842e0ae4062858b0e210ae606281590afe1c9c04c861d0ad20ae2207c2f705ea))))) (q (q (q (ReplayFast.packedGroup 6 0x70c041804f04a104ee07d800d007e19641a5833d124903ee034806d053a0bcc1a4806d01f6003419e83ef05e2003c0db80b702760cb207dc00d06920cf41f7816b030205f40d9803f0cb6054c1a1800f18b60b84132818502ce046c07d888682cf0d2419e83ef05ea0d0c17988ff083a0ec40b3418580da056403381da83030d2417a8343001e0bcc05c80b705060684170841d04d20ec40ce417d801a05f41418349067a0fbc17a8343001e0bcc1708269058a0b0420e8121076205540b3c167161a064c5d6417d801a0d2419e83ef02d60bc4179803f0cb624042c9416b801a00fc178800f05e6249c0c080b9027605ac2d0832a82d70034147817c82770b5c0368349001e01ec0db81ab023604b409d818519ca05ac396418180da003c22e80b7036e0a3c00780b90b0a05f60d982e082d71d840b5875e80e706dc05b400d80d2075c006818100e62dc44a98951186a131c0f28f7a80e719ec03481d7001a06640c0817d00da01cc493804f0afe06d40ef8067053e178c5b384fb154906d617b82f1098211ea0ccc069001a054c0eb834905e20d0c179832b05ce12f420b8199033b059c5b4419980e601b40cf81958102019c0ef4181830201cc03681b700d2013c041418180da01cc0db808100ce076c10b821c827b24d4170411f94aa29ec0028a5880e70cf466a807304dd0406041806c80e701a403682f105e63fcc039409f83fa2fca039c00d00d20bc417a800f00e62b742c482b1013e0e4c05a821d0bc6361204fc073001a2b74034858903ae06744a98add056216241a582f105ea0d0c007861d0302027c2a8854d096615041c986790169027e1a5833d05ee0d0c2f6407380d201b417882f3052a00340eb807300d20d241788343001e0bcc196843912b60b9c20b84df10061d5c39d80e5013a046c4328af880e701a404f8153127201a40368101009a01ca080c07f00d901ce00681d70692003c034809f084619cc08f815303120bc4179895b016e04b4039832c813f00340eb809f00da0d24007811f0236170c0d5829f02f9027e03481d7001a0624036807f013e039621c812c813f01b4026804f00e700d4396874b04fa1d5c3b0895b05ce1d4c3aa83fd018616a46238bde801b075c034834905ee0bc4006800f05e60ac404f858b06f6303c03981d302021874326813d016e095c13181d9043a24b42d785c30bc6047c0ca832d056e19bc24f80e5027604b428d831703321d720cac13d067a335409e809f0b160404326840f0eb504f6036809f181e01cc03381b90101040604f8069181e01cc1bd82b103ae01b40078b71020231a405b81b9027a0b9446d410196e2027c60780730446075c19e828311b604f466a8085992e2a92039c06903ae027c0428101001e0ac41bd80b718d60cf4039834911b62dc410e85c30bc6047c15c41018b1604040ef815380da132c474410185ee0bc40da40e5801e0ac41bd80b718d6162c17a82f30c921fac07287df075a099412b40e58e6a030c3a7861d00da1f742b7809d1c3e109c0c4803500f90216042809f0b160fac1a5867b0399027e03482f105e60cb404f83eb00da01a4158800f009e256c05c856503b5027e03482b105e2003c1798277016a04047fe87530e9a1d3c396857d04e2349404f868d0cce249c01a80e5073e1d24206875482030bc4034800f016a3ff413b81d7032a0bc4034800f016a3ff412482bd0b8616bc13b81d700da19344a78b71057e054c16d81ad02020b6457141018fd61edc39a856f04ea349434386e30b3a1284155810082a7093c3f587b70f961cd42b781531d9e3492127c8e1049e189c3e486ef0e8d093e3e287d50afa093c767815285b71de43b486270ef90656124883d0f861fa43a088090afa065464a861d11b6321472d845e857b01a417882f3065a01a4036804f04ee075c14f82bd16e2236c62c81e0857f203c40586270fb90af6034806d001e193467185890176249c02682bd0eb50ae6096875a856f01b417882f306560cb402784d0853f15fc671427780da070c14f41d783ae01b413b806700fe01b4034804f11ea16f410e82b684ef0ae42de821d00d201b417882f304ee161c72e832c857b092457442778c6e09dc2de821d00d20d2419e82f105ea003c2fa83f10562251215cc27700d201b415a804f0b7a08742f782b78b0e078213bc06900da0bc41798277009e0cb215ac92700d10ac6036829d85e20bcc14ac04d065909de2de821d122a16f4034806d11d224e467142738696244a137c08100d9097e2bb86830cd2176a128cccf010109367558440848b1e7c3ce87950eca12743c942178696346a0fdc34905ea0d0c1798f688333113c37086fb0bfe20f20cbc7850fba09043d341938eda1d241ec877a8323098c1338a3083030fb441e417d86ca198c5b8416782ce209c122877c82cf059c3b883fd0edd059e20084031021042e05a838e81f70b9c20b40cb90561cf440d87730502064448c40c585e20bd47ab40ad8c8a026c41d408580da06e476240698ff601a406280ad010a18ec4b380a0810b031403487fb015a1f6c3fa87fd0c6209ec5b886350ffe059c085859f0dc21bb434e86ad02fa021470a876a810b03143fa80690fb61fec05687fd0c622dc431a87ff02ce042c13d859f0dc21a7437186990ad60bac006800f019602141eb85dd0b66) (ReplayFast.packedGroup 6 0x13647e940c7801a3672062c13f1dc902fe0f884b1188502e62f58f910446325a05bc86b14b902b64c7897b048225fa050c3cd19dd02762c68cf68137110445b40998c46189c464408b801a07dc00840739ca2310c4da406d877a03e2034c02b03f100fe1148516801f0ecc727400d922e01b400682b5009e01a2006c03f001a0cf41a58073001e143c5b6403f807e0ac4034403f80da01cc007800d04ba0bd41798105007e028404c809b075a168467183a90c0e0d0c3308069124e0bc406b8ccd071a10ec0408067011611740f0409b801e0034082803f014202642d087410f161fa4409809d013607a441884b700d1027617b82f505660ab441e8c3d0fa5026e061827d020a128434a86810136080a04cc2f305ee003c006803f01421974082807309a22f4c3c580990fd1026e179806905e2248a04cc2410f5d003e082800f098e01a2007c2f105e601a4195806d00d2054c006803f014218741a4833d05ea0bcc04c809b015a19041d4800f010211041fb814900ce09341228b0d00e6003401f80a10c3a1dcc3bd87790aaa1d8a007c0690562003401f80a10c3a01b40c481b9087a06b404e80b7001a00fc050861d0312027400787530eaa12743a4400f85e201a4179832d0692003c08d806d00f6039205bc7ef1082203c3b086d10e8d02b6006803f0142151c034809b013215242598153007e0034050865f1ac20bcc034806d05e20bd419683a9009a02b405b803f001a028432f8d610bf20bcc05c8521173502e6034806d009a00d401f8349001e009c5f38dd906220c4c11782bb02b6031c0f68121161a062414c829b01d502de5cc8bf91771026e034806d05e20bcc04d803f001a028405b865f0c0e0cb402680350a8e02641a4833d07de02e4039834319c6164c2b4860b0942054c17a80c5044606a4033819f083209541d680bf04d6032c11d819706f20bec0308a88818b01cc0ef40b986920d0c17980b8816f026c036806902a601cc0dc819481370fec04c800d007e028403680690a8e12840a98349067a003c17983f70136040402680b7018a190407480fb06f22c0c5fc8af881f701cc006803f0142187440687dd100a202c407857304f6166437c8ebe81d30bcc5d98bf9172503161a4800d067a0fdc1a182f3027602e67268b9281370d24006833d07ee01cc01f80a1087604ec05c8da1013502e61a482f506860bcc20c8de30391026e034806d05e20bcc0ad832d00f6325c20d409980d2054c039816700d201b4006803f0142054c04c865f087a02040398f4481330bc4036800d007e02840a98349067a0bd432083f501320e4c2c8807303c102660a68151010101ce0828073097a01a2039c10505e20bd4039858d072602e404c809b001a20ec01f80a10c3a0bc417980690cca20e415888f9065a15ac3a08813006a109a05cc105001a00fc050865d01371304034407380e6076404d40ad801a00fc050861d0fda20343a2878f107e205c41a87d704f615bc15780c303d22c9a04dc2f7001a00fc050810500d2130432e82f500e6163c1394073801e01a415880b900e601a4006803f01420414262845316da0c0400e81db044621e46e08aee80e701a408284c5122900fe17882f3013601a4480807300d20ac401f800d018a0d2419e83f505e2003c056810a818b026c034807302a63acc0f0409b801a031404d803f01d2196c163807300da0d2419e82f1001e02b407d83f5071e19d405a40fb801a01cc07d858d007e02b4062809b01d2196c163806d036e177c0f040fb801a01cc01f8349067a0bc417a838d07260fd40a88123195e2a92074c03f00e6003407440c5807e01cc00680c5107e03a62c1828f00d23b342d580ad1cb50316039806901f6054c07480c502cf12340f040e9801a00fc039859500d203ec0a9878f06920cf41fa8eb30f8e03a46db8e25125212842538499106903a6006806901f6054c3c7827f05e20bcc374868106560cb425984bd006a20d471b882c815b0d2419e8eb307ea123201fc03f0aa601b201fc0730d8a20e4006807300d201b415882f105e60cac25080ad007e1874196804f006a03ec2b585970dc21bac37d866701d2059c00680730b2206cc1418a3100d9059e17882f5001e02d41c9858d03c103a601f861d00da070c1788eb307d20e3c220809907f603a412c828104ea3af447140e988161f243988ebd04b603a207dc00d107501ce03680fb00e6070c32282e480e70034039813b001a0d2419e83ef16cd01ce006806d036e0cf41a483ef01f60b1c0b380730aae0b840b5c28303cd01ce036800f00e606120b3c0fb058e19d4036409d901a20fc3bd87450ebe030404e8e1e827704ec406875f07aa209209dc96511de1d4a082c45f00d103ee17882f300d20cac07d806d001a00fc03486590386059c0418081009e04140be806d056200fc32c865706960d0c0b5825d095e14dc0c88f04820b03ec034806d0276070c041804f0102059c158818105860414033813c830b003c36d80b8820b00341a4833d001e02dc1fb81050ea50606006803f01f601b40e1808102ce1964499817d80ce1d6a082c105160105ae01f861d04ba20e4257816b0f5e20f44048741106216c414686f91da505ae3c787b3047a1e720b3c349001a0cf409183f701f601b40e1844102ce1b6c13482c503f5059e07d806900da)) (q (ReplayFast.packedGroup 6 0x260348b2300d2030c07c821d002a008c04482ef001103e601d8a49004601dc5fb822f19be2c22061c0c300d22ec206fc363033a13a409d40c38346007201bcdb3165d007600e806916b1002667a8e7f001238ec01b80df089607ac17781d10cfe1ae436b848309b6040c78f83bb073901a603480c30197009c5fb8077045e03e2061c2ef020e37b204dc07b19f901560aa8cd4803b026c02a805d002e2cbc061801d1cd2356c0bd40c3807636cc56f409b80aa2cbc6b5800501350156061805501962fe4013807719c22ca2065c11f003a022401382ef0195047e013803b17f208cc58440cb80ee0c0417f823108aa00246ec867f1af2391435e8e6a818735ac034c069013700ec5fc802700ee33845704069804e0bbc065807680ab030c02a8035047a2fe404d4055818601a453d807b17f205ec5e38bc3044e337c274821f1ab2083c230806f03be08e45ec855b067601547178fd880d3030c1ad822d184601ec5298bf914fa047c26e806914f1030e0c480c302b904161ad810482bb05745b640cb819637b20aec03b184601ec6b58a4482530cbc439411f804e35e201dc15f00750416115810a80d302446ac403b80d2052c597803b004e2fe40ae406980d200ec6e4807d804e01dc5fc822f19be2e3201dc069023e00ec01384811bb239145f3831302b60e64117847d1e6e01f41aa8d3b165e001466a814501f3337c58c407d845e009c0c18b2f1b6a001403e8f2b028a02346608c2b01ee061c5c78345069a09b4166854080fb337c58f403b823e356c0138069020a03e45978083086201d400283f919fa056c0418027061e2cbc6da832f048201f444d88a10252194c44788a3031e129c01d424194ce37fc527411f80ba005c0a58069020a3ba45fc8dc9172101a601380690482120408f8b2f02bb36d46ec8ee902b905ee01384811dd22f1a08fc105048a047a034c0270482047c0828245165e01d40028db502b639141cc8f37165e009c24082f91dd201a4102820b16322da40bd826c848b0be4187814b01e601ec035832b1a89090608f805d002e060e0a580ea823f017418780f9002e2cbc0c1810505f20cbc041823d0862226c08f84571cd2228417e80010aa21934188861d0c82229403a849d114d047e02e8017165e08f46f482f9023e009c6da8a7e847b37a410ecbf91dd229f207cc02701f104061b1810083073f0c06b4161878e0612082c02700ba128400b80f98296038a07acd4500d503ae03d8d3c81c701dc11780e19e9a335204fc09f1719026e07c8e7e80fb0b94686888e8073020c249401781c23ba400b8039159602040c14039802e2cbc10e80e11dd200e401380051b6a2f9c54c8ad7045e30bc11e403981022f9c117843107f211f401c807d088e226c25e88b680fb151c29c8609013500e61fc847d01022f9c117820f086200e42a3853909a218f445b4039888e0b946868890802f2cbc0708ee9004e005c52080f51be236d40b0816315322b5c1e48be71c7639fc117847d03da038c55a8d8b2009005e0708ee914762cbc10e8e7f01ea056c0708ee9002e11c417c807d0862146c01c8441048222da01cce3b073239fc1b182450209005e013801709de36c41ae8039146e36d40cc8a3e8073009c07a8db502c2058c5f38e3b1cfe07b40718a9103322aca00bc027002e290c0028db509ba150c51b8a3f0072064a00bc0270a36005c6da8ab701d613742a18f7e848b11c417c851b0a8e111c120c89b116a131c2658449117221d42b68319194908f61ae8198843b03847748ac680730d0419d83b6802f008c00b8e831cfe0c0401c83771e9503860708bf9159d03860708bf916ed0386597821d004e36c45fc8cc914c203845778cc906aa020c74e8b18843b2fe410e8b871ad62bbc0138db1047a083c034c0271b6208f472283991bb2056c79b8be7045e0c4c23e8227043233140348dbd163108f6013823d14d62c7c07a8db502b62e3c1e480e11bfa2bd211ec0271ad60c4c6ec8db502b605840b18be71c8a07b40718a57149a37fc540421d97f22eca0f4cd190021047e5348dd91ad6056c08f8dff149503ae0758ab281f3005c5f981e901f103ae00b80ea842f06645b4420386c606541014105820a37dc1db40e3802e3fb474180e31cd505760ae8bbe84070d8c5fd818482bb056c0ae8dff165107f61948e810616134c19d83830716121c378409186c60652006c00d0121033600680cc81a3003406841fb801a1a8a0fcc00d1f2507de00683ae81b3003406c41e7801a216a0f2c00d10c5075e0068ef0839b00346d741b5801a3ed20d9c00d1b1906a60068530814b003405241a1801a2ffa0cec00d19a106660068da8832f00342e04195801a37320c9c00d17e906460068410830b00341a74011801a00420c1c00d065211c41078f0306160784058828710b5060630785ce82fb2d445a64167801a381a0a9c04f1e89054622b84f880cf26fc0338940829b00346178cc5046e3754351885e8277370c10f412186e23a22085c4e310cd041601180771ea239fa080c60903e9030e00b80c281f70ef46a6409f802e027a07cc30105fe15e468840c39bd22fcc18082ff1cfe15e41bc844908b638ec73886cd018609f47c740eb86020bfc73f85790892116c71d8e710d8e030c0c140e98abe0f3a072c5e11ae5035e0418c228197) (q (ReplayFast.packedGroup 6 0x114426e818f0276360a07ec0a703b5033e03f80c908ee3cfa064c159005a033c125821d04de07ac06480fd02ae00440868a9281fb00b413482570ab613746ac802d04d231a478c845d036a23ac13880dd058a0472064c02d04d2137428381d30022360c02981f70316032408a8251032608c407e427181322dc20c8c02d06c2149c0c8832084df0564016824b043a07ac1348c69048909a6105828700a50566067815904de14141b08503032e21c212cc8931186189c4634159848a033c6c08c171842092c5b888eb0131033e10e826902b200b46c08291040a014466980cf0a6a32d40ac8269043a36041488051005a334c29a82590a8a34b4626801084d3092c10e826902b200b412d805282b3092c2a2815884df092c0acc1111e7d04c6098815910ad09a62a2824484bb07fc609424b9b02092c10e807f04b7082c12ccc6903d5094626e85070022043c690424f9f620042126c0dd1525092e122836100fe3604124c04f048309047474245845214420f6c1ed1a2109062948c2e8133226404c8897112908f60e38ff1039d08de5b88feb045508ce451861f114d08c621f81ca843b032c10e422b915227f4515862313f508760f582531b02084c0f78c2e803b00746b9865c842f19943028d7283ff0b4c167853c83d708a40f141e5837228220e8ca29144a189c4fc417d978205f2058c545016106ce659842519e1068e60c841f0282020a0a2c1451959063e6be8d82831b00840098db510d1061e445807882f7006c64b8f09060105c61dc8169010d04fe6218538820b3464049801081df03cc780813f0bee05c4077407186b608ac082814100e105de1168ea106b6137466e810b1ab214bc2b1855b0ac206ca0afc229199614420a3c6050cb504de26e8229185e14bc289411982ee1b7a088c35309ba11dc6b28a930452144c28b85c30a8a354a083c0830282042a07ccc4b03b503a66208a9281c718dc70440c588ee068c1148a93054203e2058c19701d217c2014c3791511009e1338c4318e900267f48029004e057c00480e3061e39f400c8f9d148d00a6013815f00120c3c014800914e9009e058802717ee002453b40b1820e057c00480e31bb20fe40ad847d022239247be80b1018a2cba088cbe7045e002407184e90436088c6f58a44818b34d4062833f0b9a0f2c6df8d331a62320a058ca51025e297a014c0430611008e7b98b6c801305ec08380e3044a0444107800901e62fe40af8855065211c402c8e8106160784014833f07060e2c12980b31a320b2c0318f2508c237540118d3280130444107817b001202040af832908e23c0c18580b103c1044608380e302f604dc091811101e608945f3822f02be0464694838708a602f427b81d909b2086a08cc17b026e048c083802701c60c4c23e8be7045e37640ad8bf9030e13bc08c8f2509d23f1c5b48d79164504660468118822304dc0c380e3020e089464b8009165e009c5fc8db502222d6c5b48b1716e62ddc1a881988223041c0bd8137165e038c0138db517f2049c11284ef1bb22f9c189815b031a08bc23e824b094a13dc26c8b691f8e04440a38b18830f038c083822502f63a9459780f3026e048c09781871626009c0468cb91b0e0e0c1898d331a623f120c3c0e3020e0894091812f192e2c3c6ec808d02b60466008811901ee36ea0bdc0e3020e2ba40b0c0191cf9057e5ab81071dde038a0aece7d00322bc209bc1071c92038a024cd6d0452068c7db8049018d022611184530111047e576813716e5044609a8b74820f356c5b6410389ba151429b40f9836a078a075c2291aad038e0048aa481c310941ed40cb84520532061c07f06d9027e1148089985e2a4c1648eaf03bd01f62e18a9280d313840b040439ada11ac11484e303be132c47d4023854633fa00ec5e10cb9005e26e8852802b089c10781df199e11bc12b86f304c208ec27682a90431002600483591e620072004c0150012008c6d18017007730bc549810d054200de008802b0475005e18780150012008c00b803b1b46308c11684a119be2a4c11b810d022200440f28043008214bc0398ccf05123642011c017006e008c0bd4017802a002402e8017028203aa00ac009002a368c0a080d6802b01a400a8037004608f45c540698206002200ac0370012008c01d805d002e05046d18b0714f600546e48b8b17f22f1c180822719aa038422981e3067e08e411b81df050a3bd201bc02300ba00dc03480171e7a047a034c009028203ac01b802305f2087469c8ee9013d00de01b802300fa3e9402e8017165e032c0044037801205040758023006e299469c8ee9171900de01b80088047008c02e8089165e005c03480e31ad6030c1a081fe81c72f9c74b822f19be2d72044c069004e0504071402380ba03e40448023002e041c0138077045e3a5c66f8bb8820f35546d140239f56008a081c0371f4903e602e80890136005c034809b165e032e277800d044e30641aa8cd5199200ec1878f85004e01d403b8e4516d2085c0ad822f07320f242a5821b09da08641a384eb1946380c08682a10842157c0088f3b1ba21bcc021863d00e5030e01d8f851d2e085c57740899f4a0d547f7806880ab0ecc21283de806f05046e4401d819600dc7eb8009801200741aa803b00a9002600e809b0011008e00e800900d201ec60c822b1761) (ReplayFast.packedGroup 6 0x4140ed810503ee0cac0ff40cf89ba035c067803e81af033c1ad802f0666009c60e800909de146c354807f114622740c9856d0a5a149c43f8147113d033e017804f08ca11dc23a832f01be033c3544027809e0d8c01784dd004e032e2a2860903ea0912013c4dd004e00fc06d802701ae032c283820b09ba30bc0f58239042e053412b40db804e360206bc245004f00bc23b832b01be009a049c04f06c6137410e402788ea1194065804f06c600bc26e81f5004e183474480cf020a024a067c4dd06b6080a049c093009e0d8c01784dd004e032c040822900ad024e027836309ba00bc0fa860d1d12009c06580931aea033a049c20b040a3cec7fb8d1917c60e8c04980da819f002401780cb009e0d8c26e80d7019e14340c240cf86c613740fa860d1d12035c0138e0b03b6015c1ab8c4b019e098c12980730381033e68c8e53002206fc0d2836f0831032e01780cb065e0c2408840cb89ba033c0bd80df037601fc065822910f5032e027888f06c613742778181039a032a0c0c88f03020736296823f10fd037e06f804e82f713740bd81bb0d5105ee06781d503d9033e6b6802f009e0d8c00484dd039a06ec354807f0252223c452822b0a0e05ec0c280cf0c461024453422b848621ea10ec0d703090736027821d01bf13fc0e6850101bd087623a8465009e13740f6850d0405084e5518b6116aa35ec57341ed83da382a09fc45d051204f60798e5280b7099c16382c3027d013e114804f0a8a00bc26e85111cce232c0da80270c0a3a24109810500b604f40da86051d12041423a82df03b6346462d808f0021016e02785450a22399c26e88cb005e009c0da86051d12084c08288fb043a0cac02d421d809e15142888e6709ba232c0178027036a18147448213020a0d6c22988fb001208740ed817d0cca0cac02b8073037e098c729421d95823c3c5bd41058416041479d405b8426013c2a284dd119614440178e67004e0d6c040805780ae016c68c4213809e00bc2a284dd11f60cbc73381ed86b61aa20f4c08f1b2105f622e8289011e07a2027c229009e0d5c705809986ae13745498c2f047214bc6bf8184809f02dc017800909ba013c61181bb00f6114c23b817d05ca02620becb7f174e2ce480183008133013c05b8c2300f6045426e81bb08ee08b40be802f11ca0cac50689f30c5a282a027c051009e03a404c4147894607b204cc099049a07aa04ccb71023a0262027c0e9016e01440408b710426070c6c0804f03d6312c0a3421380a2047410942178ab63cec0068d58842710fc26f822a840303740ed41ff926a394a0bdcac502f62dfa0e2c36f075107065608b9f1c7a2bea0dac4dd067613fc0fa419382b22b145388cbb1755051e26f81468323298c1008b7a81970a14065418f9546325c5aa4181914a2204453888f0b62188c12f417d9d0a110a0acc2331149051e5078a0d0c3e282a09cca710eb22dfa071c32f0d510146017847708a600245518f0f16a900be028814706c2122c45f854309ba31d4235802f0272182468b894d09a100be2a1836109ba122c63a88bf08d633a42288e0901c61bdc31c8f6d042e083468b83a5005d051e02881458a8604c61148e7a824306dc0e183f480a30484114805109ba0d5c22883610bda145a090c47500a2114468a8fa300a1047662581ea822b03340be410f805a00c45f18058821b27e44e382431375035e1e286b081a3312c60b81dc819f229444d862f111d03362198b5108522d12065c5fb0646084c5ed81ef0a8102c65148a270c4627e2028c45100a20d6c6118da3045a360c065807b016207341e2809102aa3a242b3825503c502c60288c23019601ec6d1835b1b0602c40aa810f0a5502c6611807b005a0d6c6c1822d1b460d8426e81451b8605fc05880cd1c16399c0c88c87019e013c07e8010819f0d840168e8f006232f429482d51b72064a066c361032e0482058c22d06b613740dd80b10a25032e26e8051045a0d6c6c18da3019605046e18cfa8197035c02840c998a607aa028c0c908ea033c065811d01a2033423a802d021a3d6c12b845109fe063c0ab85010a8a0d840ed811500a2090208ac23d01be10fa086c4ff09fa15141728447022903361b080c908ea033c08e80d1019600b426e80cd18b624dc0ac8f5b05c604340e0847501a22f8c0a38e8a821b00b423a8c5b08ee00240298f3b001a055c096838f006a03644258859108a213c428827506d1033606480cf023a032c066813081a3302401684c300a5033606880f1005a04340288cd3019a0dbc1188096821b11d40168f5b04ae06d2068c02d1eb60d8423a845109ba014c10280d102ae063c0068d7d0022142413686f5021a0602068c1c503fe034479d4131823a032c09841478a1a142c0a38121805a00440908d82823b032c06780c9023a00b423a825704ca076426e8011043a08c642386f4843b025c2b18d5883a7025437a86050039047606780c9023a074c1b0824883a714040ed411d819e047402581b58452076a08ec0cf0102032c01680c908ea114408e8157033e06e40c7833f0a1a076c027801119a6064c36f8c4c823b0d8401684dd0452076c105804f00223a3c669819306de09746268fb11d120f24152811c832700b402c8cd301b23cea0acc2e119b63c6a08ac191046d032e06580cf8192033c27f850108ea)))) (q (q (ReplayFast.packedGroup 6 0xa041be410380122e4c07bc22500c6048c73e80030032040407980090766393c0238b651e0202347c4800d018e16441c180f71baa34641508cfe8203002457340ff9a82025a007cac7001e2b3a06cc02d1ebd019619d853e80670d541138cd5017630644e38141033e25f41ff8401138a272c0e280d917b20194019801081770d541138cd50372306205acc4d017630cc05a40f9822a22da075c32908e2083c26b81e11b0a117409f823903f903a62748d0a812f0c94016852b189a334c18f831b06760d1c6878307089a11e45e78c07180a0dac2b38fe7044209ac15380f3012d038e016824e81970c94040807d06a2032c60640e1805a0c946a78dc71ce6334a06fcc330615037603d80be81b7349c03b40d780022fda068c2350a3d033e0418441036622da066ce8118ae032e00e853e80fb11040d9807c81630d4c2318f208087187451380430162187c60e8a24808718745148f5318e2010a058c61d0162010e02188bc8193187422180c385ca34344fc40bf864e2f92051cc791655026630e804480b7074402d86310c5228ca02dc1d1140a18945004045802e01145498229185e170c164823b04d6098c04c8dc500b61bd40fc40999526170c63080be808b04c4022409586ae0d341e083bf1d12143a049c4e304521452022c0450fca005c7828c2e808b08a4022408f85263aba022c017008a35847204045808a280c5b8404591ca1442021c6190c2609842ad85a6804f08045494017804e005c2a1846b008a2a4c0398043045230bc4418e05011e18e42f381031b0208345ed82e102de34d462d81e2811f03746d581dc81170d14682407389c6057a02dc3570215015e60180d080a31874066404f869a370a021c33b026d01061a6813a807b0d4401e403f804e3f1a017c0271b1100761828fc0802f009c02180271df6009c2a184dd007e0d8c230846b005e013c00b8609065a010426b865d003a08341e28229199637540bc83a30841013e0138543007e0d8c6c7807f005e11ac0278b7100ae01040288c2e80af150c45f84b904b1013e013846b009e01047b68c2e809f009c6c7807f0a860104051403f804e11ac01f835701d500fe022803f0bc2179c013846108d6150c26e804f041a081c1148c2f199638142b38dd500ae025463481fb01b2046c059837280af009c23581ea80a314cc19684ce809f0104013846b0a8600bc19684d6807f002401780271b1e010403f8543007d01160a28026808308a4013846b0a8639ec6ab8d5d06ae03fc45f84b903bd00fe01f80e904b100fe5d18ac516fe29c40c68ba6804f010401f80270bd60442020c02f007e1514013804109ba011402880e280830024017832b007e009c020816d0bc21514285805b009e024c02b8b9680a301446c0404f8a12142c04c80728083009c020804f00a313741148c2f199608e40068f3a808301046c0404f805e00fc26e8545008201140614041804e00fc2f085eb0a8a142c28480511846368c027808b013235d4020801108ca151474481d3011e055204ccda3020e308a045c4c3009f0144017803f0a8a009c28584770bc2022c02780990656015a04cc051001200bc013803f0a8a17ac26e81011b46048c2e88ba500aa2e7a027c03f004e1784744850b0bce013c13085aa8117368c61185090a16041a039c47700fe032a027c17d03b500fe01f804f1846321c6d1404f809e11dc013803f00e634a463581ea80e70444027c04f0132013c1ab807309ba35da039c02f004e00fc28584fd00b605ac171405780e626d4744826303d2022a027c03f005e009c02b836301ae033c06d8205009e36ac6398d010191036e0678d8081af00240178057004e00fc0b6832f00fe228c067889d01ae308443940d789522e5a067c4dd08ca11d4284820280af009c02b80be809f36ac66c82c7009e14e202bc02f004e00fc27e805b19b20024017802709fa00fc02d850b019e0cac02b81f303fd033e0b6832f00fe228c065889d019e308409440cf832212a45378ba5158206345cf40cb865e13f4450403f807e059c065404f98fa15742b085f0807f013c01f84dd008a0264065404f805e009c027803f019e035c1848d2904b5035e0678009005e009c6b283750ba22e4c0708b94819f002401780cf0446063a067c03f01960d5c26e80990a25032e013803f017f2a4c48181ea809f00fc6c0404586b62ff201fc02709ba119423a8509040600bc02280bf004e00fc27e804f0bca024c5498c41059214e2049c1051d11011601384fd0a1603e4022809302ee13f40748081014709645b8409388860454086407d810222da022c02f08ee0cac022404f88ea01f42f84045805e0024013850b09fa03e4022826700e62d8a022c02f0012009c28584fd01f200fc23a8b6300e6098c09e86f2807f00bc01384fd0a16137401f85fb064602fc704853903de00cc54980110b861bd46ac403f88ee00bc197802709fa00fc04188a0807f00bc00480270a1603e423b84fd08a603a419786a91846368c74280a30272079431489f4804f00bc26e804f06c6032c26e8027008a00fa023caa3162204bc5b040458126009e1a9802f0656009c17280d7019e00bc0278027048a141c023811d0012077c1058045173a05643088be31dfd01160d581c318e6011206bc353019e009c027802f036a1434308860d1d12) (q (ReplayFast.packedGroup 6 0xcc4468161007903ae247821117c63f9a01ec35f064a00e434d803d161101560688b6e807300b41af832506361b9c071402996da039c0148ad1044a3bbc6f58af68053011401480e700722abc56383bd01be0d7c75380df005a0d7c5448f3d15960c9c0de831d074e123c1088be3110900e6073803880532db45b8804508760f44073838f06ba00cc1af8039155e00a402a83c902e63bcc7368e43064e3a9c20e85c5074e3a3c108848f091232d45f1826d19da159c2d1858b052d01561af843b00520f240b986e7083a17e4290805480530f440ab812d0052252a01cc2251dde00e2073cb7116da2a9402280e70066025434d8b6e81cf01146168aa516da002411280e516aa0d7c64f822f046a03a45ae40e59dde2db206ec22f00f1012622b815105fa174402440db992e2b32045c07b1f5a022a066c24f063501ae03d81411f9205cc675806b0682085466e408b887601ec61280f3185a052c045833b067e0d040e781c71d4e0b7c0ba826d1a7e346410881ef03e20cac190841504423664711865b0ab61332058c327037a02c474740c184ce3012058c3a7074212242478cb501ca3e8204ac43b064a025401880f317c601b408c403d86a200f4183409598ae1824016843b064a3f9c66980311c4e0e9c65a404986ea10b2022c003008a01ec0384045800601146b780df008a000c0248d6f001202545ce409380122e6a024c003008a00240248093172638f457c4095887a17ac0588df308ee35c2049c3530a7e3bf423980d9072101160498aaf0126000c00b8045019a0d5c21e85eb01822b645fb800105fe025463340c18bd60d5c21e8f07159e030454a40cd81262b240018093002e2b1c567823517ee367c0008a9505fe03bc01440938006033406d835701262e2206dc003008a02e621e80b8819b000c06d8b83019a2eb46bd8afe81b7000c06d80dd15e238f45c040dd802e2e1c11a8d9f01de2c6a06dc003019f005c044c01b0602022464b40cd81de006c039c0730601024e2f58092818308d46cf40bda0422d62056c8d316b1028e00d8f2500bd01ce2298072811701ec0a580f301e9021e6a7802d064a315c066833b017a0c6a041cf3b021d00660318b2d024e2c3a001c01900062d5a01ccdeb15e100d662b8b7880072db4001807706b200d47eb8038806b01dc0018bed16d200d422280830856030a01acb69000601dc5f68035010610ac0b290011b6a00047348079045e021c1078f3302fe266c4bd80ad0cae191432889a1134a0cc44d1408786b23ccc66a8cdf0246028a042ccdf1751020e5f68b2e80ff0bb403f8f3d1cd22a0c0008d7880ff2a641dc81691b3e14ac727822f010e2b6a03bc085044a2a9202acadb1e7a2a32010cf3d150d003e1078884800f0dd47b2400396da00640078b81001e00645b4800300122d541d9842500fe13a41b0818702ca2cb2001cb69001e00640018055044e109401080070e46207c3cb81c30fce08fc03b4021844e0ecc19c84d9043608bc03b802114b5015603d872300a901fe4578b5c801f2da4001800f00fe033c041820f1e8a333c237808b110a042464c408b80122cdc0b2900100f233845d04083810639a46458001045e08d46da8cdf1695020e5a38165200201e46708bc480ff003c001807f10da29ca03fc00900f634f40a58b6115d6037479e8b6a801f003c5b482ed000601fc04180559c96089c69e887d024613c402a407f96d2003c001807f07660bb40048339115e136466e822f00ee007c010801114da29dc62683611e9101fe0c48b69084a006479f83351ad628240e181bf035a27d4476899104f2030407386670d563852007cb690006003c019807f041e315c0458109199d022e04583dd20022bba045c3b3115e2cd203fcb2f16d601f67fa8db4801f01ec6b58f6b15d1000e0018019001e004e0048b54801f000c77780de80072a9477780191542003c5b4801906ba2e0411283b31cfa000c0758e4f09b22d741b08c9f045e14f42958221033a045c5ec400f80320d745b4801300fe3bbc0078a3d180234e40108ad301b62b52007c07d05da392c26c842503123cfc00788b707660d842458d210a6e022c2fc86450c6e18f42038893118a383c461401380322da403f872300262ac451c83b31c96008472784d9157201dc1178d231e7d004e73e801314b5040e0048b98815300b405480108203107c6ef8f0c81ff10942158b48803300645b640bb99be2d9200cc019006700245af40198066006405d885506aa14fc6e38efd0b1a0c94016852b044e3134379873f063d02ee00c803306aa14fc06c8efd0b1a14ac66a80a9072100ce00c8b69017600cc43b8b2f0012089c7008ea115ce049458840f780122e4a019cb69003202ec0198fa481d7000c7254033801200cc1118c19083e2d8409181b9084a0ecc02a881f09e20ce205dc0191f4a00641aa814f00320d540d78b6901d6089c66a80bb1832068c0db89c7008227e4086823f0bf62dc44eb861b0352389a075c42516cd032e131823a803303ac06f80b70032020403e80e1019503ae00c8b69165e400c73e401996d202dc07f801901bf002455d40bd9f7e037a00cc0ff0012006442a80f70d3603ac5d040199cfa00641128063024600d417c8103020203cc69483870702114c05e83a909f23ad40ec85d11386272446e89c5034e) (ReplayFast.packedGroup 6 0x10e00380b6804f009c05b404189de02dc0208047008a010427780b7064a2f5c01084530006187402884431a2617446648042808b010427780b7008a011e0408027810e009a022c04109de02dc1928bd71cca114c1ba8021000618740288443008a030c5a540459a8e175c11183e1083d008605b83251cca2f5c016854b004212ac02c8c33063d010605b803d010202dc192835f005a0c6c1d38d4f1f7e329c052830a807b0c94016835f06360e8465b835517ae3994226858d032a159a00dc01b15890046113803d002100fe1aa8471044e3d141868cd503c602cc6b3403d9c023a847d8403b985e023c14980cb1b2100e61b0835909d206741138f0b008100de1ac819c804b08d4645800905da2fdc727851f0002009418082ff0a42116422a848506ce16e2017c229005d002e732835502923cbc2e38de51bf230c40058d4a806b0044053818b01560402013c54b00061874013403187663c52013c029088603e200dc5470005004e1168da3185e00ec047829302aa03f401b4007800e00cc0098d6f000e0c9400d854b0a9a00847f380f1004e12ac0758efd06160cec19f81bd1d4e30ca013c325005a32dc18f820900c9004e00380330036315c1b08029196e149c0098c57012e00b419280f300b2334c018843b1fee0e9c4378cb50a7e02a40e4402386be0652010c4b5097e32dc19d8efc802700e404b400d9e76014a003c01b0046003477d80070042153421e820f00da004a010c007001200d4006c0230036003401e801b00462fb40048007155a0d84016802909d214ac0768047004e2acc0278c4d064214a4661802102e22a42010c43d02863a340898cb500410036011801b007a008c0038017170a00fc11284e90a56011c73e80630002048c011801b005210f40038bed004e01d40278c4d02b6008465a8f37001a04aa01fc013000f01840118007041e006c01f80bf001e0c9c02280f1037e01aa01fcbed01bd00860e4804d0395001e011801b00c2008401e80470a5613a40168361002e006c014843d004e313419085290436088c0038b6c804f03ec357831502b6037401f400797da2b2c79e845702a2012454582fd0ba2001c03f402180c2008c5f6801b0042009c2a5402180c2008c5f6801b0052005c21e800916da015c5608049004101b605f800f064e0114078806b83623d8403584ab03c101ae0168e8f063e082423640618046018400d88890079018600b80e4808f14ac0168cd301a6020c74a8c4c807b00a42a5843d06ae138c1148c2f0bd600bc6d38293047611d423281db04c634543d88d908047008c03d8c23004600f403d80bf0046006c023854a807b004c07b80230012060c01e405f876622ba011cb5700462b1c02f8efb00c1017e011805e80c3006c03080890a950186011801700bf3bbc5d840238046017c6b58a8880bf008c6bd8ae880472a940678022804f002400b8ac317ee000401383008047008c079800f0065015e5b682251545008e077801b0a9613a41ae80231a420104111807701b5008e0048aa300462d8a027cf4f189a3b8a023c07b09d23e9c66e8d3d0592052c0a082a90ab6158423d885c808b03cc44240298aa2005c2a7402788a6027a00dc0330052006c04c835f0342006c01480170c3a30bc54982291df6023c6e881db00ae009c4818a0280532db4022809b008a00a41a8804700be00ca023c0470ba20114014801b0c3a21544588ca906a200cc19288bb1dfa14fc090846706fe280c67785670b8a38a41af86191822099c24d831e808f01140148351008e013c02fc8bb1dfa14fc72a801c809f011c00d8045005232a4462861d0bde16fc2e18221043e08bc1118c9f01bd011e00d80450052187442a88b119520d4401983251176371c77e853f08ce0dfc02385ef07ce170c2de805b0fca06ac67783c30936038c18f4029803628d400d861d0be6231400d861d0be601140148047864a286a014c0090c3a17cc0278a27005210fc551804702c230b4573404f885e03da022c01b008a2fb430e807b0be628d44624045808a2db2025c235066d011603b8b56805325b40dc8a268037006c04d801b005201ec0388bed00f62ed42f98bbb1fa22312014c045003600a41af808b087601ec03582271f4e14ac5ec804f1f62105a014c01b17da0114045807b005100f66b58af880530e3c00488ab17263e545bc401b96e200a406280450052005c00d803d155e2b3c02580d705fd012e1ba8def1f3100f66168aaf159e2fdc000807280370114014803d00960d7c00b806d0035012e1af843b0161006e00d8b87046a2fdc64f80010446017c09181330179006e21b801b08762dbc11a8061060201e4111845302b638142888caf083a18e431981230bf2047c0e581c90a46012c36c406d807a0114014801701e60d7c616843b00da08d45fb8079193e00040ad822300be048c09981c9015a0c042298e051d621442036cc2d16ba10dc051403d80122aec014803d002e0024049823517ee327c000805f0446048c0998212807b00a477d8045185a03cc21d8017065600f45fb8235003e274402c828b1d5e0b44713403d80122df459080b91c722e82014c0e7008a00a401e810317760d7c192802d06360e9c0368ea700223cec06a8de0807b00a4022803d01be2b4404a835f196e11f40688ace807b0114073802916e2))) (q (ReplayFast.packedGroup 5 0x6e05b80070036017c59d401b816e001c59e4015800202dc0058005007a2da40b28079045e089c66f8e01006900468008b68801702dc003800901020004002800b017e2cbc6da81652002007c5618d510336006a005c009016e02fc55f400580160004008800516d201f40b28079045e0054800801d19be2f1200ecf43006100565b4816500f208bc0049001010a00e45bb400b802a0042002c01100022b2455480b7000e01f45974001800202dc019802d06be315c193831d08fa0152000c011002a002c5528b6b1cd200046b5800500ea056c5748dff1625002e0058011003a2ebc645822f046a337c5d9401d8022002c00a800306ba2b4c0128ad51cd206640008db1152d005600a80b7000e2cfc645822f046a337c5a14015816e001c54e401180062d5a005c3bd00220d8c01b800b0022037c05b8c57003a14ac0468acb06c6322c734822f000203a403a8df50051004602180b700420044011801500062e1a011c0b70022009c00ac01506b202dc001822719aa38040378123006a152c1958066802b002405b82231c022b9c01a8f3d16c500461138ea11c020d7c0168359077a008c00a801119e60c84719849b0432099c1544035844e3a8400a4027816e00bc1af802d000600d40138011037900d61118ea1165a372c587402f8012000c5bc4027846a000c6e082470a3e12945ad4021959e0094005401d95963cf4544400b955e000e001800b002e2db2005c0b7000e000c01e800b00ba020401980e11dee2d9a005c003006602dc1b08cb7092200b41928cd3154a0d545eb8e6508f2036404e80910142038c01a80a90169000e0048003016e11a4010847709c600ba001cb5f016e001c0108351064a00b46e388bb0a7e3bf41c2837f003a2154698854b0102002c001861d05ca1694222805b18221864060831e80170d441af8197019a06142e5800a8043008407b8027018a02da013c027007b010c5974027804200245b2800900422e64010802709b6002405b8031007e00f42298f9b09ea17542ec8b6301a222bc2908dd708fe0ed40b185590dfe3af201ec2271832054c5eb402780423bdc06f4021808e010c01e802100822f1c5a4900117790086023802100ba010c01e8081004d00860228047008600f402080b7064a2d3c54f8b5301fe00840258002808b0114023cd6f016d011601e80430862009c04080210192000a01ec043008201145d88045008601045a08047026a011405b8043007a02dc192802d06be0c6c1d38cb70102353c6958fbf194e3dbc18580af10ad011e0238045816e0c94016835f06360e840224047808602dc01e8041159901161a980691181) (q (ReplayFast.packedGroup 2 0x401e8189000602da004c22d1c02001e00080170075001611480008007005c009400196da00047778001001200bc05b802d000e0894001800480130004001815c800b031c00c4001816e00140038001001600540088b2f16d2003c0b28079045e002405d40118022006a007c00f041e333c084828703cd) (ReplayFast.packedGroup 1 0x40018004800300040048005807a06240408005000e02dc0008017185e023c14981db047609ac01581d70019001e00280068007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21909 : (runProg 6 (evenMask 217) (s21909,get4 s21909 0) p21909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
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
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h30 h36 h38 h44 h56 h66 h71 h82 h85 h88 h94 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6505 u30 30) u44 44) u94 94) u108 108)
  have u89 := (R (R (R (R Z6506 u30 30) u44 44) u94 94) u108 108)
  have u59 := (R (R (R (R Z6507 u30 30) u44 44) u94 94) u108 108)
  have u123 := (R (R (R (R Z6508 u30 30) u44 44) u94 94) u108 108)
  have u24 := (R (R (R (R (R Z7636 u30 30) u44 44) u88 88) u94 94) u108 108)
  have u40 := (R (R (R (R (R Z7705 u30 30) u44 44) u94 94) u104 104) u108 108)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u39 := (R u40 (R u37 (R u7 Z1962 7) 37) 40)
  have u168 := (R (R u40 (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) 40) u56 56)
  have u194 := (R u168 Z3689 168)
  have u196 := (R u168 Z3690 168)
  have u198 := (R u168 Z3691 168)
  have u199 := (R u168 Z3692 168)
  have u201 := (R u168 Z3694 168)
  have u202 := (R u201 Z3756 201)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u195 := (R u196 Z3868 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3353 u197 197)
  have u134 := (R Z3373 u195 195)
  have u135 := (R Z3382 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3472 u200 200)
  have u152 := (R Z3550 u202 202)
  have u162 := (R Z3633 u195 195)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u174 := (R Z3743 u195 195)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s21909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4588 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1008 24),(R Z5747 u56 56),(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2392,(R Z3234 u59 59)⟩,⟨⟨(R (R (R Z403 u71 71) u88 88) u104 104),(R (R Z4828 u8 8) u36 36),(R (R (R Z403 u71 71) u88 88) u104 104),(R (R (R Z403 u71 71) u88 88) u104 104)⟩,⟨(R u27 Z1404 27),Z6876,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2600,Z3512⟩,⟨⟨(R Z616 u108 108),(R Z5069 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u162 162),(R (R Z7275 u44 44) u108 108),(R (R (R Z1735 u36 36) u38 38) u162 162),(R (R (R Z1735 u36 36) u38 38) u162 162)⟩,Z2792,Z3885⟩,⟨⟨Z773,Z5235,Z773,Z773⟩,⟨Z2150,(R (R Z7748 u44 44) u108 108),Z2150,Z2150⟩,(R u121 Z2974 121),Z4272⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4660 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z5812 u56 56),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,Z2434,Z3267⟩,⟨⟨Z478,(R (R (R Z4864 u8 8) u36 36) u56 56),Z478,Z478⟩,⟨(R u85 Z1487 85),(R (R Z6982 u30 30) u94 94),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2647,Z3595⟩,⟨⟨(R Z670 u69 69),Z5115,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1817,Z7368,Z1817,Z1817⟩,(R (R (R Z2830 u39 39) u56 56) u183 183),(R Z4032 u8 8)⟩,⟨⟨Z806,(R Z5307 u56 56),Z806,Z806⟩,⟨Z2207,Z7785,Z2207,Z2207⟩,Z3089,Z4372⟩⟩,⟨⟨⟨Z173,Z4728,Z173,Z173⟩,⟨(R u24 Z1206 24),Z6727,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R (R Z2483 u104 104) u108 108),Z3298⟩,⟨⟨(R u27 Z518 27),(R Z4892 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1580 91),Z7005,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2687,Z3760⟩,⟨⟨Z699,(R (R Z5153 u36 36) u56 56),Z699,Z699⟩,⟨(R u101 Z1892 101),(R (R Z7471 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2858,(R Z4108 u56 56)⟩,⟨⟨Z822,(R Z5472 u36 36),Z822,Z822⟩,⟨(R u101 Z2310 101),Z7836,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3137 121),Z4452⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134),(R Z4772 u8 8),(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1379 91),(R (R Z6837 u30 30) u94 94),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u82 Z2571 82),Z3314⟩,⟨⟨Z576,Z4988,Z576,Z576⟩,⟨(R (R Z1653 u88 88) u94 94),Z7186,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,(R u101 Z2734 101),Z3858⟩,⟨⟨(R u7 Z729 7),Z5180,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u101 Z1996 101),(R (R Z7699 u30 30) u94 94),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2939 121),Z4188⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R Z5616 u36 36),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,(R (R Z2355 u38 38) u174 174),Z3186,Z4528⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u129 129),(R Z4608 u56 56),(R (R (R u1 Z18 1) u5 5) u129 129),(R (R (R u1 Z18 1) u5 5) u129 129)⟩,⟨Z1025,(R (R Z5770 u36 36) u56 56),Z1025,Z1025⟩,Z2411,Z3245⟩,⟨⟨(R u1 Z411 1),(R Z4846 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1424 91),(R (R Z6910 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2623,Z3566⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z5074,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R Z1761 u66 66),Z7281,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2796,(R Z3984 u8 8)⟩,⟨⟨Z777,Z5245,Z777,Z777⟩,⟨Z2162,(R (R Z7753 u44 44) u108 108),Z2162,Z2162⟩,(R u121 Z2978 121),Z4296⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4680 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z5849 u56 56),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,(R u40 Z2443 40),Z3274⟩,⟨⟨Z492,(R Z4869 u8 8),Z492,Z492⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z6988 u30 30) u94 94),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2662,Z3616⟩,⟨⟨Z675,Z5124,Z675,Z675⟩,⟨Z1860,Z7386,Z1860,Z1860⟩,Z2839,(R Z4044 u8 8)⟩,⟨⟨Z810,Z5327,Z810,Z810⟩,⟨(R (R Z2217 u108 108) u123 123),Z7792,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R (R Z3101 u108 108) u123 123),Z4396⟩⟩,⟨⟨⟨Z177,(R Z4752 u8 8),Z177,Z177⟩,⟨(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152),Z6758,(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152)⟩,(R u57 Z2490 57),Z3302⟩,⟨⟨(R u91 Z541 91),(R Z4901 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1590 91),(R (R Z7017 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2691,Z3776⟩,⟨⟨Z706,Z5159,Z706,Z706⟩,⟨(R u101 Z1898 101),Z7476,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2896,Z4124⟩,⟨⟨Z826,(R Z5503 u56 56),Z826,Z826⟩,(R u101 Z2317 101),(R u121 Z3144 121),Z4468⟩⟩,⟨⟨⟨Z289,(R (R Z4780 u8 8) u56 56),Z289,Z289⟩,⟨(R u91 Z1388 91),Z6845,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2579,Z3339⟩,⟨⟨(R Z589 u44 44),Z4999,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1658 u88 88) u94 94),(R (R (R (R Z7241 u30 30) u44 44) u94 94) u108 108),(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,(R u101 (R u85 Z2742 85) 101),Z3862⟩,⟨⟨(R u7 Z739 7),Z5185,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u121 Z2093 121),(R (R (R (R Z7713 u30 30) u44 44) u94 94) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2946,Z4212⟩,⟨⟨(R u27 Z945 27),Z5675,(R u27 Z945 27),(R u27 Z945 27)⟩,Z2368,Z3196,(R Z4540 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4624,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1035,(R (R Z5775 u36 36) u56 56),Z1035,Z1035⟩,Z2420,Z3257⟩,⟨⟨(R u65 Z443 65),(R Z4852 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1428 91),Z6922,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2632,Z3572⟩,⟨⟨Z654,Z5082,Z654,Z654⟩,⟨(R (R (R Z1787 u36 36) u39 39) u163 163),(R (R Z7344 u30 30) u94 94),(R (R (R Z1787 u36 36) u39 39) u163 163),(R (R (R Z1787 u36 36) u39 39) u163 163)⟩,Z2801,(R Z4000 u8 8)⟩,⟨⟨Z784,(R (R Z5273 u36 36) u56 56),Z784,Z784⟩,⟨(R Z2166 u108 108),Z7764,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2982 121),(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4696 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u7 Z1154 7) 24),(R Z5869 u56 56),(R u24 (R u7 Z1154 7) 24),(R u24 (R u7 Z1154 7) 24)⟩,(R u40 Z2450 40),Z3283⟩,⟨⟨Z501,(R (R Z4879 u8 8) u56 56),Z501,Z501⟩,⟨(R u27 Z1559 27),Z6995,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2677,Z3708⟩,⟨⟨Z682,(R Z5134 u56 56),Z682,Z682⟩,⟨(R Z1868 u108 108),(R (R Z7438 u30 30) u94 94),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2847,Z4072⟩,⟨⟨Z814,Z5360,Z814,Z814⟩,⟨(R Z2222 u123 123),(R (R Z7820 u44 44) u108 108),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u57 Z3106 57),Z4412⟩⟩,⟨⟨⟨Z187,(R Z4760 u8 8),Z187,Z187⟩,⟨(R (R Z1331 u18 18) u25 25),(R (R Z6772 u44 44) u108 108),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,(R Z2537 u81 81),Z3306⟩,⟨⟨(R u91 Z550 91),Z4909,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1597 91),(R (R Z7021 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2695,Z3786⟩,⟨⟨Z715,Z5171,Z715,Z715⟩,⟨(R u101 Z1936 101),Z7482,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R (R Z2911 u88 88) u104 104),(R Z4152 u36 36)⟩,⟨⟨(R (R (R Z852 u18 18) u21 21) u25 25),(R (R Z5547 u36 36) u56 56),(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,Z2329,Z3158,Z4488⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4787 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u27 Z1395 27),Z6855,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u82 Z2583 82),Z3437⟩,⟨⟨Z596,Z5037,Z596,Z596⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7250 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2762,Z3874⟩,⟨⟨Z753,Z5190,Z753,Z753⟩,⟨(R u121 Z2109 121),(R (R (R (R Z7717 u30 30) u44 44) u94 94) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2950 57),Z4228⟩,⟨⟨(R u91 Z971 91),Z5705,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2377,(R Z3207 u94 94),(R Z4556 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4648,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z5783 u36 36) u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2430,(R Z3262 u123 123)⟩,⟨⟨Z459,(R Z4858 u8 8),Z459,Z459⟩,⟨Z1447,Z6928,Z1447,Z1447⟩,(R Z2641 u123 123),Z3578⟩,⟨⟨(R Z665 u69 69),(R Z5092 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1801,(R (R Z7351 u30 30) u94 94),Z1801,Z1801⟩,Z2805,(R Z4016 u8 8)⟩,⟨⟨Z796,Z5293,Z796,Z796⟩,⟨Z2170,(R (R Z7779 u44 44) u108 108),Z2170,Z2170⟩,(R Z3074 u59 59),(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u36 36) u132 132),(R Z4712 u56 56),(R (R (R Z164 u8 8) u36 36) u132 132),(R (R (R Z164 u8 8) u36 36) u132 132)⟩,⟨(R u85 Z1189 85),Z6721,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2465,Z3294⟩,⟨⟨(R Z509 u66 66),(R Z4886 u8 8),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u27 Z1566 27),Z6999,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2682,Z3721⟩,⟨⟨(R Z694 u30 30),(R Z5148 u36 36),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),Z7460,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165)⟩,Z2854,Z4088⟩,⟨⟨Z818,Z5398,Z818,Z818⟩,⟨(R u37 Z2291 37),(R (R Z7830 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3117 57),(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4765 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u27 Z1363 27),Z6790,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2558,Z3310⟩,⟨⟨(R u91 Z558 91),Z4934,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u24 Z1626 24),Z7029,(R u24 Z1626 24),(R u24 Z1626 24)⟩,Z2700,Z3830⟩,⟨⟨(R Z723 u94 94),Z5176,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u101 Z1940 101),(R (R Z7691 u30 30) u94 94),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4172⟩,⟨⟨(R u82 Z927 82),Z5591,(R u82 Z927 82),(R u82 Z927 82)⟩,Z2348,Z3175,Z4512⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39) u135 135),(R Z4797 u8 8),(R (R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39) u135 135),(R (R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39) u135 135)⟩,⟨(R u27 Z1400 27),Z6869,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u82 Z2587 82),Z3463⟩,⟨⟨Z608,Z5061,Z608,Z608⟩,⟨Z1712,(R (R Z7258 u44 44) u108 108),Z1712,Z1712⟩,(R (R (R Z2779 u38 38) u56 56) u182 182),Z3880⟩,⟨⟨Z763,Z5199,Z763,Z763⟩,⟨Z2135,(R (R Z7734 u44 44) u108 108),Z2135,Z2135⟩,(R u57 Z2954 57),Z4244⟩,⟨⟨(R Z985 u81 81),(R Z5734 u56 56),(R Z985 u81 81),(R Z985 u81 81)⟩,Z2381,Z3211,(R Z4572 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4596,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1013 u18 18),(R Z5748 u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,Z2401,(R Z3236 u59 59)⟩,⟨⟨(R (R (R Z404 u71 71) u88 88) u104 104),(R Z4840 u8 8),(R (R (R Z404 u71 71) u88 88) u104 104),(R (R (R Z404 u71 71) u88 88) u104 104)⟩,⟨(R u91 Z1421 91),Z6901,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2616 u59 59),Z3515⟩,⟨⟨Z621,Z5070,Z621,Z621⟩,⟨Z1750,(R (R Z7276 u44 44) u108 108),Z1750,Z1750⟩,Z2793,Z3886⟩,⟨⟨(R Z774 u71 71),Z5240,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z2152,(R (R Z7749 u44 44) u108 108),Z2152,Z2152⟩,(R u121 Z2975 121),(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4664,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,Z5829,Z1095,Z1095⟩,Z2435,Z3268⟩,⟨⟨Z488,(R (R Z4865 u8 8) u36 36),Z488,Z488⟩,⟨(R u85 Z1488 85),(R (R Z6983 u30 30) u94 94),(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2649,Z3596⟩,⟨⟨Z671,Z5120,Z671,Z671⟩,⟨Z1847,(R (R Z7377 u44 44) u108 108),Z1847,Z1847⟩,(R (R (R Z2831 u39 39) u56 56) u183 183),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨Z807,(R Z5308 u56 56),Z807,Z807⟩,⟨Z2209,Z7786,Z2209,Z2209⟩,Z3096,Z4380⟩⟩,⟨⟨⟨Z174,Z4732,Z174,Z174⟩,⟨(R u24 Z1212 24),Z6728,(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R Z2485 u104 104),Z3299⟩,⟨⟨(R u27 Z522 27),(R (R Z4898 u8 8) u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1584 91),Z7007,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2688,Z3762⟩,⟨⟨Z701,(R Z5154 u36 36),Z701,Z701⟩,⟨(R u101 Z1894 101),(R (R Z7472 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2886,Z4112⟩,⟨⟨Z823,(R Z5477 u56 56),Z823,Z823⟩,⟨(R u101 Z2311 101),Z7837,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3138 121),(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R Z4775 u8 8),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1380 91),Z6839,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2573,Z3315⟩,⟨⟨Z582,Z4990,Z582,Z582⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z7191 u30 30) u94 94),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u101 (R u85 Z2736 85) 101),Z3859⟩,⟨⟨(R u7 Z732 7),Z5182,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u101 Z1998 101),(R (R Z7701 u30 30) u94 94),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2940 121),Z4192⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5644,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,Z2361,Z3187,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4612,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1029 82),(R Z5771 u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2414,Z3247⟩,⟨⟨(R u65 Z434 65),(R Z4847 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1425 91),Z6912,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2626,Z3568⟩,⟨⟨Z647,Z5076,Z647,Z647⟩,⟨(R Z1762 u66 66),(R (R Z7296 u30 30) u94 94),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2797,(R Z3988 u8 8)⟩,⟨⟨Z778,Z5253,Z778,Z778⟩,⟨Z2163,Z7756,Z2163,Z2163⟩,(R u121 Z2979 121),(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4684,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1131 85),Z5850,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u40 Z2444 40),Z3276⟩,⟨⟨Z495,(R (R Z4872 u8 8) u56 56),Z495,Z495⟩,⟨Z1553,(R (R Z6990 u30 30) u94 94),Z1553,Z1553⟩,Z2674,Z3618⟩,⟨⟨Z676,Z5131,Z676,Z676⟩,⟨(R (R Z1865 u104 104) u108 108),Z7393,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2840,(R Z4048 u8 8)⟩,⟨⟨Z811,Z5347,Z811,Z811⟩,⟨(R (R Z2219 u108 108) u123 123),Z7793,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R Z3102 u108 108) u123 123),Z4400⟩⟩,⟨⟨⟨Z184,(R Z4755 u8 8),Z184,Z184⟩,⟨(R (R (R u24 (R Z1227 u8 8) 24) u56 56) u152 152),Z6761,(R (R (R u24 (R Z1227 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1227 u8 8) 24) u56 56) u152 152)⟩,(R u57 Z2503 57),Z3303⟩,⟨⟨(R u91 Z544 91),(R Z4902 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1591 91),(R (R Z7018 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2692,Z3780⟩,⟨⟨Z708,(R Z5161 u56 56),Z708,Z708⟩,⟨(R u101 Z1899 101),Z7477,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z2908 u88 88) u104 104),Z4128⟩,⟨⟨Z827,(R Z5505 u56 56),Z827,Z827⟩,(R u101 Z2320 101),(R u121 Z3149 121),Z4472⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4781 u8 8),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u91 Z1390 91),Z6846,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u82 Z2580 82),Z3341⟩,⟨⟨(R Z590 u44 44),Z5000,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1659,(R (R Z7242 u30 30) u94 94),Z1659,Z1659⟩,(R u101 (R u85 Z2745 85) 101),Z3863⟩,⟨⟨(R u7 Z742 7),(R Z5187 u56 56),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u121 Z2100 121),(R (R (R (R Z7714 u30 30) u44 44) u94 94) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2947 57),(R Z4216 u36 36)⟩,⟨⟨(R u27 Z951 27),Z5677,(R u27 Z951 27),(R u27 Z951 27)⟩,Z2371,Z3198,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4636 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1040 u88 88),(R Z5778 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2425,(R Z3258 u123 123)⟩,⟨⟨(R u65 Z447 65),(R (R Z4855 u8 8) u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1429 91),Z6923,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2633,Z3574⟩,⟨⟨Z656,Z5083,Z656,Z656⟩,⟨(R (R (R Z1788 u36 36) u39 39) u163 163),(R (R (R (R Z7346 u30 30) u44 44) u94 94) u108 108),(R (R (R Z1788 u36 36) u39 39) u163 163),(R (R (R Z1788 u36 36) u39 39) u163 163)⟩,Z2802,(R Z4004 u8 8)⟩,⟨⟨Z787,(R Z5276 u36 36),Z787,Z787⟩,⟨(R Z2167 u108 108),(R (R Z7776 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z2998,Z4336⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4700,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u24 (R u7 Z1156 7) 24),(R Z5870 u56 56),(R u24 (R u7 Z1156 7) 24),(R u24 (R u7 Z1156 7) 24)⟩,(R u40 Z2455 40),Z3291⟩,⟨⟨Z504,(R Z4882 u8 8),Z504,Z504⟩,⟨(R u27 Z1560 27),Z6996,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2679,Z3716⟩,⟨⟨Z684,Z5135,Z684,Z684⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7440 u30 30) u94 94),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2850,Z4076⟩,⟨⟨Z815,Z5361,Z815,Z815⟩,⟨(R u37 Z2278 37),(R (R Z7821 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3110 57),Z4416⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4761 u8 8),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 Z1347 82),Z6773,(R u82 Z1347 82),(R u82 Z1347 82)⟩,Z2541,Z3307⟩,⟨⟨(R u91 Z554 91),Z4918,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1598 91),Z7023,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2696,Z3787⟩,⟨⟨(R Z718 u94 94),Z5172,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u101 Z1937 101),Z7486,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2917 57),Z4156⟩,⟨⟨(R u82 Z920 82),(R Z5550 u36 36),(R u82 Z920 82),(R u82 Z920 82)⟩,Z2341,Z3160,(R Z4500 u56 56)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4789 u8 8) u36 36),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u27 Z1397 27),(R (R Z6863 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2584,Z3439⟩,⟨⟨Z602,Z5039,Z602,Z602⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7253,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2771,Z3875⟩,⟨⟨Z754,Z5191,Z754,Z754⟩,⟨Z2112,(R (R Z7719 u30 30) u94 94),Z2112,Z2112⟩,(R u57 Z2951 57),Z4232⟩,⟨⟨(R u91 Z979 91),(R Z5710 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2378,(R Z3208 u94 94),(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4652,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R (R Z5784 u36 36) u56 56),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,Z2431,(R Z3263 u123 123)⟩,⟨⟨Z471,(R (R Z4861 u8 8) u36 36),Z471,Z471⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R Z6935 u30 30) u94 94),(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩,(R Z2642 u123 123),Z3579⟩,⟨⟨(R Z666 u69 69),(R Z5105 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1813,(R (R Z7355 u44 44) u108 108),Z1813,Z1813⟩,Z2806,(R Z4020 u8 8)⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R Z5294 u56 56),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨Z2181,(R (R Z7780 u44 44) u108 108),Z2181,Z2181⟩,(R (R Z3075 u44 44) u59 59),Z4360⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u36 36) u132 132),(R Z4716 u56 56),(R (R (R Z166 u8 8) u36 36) u132 132),(R (R (R Z166 u8 8) u36 36) u132 132)⟩,⟨(R (R Z1199 u71 71) u88 88),(R (R Z6724 u44 44) u108 108),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,Z2471,Z3295⟩,⟨⟨(R Z510 u66 66),(R Z4887 u8 8),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u27 Z1570 27),(R (R Z7002 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2684,Z3722⟩,⟨⟨(R Z695 u30 30),(R Z5150 u36 36),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u101 Z1889 101),(R (R Z7468 u44 44) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2855,Z4096⟩,⟨⟨Z819,(R Z5399 u56 56),Z819,Z819⟩,⟨(R u37 Z2294 37),(R (R Z7831 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 Z3118 57),Z4436⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4766 u8 8),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u27 Z1372 27),(R (R Z6829 u30 30) u94 94),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R Z2563 u18 18),Z3311⟩,⟨⟨Z560,Z4935,Z560,Z560⟩,⟨(R Z1629 u30 30),Z7032,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u37 Z2703 37),Z3833⟩,⟨⟨Z724,Z5177,Z724,Z724⟩,⟨(R u101 Z1941 101),(R (R Z7693 u30 30) u94 94),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2931 121),(R Z4176 u56 56)⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5593,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,(R (R Z2350 u38 38) u174 174),(R Z3180 u30 30),(R Z4516 u36 36)⟩⟩,⟨⟨⟨Z390,(R (R Z4803 u8 8) u36 36),Z390,Z390⟩,⟨(R u27 Z1401 27),Z6871,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2588,Z3465⟩,⟨⟨Z612,Z5065,Z612,Z612⟩,⟨Z1732,Z7261,Z1732,Z1732⟩,Z2781,Z3881⟩,⟨⟨Z766,(R Z5204 u56 56),Z766,Z766⟩,⟨(R Z2138 u44 44),Z7737,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z2955 57),Z4248⟩,⟨⟨Z989,Z5735,Z989,Z989⟩,Z2382,Z3219,(R (R Z4576 u36 36) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4600,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1018 82),(R Z5749 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R (R Z2403 u39 39) u175 175),Z3239⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4842 u8 8),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u91 Z1422 91),(R (R Z6906 u30 30) u94 94),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2618 u59 59),Z3563⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z5071,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨Z1752,(R (R Z7277 u44 44) u108 108),Z1752,Z1752⟩,Z2794,(R Z3976 u8 8)⟩,⟨⟨(R Z775 u71 71),Z5242,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z2160,(R (R Z7751 u44 44) u108 108),Z2160,Z2160⟩,(R u121 Z2976 121),Z4280⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4668,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u24 Z1111 24),(R Z5847 u56 56),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u40 Z2437 40),Z3270⟩,⟨⟨Z489,(R (R Z4866 u8 8) u36 36),Z489,Z489⟩,⟨Z1489,(R (R (R (R Z6985 u30 30) u44 44) u94 94) u108 108),Z1489,Z1489⟩,Z2651,Z3614⟩,⟨⟨Z672,Z5121,Z672,Z672⟩,⟨Z1848,(R (R Z7378 u44 44) u108 108),Z1848,Z1848⟩,Z2834,(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z808,(R Z5309 u56 56),Z808,Z808⟩,⟨Z2211,Z7787,Z2211,Z2211⟩,(R (R Z3099 u108 108) u123 123),(R Z4384 u36 36)⟩⟩,⟨⟨⟨Z175,(R Z4733 u8 8),Z175,Z175⟩,⟨(R (R u24 (R Z1222 u8 8) 24) u152 152),(R (R Z6753 u30 30) u94 94),(R (R u24 (R Z1222 u8 8) 24) u152 152),(R (R u24 (R Z1222 u8 8) 24) u152 152)⟩,(R (R Z2486 u104 104) u108 108),Z3300⟩,⟨⟨(R u27 Z529 27),(R (R Z4899 u8 8) u56 56),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1585 91),Z7008,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2689,Z3763⟩,⟨⟨Z702,(R Z5155 u36 36),Z702,Z702⟩,⟨(R u101 Z1895 101),Z7474,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2887,Z4116⟩,⟨⟨Z824,(R Z5484 u56 56),Z824,Z824⟩,⟨(R u101 Z2313 101),Z7838,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3142 121),Z4460⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u38 38) u134 134),(R Z4776 u8 8),(R (R (R Z272 u5 5) u38 38) u134 134),(R (R (R Z272 u5 5) u38 38) u134 134)⟩,⟨(R u91 Z1381 91),Z6842,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u82 Z2574 82),Z3316⟩,⟨⟨Z586,Z4995,Z586,Z586⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z7238 u30 30) u94 94),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u101 Z2738 101),Z3860⟩,⟨⟨(R u7 Z733 7),(R Z5183 u56 56),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u57 Z2067 57),(R (R Z7703 u30 30) u94 94),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2942 121),Z4196⟩,⟨⟨Z936,(R Z5671 u36 36),Z936,Z936⟩,Z2365,Z3192,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1030 82),(R Z5772 u36 36),(R u82 Z1030 82),(R u82 Z1030 82)⟩,Z2415,Z3251⟩,⟨⟨(R u65 Z437 65),(R Z4848 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1426 91),Z6915,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2627,Z3569⟩,⟨⟨Z650,(R Z5078 u36 36),Z650,Z650⟩,⟨(R Z1763 u66 66),(R (R Z7300 u44 44) u108 108),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2798,(R Z3992 u8 8)⟩,⟨⟨Z780,Z5255,Z780,Z780⟩,⟨(R Z2164 u108 108),Z7757,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2980 121),Z4304⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4688,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1140 82),Z5851,(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2445,Z3277⟩,⟨⟨Z497,(R Z4874 u8 8),Z497,Z497⟩,⟨(R u27 Z1554 27),Z6992,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2675,Z3619⟩,⟨⟨Z678,Z5132,Z678,Z678⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7434 u30 30) u94 94),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2841,Z4052⟩,⟨⟨Z812,Z5354,Z812,Z812⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7818 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R (R Z3103 u108 108) u123 123),Z4404⟩⟩,⟨⟨⟨Z185,(R Z4756 u8 8),Z185,Z185⟩,⟨(R (R (R Z1329 u18 18) u25 25) u30 30),Z6762,(R (R (R Z1329 u18 18) u25 25) u30 30),(R (R (R Z1329 u18 18) u25 25) u30 30)⟩,(R u121 Z2516 121),Z3304⟩,⟨⟨(R u91 Z546 91),(R Z4903 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1592 91),(R (R Z7019 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2693,Z3783⟩,⟨⟨Z710,Z5162,Z710,Z710⟩,⟨(R u101 Z1901 101),Z7478,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2909 u88 88) u104 104),Z4140⟩,⟨⟨Z828,Z5516,Z828,Z828⟩,(R u101 Z2322 101),(R u121 Z3150 121),(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4782 u8 8),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6849 u44 44) u108 108),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2581,Z3432⟩,⟨⟨Z592,(R (R Z5017 u36 36) u56 56),Z592,Z592⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7244 u30 30) u94 94),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u101 (R u85 Z2746 85) 101),Z3864⟩,⟨⟨Z747,(R Z5188 u56 56),Z747,Z747⟩,⟨(R u121 Z2102 121),(R (R (R (R Z7715 u30 30) u44 44) u94 94) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2948 57),Z4220⟩,⟨⟨(R u27 Z954 27),Z5690,(R u27 Z954 27),(R u27 Z954 27)⟩,Z2374,Z3201,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4640,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1070 85),(R (R Z5779 u36 36) u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2427,(R Z3259 u123 123)⟩,⟨⟨(R u65 Z450 65),(R Z4856 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1430 91),(R (R Z6925 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2636,Z3575⟩,⟨⟨Z657,(R Z5084 u56 56),Z657,Z657⟩,⟨Z1799,(R (R Z7347 u30 30) u94 94),Z1799,Z1799⟩,Z2803,(R Z4008 u8 8)⟩,⟨⟨Z789,Z5282,Z789,Z789⟩,⟨Z2168,(R (R Z7777 u44 44) u108 108),Z2168,Z2168⟩,Z3052,Z4340⟩⟩,⟨⟨⟨Z141,Z4704,Z141,Z141⟩,⟨(R u24 (R u7 Z1158 7) 24),(R Z5871 u56 56),(R u24 (R u7 Z1158 7) 24),(R u24 (R u7 Z1158 7) 24)⟩,(R Z2458 u44 44),Z3292⟩,⟨⟨(R Z506 u66 66),(R Z4883 u8 8),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1564 27),Z6997,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2680,Z3718⟩,⟨⟨Z686,Z5136,Z686,Z686⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7442 u30 30) u94 94),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2852,Z4080⟩,⟨⟨Z816,(R (R Z5378 u36 36) u56 56),Z816,Z816⟩,⟨(R u37 Z2281 37),(R (R Z7822 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3111 57),Z4424⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4762 u8 8),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u82 Z1353 82),Z6776,(R u82 Z1353 82),(R u82 Z1353 82)⟩,Z2547,Z3308⟩,⟨⟨(R u91 Z555 91),Z4925,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1603,Z7025,Z1603,Z1603⟩,Z2697,Z3789⟩,⟨⟨(R Z720 u94 94),Z5173,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u101 Z1938 101),(R (R Z7688 u30 30) u94 94),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2923 57),Z4160⟩,⟨⟨(R u82 Z922 82),Z5567,(R u82 Z922 82),(R u82 Z922 82)⟩,Z2342,Z3166,Z4504⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39) u135 135),(R Z4792 u8 8),(R (R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39) u135 135),(R (R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39) u135 135)⟩,⟨(R u27 Z1398 27),(R (R Z6866 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u82 Z2585 82),Z3452⟩,⟨⟨Z603,Z5048,Z603,Z603⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7255,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R (R Z2774 u38 38) u56 56) u182 182),Z3876⟩,⟨⟨Z757,Z5192,Z757,Z757⟩,⟨Z2117,(R (R Z7721 u30 30) u94 94),Z2117,Z2117⟩,(R u57 Z2952 57),Z4236⟩,⟨⟨(R u91 Z980 91),(R (R Z5713 u36 36) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2379,(R Z3209 u94 94),(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4656,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z5785 u36 36) u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2432,Z3264⟩,⟨⟨Z472,(R (R Z4862 u8 8) u36 36),Z472,Z472⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z6939 u44 44) u108 108),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,(R Z2644 u123 123),Z3589⟩,⟨⟨(R Z668 u69 69),Z5108,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1814,Z7358,Z1814,Z1814⟩,Z2824,(R Z4024 u8 8)⟩,⟨⟨Z804,Z5295,Z804,Z804⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7781 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R (R Z3076 u44 44) u59 59),Z4364⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u36 36) u132 132),(R Z4720 u56 56),(R (R (R Z167 u8 8) u36 36) u132 132),(R (R (R Z167 u8 8) u36 36) u132 132)⟩,⟨(R u24 Z1202 24),Z6725,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2477,Z3296⟩,⟨⟨(R Z511 u66 66),(R Z4888 u8 8),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u27 Z1571 27),Z7003,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2685,Z3724⟩,⟨⟨(R Z697 u30 30),(R Z5151 u36 36),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u101 Z1890 101),(R (R Z7469 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2856,Z4100⟩,⟨⟨Z820,(R Z5412 u56 56),Z820,Z820⟩,⟨(R u101 Z2304 101),Z7834,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3132 121),Z4444⟩⟩,⟨⟨⟨Z247,(R Z4767 u8 8),Z247,Z247⟩,⟨(R u27 Z1374 27),(R (R (R (R Z6832 u30 30) u44 44) u94 94) u108 108),(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R Z2565 u18 18),Z3312⟩,⟨⟨Z565,(R Z4962 u56 56),Z565,Z565⟩,⟨Z1642,(R (R Z7177 u30 30) u94 94),Z1642,Z1642⟩,(R u101 Z2729 101),Z3835⟩,⟨⟨(R u7 Z726 7),Z5178,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R Z1957 u104 104),(R (R Z7695 u30 30) u94 94),(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u121 Z2932 121),Z4180⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5595,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,(R (R Z2351 u38 38) u174 174),(R Z3181 u30 30),Z4520⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),(R (R Z4809 u8 8) u56 56),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u27 Z1402 27),Z6872,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2594,Z3483⟩,⟨⟨(R Z614 u108 108),Z5066,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u162 162),(R (R Z7272 u44 44) u108 108),(R (R (R Z1733 u36 36) u38 38) u162 162),(R (R (R Z1733 u36 36) u38 38) u162 162)⟩,Z2790,Z3882⟩,⟨⟨(R Z771 u71 71),(R Z5218 u56 56),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z2141 u44 44),Z7739,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 Z2956 57),Z4252⟩,⟨⟨(R u24 Z995 24),Z5736,(R u24 Z995 24),(R u24 Z995 24)⟩,Z2388,(R Z3232 u59 59),(R Z4580 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4604,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1019 82),(R Z5760 u36 36),(R u82 Z1019 82),(R u82 Z1019 82)⟩,(R (R Z2406 u39 39) u175 175),Z3240⟩,⟨⟨Z406,(R (R Z4845 u8 8) u56 56),Z406,Z406⟩,⟨(R u91 Z1423 91),Z6908,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2621,Z3564⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z5072,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R Z1760 u66 66),Z7280,(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2795,(R Z3980 u8 8)⟩,⟨⟨(R Z776 u71 71),Z5244,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z2161,(R (R Z7752 u44 44) u108 108),Z2161,Z2161⟩,(R u121 Z2977 121),Z4292⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4672,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z5848 u56 56),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,Z2439,Z3271⟩,⟨⟨Z491,(R (R Z4867 u8 8) u36 36),Z491,Z491⟩,⟨(R u85 Z1493 85),(R (R Z6986 u30 30) u94 94),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2656,Z3615⟩,⟨⟨Z673,Z5122,Z673,Z673⟩,⟨Z1854,(R (R Z7380 u44 44) u108 108),Z1854,Z1854⟩,Z2837,(R Z4040 u8 8)⟩,⟨⟨Z809,Z5310,Z809,Z809⟩,⟨Z2214,Z7790,Z2214,Z2214⟩,(R Z3100 u123 123),Z4388⟩⟩,⟨⟨⟨Z176,(R Z4751 u8 8),Z176,Z176⟩,⟨(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152),(R (R Z6757 u44 44) u108 108),(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152)⟩,(R (R Z2487 u104 104) u108 108),Z3301⟩,⟨⟨(R u27 Z531 27),(R (R Z4900 u8 8) u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1586 91),(R (R Z7016 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2690,Z3775⟩,⟨⟨Z704,(R Z5156 u36 36),Z704,Z704⟩,⟨(R u101 Z1896 101),Z7475,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2890,Z4120⟩,⟨⟨Z825,(R Z5490 u56 56),Z825,Z825⟩,⟨(R u101 Z2316 101),Z7840,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3143 121),Z4464⟩⟩,⟨⟨⟨Z287,(R Z4777 u8 8),Z287,Z287⟩,⟨(R u91 Z1387 91),Z6843,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u82 Z2577 82),Z3337⟩,⟨⟨(R Z588 u44 44),Z4997,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1657 u88 88),(R (R Z7239 u30 30) u94 94),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u101 Z2740 101),Z3861⟩,⟨⟨Z737,Z5184,Z737,Z737⟩,⟨(R u57 Z2070 57),(R (R (R (R Z7712 u30 30) u44 44) u94 94) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4200⟩,⟨⟨(R u27 Z941 27),Z5674,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2367,Z3195,(R Z4539 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1031 82),(R Z5773 u36 36),(R u82 Z1031 82),(R u82 Z1031 82)⟩,Z2418,Z3252⟩,⟨⟨(R u65 Z441 65),(R (R Z4849 u8 8) u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1427 91),(R (R Z6921 u30 30) u94 94),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2630,Z3570⟩,⟨⟨Z651,Z5081,Z651,Z651⟩,⟨Z1765,(R (R Z7343 u30 30) u94 94),Z1765,Z1765⟩,Z2800,(R Z3996 u8 8)⟩,⟨⟨Z783,(R Z5264 u56 56),Z783,Z783⟩,⟨(R Z2165 u108 108),Z7761,(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 Z2981 121),Z4308⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4692,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z5852,Z1148,Z1148⟩,(R u40 Z2449 40),Z3280⟩,⟨⟨Z498,(R Z4876 u8 8),Z498,Z498⟩,⟨(R u27 Z1558 27),(R (R Z6994 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2676,Z3620⟩,⟨⟨Z680,Z5133,Z680,Z680⟩,⟨(R Z1867 u104 104),(R (R (R (R Z7437 u30 30) u44 44) u94 94) u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2842,Z4068⟩,⟨⟨Z813,Z5356,Z813,Z813⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7819 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3105,(R Z4408 u56 56)⟩⟩,⟨⟨⟨Z186,(R Z4759 u8 8),Z186,Z186⟩,⟨(R (R Z1330 u25 25) u30 30),Z6769,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,(R u121 Z2519 121),Z3305⟩,⟨⟨(R u91 Z548 91),Z4908,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1596 91),(R (R Z7020 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2694,Z3784⟩,⟨⟨Z712,Z5165,Z712,Z712⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7480,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R (R Z2910 u88 88) u104 104),Z4148⟩,⟨⟨Z829,Z5529,Z829,Z829⟩,Z2325,Z3155,Z4480⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4783 u8 8),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1394,Z6852,Z1394,Z1394⟩,(R u82 Z2582 82),Z3433⟩,⟨⟨Z593,(R Z5020 u36 36),Z593,Z593⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7246 u30 30) u94 94),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2753,Z3873⟩,⟨⟨Z751,(R Z5189 u56 56),Z751,Z751⟩,⟨(R u121 Z2106 121),(R (R (R (R Z7716 u30 30) u44 44) u94 94) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2949 57),Z4224⟩,⟨⟨(R u91 Z967 91),Z5699,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2376,(R Z3206 u94 94),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1077 85),(R Z5782 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,Z2429,(R Z3260 u123 123)⟩,⟨⟨(R Z455 u89 89),(R Z4857 u8 8),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1446,Z6926,Z1446,Z1446⟩,Z2639,Z3577⟩,⟨⟨Z663,Z5085,Z663,Z663⟩,⟨Z1800,(R (R Z7349 u30 30) u94 94),Z1800,Z1800⟩,Z2804,(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z793,Z5285,Z793,Z793⟩,⟨(R Z2169 u108 108),(R (R Z7778 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R (R Z3073 u44 44) u59 59),(R Z4355 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u36 36) u132 132),Z4708,(R (R (R Z163 u8 8) u36 36) u132 132),(R (R (R Z163 u8 8) u36 36) u132 132)⟩,⟨(R u85 Z1187 85),Z6715,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2464,Z3293⟩,⟨⟨(R Z507 u66 66),(R (R Z4885 u8 8) u56 56),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u27 Z1565 27),Z6998,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2681,Z3719⟩,⟨⟨Z689,Z5137,Z689,Z689⟩,⟨(R u37 Z1885 37),Z7455,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2853,(R Z4084 u36 36)⟩,⟨⟨Z817,(R Z5381 u36 36),Z817,Z817⟩,⟨(R u37 Z2285 37),(R (R Z7826 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3112 57),Z4428⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4764 u8 8) u56 56),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1356 u89 89) u94 94),Z6777,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,Z2553,Z3309⟩,⟨⟨(R u91 Z557 91),Z4930,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1606,Z7027,Z1606,Z1606⟩,Z2699,Z3792⟩,⟨⟨(R Z722 u94 94),Z5175,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u101 Z1939 101),(R (R (R (R Z7690 u30 30) u44 44) u94 94) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2926 57),Z4164⟩,⟨⟨(R u82 Z924 82),(R Z5568 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,Z2345,Z3172,Z4508⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39) u135 135),(R (R Z4795 u8 8) u56 56),(R (R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39) u135 135),(R (R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39) u135 135)⟩,⟨(R u27 Z1399 27),(R (R Z6867 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u82 Z2586 82),Z3456⟩,⟨⟨Z605,Z5049,Z605,Z605⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7256,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R (R Z2776 u38 38) u56 56) u182 182),Z3879⟩,⟨⟨Z760,Z5196,Z760,Z760⟩,⟨Z2134,(R (R Z7728 u30 30) u94 94),Z2134,Z2134⟩,(R u57 Z2953 57),(R Z4240 u56 56)⟩,⟨⟨(R u91 Z982 91),(R Z5716 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,Z2380,(R Z3210 u94 94),(R Z4568 u36 36)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4659 u56 56),Z88,Z88⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z5787 u36 36),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,Z2433,Z3265⟩,⟨⟨Z475,(R (R Z4863 u8 8) u36 36),Z475,Z475⟩,⟨(R (R Z1473 u21 21) u25 25),Z6943,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,(R Z2646 u123 123),Z3593⟩,⟨⟨(R Z669 u69 69),(R Z5111 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1815,Z7360,Z1815,Z1815⟩,(R (R (R Z2829 u39 39) u56 56) u183 183),(R Z4028 u8 8)⟩,⟨⟨Z805,Z5300,Z805,Z805⟩,⟨(R (R Z2194 u44 44) u59 59),Z7783,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R (R Z3077 u44 44) u59 59),Z4368⟩⟩,⟨⟨⟨Z172,Z4724,Z172,Z172⟩,⟨(R u24 Z1203 24),Z6726,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R (R Z2482 u104 104) u108 108),Z3297⟩,⟨⟨Z512,(R (R Z4890 u8 8) u56 56),Z512,Z512⟩,⟨(R u27 Z1572 27),Z7004,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2686,Z3758⟩,⟨⟨Z698,(R Z5152 u36 36),Z698,Z698⟩,⟨(R u101 Z1891 101),(R (R Z7470 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2857,Z4104⟩,⟨⟨Z821,(R (R Z5469 u36 36) u56 56),Z821,Z821⟩,⟨(R u101 Z2307 101),Z7835,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3136 121),Z4448⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134),(R Z4768 u8 8),(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6833 u30 30) u94 94),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2570,Z3313⟩,⟨⟨Z567,Z4986,Z567,Z567⟩,⟨Z1651,Z7182,Z1651,Z1651⟩,(R u101 Z2732 101),Z3837⟩,⟨⟨Z728,(R Z5179 u56 56),Z728,Z728⟩,⟨(R u101 Z1995 101),(R (R (R (R Z7698 u30 30) u44 44) u94 94) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2933 121),Z4184⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5596,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,(R (R Z2353 u38 38) u174 174),(R Z3183 u30 30),Z4524⟩⟩,⟨⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),(R (R Z4816 u8 8) u36 36),(R (R (R Z402 u71 71) u88 88) u104 104),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨(R u27 Z1403 27),Z6875,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2595,Z3486⟩,⟨⟨(R Z615 u108 108),Z5067,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u162 162),(R (R Z7273 u44 44) u108 108),(R (R (R Z1734 u36 36) u38 38) u162 162),(R (R (R Z1734 u36 36) u38 38) u162 162)⟩,Z2791,Z3883⟩,⟨⟨(R Z772 u71 71),(R Z5231 u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z2148,Z7740,Z2148,Z2148⟩,(R u121 Z2973 121),Z4260⟩,⟨⟨(R u24 Z1006 24),Z5737,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z2389,(R Z3233 u59 59),(R Z4584 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21909 ok21909)
