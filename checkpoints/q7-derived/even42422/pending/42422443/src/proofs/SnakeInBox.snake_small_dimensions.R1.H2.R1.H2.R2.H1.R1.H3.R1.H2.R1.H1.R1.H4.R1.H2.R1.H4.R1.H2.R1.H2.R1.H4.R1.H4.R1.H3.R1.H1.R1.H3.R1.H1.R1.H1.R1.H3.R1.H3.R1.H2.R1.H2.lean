import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s28648 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3408231) (lf 286727) (lf 286727)) (node (lf 1071953480082833550) (lf 9150548914451132366872) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510223433) (lf 135799618699284) (lf 6510223433) (lf 6510223433)) (node (lf 141303419363565) (lf 8560027928508030550048) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161240211) (lf 117660831105052) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 131956428505116) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 135805658841156) (lf 14967070875) (lf 14967070875)) (node (lf 141303956185273) (lf 103365904662576) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6241624093) (lf 1116999921649516590) (lf 6241624093) (lf 6241624093)) (node (lf 8523358271) (lf 1080962878292787246) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490653) (lf 129751902421006) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106334) (lf 990895278289092668) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15369281699) (lf 1035944475614822484) (lf 15369281699) (lf 15369281699)) (node (lf 7896134315035445444742) (lf 1080981571735568456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016103) (lf 9932668948) (lf 16712016103) (lf 16712016103)) (lf 3227941))) (node (node (node (lf 565253) (lf 3408249) (lf 565253) (lf 565253)) (node (lf 12953460909) (lf 1135001672419213340) (lf 12953460909) (lf 12953460909)) (node (lf 134155184283858) (lf 98417028759584) (lf 134155184283858) (lf 134155184283858)) (node (lf 111830139851395718072385586) (lf 8707655924293503942688) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 116560313385109) (lf 878300893987373086) (lf 116560313385109) (lf 116560313385109)) (node (lf 138001394393243) (lf 1080962877219045406) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218715) (lf 5682263785514463297550) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816699) (lf 140750105870396) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326799) (lf 1116999922052169780) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325151) (lf 8264979113515059462196) (lf 17114325151) (lf 17114325151)) (node (lf 59930162520133) (lf 9445579720543152078862) (lf 59930162520133) (lf 59930162520133)) (node (lf 14167680481138641207360) (lf 1071978764487606340) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1368229) (lf 131956428857440) (lf 1368229) (lf 1368229)) (node (lf 15570903238) (lf 8412724220483030745172) (lf 15570903238) (lf 15570903238)) (node (lf 15906726115) (lf 8117459186528457113620) (lf 15906726115) (lf 15906726115)) (lf 3506487))) (node (node (node (lf 1646745) (lf 107212584484888) (lf 1646745) (lf 1646745)) (node (lf 103916265447573) (lf 864793387331960860) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 12013928496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 8781641058972081029152) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598996) (lf 837764098019508268) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860077) (lf 9297996777246626889772) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424395685918) (lf 693632412504244238) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224768189) (lf 129757136912476) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 4362346527) (lf 1144021520219095098) (lf 4362346527) (lf 4362346527)) (node (lf 141300197744801) (lf 1080980471284400186) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099008067021611234) (lf 8191345238716696985614) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224555201) (lf 1071978764487606352) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 3288703013) (lf 1144039659006836836) (lf 3288703013) (lf 3288703013)) (node (lf 1794243) (lf 9298185957018279116896) (lf 1794243) (lf 1794243)) (node (lf 132507057823949) (lf 8707583863400931000346) (lf 132507057823949) (lf 132507057823949)) (lf 3260741))) (node (node (node (lf 401423) (lf 1135014318682636312) (lf 401423) (lf 401423)) (node (lf 1515671) (lf 1008916274136809500) (lf 1515671) (lf 1515671)) (node (lf 8120967241) (lf 98418102501424) (lf 8120967241) (lf 8120967241)) (node (lf 16980549813) (lf 792723699739787300) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983751221386) (lf 1135014320024813612) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100906021045) (lf 8265105209906579554348) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051153) (lf 738668408778031118) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345000124) (lf 8560181059691454447664) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123158188531870) (lf 1144021520621748288) (lf 123158188531870) (lf 123158188531870)) (node (lf 581699) (lf 9298167925027583557696) (lf 581699) (lf 581699)) (node (lf 9076843046387410583718) (lf 8117261028144852451348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195149)) (node (node (lf 129754989961380) (lf 1144052853146370172) (lf 129754989961380) (lf 129754989961380)) (node (lf 15906611405) (lf 1144050660901109880) (lf 15906611405) (lf 15906611405)) (node (lf 69826438324327) (lf 8560136011600552755226) (lf 69826438324327) (lf 69826438324327)) (lf 3211609)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 1008893184392282140) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1112518860265586708) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363505) (lf 103364830920736) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 46731190542357) (lf 125357412614172) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 131956696973340) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 120958292295760) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 120958090969136) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52229017165851) (lf 837768496066019380) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228243487) (lf 9371810776238875213870) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 7305703364793423233038) (lf 140752589668572) (lf 140752589668572)) (node (lf 9408965512754617893054) (lf 1044943972181000260) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229502117) (lf 1135023667417153620) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 9150593976835685220424) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 792714903646765076) (lf 16175145189) (lf 16175145189)) (lf 3440943))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 1080969475564880044) (lf 1008901980485435420) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1098999269653364884) (lf 1112516662047604768) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007251) (lf 8560136014899087638560) (lf 2007251) (lf 2007251))) (node (node (lf 5838725143) (lf 954870333990141982) (lf 5838725143) (lf 5838725143)) (node (lf 9224227824150620029082) (lf 1135039058096914462) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197329612) (lf 6493920524759159963662) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 2072701) (lf 14898937924) (lf 2072701) (lf 2072701))) (node (node (lf 122606218043535) (lf 878307492936286266) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862469153) (lf 1080969475765305396) (lf 70922862469153) (lf 70922862469153)) (node (lf 64328745918533) (lf 999877188910612494) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304359002305) (lf 990900775847329862) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12416589989) (lf 1135030260728823904) (lf 12416589989) (lf 12416589989)) (node (lf 876611) (lf 9298194957620464107604) (lf 876611) (lf 876611)) (node (lf 68726792478821) (lf 1044916484390387732) (lf 68726792478821) (lf 68726792478821)) (lf 3440955))) (node (node (node (lf 368669) (lf 878300893584719896) (lf 368669) (lf 368669)) (node (lf 134702859460757) (lf 1026922976333217820) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167513) (lf 13289021510) (lf 5839167513) (lf 5839167513)) (node (lf 8121131061) (lf 96768029491236) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780629) (lf 954857688331354156) (lf 10805780629) (lf 10805780629)) (node (lf 68723839311925) (lf 9298023798844391161900) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862815) (lf 87970459942926) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719085) (lf 140753461313646) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346525) (lf 1008911878976176192) (lf 4362346525) (lf 4362346525)) (node (lf 141300197728433) (lf 1135039059975962682) (lf 141300197728433) (lf 141300197728433)) (node (lf 1099008066820260004) (lf 8560289127390813863950) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482770506747171700960) (lf 1153049056546455632) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 4094009381) (lf 1135033563021803622) (lf 4094009381) (lf 4094009381)) (node (lf 1925259) (lf 1144046261780856928) (lf 1925259) (lf 1925259)) (node (lf 132507057627309) (lf 103364428267546) (lf 132507057627309) (lf 132507057627309)) (lf 3227975))) (node (node (node (lf 5436219407) (lf 107213926793244) (lf 5436219407) (lf 5436219407)) (node (lf 1466519) (lf 1117002666804314140) (lf 1466519) (lf 1466519)) (node (lf 12691792315561036808216) (lf 1112516663121346608) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 9298276040562678857908) (lf 8781442902787499622436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1946378261) (lf 864786795295408174) (lf 1946378261) (lf 1946378261)) (node (lf 139101174472877) (lf 9298167914032467279916) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838175) (lf 8560027918612425900046) (lf 8657838175) (lf 8657838175)) (node (lf 2089087) (lf 1044931877553176624) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 1026930675532202056) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 1080990367291850816) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 720657308803399700) (lf 66527500755045) (lf 66527500755045)) (lf 3326221)) (node (node (lf 61026184060943) (lf 1008889885857382424) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989319) (lf 806241099852414990) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 990876586591518746) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3277149)))) (node (node (node (node (lf 1335435) (lf 3342701) (lf 1335435) (lf 1335435)) (node (lf 4362477613) (lf 837764092583575580) (lf 4362477613) (lf 4362477613)) (node (lf 8043744303020015894674) (lf 135800021352474) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419314353) (lf 122056528871456) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 83418980840616371454885892) (lf 136348770959388) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711688377) (lf 138554572242972) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 127555362160720) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 130853695766576) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550765582) (lf 900827139937992756) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953575599) (lf 9298113871936450363438) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652128) (lf 8560081961807954444302) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023841345) (lf 127550328799300) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1368227) (lf 1035945575126450262) (lf 1368227) (lf 1368227)) (node (lf 5436416071) (lf 9371972920119112007752) (lf 5436416071) (lf 5436416071)) (node (lf 16712081641) (lf 8781442893991406600212) (lf 16712081641) (lf 16712081641)) (lf 3424565))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 1532083) (lf 1144009971319816220) (lf 1532083) (lf 1532083)) (node (lf 52232641470535) (lf 1112485875990003748) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023635) (lf 1062937480237973536) (lf 2023635) (lf 2023635))) (node (node (lf 14429659287) (lf 1026927928028200990) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026805) (lf 7084360466799689891884) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232471756) (lf 8117234003248553295886) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 70926889361469) (lf 17180917828) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8191210140627843104918) (lf 1008913531397734458) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96718788228421268288176160) (lf 9371909858729212428340) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 107598382910851810972958756) (lf 1152999578522910734) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 141304358904033) (lf 1153030364848586822) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15637880997) (lf 1035953267949748324) (lf 15637880997) (lf 15637880997)) (node (lf 1679555) (lf 9298276022413756923988) (lf 1679555) (lf 1679555)) (node (lf 13429788191944845590604) (lf 8707854076080038838292) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3375425))) (node (node (node (lf 3154370575) (lf 954870333587488792) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424759956) (lf 1144016568389681180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120885321) (lf 15570722920) (lf 8120885321) (lf 8120885321)) (node (lf 7852564533) (lf 11006509092) (lf 7852564533) (lf 7852564533))) (node (node (lf 828750302635278484) (lf 1008913530458210348) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33538661785629) (lf 8412616112101741101100) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161194702) (lf 720654011073822734) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224653501) (lf 990888681219326000) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6510092321) (lf 1035935129564659776) (lf 6510092321) (lf 6510092321)) (node (lf 141300197630113) (lf 8412616123096857378880) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118798886) (lf 9445804900524521013262) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 9482770504547611443392)) (node (node (lf 103915728511141) (lf 138554572365948) (lf 103915728511141) (lf 103915728511141)) (node (lf 7315529805) (lf 1080990369707769956) (lf 7315529805) (lf 7315529805)) (node (lf 139104127393965) (lf 792718201376342042) (lf 139104127393965) (lf 139104127393965)) (lf 3244363))) (node (node (node (lf 5436219425) (lf 102263909990428) (lf 5436219425) (lf 5436219425)) (node (lf 1368215) (lf 1026937269984591900) (lf 1368215) (lf 1368215)) (node (lf 8255168603) (lf 1112510066856788028) (lf 8255168603) (lf 8255168603)) (node (lf 974935) (lf 8560181053094384680996) (lf 974935) (lf 974935))) (node (node (lf 6241361947) (lf 963877534318641198) (lf 6241361947) (lf 6241361947)) (node (lf 1135012671898730676) (lf 9150611975841031946284) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6510321745) (lf 96766553096206) (lf 6510321745) (lf 6510321745)) (node (lf 115457101795695841518534718) (lf 8191345257408394657840) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 131954818703432) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 9298276011418640646208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1621353597059760200) (lf 90169885884436) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3162395)) (node (node (lf 131403519221927) (lf 8412580072309605793816) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989263) (lf 135799216144398) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735759) (lf 1153006175592775706) (lf 140203907735759) (lf 140203907735759)) (lf 3277151)))) (node (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 132503030849709) (lf 1008900880973791260) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704818709) (lf 1112511164086730778) (lf 5704818709) (lf 5704818709)) (node (lf 1153054011731837104) (lf 792721499911225376) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 98966248267922) (lf 139651063988252) (lf 98966248267922) (lf 98966248267922)) (node (lf 11585104751533025091634) (lf 1144052852273938460) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105181121531399715726917660) (lf 140749501890640) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980599003) (lf 122058407919676) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606352326811) (lf 1008913530995081268) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325087) (lf 1080990366083891246) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 846754799835119630) (lf 15772475619) (lf 15772475619)) (node (lf 70926889590881) (lf 1044956066809086020) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11745419427) (lf 1144031966183538774) (lf 11745419427) (lf 11745419427)) (node (lf 57729796874309) (lf 1144046260170244168) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 990873288056537108) (lf 1925227) (lf 1925227)) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 33538661720085) (lf 963869282075574300) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951430) (lf 90167940087844) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859795) (lf 1071944679627030560) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 1135014319085289502) (lf 14429708439) (lf 14429708439)) (node (lf 33539064504365) (lf 9297969755648862617644) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701855) (lf 6051225688587089690638) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852565098911132447113276) (lf 15570108496) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1318945) (lf 131954483085370) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 1144046258828066868) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307497681061) (lf 1044913185855504398) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751841) (lf 1062970465587003472) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1908921) (lf 1117018061242564708) (lf 1908921) (lf 1908921)) (node (lf 1695939) (lf 9298167937122211463254) (lf 1695939) (lf 1695939)) (node (lf 13429788191944442740780) (lf 6936696432321592819738) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3547567))) (node (node (node (lf 927837190347636870) (lf 1026904287253135384) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93696104730989123072213014) (lf 1116998268757737500) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967253) (lf 16577839214) (lf 8120967253) (lf 8120967253)) (node (lf 16712114389) (lf 130852890460196) (lf 16712114389) (lf 16712114389))) (node (node (lf 120407194820755) (lf 131954482970668) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557187765) (lf 8265096202707324796972) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918370892693662) (lf 9445453619753585475598) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664395965) (lf 1071953475719954480) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123708011454617) (lf 1116999922857476160) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595480224) (lf 1080980471687053376) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526599) (lf 6936669407425293664276) (lf 131407143526599) (lf 131407143526599)) (lf 3514795)) (node (node (lf 103365905588388) (lf 1135043454868357240) (lf 103365905588388) (lf 103365905588388)) (node (lf 630853) (lf 1117024664419237990) (lf 630853) (lf 630853)) (node (lf 9298240007368015970476) (lf 8191147086930162090010) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3211601))) (node (node (node (lf 10403094675) (lf 109960491499548) (lf 10403094675) (lf 10403094675)) (node (lf 4362543157) (lf 1135023662652096540) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 135804584968260) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 1071946878650286116) (lf 2023639) (lf 2023639))) (node (node (lf 6241394717) (lf 1026927929101942830) (lf 6241394717) (lf 6241394717)) (node (lf 1564735) (lf 9298276000423524368428) (lf 1564735) (lf 1564735)) (node (lf 70925010313249) (lf 9530114062) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358756543) (lf 8781650074967428808752) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274414894044026257412) (lf 963886881576763476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 1080980472223924296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257893) (lf 738671708118220820) (lf 15638257893) (lf 15638257893)) (lf 3490077)) (node (node (lf 131403384938639) (lf 7896161310237346398232) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845519) (lf 806234503185203220) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 7305649331493499338784) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424613))))) (node (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (node (lf 1071961176731410574) (lf 9150593950447406153752) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12396644407632502292552) (lf 98416223453204) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507192107185) (lf 8707601881097975398432) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 123154631229468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 1117015860944044060) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 108863664291910) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284712) (lf 11811717168) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85837127663781805736280084) (lf 1135002772938129454) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341807) (lf 8264979110216524578862) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212065) (lf 130851414065166) (lf 123710025212065) (lf 123710025212065)) (node (lf 9445881521099734106302) (lf 1044938474622844988) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12148121765) (lf 131955624009812) (lf 12148121765) (lf 12148121765)) (node (lf 8486430125394151096454) (lf 9150548940839411433544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 9932767252) (lf 15638257865) (lf 15638257865)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 16174686381) (lf 1144008871808172060) (lf 16174686381) (lf 16174686381)) (node (lf 120960574963860) (lf 135800424103968) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023669) (lf 8781442900588476366880) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 878304192522305566) (lf 1237015) (lf 1237015)) (node (lf 138001528610971) (lf 8486403080700132130846) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103322218709) (lf 5903624714399380570126) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 13288128580) (lf 16846250171) (lf 16846250171))) (node (node (lf 122608365609119) (lf 1135014320561684532) (lf 122608365609119) (lf 122608365609119)) (node (lf 1581121) (lf 1080966177230372916) (lf 1581121) (lf 1581121)) (node (lf 59930430971973) (lf 891790796243107854) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304359002361) (lf 1071984262045827140) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15637733541) (lf 131956429316192) (lf 15637733541) (lf 15637733541)) (node (lf 647245) (lf 9150593983432754987092) (lf 647245) (lf 647245)) (node (lf 16846266603) (lf 8560181044298291658772) (lf 16846266603) (lf 16846266603)) (lf 3522871))) (node (node (node (lf 13423018118) (lf 878288798956634136) (lf 13423018118) (lf 13423018118)) (node (lf 101716973625493) (lf 900822184887795740) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510272597) (lf 16577331248) (lf 6510272597) (lf 6510272597)) (node (lf 8389599349) (lf 9445723845626832846880) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929301) (lf 878304193461829676) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723570860061) (lf 8265006130714777223212) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025195735) (lf 693632413309550606) (lf 123710025195735) (lf 123710025195735)) (node (lf 139105067180253) (lf 130856782774366) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6509830175) (lf 900827140743299136) (lf 6509830175) (lf 6509830175)) (node (lf 106115557171361) (lf 1080987068354265146) (lf 106115557171361) (lf 106115557171361)) (node (lf 9003074085041039229092) (lf 8560280120191559106574) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141303956250817) (lf 1153043558988234832) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 59926672416805) (lf 1144039662764933220) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925315) (lf 1080990369439334496) (lf 1925315) (lf 1925315)) (node (lf 132507057823917) (lf 6493992588950267789338) (lf 132507057823917) (lf 132507057823917)) (lf 3293509))) (node (node (node (lf 663567) (lf 1144021517937393688) (lf 663567) (lf 663567)) (node (lf 2023609) (lf 1026930672914726940) (lf 2023609) (lf 2023609)) (node (lf 6510157849) (lf 135801497845808) (lf 6510157849) (lf 6510157849)) (node (lf 16443547861) (lf 8117360116132747804708) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618172539877081226) (lf 1144021519279570988) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100906021037) (lf 8412679162496524402732) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010329693) (lf 738668409583337486) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513899808129212) (lf 8781541988576371720240) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1008911880453079192) (lf 954873085252239432) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630403) (lf 9371954901322555981888) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 8559982885914686996500) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244301)) (node (node (lf 1062952877965025444) (lf 1144052856904466556) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465223) (lf 1144052859924365436) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 84667764604954) (lf 69826438291503) (lf 69826438291503)) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 35737416622125) (lf 1144001175226662940) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 16577151002) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347177) (lf 10737975328) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46732801155093) (lf 126456924258332) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 1135032458745249820) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057755) (lf 135804450734160) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315186360) (lf 122057602613296) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 52228882915343) (lf 878304193998700596) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 8265042160611307880494) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095008) (lf 792711605111881742) (lf 123709958095008) (lf 123709958095008)) (node (lf 2105473) (lf 1153030364848504900) (lf 2105473) (lf 2105473))) (node (node (lf 1026919682631049378) (lf 1144030866671910996) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453701) (lf 9298167929425630068808) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016101) (lf 8117360107336654782484) (lf 16712016101) (lf 16712016101)) (lf 3178801))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 434227) (lf 1026916379263352860) (lf 434227) (lf 434227)) (node (lf 134155184283796) (lf 12013830180) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007219) (lf 87966299488288) (lf 2007219) (lf 2007219))) (node (node (lf 10268893331) (lf 963877533244899358) (lf 10268893331) (lf 10268893331)) (node (lf 1126003273486450842) (lf 1080959579623637036) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232520916) (lf 6936642382528994508814) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889607277) (lf 15570108484) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 122608365592719) (lf 900827140340645946) (lf 122608365592719) (lf 122608365592719)) (node (lf 96716463925156082222497824) (lf 9298023803242437673012) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 59930162274341) (lf 1044913185855406094) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358969585) (lf 999907975236288582) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1450149) (lf 1135030264486920288) (lf 1450149) (lf 1450149)) (node (lf 876635) (lf 1117024663211278420) (lf 876635) (lf 876635)) (node (lf 59930565189677) (lf 1071938082557263892) (lf 59930565189677) (lf 59930565189677)) (lf 3506491))) (node (node (node (lf 1207006484530167812) (lf 878304192119652376) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 134702322458773) (lf 131953878056988) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272585) (lf 1466448) (lf 6510272585) (lf 6510272585)) (node (lf 8389566565) (lf 103365099356196) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715631349909) (lf 954870334929666092) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738221912093) (lf 9371810775139363586092) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699612375) (lf 6493974567954688507918) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719069) (lf 846773491532791856) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830173) (lf 1008913531800387648) (lf 6509830173) (lf 6509830173)) (node (lf 141300197728417) (lf 1144046259230720058) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099008067021611172) (lf 8781650056275731136526) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 9482770506747171700928) (lf 1153052355081388112) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 59927477723173) (lf 1144040762276560998) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634058124478226382986) (lf 9298276029010826690656) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127590605) (lf 10335322138) (lf 139104127590605) (lf 139104127590605)) (lf 3293511))) (node (node (node (lf 401441) (lf 107214061027356) (lf 401441) (lf 401441)) (node (lf 1564839) (lf 1135017065582231580) (lf 1564839) (lf 1564839)) (node (lf 6376104027) (lf 1112519961656279088) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 846766894463025188) (lf 991351) (lf 991351))) (node (node (lf 33537051025429) (lf 878307492130979886) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100905971885) (lf 9371954890327439704108) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010329681) (lf 8707601871202370748430) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023726687) (lf 1062946276331094064) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15235063971) (lf 1026930679290298440) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115943860034904130) (lf 1117024661869101120) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 57731273498697) (lf 720657309608706068) (lf 57731273498697) (lf 57731273498697)) (lf 3227925)) (node (node (lf 11142112670088899641358) (lf 131951596109848) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7449731143) (lf 1112485874513608718) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735787) (lf 999883785980477466) (lf 140203907735787) (lf 140203907735787)) (lf 3342685)))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 1369129474381430828) (lf 864785690750451740) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1744981) (lf 98416626106394) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 127554087092256) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516071190675) (lf 136352529055772) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515673) (lf 139654083887132) (lf 1515673) (lf 1515673)) (node (lf 68725718556701) (lf 135805256138832) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833403) (lf 140749300564016) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357615255) (lf 954870335466537012) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575583) (lf 1080987067548958766) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 8707655914397899292686) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808609) (lf 129749620490308) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1433767) (lf 131955758227542) (lf 1433767) (lf 1433767)) (node (lf 57729796874311) (lf 1080990367828721736) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145161) (lf 846758098370002964) (lf 16175145161) (lf 16175145161)) (lf 3473717))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 1466531) (lf 837768490630152220) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 1112497970618089508) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056419) (lf 990879885126402080) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 1035935127282958366) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026797) (lf 7379508371979579588652) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 8191020979543525720078) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 13288210502) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8191210140627843104910) (lf 1026922978950807610) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788228421268019740704) (lf 1080987067951611956) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 107598678058756990325784612) (lf 891790796914212878) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 141304358904001) (lf 8781650087062056714310) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1908901) (lf 1035953271707844708) (lf 1908901) (lf 1908901)) (node (lf 1794253) (lf 9372081013107238862932) (lf 1794253) (lf 1794253)) (node (lf 13429788191944845590572) (lf 9445723839029763080212) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408193))) (node (node (node (lf 113811198697607) (lf 963877532842246168) (lf 113811198697607) (lf 113811198697607)) (node (lf 9002839869819446395028) (lf 900825483422728220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839069209) (lf 16577790056) (lf 5839069209) (lf 5839069209)) (node (lf 7852433461) (lf 120957285662756) (lf 7852433461) (lf 7852433461))) (node (node (lf 32437673631771) (lf 1026915282369413164) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810925) (lf 1080973873275011116) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265145767599913156766) (lf 8117288046444081840142) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224522429) (lf 999895880608284720) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 106113677910169) (lf 131954281373760) (lf 106113677910169) (lf 106113677910169)) (node (lf 7121298999747529801888) (lf 8486403099391829803072) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407277777123) (lf 5903651739295679725588) (lf 131407277777123) (lf 131407277777123)) (lf 9482761497348356702400)) (node (node (lf 130304007577765) (lf 138554572824700) (lf 130304007577765) (lf 130304007577765)) (node (lf 663629) (lf 1117024664285020260) (lf 663629) (lf 663629)) (node (lf 9298240007368016167116) (lf 7305703371390492999706) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3260747))) (node (node (node (lf 1204243) (lf 107214866432028) (lf 1204243) (lf 1204243)) (node (lf 2023591) (lf 1035944469373550620) (lf 2023591) (lf 2023591)) (node (lf 6376087579) (lf 135802974158916) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 990882084149657636) (lf 2040055) (lf 2040055))) (node (node (lf 51131384569883) (lf 1008901983371526190) (lf 51131384569883) (lf 51131384569883)) (node (lf 1135012671898730668) (lf 9150620983040286703660) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 8657838173) (lf 103363622961166) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985967) (lf 8560280138883256778800) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 29140078338083) (lf 1117002671837872200) (lf 29140078338083) (lf 29140078338083)) (node (lf 1630279) (lf 7896161336625625464904) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 6493992585651732906004) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195163)) (node (node (lf 105015240155279) (lf 7896107267041817853976) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972615) (lf 1112510063769780238) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 90170691190816) (lf 140203907735727) (lf 140203907735727)) (lf 3318163)))) (node (node (node (node (lf 873787397950750854) (lf 3391859) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 12953460911) (lf 1026915279751708700) (lf 12953460911) (lf 12953460911)) (node (lf 51132995510293) (lf 12013797408) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153054011731804336) (lf 792721500716531744) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 116558434312338) (lf 774706006654812190) (lf 116558434312338) (lf 116558434312338)) (node (lf 94905178124558541550665754) (lf 7895981169550786134046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105181121517887267174711324) (lf 140754065293392) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980598971) (lf 127555966140476) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357582479) (lf 1026919680415924276) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325179) (lf 1135039059170656302) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 7305757407988951777294) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590849) (lf 1062970465587003460) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15503515811) (lf 1026943869671735392) (lf 15503515811) (lf 15503515811)) (node (lf 7047028805) (lf 8265105231896812109908) (lf 7047028805) (lf 7047028805)) (node (lf 7449976939) (lf 999880487445495828) (lf 7449976939) (lf 7449976939)) (lf 3408183))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 131953475354652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 135800692539428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859763) (lf 1153009474127659040) (lf 1859763) (lf 1859763))) (node (node (lf 14429642887) (lf 1144021518340046878) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 7084387488397454164012) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364418591) (lf 84671925010446) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792886373586534460) (lf 15838576720) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 18144022470681) (lf 1116999922454822970) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197744829) (lf 8265006138411358617658) (lf 141300197744829) (lf 141300197744829)) (node (lf 134706081112293) (lf 1062927584633421838) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224751809) (lf 1071977664975962192) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1044936280432230564) (lf 1117018065000661092) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1794255) (lf 1080990368768245846) (lf 1794255) (lf 1794255)) (node (lf 139104396091627) (lf 720660607338283034) (lf 139104396091627) (lf 139104396091627)) (lf 3178821))) (node (node (node (lf 927837191354310794) (lf 1035935126880305176) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1515699) (lf 1135012667535654940) (lf 1515699) (lf 1515699)) (node (lf 6510256153) (lf 98418102403120) (lf 6510256153) (lf 6510256153)) (node (lf 16712114357) (lf 140748495257636) (lf 16712114357) (lf 16712114357))) (node (node (lf 837756402512576650) (lf 1116987274916986924) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115557187757) (lf 8412670155297269645356) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371950412022486253726) (lf 90169483231246) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104127525053) (lf 891809488611885104) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105563922088088) (lf 1135012668542779456) (lf 105563922088088) (lf 105563922088088)) (node (lf 9445602264933327044768) (lf 9298113881832055013440) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 693635711039127572) (lf 131407143297191) (lf 131407143297191)) (lf 3547567)) (node (node (lf 1062952877965025444) (lf 1135043458626453624) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7315628109) (lf 1135039062928752742) (lf 7315628109) (lf 7315628109)) (node (lf 9298226494919463764140) (lf 8781442897289941483546) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3244369))) (node (node (node (lf 14161191059) (lf 109964249595932) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 1008923970718318620) (lf 3825639449) (lf 3825639449)) (node (lf 14832853147) (lf 135805256138820) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 1153011673150914596) (lf 2039929) (lf 2039929))) (node (node (lf 4093878293) (lf 1035935128356700206) (lf 4093878293) (lf 4093878293)) (node (lf 4362592315) (lf 9372062976718496792620) (lf 4362592315) (lf 4362592315)) (node (lf 8657838161) (lf 120955809267726) (lf 8657838161) (lf 8657838161)) (node (lf 140204578824415) (lf 8781695110963702595632) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10773348927599370608644) (lf 1008922874092453972) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 98531217785703672605851654) (lf 9150539933640156676168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 8117306064141126238228) (lf 136905372803303) (lf 136905372803303)) (lf 3359007)) (node (node (lf 131404458745999) (lf 8265096191712208519192) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972559) (lf 1112479277846396948) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762365821102) (lf 738678305187987488) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3457381))))) (node (node (node (node (node (lf 548899) (lf 3457383) (lf 548899) (lf 548899)) (node (lf 8781505959783715618958) (lf 954849988058529820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 135799618797588) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 8781388857392947822624) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 123158389325852) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 1135030259721961500) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 135802974240838) (lf 16846119067) (lf 16846119067)) (node (lf 9445854497302812360888) (lf 108863462883376) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302559) (lf 1135014320159031342) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 1080969475362652206) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490593) (lf 140747018862606) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881521099733975230) (lf 1153024867290349628) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15369347237) (lf 1117009268907638868) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 8412724213885960978504) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 792714902841458708) (lf 136905372803301) (lf 136905372803301)) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 132504104607917) (lf 810743593928343580) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364884) (lf 1112510064977739808) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056437) (lf 846764695439769632) (lf 2056437) (lf 2056437))) (node (node (lf 2080579607) (lf 878307491057238046) (lf 2080579607) (lf 2080579607)) (node (lf 855787295844221082) (lf 1080987066475216926) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103322218701) (lf 6051198666989325418510) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846119099) (lf 655428) (lf 16846119099) (lf 16846119099))) (node (node (lf 87421577519247) (lf 1144021519816441908) (lf 87421577519247) (lf 87421577519247)) (node (lf 70922862567473) (lf 9297996781644673400884) (lf 70922862567473) (lf 70922862567473)) (node (lf 59930430971941) (lf 78070694838286) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304359002353) (lf 1153049056546455620) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1450151) (lf 1117015862219309152) (lf 1450151) (lf 1450151)) (node (lf 876621) (lf 9298185950421209350228) (lf 876621) (lf 876621)) (node (lf 16846282987) (lf 990873288056635412) (lf 16846282987) (lf 16846282987)) (lf 3359035))) (node (node (node (lf 1171595) (lf 878296495538143256) (lf 1171595) (lf 1171595)) (node (lf 103915996881045) (lf 954865381221548060) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167561) (lf 1466436) (lf 5839167561) (lf 5839167561)) (node (lf 8121131109) (lf 9445732852826087604256) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893333) (lf 878307491996762156) (lf 10268893333) (lf 10268893333)) (node (lf 35738221977645) (lf 1080969475228434476) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862871) (lf 8117261024846317568014) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 129757942218856) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2214830105) (lf 954870336271843392) (lf 2214830105) (lf 2214830105)) (node (lf 141300197728441) (lf 9298167921729048674362) (lf 141300197728441) (lf 141300197728441)) (node (lf 1062977070778040484) (lf 8781641049076476379150) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 141303956119745) (lf 1062977062656868432) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 4094042157) (lf 131956831969382) (lf 4094042157) (lf 4094042157)) (node (lf 1925339) (lf 1117024664016584800) (lf 1925339) (lf 1925339)) (node (lf 139104396091597) (lf 738675006653104154) (lf 139104396091597) (lf 139104396091597)) (lf 3342661))) (node (node (node (lf 3288604687) (lf 107212987154460) (lf 3288604687) (lf 3288604687)) (node (lf 1564851) (lf 1035937872303685660) (lf 1564851) (lf 1564851)) (node (lf 8120967193) (lf 1112510066051481648) (lf 8120967193) (lf 8120967193)) (node (lf 16443547829) (lf 8191147092427720228900) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214830107) (lf 878300895061114926) (lf 2214830107) (lf 2214830107)) (node (lf 106115557138605) (lf 9371909854331165917228) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690051105) (lf 8117306060842591354894) (lf 53332690051105) (lf 53332690051105)) (node (lf 9335178535360133824700) (lf 990888681219424304) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 123158188531864) (lf 963880284506996808) (lf 123158188531864) (lf 123158188531864)) (node (lf 1728707) (lf 1080989267780206656) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 9445426601454356086804) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260685)) (node (node (lf 1433647) (lf 810731499300290584) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 12013649934) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 990876586591420442) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3195229)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (node (lf 3288719405) (lf 783720896249823260) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 1112492472388780058) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 108862389141536) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46732801187861) (lf 16107266076) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581241) (lf 1144039658134208540) (lf 1581241) (lf 1581241)) (node (lf 68725987057749) (lf 122057803939920) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 127555160834096) (lf 2056315) (lf 2056315))) (node (node (lf 86440483642843358226989070) (lf 864790093830291508) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341855) (lf 8412616113201252728878) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564941984) (lf 8117360104038119899150) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023841401) (lf 120952453726276) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1368103) (lf 1008923977362178134) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 8486529204579442917448) (lf 4899528773) (lf 4899528773)) (node (lf 15638241481) (lf 8191147083631627206676) (lf 15638241481) (lf 15638241481)) (lf 3375413))) (node (node (node (lf 1171591) (lf 3375485) (lf 1171591) (lf 1171591)) (node (lf 483379) (lf 1116988373152940060) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 16577232932) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 990879885126303776) (lf 2056439) (lf 2056439))) (node (node (lf 10671562903) (lf 1008913529518686238) (lf 10671562903) (lf 10671562903)) (node (lf 1126004372998078618) (lf 9371729710346070769708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520908) (lf 666610814739972110) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 70926889492573) (lf 15838576708) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 7010483411371519295630) (lf 954870335869190202) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96718788228421268288241712) (lf 8265042163909842763828) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 107598678076773038304280644) (lf 1062927584633323534) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358969569) (lf 1044943972181082182) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 15637815461) (lf 1144037459983581280) (lf 15637815461) (lf 15637815461)) (node (lf 12175328519692063703106) (lf 1135039061720793172) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 68726792478765) (lf 1153002877057892372) (lf 68726792478765) (lf 68726792478765)) (lf 3522875))) (node (node (node (lf 1171471) (lf 878307490654584856) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 1116994970222805020) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120967255) (lf 2023504) (lf 8120967255) (lf 8120967255)) (node (lf 8389566549) (lf 11006410788) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393365) (lf 963864887586111532) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311917) (lf 7822320301741961707564) (lf 68723839311917) (lf 68723839311917)) (node (lf 122610245099679) (lf 6936696425724523053070) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224719037) (lf 891809487940780080) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4362346521) (lf 1026926277485690944) (lf 4362346521) (lf 4362346521)) (node (lf 106115288670369) (lf 7822320312737077985344) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 8707908115977032499214) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171569856) (lf 9445732885811436437596) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 7315234853) (lf 136355549110392) (lf 7315234853) (lf 7315234853)) (node (lf 5436448837) (lf 9372063005305799114848) (lf 5436448837) (lf 5436448837)) (node (lf 139104127590573) (lf 10335420442) (lf 139104127590573) (lf 139104127590573)) (lf 3162443))) (node (node (node (lf 663585) (lf 98965375057948) (lf 663585) (lf 663585)) (node (lf 1564823) (lf 963886874261880860) (lf 1564823) (lf 1564823)) (node (lf 6241869851) (lf 103366106054716) (lf 6241869851) (lf 6241869851)) (node (lf 1040503) (lf 90165322743844) (lf 1040503) (lf 1040503))) (node (node (lf 51129237069845) (lf 900827139535339566) (lf 51129237069845) (lf 51129237069845)) (node (lf 864795044787683500) (lf 8486529189186280128556) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 53332689952801) (lf 8781388847497343172622) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457138711704186634747966) (lf 1071953475720052784) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15235080355) (lf 1035937878545055816) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 1135039060378615872) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 8117288049742616723476) (lf 66527500755017) (lf 66527500755017)) (lf 3277077)) (node (node (lf 91277957943850287122137102) (lf 8412490000317058220056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302181903) (lf 135799216046094) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735783) (lf 1044919782925271066) (lf 140203907735783) (lf 140203907735783)) (lf 3162463)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 11879702701) (lf 900814488306286620) (lf 11879702701) (lf 11879702701)) (node (lf 6241820741) (lf 135800021450778) (lf 6241820741) (lf 6241820741)) (node (lf 9445818464107210014896) (lf 129753110380576) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117110136283283) (lf 138547794247708) (lf 117110136283283) (lf 117110136283283)) (node (lf 2039993) (lf 1135043453861691420) (lf 2039993) (lf 2039993)) (node (lf 105181121531399715726983244) (lf 129754385449040) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17114833147) (lf 12617023548) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615247) (lf 963877534721294388) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114341567) (lf 9150593962542034059310) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 8781442890692871716878) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808577) (lf 130849266335812) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1368199) (lf 1117010368419266646) (lf 1368199) (lf 1368199)) (node (lf 7047028807) (lf 1117024662405972040) (lf 7047028807) (lf 7047028807)) (node (lf 16712016073) (lf 8117414150532183326740) (lf 16712016073) (lf 16712016073)) (lf 3506485))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 1466515) (lf 864790088797028380) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 90165322604580) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 999887084515360800) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 131954482855966) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 8264952087519248678956) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701911) (lf 8559955861018387841038) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658419772) (lf 14764703824) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627843072142) (lf 1035935129162006586) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788228420168508112928) (lf 9298167918430513791028) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 107598678076773038304034852) (lf 9445624756539425865742) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304358772929) (lf 999920069864292432) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1515697) (lf 131956697292900) (lf 1515697) (lf 1515697)) (node (lf 1925325) (lf 1080987070233313366) (lf 1925325) (lf 1925325)) (node (lf 13429720636300764741676) (lf 6051252716781923729434) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3440961))) (node (node (node (lf 783713206178758790) (lf 1008889888743620632) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516153) (lf 1008911876090232860) (lf 516153) (lf 516153)) (node (lf 8120885273) (lf 16577822828) (lf 8120885273) (lf 8120885273)) (node (lf 16980582645) (lf 127554355527716) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404368998033204142098) (lf 1026927928967725100) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570810909) (lf 9150485875051465343020) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194654) (lf 8560009904213916385294) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104664527069) (lf 1044931877553078320) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123705863954585) (lf 131954483134528) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933595545776) (lf 1080973874617188416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407277777095) (lf 84672327663636) (lf 131407277777095) (lf 131407277777095)) (lf 3318163)) (node (node (lf 130304812916909) (lf 139654083993726) (lf 130304812916909) (lf 130304812916909)) (node (lf 6241755205) (lf 1135039062794535012) (lf 6241755205) (lf 6241755205)) (node (lf 9298240007368016167084) (lf 792718202181648410) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293515))) (node (node (node (lf 1812111379) (lf 105562444922908) (lf 1812111379) (lf 1812111379)) (node (lf 2023575) (lf 131955623100444) (lf 2023575) (lf 2023575)) (node (lf 14967087323) (lf 12013142084) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 999889283538616356) (lf 2089207) (lf 2089207))) (node (node (lf 2214830101) (lf 1008913530592428078) (lf 2214830101) (lf 2214830101)) (node (lf 1135011022429913260) (lf 1117024660526923820) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 70925010313297) (lf 9530015758) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358887647) (lf 8781641067768174051376) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 55528894341157) (lf 1135017070347386952) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 8265096218100487585864) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621361843598311496) (lf 6936714443421567451156) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3244315)) (node (node (lf 131404458762415) (lf 8265042148516679974936) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714439) (lf 1112511163281424398) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 6493992592248802672672) (lf 140203773452463) (lf 140203773452463)) (lf 3514795)))) (node (node (node (node (lf 172037) (lf 3252619) (lf 172037) (lf 172037)) (node (lf 16174686383) (lf 131952938418204) (lf 16174686383) (lf 16174686383)) (node (lf 121510330785941) (lf 1112485875721568288) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011597586608) (lf 8117360113933724549152) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 954862087250813074) (lf 878296495940796446) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105016045559963) (lf 8264916051025648255006) (lf 105016045559963) (lf 105016045559963)) (node (lf 105181121531399715324264476) (lf 1112518865097424988) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 17114816747) (lf 129754989428796) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606352326807) (lf 131953476067380) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819226783) (lf 1144046258425413678) (lf 12819226783) (lf 12819226783)) (node (lf 8634112179769926238370) (lf 8117414147233648443406) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889394241) (lf 1153042459476590660) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15503581351) (lf 1026943873429831776) (lf 15503581351) (lf 15503581351)) (node (lf 7047094345) (lf 1080981572540874836) (lf 7047094345) (lf 7047094345)) (node (lf 8255299691) (lf 1044916484390289428) (lf 8255299691) (lf 8255299691)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 1116991671687872540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 1112516662316040228) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1728691) (lf 8191345248612301635616) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 878297596391964716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860085) (lf 7379535393577343860780) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664186958) (lf 6493947546356924235790) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224768237) (lf 15972810832) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 2214846493) (lf 1135009370007896122) (lf 2214846493) (lf 2214846493)) (node (lf 106115691323553) (lf 1080969476167958586) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307766132901) (lf 1071934784022380558) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224686305) (lf 1153042459476590672) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1417261) (lf 1135032459752079460) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 1144046261109768278) (lf 1925327) (lf 1925327)) (node (lf 139104127639725) (lf 8117288053041151606810) (lf 139104127639725) (lf 139104127639725)) (lf 3195205))) (node (node (node (lf 7600842271574514024582) (lf 131954482806808) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564857) (lf 1144019866924613660) (lf 1564857) (lf 1564857)) (node (lf 8120868937) (lf 135801497747504) (lf 8120868937) (lf 8120868937)) (node (lf 16980549861) (lf 792723698934480932) (lf 16980549861) (lf 16980549861))) (node (node (lf 981871590588432522) (lf 1116999921515298860) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 139101174472891) (lf 9150539918246993887276) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 6493992582353198022670) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 8117459201921619902512) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123156108132504) (lf 1135014321366990912) (lf 123156108132504) (lf 123156108132504)) (node (lf 9445602263833815416992) (lf 1080987068756918336) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266394310) (lf 7305604288900155785236) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3383707)) (node (node (lf 129754184655012) (lf 1144050654123114616) (lf 129754184655012) (lf 129754184655012)) (node (lf 761933) (lf 1144046262183510118) (lf 761933) (lf 761933)) (node (lf 9298240007367613317292) (lf 846761396904886298) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3260753))) (node (node (node (lf 10403111059) (lf 116557561364508) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 1144031961552699420) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 129754385449028) (lf 14967070931) (lf 14967070931)) (node (lf 8658034793) (lf 8707854084876131860516) (lf 8658034793) (lf 8658034793))) (node (node (lf 6241361941) (lf 131954482987054) (lf 6241361941) (lf 6241361941)) (node (lf 4362592303) (lf 9372080991117006307372) (lf 4362592303) (lf 4362592303)) (node (lf 6510223393) (lf 122055320911886) (lf 6510223393) (lf 6510223393)) (node (lf 140204578824383) (lf 8781713125362212110384) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 11611185315) (lf 1008922877850550356) (lf 11611185315) (lf 11611185315)) (node (lf 127007486189767) (lf 8265105225299742343240) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145191) (lf 96766955749396) (lf 16175145191) (lf 16175145191)) (lf 3440927)) (node (node (lf 855780697969049742) (lf 9150539907251877609496) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040714383) (lf 16577101844) (lf 16040714383) (lf 16040714383)) (node (lf 9372022478413690945710) (lf 8117306070738196004896) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3539301))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1071961176664227982) (lf 963857187447488540) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698586323) (lf 1062947928283119636) (lf 14698586323) (lf 14698586323)) (node (lf 132507192074417) (lf 96767761055776) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 29139004497941) (lf 125353654517788) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515701) (lf 1144037459110920220) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029675162) (lf 1112516664597741638) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 11811815472) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18144022454287) (lf 1144021519413788718) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341883) (lf 9298023799943902789678) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474209) (lf 792711604306575374) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881518900173848766) (lf 108857020432452) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15369412773) (lf 1135023663659057236) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489704943750) (lf 1080987069293789256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 7305703368091958116372) (lf 132506789388489) (lf 132506789388489)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 16174817457) (lf 837765192095219740) (lf 16174817457) (lf 16174817457)) (node (lf 134154714497172) (lf 1112511164489383968) (lf 134154714497172) (lf 134154714497172)) (node (lf 2007267) (lf 8117414157129253093408) (lf 2007267) (lf 2007267))) (node (node (lf 5838675991) (lf 900827138461597726) (lf 5838675991) (lf 5838675991)) (node (lf 1126004373065261234) (lf 1080990365010149406) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811344076) (lf 81373390077966) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9372081034554964132026) (lf 14764703812) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014032031887) (lf 864793392365174842) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862567457) (lf 8265006135112823734324) (lf 70922862567457) (lf 70922862567457)) (node (lf 57731139018789) (lf 990869989521653774) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304359002337) (lf 1153051255569743940) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1908903) (lf 1117015865977405536) (lf 1908903) (lf 1908903)) (node (lf 876623) (lf 1080990368634028116) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 999880487445594132) (lf 1941613) (lf 1941613)) (lf 3391803))) (node (node (node (lf 1269899) (lf 878297595049787416) (lf 1269899) (lf 1269899)) (node (lf 134702859460773) (lf 1008908577555300380) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120885333) (lf 2023492) (lf 8120885333) (lf 8120885333)) (node (lf 8121131093) (lf 8707908125872637149216) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780631) (lf 900827139401121836) (lf 10805780631) (lf 10805780631)) (node (lf 35738221977629) (lf 9150449846254446313516) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025162911) (lf 8191048001141289992206) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067049149) (lf 140753058660456) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 35736342732825) (lf 963877535526600768) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557105825) (lf 1117024661466447930) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099005867797004452) (lf 9445723835731228196878) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 141303419248833) (lf 1071984262045827152) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 7315267629) (lf 1117019164512288870) (lf 7315267629) (lf 7315267629)) (node (lf 1794187) (lf 1135039062526099552) (lf 1794187) (lf 1794187)) (node (lf 139104396091565) (lf 96767358402586) (lf 139104396091565) (lf 139104396091565)) (lf 3162439))) (node (node (node (lf 5436088335) (lf 94567328481308) (lf 5436088335) (lf 5436088335)) (node (lf 1466535) (lf 131954817695772) (lf 1466535) (lf 1466535)) (node (lf 8120770585) (lf 1112511165563125808) (lf 8120770585) (lf 8120770585)) (node (lf 16443416757) (lf 8560081973902582349860) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477275) (lf 878304193596047406) (lf 33537319477275) (lf 33537319477275)) (node (lf 139101174472885) (lf 1080987067414741036) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338129) (lf 8191093037137563779086) (lf 6510338129) (lf 6510338129)) (node (lf 9445872510601273245884) (lf 999895880608383024) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1335331) (lf 1008916280780783688) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 9298185939426093072448) (lf 1859779) (lf 1859779)) (node (lf 1908841) (lf 6936696429023057936404) (lf 1908841) (lf 1908841)) (lf 3293453)) (node (node (lf 26941189316623) (lf 954846689523630104) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449747535) (lf 16577052686) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538449985582) (lf 891797393983979546) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3244381)))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 1204363) (lf 1204363)) (node (lf 4362477615) (lf 810742494416699420) (lf 4362477615) (lf 4362477615)) (node (lf 14698569875) (lf 98416626008090) (lf 14698569875) (lf 14698569875)) (node (lf 141303419347121) (lf 10738073632) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 83418980732527781374738436) (lf 16107724828) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526425) (lf 136355548954652) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 135804584968272) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523849851) (lf 129754184122416) (lf 8523849851) (lf 8523849851))) (node (node (lf 86441664369572614550798358) (lf 878307492533633076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575611) (lf 1080980470479093806) (lf 12953575611) (lf 12953575611)) (node (lf 140752589668512) (lf 8191147080333092323342) (lf 140752589668512) (lf 140752589668512)) (node (lf 70927023841377) (lf 122052099571780) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6912598055) (lf 1026938375871692886) (lf 6912598055) (lf 6912598055)) (node (lf 57729259987013) (lf 1080989268317077576) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 8560081965106489327636) (lf 136905372803273) (lf 136905372803273)) (lf 3391797))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 1482931) (lf 1135002771930857500) (lf 1482931) (lf 1482931)) (node (lf 6376054855) (lf 806241101328810020) (lf 6376054855) (lf 6376054855)) (node (lf 2023651) (lf 1044923081460056096) (lf 2023651) (lf 2023651))) (node (node (lf 10268893319) (lf 1026907585788018718) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 6862999537914772619308) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703500) (lf 666610815545278478) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 70926889492541) (lf 15972810820) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8191075032088930599054) (lf 963877535123947578) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96718788228421268288241696) (lf 1080980470881746996) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 107598678076773038304280612) (lf 1071934784022282254) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358969537) (lf 1071965570347958342) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1515685) (lf 1144037463741677664) (lf 1515685) (lf 1515685)) (node (lf 1695949) (lf 1144046260975550548) (lf 1695949) (lf 1695949)) (node (lf 68726792429613) (lf 8560280123490093989908) (lf 68726792429613) (lf 68726792429613)) (lf 3350935))) (node (node (node (lf 2080497671) (lf 900827138058944536) (lf 2080497671) (lf 2080497671)) (node (lf 9002857885867424759972) (lf 1135009369000722460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272537) (lf 16577708126) (lf 6510272537) (lf 6510272537)) (node (lf 8389566517) (lf 108862657576996) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416458905) (lf 1008900883859898412) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311901) (lf 8265042159511796252716) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699579551) (lf 720654010268516366) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653533) (lf 96762392510512) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6509830169) (lf 1026927930309902400) (lf 6509830169) (lf 6509830169)) (node (lf 141300197695649) (lf 8265042170506912530496) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616135) (lf 8781695092272004923406) (lf 61029942616135) (lf 61029942616135)) (node (lf 9482770506746634698944) (lf 8781713156148537688168) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 7315365933) (lf 136355549569144) (lf 7315365933) (lf 7315365933)) (node (lf 6241787981) (lf 9372081019704308629600) (lf 6241787981) (lf 6241787981)) (node (lf 130307497500845) (lf 130852219371546) (lf 130307497500845) (lf 130307497500845)) (lf 3195211))) (node (node (node (lf 663601) (lf 107214463729692) (lf 663601) (lf 663601)) (node (lf 2023615) (lf 1008922871206674460) (lf 2023615) (lf 2023615)) (node (lf 6376087635) (lf 135802303053884) (lf 6376087635) (lf 6376087635)) (node (lf 974951) (lf 891802891542118436) (lf 974951) (lf 974951))) (node (node (lf 4093878299) (lf 954870335063883822) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808194401697964) (lf 1080989266438029356) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329633) (lf 9445471634152094990350) (lf 70925010329633) (lf 70925010329633)) (node (lf 115457138711704186634616894) (lf 1153018270220681264) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1017911383462019235) (lf 131954818244680) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 97926681079912863791333380) (lf 1144046259633373248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 8560009907512451268628) (lf 66527500738633) (lf 66527500738633)) (lf 3490073)) (node (node (lf 97318524477583) (lf 1080966175351324696) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449862223) (lf 98415820800014) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058031) (lf 1071941381092147226) (lf 132507192058031) (lf 132507192058031)) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 106114751783085) (lf 954857684640038940) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241820693) (lf 1112510064575086618) (lf 6241820693) (lf 6241820693)) (node (lf 1085498367919587504) (lf 130852622024736) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117110136316053) (lf 138551552344092) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622809) (lf 1144050653250650140) (lf 16711622809) (lf 16711622809)) (node (lf 105180088500219139439820828) (lf 135805658841168) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599019) (lf 12617121852) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014166282395) (lf 1008905281906409524) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325103) (lf 9298167915131978907694) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 9445525677347623534606) (lf 15369789603) (lf 15369789603)) (node (lf 70927023611969) (lf 140746078945348) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1892519) (lf 1135024766928781398) (lf 1892519) (lf 1892519)) (node (lf 5436416069) (lf 1135039060915486792) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579048063176) (lf 81369229721620) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522869))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 900818886352863260) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 98417297195044) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 1044923081460154400) (lf 2056371) (lf 2056371))) (node (node (lf 10671546503) (lf 1116999920575774750) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311931) (lf 1080962878158569516) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 9445399576558056931342) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658288700) (lf 14898937936) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140077751713934) (lf 131953878720570) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421873) (lf 1135039059573309492) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307766132963) (lf 990869989521752078) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224751857) (lf 1044956066809086032) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1908913) (lf 131956697751652) (lf 1908913) (lf 1908913)) (node (lf 1679499) (lf 9150593984532266614870) (lf 1679499) (lf 1679499)) (node (lf 13429788191944845393964) (lf 87971265249306) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3522881))) (node (node (node (lf 927828394254614662) (lf 1008913529116033048) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 319511) (lf 131954280759324) (lf 319511) (lf 319511)) (node (lf 6510256201) (lf 15973376110) (lf 6510256201) (lf 6510256201)) (node (lf 16712114405) (lf 129753378816036) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404369013426366930962) (lf 1035935128222482476) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570745373) (lf 9298059827641410191404) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161129118) (lf 8707583856803861233678) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664527037) (lf 1062946276330995760) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123708011454623) (lf 1116998270033264704) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545760) (lf 9298059838636526469184) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608413863) (lf 6493947549655459119124) (lf 128108608413863) (lf 128108608413863)) (lf 3326211)) (node (node (lf 130304812884133) (lf 139654084452478) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315497029) (lf 1144046262049292388) (lf 7315497029) (lf 7315497029)) (node (lf 8855504637150434525356) (lf 8117360110635189665818) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178833))) (node (node (node (lf 10134659219) (lf 107215269134364) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361316282518) (lf 1117009263874179100) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 16576544836) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 1044925280483409956) (lf 2023655) (lf 2023655))) (node (node (lf 4093911069) (lf 1026916381881040942) (lf 4093911069) (lf 4093911069)) (node (lf 1135012671898681516) (lf 1144046258291195948) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 53332555735073) (lf 108861181181966) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358887615) (lf 8560289146082511536176) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10773348923200854310916) (lf 1144024269602144328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768226848834) (lf 8412670170690432434248) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1621361843598295112) (lf 738671707312914452) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3293467)) (node (node (lf 131403519221903) (lf 9150485864056349065240) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 1153057303823384590) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762366017742) (lf 738678304382681120) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3391845)))) (node (node (node (node (lf 303109) (lf 3375481) (lf 303109) (lf 303109)) (node (lf 132504104607919) (lf 1116987273641295900) (lf 132504104607919) (lf 132504104607919)) (node (lf 134705007206549) (lf 1112492472791433248) (lf 134705007206549) (lf 134705007206549)) (node (lf 958563) (lf 8560081971703559094304) (lf 958563) (lf 958563))) (node (node (lf 116560313360530) (lf 878297595452440606) (lf 116560313360530) (lf 116560313360530)) (node (lf 138001528627387) (lf 9371720695450234617886) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709890978005) (lf 1112518865231642718) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816731) (lf 130854501072956) (lf 17114816731) (lf 17114816731))) (node (node (lf 105014166282383) (lf 131954483036212) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325167) (lf 7084387492795500675124) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 8560136005003482988558) (lf 1876069) (lf 1876069)) (node (lf 70926620958785) (lf 1044957166320730180) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11879637157) (lf 1035951072684589152) (lf 11879637157) (lf 11879637157)) (node (lf 15638012103) (lf 9150548947436481200212) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 891794095449096212) (lf 16040960235) (lf 16040960235)) (lf 3473719))) (node (node (node (lf 1253511) (lf 3309953) (lf 1253511) (lf 1253511)) (node (lf 93091568025196665124454420) (lf 1135006070465789980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108007568553853078) (lf 1112519960850972708) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056518695862450) (lf 8707854082677108604960) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 878300894926897196) (lf 1253401) (lf 1253401)) (node (lf 33539064438813) (lf 1080966176693501996) (lf 33539064438813) (lf 33539064438813)) (node (lf 105784551419033653416149022) (lf 6936669404126758780942) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224768221) (lf 17180917840) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 35736342749213) (lf 1135014320964337722) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744817) (lf 9298023806540972556346) (lf 141300197744817) (lf 141300197744817)) (node (lf 134706081079461) (lf 1152999578523009038) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224686273) (lf 1044957166320730192) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 33538393350181) (lf 1135032463510175844) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695883) (lf 8486529217773582450784) (lf 1695883) (lf 1695883)) (node (lf 139104396091621) (lf 8560009910810986151962) (lf 139104396091621) (lf 139104396091621)) (lf 3227973))) (node (node (node (lf 270351) (lf 1116999920173121560) (lf 270351) (lf 270351)) (node (lf 1515687) (lf 954873077803057180) (lf 1515687) (lf 1515687)) (node (lf 8120868889) (lf 1112497971423395888) (lf 8120868889) (lf 8120868889)) (node (lf 16980549845) (lf 7305703376888051138596) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983952621706) (lf 1135001673426501676) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103916399665325) (lf 9298113870836938735660) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338141) (lf 6936714440123032567822) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345131196) (lf 8191246178216592326704) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1008911880453079192) (lf 1144019867797536832) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 565315) (lf 9150593972437638709312) (lf 565315) (lf 565315)) (node (lf 9076870068535266394278) (lf 693635711844433940) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178765)) (node (node (lf 129754989985965) (lf 1144050657881211000) (lf 129754989985965) (lf 129754989985965)) (node (lf 893005) (lf 1135043461646352504) (lf 893005) (lf 893005)) (node (lf 1957999) (lf 8117414153830718210074) (lf 1957999) (lf 1957999)) (lf 3293521))) (node (node (node (lf 14161207443) (lf 116561319460892) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 1026943867054456860) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 135805524607044) (lf 16846151899) (lf 16846151899)) (node (lf 113643749955258445950943288) (lf 8781695104366632828964) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569877) (lf 1116988374428614702) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362592287) (lf 8264952088618760306734) (lf 4362592287) (lf 4362592287)) (node (lf 70925010214945) (lf 127552879132686) (lf 70925010214945) (lf 70925010214945)) (node (lf 140203773386943) (lf 891816085010546748) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12148056227) (lf 1026937272601968724) (lf 12148056227) (lf 12148056227)) (node (lf 127008023060679) (lf 8486466154184659615816) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 103364025614356) (lf 136904835915977) (lf 136904835915977)) (lf 3490079)) (node (node (lf 1071961176731410598) (lf 8265105198911463276568) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1071978770998018190) (lf 98416223354900) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192107241) (lf 8191093047033168429088) (lf 132507192107241) (lf 132507192107241)) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p28648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc64154507f81ee04040778dbc9f3b19cc7ce42a784620a9a21ec6790879200e4128802a0fb05840ae828f06a9206e202863e8c43206c310507b8e8e28723bfc7f50efd41e60358cd0a08f02b48235077892e41d63f287d8a0e7064c0ff50718cf202e421e476b903a1daa3b8c77110521eea80fc679203d016e022805aa08b11d4822506f9e663cbc1f78f2a9e670f9c1f28f32a0db0184699506b802e0f2a828c50520a141a637f84d6a0cf1bd42fd46e58caa1b92832c69b054d418e1b3863ea0c3138c24c505f8192010a3b4c7af0ed14176064809a8fcb20ac3f2505b808e416603c8fb8a0af01140168056a0ab19e433a84daa0a719e433a84d08ae315c41b750518dea135a360c6c10d9a18fa827c341069e09da826c3b1076e412e11a823300353dc67b885b689fb13c427e8e3ca093412482584e709e23d32825d0491e7a137c7a1504989d213ec2798f34a08f010c14980d09f93046c08f8276901f0f7c00e804b1ee216d226cc7f3101d135626c83bb09a9278605a843a92bf19d418d8fc88e0b19d438242a584620a924abc95713c2256c386895e93c31c5438d89e093a327444e650458a0612b2821c7bd0fb10a9618c82a4a0830c541aa46878ce61a1a81fc04520053e863398fa0a07b19cc2c787e08d1719cc345503b80a233c2460c8c110e20b0443348c185860b5c4605039808a33c40318e86a05340a40228ccb00c6386a7bfc6731efd09c6023804504e140de7e5823ca06b0a5c7bf50338b224092818c3150e660d6a14dc22d01a60a6a817c22d053540b6130825d025940ae3d88835906e20d2814c04500be409e0368d0aa04b19cc14a8684a04711cc08580d49ddf09b41ad47bd90561ef268bc0451dde345a810c0d51ee61d7a7d0c5951f41407e202843ca03b1da43d787c484e30c740fe827102593bbe0318eeea03701147ed47b78f6e1ee44194791904a1e4280cc08b04791e9641b87a4a02f064c0fe825d0375405618e81fc995332a40318d88a02703c46ad50119a56018c788500f8afa4032770cee91dc20e2c76a500d832e1582805c7b30655400e1889002a01335a40728d5aa00f14dc31f5005826608f27e3c673052a3f1a801c193043607f2800c6730b161a127ffc6731f8d3ff632e85bf0db9081e18f85f30326081a7fdc673052a19542c886849ff318d43704ff7863e17e27fac9a1139a1c7c4a94fdd851a0c5411383548bd73f742f54ff38b26010a4eac9a10e2627527f5c09709513f9617e832a9fbb3f747f249038e36240a3cbc31b1fd51d6e3ad8796847b08ac11e4ff18cea1a543804fd1810a03d47e84fef845e0b9c142866104a127464e8871b12a53fb6264812e9fd7011c7f4c2310d420ab27f3c08d091e034c6b04fe592be1c7c4d64fe38f6a208e41288229fc3011410f8fda9fbf19743704fdd8e261c544a44fdb8be608027e7c04704623f3a7ecc22f050a09427ebc2d1057221c2099c78f104104be097826d02653f4607e8fd09ab335640788d949fab19843704fd38eb61eda7e8c0471ada03a46de4fcf861e0a92402c81710092066339865b05161a123aec75d103218827e6c5150ac13dde12c8f7706553f2e3d9878f90621e3a7e4c6a10e091e663ae879904b11ffe41b87fe9f8f19543424d5381f2354a31bc63704ed3f1633282529f8702f413b476f81e203946b647598eb21dba4eec2310cea1a8431f424f845e093a129c22f04a5276672481cd1d1d255e4ec89dd0e22255a7e0c1cf1d013efe3488f6e9f7b0c0c3488299845a0a62101c6950e050806100826b04051db6409876c9f7710142134fb988f60372373c1170226038411882a70c5a09da126c22f04991b8e37386250dc53ede118869b05553ed633c80b1080a10ea7d9c6730cae27ea7d8c23105493eb63398fac9f5f197c3724f779eee1ec27cdc6731f35152e33b819b0a36157a2a2c5450c4e152a1aec415083232c21acc35d04ba0d627d6c2950cb21a227d5cb6b17be1c445f048098cc615022b8c7c30ae21d563aa8808901b20343dfc81d0f7d3ea613583548fc30a4434547898f7a20ac3f041ed83da09643c488250f390e0e1b183829f4f19cc7d0c2950d1517ae4ee89a50e2e255a265cfa104da1c1a215c6790bd60f2c20584cb0d3e10ec13687048847108c314842a9f4b189431a84209f4708d40598f6a9f4319d421d86350e0127f60cb856293f70a54344444393f627f4500844314053e7e04b84269f3b0a5c3454f9b852e1a224fdc9f913fe111c4fd49f9889a11644fc4f99808a01627cbc19d0a2a157a341c6570d053e5605c84cf064210ec31a87049f27011402b8059008602e418e82931ed53e4624c8f8f8eca3e3640987e89f170d7c1eb852b004e0dba7c4c59f07953e1e06480989f0b1f0c3c1c7f30f053e0e23e863e9f0312041e54f7f8caa1a1a7bec29303753dee147835a8f8f20a43e34f7984b21e347bbc8370f313db619086951ed93dd606382769ee720a43b84f71901e1fcc3b347818ec620743c0464d891a193435b4f6f85f608b415982989edb19d426487270e093dae33b819704ed3da618d86a105513d9e1fe805c9ecb060400d4f638cea17d47b0c19d0ac93d7e2b58b949ebb065c2af4f5b84f208ac0ba82c504753d66058843a9eaf00ec1c34f5584f20ac41964f538a2615427a8c17d0035) (q (ReplayFast.packedGroup 6 0x17cc10151438c4a18a4262843b04da1c128a0c5ed0e0d44fe3118631084d44f62cf85d8a2771a54382506188d6418289cc47507f20f2a89bc4e10805122e24585b0a26b10448725115a22a3e4a899c3190fe944c61e285d6a25f0f1425450e38bba175c34b90e2a25b073474e512b87f6048402b48118d9e141c25683c50ba51e163c28810a2531fd407151278f921f6a2abc55704ed44961f98382a07b0d7c81e5123890204d288ec59f0bf51e86332911c8bcb17943d051219f0a05da84cd099025304a402b511f804e14ac1b8511d8312093a2f8c3f7006617c288dc27d0cfd40f6291903ca2331a8488bc31b0e05445618c80e0a187009486143ad9f1a0eb23f7c7730fdd411e8238042a227185c2178b80a2231f243ba510f817210fa3c4c59b0b6911a61b6878908d142260d390888be30e042f88382a133015c84c8f98a21b0a2412850e7a1ce012a885c41d21c904ae094812b04ed426618e9098a21301e407046a38796038435182a6a20f10cc208510587fa015a1bdc3eb06f5440e18d86a1054d4406039808ea1f30d8c87c50ff807a09da87ec3e10daa107c2574f81808e3e0287dc317040915561fa8554a1f3167c84d50db8cb6436a87bc10b105543d621790e8a1e710bc2a78b7ea1e30264333809aa1df04841fd9056a1db0ff401b8fc920ad43ae28384ac9eab0ff47aa50e987d6153c1bb50e7a03a0dba872c5a321c7168431f50e18132026c333824ea04701d407490228aef1d542bb50df885e0de286ed08b0c7e168c1e550db85161a1a86cc11500b91f56241863e8a5f20043ea852ea1af0f842e98f058daa1b0c8458f050c7d435608a8f92a1a70c5c3fa50d1820a429607490a4a1870f5486147ef8fde12fa867c3f71f31433620c836ca197047c08d8830a1930f84863c6cf0ba54316293836ea187106c1b650c186361a8438450078a76401a85fc5150abd42f61d783bd0bad42ee02b803504ed42e6202843aa16f167c30185d6a16b18342a350b38a3e175a7bac0cf1ee942c621b80bca12b11ac84a50af86da42b63e387baa15701d407680d4a15309dc853c0b3016e006a852c07501a9428e08b80e1054e1fd431a86250b5b109c25745ab883600941ed85ad0b56126c3f49064a143002c021509589be125a7c0c3f91f0105ce019801a800f02440b98006a0df0d440ad416982d2006a3d6c7ad107941a607e801d009520a62408828a0cb106c1b85051800605da810c6f50e9d3e7e06388308bcb20542f240d788da01d406b437b8a9e0dea3e5c8150f953e4e03c80dc9ebf0cf484a4f5583ee3e627a9c4731055032e06180cb04ed3cce1fa838093f30fdc01c805c907f01e404d4837802a02622aac555070520c60d281b504ed20be1fb803900ad1b9e02386e68ae30d7c2b845f1805a3e4a215c5f1085520ae00e902090530fe4828482587f241a240ec0e90edd205e3338f9e899719d426547fb88ca27e2377c66f1ea51546337855086db0d7c1b6437186be0dc21b5c35f06d50dbe1af836e8cff19ac33f466d8cda1bba378c66d0de11bb633686ec86ef0d841bb437b86c20dea3fcc5691ebd08fe115823e847708ac11d437986c20de23fbc2fb1ea91fd611890648f7341bc1f18f328f5b1ee43d6479b904a1e6a3d7c8250ff1001e3d780068f0b1ebc3c247cd90561f323bcc7f50ef11fce40b87fa8c4320c431047ed906220ba3eac8310fed1e9e41887a68f0f20dc3c3477b906e1dea3e9c7f3107d1f2640e87c88f3f20a43cf47d190521fb21d6c7d307591f3e3e883ac8f9b1f3c1d647a18faa0eb23cfc7cd075909663d082588f3b1e7c12c479b8f3a09623abc79b04b1001e3ab8006a123011c022812ea07b0f5c84850358ce640d2807c7432079403633b900ca00319dc80749e1881a2782101c67504053fee14a90009f9b19dc7e64fdd8e663f727dcc0471f713e5633a8f948d0719cc34147e18ce61f824fdc67313f53e5e33b8f9693fb19dc4fe40df808e037a06dc04701b5038602380e081c7011c071438786c60e1a02ac04500a93d9e0228f6680bb011402e4f5786c63d5a380c6750e010ab611882ac855708c415547098cea1c22381c6750e05037602380dc88230d9420846898ce61a22342c6730d091c1e33a8706810708d40414251845e09422b0c6770ac13d8633b8f608acb19dc2b2455d8cee15727adc6511eb53d7633b8f5c8abf19dc2af45638cee158a1c2c36307090e061b183808a3b0d9c28e416f846605ba02bc04500ad3d6633c8f58887319e421c44418cf2110221dc679087510fe33c843e806f0ff401b4fb38e6e3fea409c58b1f651fc640987f0a04303a403a90210095427e33e8576a13b09dc06582430131426e1fa83caa11711e48455059808a416284cc1ef04ed20563f988148bcf1bac2f3509783ee17e284ac34d212700bc0188276a1230dbc0fcc80d0b6901663598498806f011401b81f900b1423e142828f013142361438098a11711dc31f506fa0de0fa41f58f40a11306e413b47a384b21ee43d146e58e9e1b943a8477390561dca843c0150139421614683529b7336e407280f91bbd36e671380f11b711d8641587609e0b0d941e54f019e021ab47825083a10603cc07f8ca0a10732c40758cc49ed308c47b450819296258438989588fd31fa440987c0a0b3045482c42a98462) (ReplayFast.packedGroup 6 0x11480188f71236088417482db03ba26f449981710d220c0c4da823f22f21e3211fc9bd0c9e221c1e383b7047608fc13e8fd1137212bc2c88fac9c973f3c4998e4b0442077a725c91b0022234c0c582b9136344b4725497f9362234c0c1902b03b908660a4888683c308644cd81e123e207740d98969a3f625a4020885908ca116c4bf51fb88c2115c4bfc9b91f5a25fa8f8c1e12057088c4da479788da20aa0f0c8d3203606ac0f08ebb039a39420f0c8d30432406c0d581e1133610044b489b51206253409c81b5036e40ac48d8279058a087402088f710b2058c17e832b0f621e9441a8797137a3ecc23289b8a05700248f889690086115c5be897ea037234c481903883c30784469890320723f2e11389b483c308640048fcb115e054c0f04fcb820a088402281df03ba2fa419c903902ba06848c28f74843300247b7821902b20786021822103c207741a58fa1203626e210cc1391ede25344da821911ee0bf4107822303ba060c0d9891b1f96185c13c870b0e7a1cc42ef8333137a27048159144843308640ee81df008a064c0c181b303fa187418b873d05e107860ef81ab03c1477e02391dea3f31a448174fbf863e1c1a7b7c8d3136301244434797936227043cb8fbf126526c617e80470e221a3c8a28f6f0bbe178c49989b106320ab40cb857d0c66157a8fbc71123eb1a3c33651f1a3e247944dc51f188ca010442c4fcba3e605c4008891b04f247c40c581df055e0cac7e5823aa3e727640ee88d2a3e3190432489b9052a1a1a8f7c0450412083c10088f6a03705c4157804505ca0ba416d891b137a24cc327827d20061a4411d88f70f1a0c0c8bc4909862e17ea481c20d042223dc81f894c91ff249c48482c912791e06305868682f31e040bc48e993a2255c80d88e9120623fa8f6c6d3095947ae349866c93ab27544e6518d8c0646328f4c2870cca061c12951e58cb647921abc31306ad479e1458250a3cb0a2c34451e38516196c12751e187920edc143818303b2078412782230cca19842e94987930e26a4249897aa3bf0c5c7d851dd8db617628edc3df0095261e8ed848f0922261a8edc87d091a22528ecc7bf0f9d475e1b18365232d4106148872f2081411e18e8043016e411c066819304ed475605b9088a3a719647cd46f98df2048c26b51d1852609da8e7c3a10085473636c863ea39711f426851c99f3605928e3c3c30bf90936144824ca38b01c471844b1879e12c21bdc02b06f5470e1e1801aa383072402551bf80f23e4c2418fb9237b43c4210809aa37700cc1c151b9817e13740b151b7805a06d40d28fc900a946d61a38164a367045c0ad51b180fa044c06e51af850e09328d6c34b05ed46ae29f85390c7d46a61a583470c353c861f383e51e4144c61d991309ee31acc2cd8f70a0d708b418287a28543011c24282a120d5469e1ec802106d946961f083c50b7612ba1d1c3a7074607342da51a3862207fa8d0c0b90875467e3df836aa33b1b442ea50ff807643fa84dc3632135466e01c83f7070146661478356a32f02c421e506ba0d603828cac0e101ba0c641534d4d8db61b642a04d2d8946197c36e4ceb89920c843834ce99a5a3384674852319d534b669685270a563532696cd2d0a4a34aa892c43d224a10ea8c9c66b050602943cd51918876110a8c7c2cb05a20afc58f4aaf955e2ac450782b114252ac655782b505762ac28c6c1d322792aee1ec83d318e92abe5088aaf058e2aea8c5c1c51f823a3a560cae708022b4a55cd18b15922ae41588ac0a317462c55d82bd1561462e15b82c9155d4626056813696fb025c5be5187831e07b22dcc0af0156006a2d9c5b3074a16e28c2c06100de2fc28c1c6d309552fa67c28be8a303060c334417b847205ea8bfc3d70a460e641b7517d8c0244f28bdd01d009545e63d2829898c31dc406a4be998c2018c5f44f8580c201bc5f74eeb86de3e140bd4da38a6e422a5c4c0b500352e0e2ac838696fb199c1294a0394063bac0318d12940701bc0308d3a940302cc00d49ff9b520e2c6d149f780de34424fac3d907a63c424f9c6cb0cc612aa231c46313e627fc4fa844d13ed27fe22a844f171127ce2318b7d13e611945c144639406118c4ff84611401118e2338463176d280e225845108a6280a8bbc0611a4945d61f284e7080545ce0129156a2e30f141d986010ba5446e324911a8d77193c16a823d0d7620ce3ad88328ff719dc33a85f68887110c3fd9171089e11245d15171973e116c5db47fb88be1fec22a8b9aa2df166c1f3879e8b6f071c2db5101817e44023e6c0f108da0352258c46b07ca1f32255c4ab076612c205bc0b7015a010a8b6c04303263df28b5c0e1226603728b4c7d10f753dc61ef8f710095459e1a38228a2cb048c08e8830893710bc015837881af035c04882bd093542ae23690aaa2c7105c84a516187fa415a8afc36d0fd2125a8aec11722b7044c418515981920cf41a3834d21c201dc41850a3a14603728abc3cd06d9455606682410131454e0168f54a2a31c1c380825d0c4a1a1a2eec59513f517562ea83b50bb9453e2f7819d0abd1a6624080de8333006c825819904ed1a5e34b869907950c2e18586eca29b15a4377514b83f6047c02d4555873e00cc2aa51498ea21d3c32a89faa28f1a5439386dca19f00e486751458d1e1bb2392c725063e))) (q (q (ReplayFast.packedGroup 6 0x11a292cc0272189495e0628077013549560d781a104ed494e0568276a4a3153c5c9524f818a01dc05e524d8b3607e2925d175208645ba924c7bf0fb645d47455247a08645d22abc39f0372155c1c149f983f627e2916c3f724594916016804506c6412a001c0030121490e81787a70ead490603c8098a47f11ec06f523d8a56070c2da4fd1905e3f44867523b9d720e3c759523988f6442291bc4191af136f620c8d829aa70114016904a903b20746a980f501fa36f26a9c81d1aa6358291ac22f0466062a919c1c91ca104a67c7804a806b00d40945231868e0bda917c3b3078a1762916c6770cf200e41c351a5822a037a713c3e10baa46942ed4d679c4e040407e8d669c4f389c07d8d6c880b1014210522b87ce13ec201522981f61064913c04b203a0db26aac0ef01f6355274fce9f1cb142ae0f9811f00a91dc6861877121553a7e0e48e9ea44b075436d85d4a447430c80e90689c8b138427a8e44a44319dc1c34a01836a06dc86781f303de20bc1fb836322a600b4022904b23fa0e1c33b854b1401487e0ea91dca1bb0f8486e51f1875e47c290ec3e70805486e239879ea43311b42358deaa1330fec0169098a42f08bc11882f4a42b08d411880e09e9b02cc05680989b6b37f40788db489db13b427f8f4ca42704547dc800b00ad48463e884bc8fab12143ea520f805a417a906c3b324170f142ed509d822e05a484e52098a120582903c43d09b548161d783bd0bb5480e332824ea40318943198546a3ff47f41c350bb9f9242ea8fec679017209da8c7c6d12275462e1f086db2089179e1f785e6940300b40228a01106145ce32e8546a2df10648b950df816a437a4dac02713693dc60e78f7082f7008c0bd49039fe2240a0f5c71b03d516de1ef85b69563463c55850f788e643da7f0c3d122dd20461f088108b570eac2d54d2187ae3f8237cc3d51a4104ce13e81328937141437c43ed87da126a858c2af23153f060e38fc0807700ec8585065804a41923c3c27d0f0d47de18091f6a3d70c1c8f54b8387ea2e0a8fdc5072305447e1eb911ea2970ff48a5506987ba41a2414c119105107e61eb81f906dd09c61738270a3e71ce481a4b7d85122df280fc0b1203d278633c89e09ff7195c7fd51f1877a17628eec3e123b947be23d84aca3c30c4410251b38db641fa8bcc11302b544b623584bea243104c41f50df816210d48de50b7882a0e348d350958cca15027afd05f01923e7c7af91b2907f032441f4ff79fee17da28ac5150af23d7283fc47b095d418e8218402a07f0a7408b80da9f3f40fc7cf8042a07f00bc418502b823240aa5fbcc9b00c62fda815c48101b9406e3e3800106f1405e85284190eea1efc8d34fe18832447a7e8c31d03fd3f2e14b86869edf153c2b84db987163e2a2f2c3ef0bc9348620a90948ebb024c00d44a189420f2a35bc75d105a1ada68bc3cb13830d9483149bd8cb240924dcc4c90e0926d6890836e9337101421c497f85c6434a3d6c3070d260a643d686ec82671e1c099911a929b01e406d416986c600f40b4493387d2437a48dc0b101a1240e383895f062a0bca328c651047923de83f8db8915f199c04b910c910f177c3764859817204da3dbc2db1f9d1aee32c85dc8433193c11e41eb8502190c15b8691065e1edc35a41e183c207ac35d894d043226d43008d20843308644bf89b88d7708644dc81e107920edc11f85d30e8625a210cc1e10d760f241db88590ba626f40f590390432253414688870c161d1c4814887808a0d5418a83130622270445788f70e1a01446824219910e24cc38d91ef056e180410c48879f9e477c4a6820f11ed21660f581e1136a171c80d46bb83d607847b78fcb137226d435d81d7008a171c4de8859129a1c6c6908d170bfe083c80b88f690b3171c4de8643055e169c16d82e512660a3442c8fd1207e23da42cc91b110e011c00780450e1a1c644e0899b1fc240c40ab88f702b222bc42c809900a2034c0438ca0a0533fcc30d4fd186061a4435a917910591aee2d383c9078e0edc38586d10ba626f43008d21129a1d1c172834b110e12b44cd891b1fa2124413e86ba9f9707ac0f083c9076e25fc36885d30e8618044a68d21a3de40e24bfc1e107920edc46985d312d316447d348d3852a3dfa3c3c6490475086610c8e9684e30a1412bc661049d08fe39d82911efd086602280631a4107ae81581e107920edc02380450bae176c4698227129a07ac7db893305663a5c0318cf283d70edc1e481e10bae089c4a685db1f6626e4140821d11ee0bf4306860f216e08fc10c8209055e1b6c362832b0f6220d43bd878712d2266c28484b304e2048c45780510222095c0f54271808e080c15689c112661c548f5423f843207841e483b7047e175c2ed88d30c1e1834113894d04e21b6c288890392d2266a138c0471f6e24cc1598e08847f08640f083c9076e011c110822303aa25342e991e11f6e246c49982b11c11086611f8221043108fe0f083c9076e175c1138219843225320f0c1e1047e253410c8271120607844bf902b0022062c6f9427183c208fc4a680452052083c47b8271115e05040308cc89207078411f894d02e2240c0ee91f30422234a481c9032056234a725c0511991240e0f08045039a340402f8e14847f25fc008823f11a6062c4818fcb13b108fe4bf8e4b055e) (ReplayFast.packedGroup 6 0x33a41b787bf0fb61f0c26c8ae31a4213ec6824d218b6a0e9c2014ced802a027a61cc0fb020236ca61bc02107b248a2617c52b24da3e2a3a8c47b2362011c23d8f9300f24272245c48b036e1d441cd8c1580c63ae2602c39724751d460db848b07360e5c69c45b38ce619d43a8448b836e16cc30481ab0916301401080630b63167460a448b835616cc30481b70b4e00841ec835f19d20dbc3e187bb0f7e13643ed8c2f037a07340e78ced19c6337c2cd848b243a16c467284dd0d5246d42558b7d246130be01085a7035606dc67485b30c1230bc0fc4c15a4e607e25bbcf7502c916ce0db81ab0b662ddc602c1cd00c639425bbc02107b2018c2ce836f0f8a1da40258b770a0e3ad491180f11b0603248378c4d189645746e64b7780420f642ce836f0f8a1da402585a70a8a0d4461a816502c20324602842316ee488c0788d5f082a04645d084df1b4d301601083d90b3a0dbc3e287690096305436986cb1d2e3e6c07d875118063014190883096ef05940648da5084610640208b768b6706ac571802107b2169c0d581b719d20dbc3e2876906a2012c2d98bef17e230dc2838d37244604040788caf1d2e330c0648079207e456c8374c3782ca0324657922301f634dc74b86d3182916ce01083d90b4e06dc674836f0f8a1da402587bf0fb61f0c26c835119fe40f42d983a70d52100c26e849102ca305467d4c35986a059260acc15095530d60568160985f166c6814c15a3a61d4a571c1cd19b5122e2cd921d09163f823c5c397071a34ca35bc02107b242dc080917a8a5303240b2447182023dc2237c2452481084e821921c8243084c0908e8e842711bc877812104260e5c1ec924908e2084c090839722dd11c60908471253a048410984710a52011401690ef20be032435b8363245a20bc867839f2096064c2a28e671f920a1c14a809913c207744f6878b15e11ade090821308e214a4064802d20be43bc1ec8021074216347f981b90b2a069c35b83fd185e415c29581dd023627b4578843f0f17115457146b7a1de497c1cb86b71cd23be47718f8b136a10bc80d46b7819243bc0168397008a166c92692610a5630c47328fc9237e49bc6e145b780da37d2294c06d1c0d11c6238846f842601b42374471819249aa237c1211c0d084e7438121824201bc75d4121838e4aa4877802d00de0f64109846f07fa415c082811502420e241c6839b20be11c42aa85219b5237b47a98f3e88e30f646cf8de71ea63caa090d2a900de084c23783fd20ae04540e383d900420dbc3e28769009604846c180e91b99048610983d900420dbc3dd87d10f861364954806f08de0ff482b8115020a11c40ee8037038e43bc06481210aaa151475b81bb1ca227b414a8dcd15e211cc2328455074612fa090c02d20be046c87783a1087e06e42c6812115c610bc759446f88e2071c01683d908de0e241c6905f253639bc7978d9f0f1220346904471838e0f64010926b019211c41b7846f0f8a0ff43b49057009604546c180e9182630549534471871a0e6c956446f838e0f64010836f0f8613643c48ebc84274aa4877802d00de0f641af85230a56084c1c4838d255a39bc9558e7507ee433c41783831cf2079408a854d0b3617946e242138a564aa403791130b3a30dc61d927721de14ac73a8c39186a16742908529038e00b41ec802106be39e42cd83ef042648dc6bc91a724461f0c3dd87c509b2205494b879f08e21da42db811508de012c02a80fb03ca179c35b4213a1de39d461d8c37038e00b41ec835f019206e40d38fc9237e015494b81e50f16084c191815aa227148c0e392a900de0f64010926b0192031c940911307fa452c82b81151b0643343e28769009603a46f68c13182a4222940c02d035e43bc1b1922d1aa64a02889c06f1d6601bc29192a921de49ac063843f03660e848898f3ea55b43bc01681af24d606cc0638c9319224a0479652ab9cee155473752a980de01ac70752a7835e43b2952c52307b200841c78f6ea54711ec8d2521b87d2486a94bce79252e37122cec52b0a4639da238c59d08e21e7a950c19d0ac54a7e1428276985f30c461790eca53b07347244e578382395a6f3c38d1bcd179623985e4a53700e41fb83832533433c0ce8fd0a52f166c1f7921aa19b0094866529580f61082949c50308ea2092090c121191e32347e4526f87ca0f341af926e8fd3430c3f4929188da106c0768496a51f410c8ab528d83720e82945cef31dba153c77a44d58cf219d426a528983060282943c82f250b047c08d9088892b105427883cd06be45d43ec8495096144de1f2913684071ca41014fb9822a3ee2941c8af04a219842555281808a0d8c1fb90cf105e047c7e48199033a49fe4f08386a4d700b40d7926b06c60fdc916882f0342354c08f90baa4fb064c0dd527b86220d5280dd01b0f7549e63ed9174a4ef452c8768261211149d63a383588fcb0c54383455b8ab60e1a2d4c16b0a3912561d587bd0fca0dac2d484948aa31bec353452f8a2614bc2a852738b363af2938c363074149be90d87d722e949b63e184d90b6549ae021926983660e824dac52b1369380629585231c01499e1648132a4cb14ac926516fa2de35f2931c07d003549868258c2f0a5626da0e1c0270a56070c0fc525f87c60f9476f4e678a56148c733525d8a4626da92dc0250832)) (q (ReplayFast.packedGroup 6 0x5ce1b18233046a05ca843c62b0c7a108281eca5b057a29027fcc47b24293dbe1ee83d91e193b0e1f090e30daa175229dc53b21b9146628c855e9d47199431f44e59e7a13947a14e778cc63eea738c4f10805368e29d8da29c9b0eec2574e0d854e0382258c3cf09621f6489b478580520de2260c28925050dc61b88762816f130405b8c468b6b1e142da47ef88e61fbc8524c5781fa41a47c79162898302dc6228c5687d70fac37584e9085e1302702c0ef1bff007c8e04c579bfe315c05b90cb105e3a8a6ffcc57036e0dcc1d0802d21563e7a3e4c3930f920e5487a47c98f9249e26fcc1cd1c99203e292880e9bbf02c421f4db59d2a07247264c5798ae02dc7524d59803e00746bb4c57816e01b4705417981f608e40bc804a98ab315473b838f1cdd31561c583991ce100d61fd803498a7009c9324c518c5e151a624c36707620f0c2ec91730bad30b62938f6e86e31efc1b84c2b8bb217542d08546981703a46ef4bfd81f236d25c8c11b25012e3608a815a96a718a47fc4a0186a2141c0b241f39ab203bc0808d60816f02dc50081f2961b480c12b85d48c7711d41f0850122f507ce0db83a0828b151c3328663210d02de84e8145005a06ac0db80b7215607cc0d2863b043a010c016905f21de01145868f7512e2412a586c1bd0c4618bc2a38b0d00ae42f462a4b0d820a0454586463ba13a06dc05b8a01005a417c87781ab22a60154082811516a618ec8db8b0d98162ff47618c4e8c77315c61583d90042149c7b78c4883e706dc05b909d03e6087410a8ad283e728048a989fd034a06d401690ab21de06ac84e8055023618dc3848b5303e646dc315863b0a8e2c320f9c6230c5e151c0f98c2c96a7314462991b6961b30ac0f9c527161a2e345c885e3207902de0db81ab213a454c05b8a0113fa08746fc806d22a642740d581b7016e07cc50089fd043a37e46ff821b036a312c7028e79187639bc84c88310a9e39d45a9842f02822dfc05c8aa29c0b42741ec915324b23af46268eb30f7642643e390f51d6d37e67098e0d1c0a49446fc4dff80da3ae205bc1b70356427401691531f32433c02a83fb239a27f40368e131c1a02dc6fc8dff1c0a10fc87951cda2a642740db802d1f320fec02a90cf1d7227f405b843f1d663af48798eb6a3730c641564e0d87b200842938e171ede38328bdc6cf0959203e0e6859b101d1b1e36391cc89db13dc27644f989f23cd231bc62d0c6d45be1648a20a13b06dc84e515d883a01ec04d51238cc61084713c6390a8d06a689180e0833f06a40cf82768ee31164534408fa1861f047c6876d08361dc403a9291020a46e4047436d86de0db428f84131c4d456e031805f1ad5444e9198e969aff03ec6794d719afe07246b8509f99e6072466d4e01a13e0514700509f828a3402830c06300be38da7bfc1d513e11b9e37380dc9e5f495c04f823504ed3b261ec80210253040409486b120c139fe1f0923920b60c6491282a70fea168c2e94e6783aa467272cc5d31c9f0f142574e418356456271cc6b1093938060318eba9b8311f426d4d219f1a1be261fce3f01e2370260ac39f07012b8e57181b7182930be36d83e10bb52d46318842093e31b6c713459d80da16724f6c3150bf516760318ccc891707c47274145835600841ec81ef1cb230fc0db848b185e169c2a2859d06de1f143b4804b028a05244f6822116a201044f849ed8b3a169c2a28ad1008227b2617d1531c6e3cbc71c448b80da06dc61f802d22a639640f783d9004238041b7924d0f861f143df8e0509b21da43ed848b009630bc6908f990d52137424883af077612b47204e5b8c561a1a72cc1ab039a07bc6f9806d1ca130f672c8c3c987f30fc72cc05f00da33e2727c1f504ed30fe0f78c3d9992018c7074c3381c22dde040863e8b633dfc3438659095d122e0fb8e1683f308bc94f41ef891606dc84e81ab0b62122c0f781b722a607e462b8c59236d16c6245802d03de015408d90cf036e42ac8a981cd185620c461f8c33254a30f20f7c1ab091606dc8a98e4f03f216c462c81ee8b63393c0db848b22a616c20f7c48b1c9e399c8a981b71cb60d440f7802d215600841ec81f91cfe0dbc3e187bf09b21f6c6908c5709ba2dda727c1b70916454c0e68e591402393a72dc0211d92396c7978ec69cb7073472d503d98b2315c7e45017820203bc6f44f2f8b3640f20fcc59b004239a40fc4ec388e6405a733c1b709163b0c7338a012475399e7338ec3036e122c8a981ab0b6300842d84e4f9c9e4a9472a4ec3836e1c2c24585a7213a3cbc73391530c263b0c1d081ab0a8a39fc5c74ec38916454c87781b700420f64417811b250239fc1b781f90f7e0e9c3ed901d1d85399e24581b7213a1c2c2d391530c2606ac733509d94023012797c1ab036e1c2c2d385df0c26166c0108e67249a40f47974e678b4e151424581cd14020e847338b8e9cb3073472c506f872e0e34795503fa456410c866501d89d6100a80dc3d920d24074832500b8f1e402a73fc52b0a4639fa7b8c3f10f3d122e7b881b709160e6c75c4f71872e122a797c52b1ca90e1601983849dc743fc21b838695c706dc67f448b8356122c0db8ae300c63afc01083d91cd20dbc3e1875500c6427c75c4e698a56399e2918e5495c72b8c67c4de7998603a46574ae3891606dc01083d90b4e) (ReplayFast.packedGroup 6 0x2b4c7808e9c95a71ac43578f1a94171b8c7508f1d14163c9a0e7c1cf1d59297e52f8a6b091a2982521c36914e9093e14481ab049d157e5358a43058228520b4c1690abd24f62ec922f2269237e1898ad29183230446f893d057e22525c9c4af0a212e3e20886a70c7d2c362df854095e719d418a81f895db0c4433b819d03f12b4e0d4812c8ff30c4c19e894d11ed066e0d5819a8c671fe45768b928c5b0a24068462781f607ca1dfc2510c52020a0cdc3bf03360a2490181e1049e188c8f1822f044e08845868831044e0c4c19e80410c650efe0cd828907920efc12786270ace08bc113821b1ed627b47ae419b8512093c311862d03f20c4c19e8ad3037a0a241278627049a478c9018567044e066c58680410c662a8e5c78bd10ada2f4a319c6330ff22bb4533813d15452bb62b78bd895a70a24127862723c6480c1268567044e08840208ad303362bb43fc856f15e5066e01f856106c6066c3ae462d851208bc12786230c5929465238a4d0e2629420d4c1a901b530965458a490582286a316c26b1061067e144830f033e4b2c127452f892612444be44858bc614ba0cfc289061e0a9c117848506a618b40cf4a7d980a31dc1ce8c7a9417073c3598a209413282463880f71849282607c8101183d12160a992cd061e12147c98fb0890b0eec1e083b30909281e5038a0914f612ec5434a09897212dc53e4a079412281c25a8a0aa59b0a241878251259718941535279a4f232c2964c06119554b1e963917780de45da963cecf00c6341a962c6b301fe106c53c52c3943228842468a1688af115c2258a6c832306540c842998f4a0a625bfc3730a9e10bc1ca85631bbe2dfa95dc46b09c24aea960c0c9237d155e850908d0aad4afe2f981fea57b16941e552bb81fa0f4c00e838b0836457a95cc3d906dd4ade1ea9290a56b409434186550ba547461fe802d006e010c90a80af23a14ace0c190048323064400d469d8d3a1c027b3c52b1ecd4ac6010810121cd4abe0c98204a55b155468a4f89808a0ff47c4529181da4a42897c3b5225d380e28b816e9bef2cd41588b609a2f131c88745818c4a1602554cb1b00a22aa231cc6390c4e1082351c0ad099204c2319c6331c06149c71846338a4614946fb45818c66152228dc5812019066e0cd851b02dd12167d882a700f2121435145bb8d8616ec36a8d16a55704740919254a54b045482b528d86260d52935d20f251a43b23f7c10b0fdd499e1c683ec9ecf07341b84a9d85922a720fdc1fb1ecd26d61eb89b4a00b0a1c12b43358326499a198c22f050e09da12ac33504aa0cc2592c72b16f52c7e58f82b905a60b445274b1f963e28cc16b8b24963f0b0415f8a3e95d70b4c1608b1e953f1924802911a953b0cb47f1911a95372a6c5708a9d09762baa54dd26b153612d454f526b896e12e4572526585660b341628b249f5749947d5926b16dd49b607c80f51b2942c68588536a4cb1ba493652258e2a49921b8c3d906e143ae1f090eaa42f070490b4c5787ba315a90dc397244944de1b0921a8fd30f543f44e45879e44da27bc4f71c8907ae17d81ea8be349142f8416b8a7205aa88ac07922290a661838298a13b0d2484e4d59804235627b7c3d31edd399e3078e66a527048c949524f805e493a832c3d520c942e605c90b89843306c6104c9597ca3252351c0470d454a7e03c9115080d44b61f4912ca53b12dc74c4557a14243840c180988a7700cc2ab45379f823a7228ec5370a7505ae0b585590a394a5e1de85d2a173131c85c5291804a023a72bc1c71cad4a0e064815a9f2303f47c89068a5030184656527da1b6026285dc1c71d051ade0e286b6976f064c85d81fc969b08445a6435d883210546c5806106b92e7e22b844508ba2eda5cdc1c124452dee2f9831f0e052dce5cd8b7b16e611845cf4b7b889611345bd527980c2362a73ec1c1038e39f25d1cd4100c23bc25cdcb9b16ea11445d15277a42a07fa843cb51210e4952939c21d20e549b67d5926b24d949be18e8204a4d71c54935526d8e1a2db2935c71b17c5499e18e91fca4cb1c343898b608c7b09a431e843aa4c3086c146927a86e300841b8804aa4a307340e38e5c95db2bb4568856d15e145a610e927ca25b10bc26f90b722d244b2875c6cf21d5493690085d2a49700cc28a8382a0431414810517d8da245f2924c19b0a36158291dc0b715c548de11e81030ef21e52914c2910cae1d143434e6b8e36499a48dc159051e246a706ce0d038a07047354e0d9d96072472e440788462d448438407018a4952203c42300f23e94878846f0842101c7064b518c462d42606c0f118192ac607780fb19412abe5498a8f0e262a02520caaf1562290451982b31469290616282b9148148961e6924aa42f072474045a1848a062a057c0ad015e015a28ec5a10a3948567cc831d00ad0a663498298a39b0a1c92a909324c547061f086cf22f902d620680b5010545ee32c868697cb018c8bd8be4a36f0ee47cc517b816e01bc620403980720fdc1c14f87845e08d47c351738db612aa89cc59f07c244e28a9c0b702414276118822f03aa427287ac6d103b143ce4028792a19700fc00d4c1ba19601c460d50e385920adc59150cba1962f940338c1aa19702dc62050ab872e380284ec6d105dd426636d921684670f8487c41f783ee0ff42cf86030bf1)))) (q (q (q (ReplayFast.packedGroup 6 0xb41ad8f990c0207fa43cc67901be089c43c8a0718ce309c0388c8e90f319e40248a9b1832039461347f9a40a05641a3815306723dd482b819b0ff2319c0308bf48ff319e4503804915351e066d2806f1b151dc607880e91b6519361db83c90bb513061d883c30bb50c36036806f00c6332a126cdbf00d601b4772419ba40a302c90584d6832b06540d08b7c832b002c17382e50baa089c902826b032606547cc82890c9a065c4f8824d033606840d3804107060c341ad860108ae36fc032814b00d64a2c7318527177d0c360d381a100160b9c172828905b2054c06482530c5213041d9830d01be020a260c5d50bb6167c8d444579da201bc786419b84d609cc1179089008209341358197032a068400582e705ca48141c185d50ff227c414482270c9a066c1a58065258e115c2608a6914ca15a453144c188020e3c7944457950629fc2b78a608337002c173828906b603241298629224a066c22b8b9f14c1066e53c819b14e1115e22b8770849b002c172828905ce175413582270c9a064c0cb8195240a069c0208f9907060934260464d82b21d1c1ad44c194be3014963424d832a065c00582e705ca4814020838303263e642ea81a70ff20684113826b031a169c14484c106b640c43a38ba100ca4b1c2938c55049a2e2c2498b748983002c173828902b203241298629224a1216242848f16e512165b984931796111c5dc424d8922123c5d88b1117522ecc2b486450909067e5458a71091a29fa0cdca77033e29cc2b48ec680170a240cd800b04d60d4c06481a104990c361db83b103210a6e182829a80a712e418691f48017014c2b391e500a6002c1df84c10336159c14481bb007e01040c3817f0a6e152c2b788931122006a2a5c88903c2006a29bc87910f6006a06dc3b9238d014e0cd80db0a960c4c1378053045e14dc827828904ae19343aec02d00a919360d980648a6f066c06d85371fdd156e0ac874106b114de0648358833f29bc38c8a7681b7036c0cd818303b1036e260805315e6066c0cf8a2b0a3e14dc2ad80db141617548588a1c81b722bc522851f0956036c326848d1d1119361448a2108b22a5432d8e8d21621e042ea455b833e014c260819b15e628ac29b855b041a28ac457819f0982066c57980530a6e29143ae8a0d08b228645058a1c8a6f147c4578a470a6e288450b8a231422287c348870d1d420a64416864d129914de29b85d51462282c5144a318c163a6a514ce811d4208345188a2d0e2628a2523ce810a3e0a2432d875d038e3a742ea87430d0d1d768f182890cb60944433886902fe00fc3ae4a2b8982014c0cd8a471d020a245138a2b041a286a523c4c1033e30941448a27830e480a506ca4d152a0b0450f494da0f628622adca27145e0b0450640db948e156c542400b8a960c4c0cf800b078a037a005c54b0626067c00583b301bd019606d894d00ca01a471b494d9a7201c466a455f9d2e3a040388ccc81b7387c68880671dd1002e260854b062609bc0298af30336067c4578289045e253406d80df049a09447f7800b077611ec332805d0abe4b1c0d981830bb6187450186170e16413c2ef8aa30a4629245468c250f59282e0ac92748abf067c2a5831301be0a244a682510cca196c457847b1fde1304579819b0ba603440ac8341155e3a840ef8c25148a282c1b480410abd2a8e50192c720c232d468f92c51a8513062a58313033e0a242608159174a253406846338c662a8a5d2c4c102b22e925e0c3af1c9913062a58313033e130460b894d174b2e9407780f71b6d2e966e480e51c1113f627384fc97432e84247849117492e865d08493178136fe70e8e3300d2334a666ce811d2e01a46664c178c5a13062a5831300a6066c0cf80c9098103ce0798c171c52420c6df80691b4938a668e80691d2d36fe84180eb00d237a260bce811b1603ac6eb40f3982e36fc0348e8101fe03cc6ab4dbfa10632ac0768cbe982f3a5c07f80f31abd13062608c1701b6037c00583bb21b236fc08080fd25923a026dfcdbf00c23a0407d8d8a9b7f32c407d8d1c989f04047404c0b875e0ecc26b4aed9d423a642758e968a970a240cd835303f2188c2a5405395e6066c0cf88af05120c44576927b06a607e40ac81530cf2188c26a8251129a36fc0fe81ff00a638a46058c4e9c5312ac897873f0bed36fe144819b06220d4c0a98dbb83fa44140ff4cff82a60c4c0984c4f940e313a1dfc28901260efa46fc15311bd21f643e88908ab70b0450c403d807a0fd42ad487d90fa11644414c71816e237a60bc4c103e5303607b80ef1b75302e6058c0d18e1302e08080ef182d189e1d883c1095107ce31381f301fa302a5e8c09301a1290e26d850e833701040cd47f98e8620622cece1300be33fa1dac59d1d2d066e113819a849f0ed4727419b8336067c457824f0cc2196c0d5824d0ff248e45218a8f14ce117453a4a45942e29141608a78948712ac0ac81b71b7d1fe612781ab049a188c11791591c5206ac126824f0cca196c3308623033e22bc11787f9067e20c23fcd19904420c542ea87f917a22abc750855f14863092714c24f0c4608bc0ac8831067e14422a5c0c904a10e161c2838107ea152a6f0c687047e1d142554dbf9c52378407b8dbe9c5303bc0728e289e0319cc33a874897b30d8c602887a97a31b8c5058a9115a7) (ReplayFast.packedGroup 6 0x257226ac17103b505b664a84d502da2fa45f28bef00be30840f78c7482db02dc0b644d59f0a01bc0cf433797ca312a144c38f252106a62b689ba833f454c63a416da2a6316a09ac4cf064202e438286350881016e18480a50f3100fe2fc87028017002c06491e900b5002e0058289026a002c01f833b069205b448d805b0cca0b9416c82e7051208bc7e28b7d0126460c353887d066e00c4016909315e6237c0d486790c5e13543a485470c16067c2cb487d90fa261c31988c9119e116446d46a786ce0f0c2a385490c16140219bc28900b63f14049801b066e145c33285468b2f18cc54d8ba2866f016c0b6800b007e0cec48d82e7045e16243a486752111067e33c8337033e165c5038c9e8b2f07340e38c308a870d941d884ad085112ae05b845706b51096212915b194510968ad806d195d093635389c0807f016c332800b05ca0b9c144822f030e47a401f89f116fa2244049824d0a8606dc1ad845700160b9c0b68b7d09562bcc172891b00b61994117842510fa275481c89870b2d150e6158544849b22444f8803f076e0ec400d84250a2e0d6c0db854682db016c332800b05ca0b9c144822f02b209340b6818723d2024c448894d13b200fc4f88b93076e10941d8801b06b6145c0db8542884b09bc2128e03003527c613581a506b527664a6805b23d2024c0c38665078e0f042a485172195253600582e705ca0564126828900b605b40c38891049e1442448c2270b120d6c13581ba8f5b42d42a44501876217642a4424f849e4772242cd3f00da33620fcc311043e0d6a0b6c48502da1d1c0ac824d1236002c17381f917be124c5d541f9890a05b439a874700160cec3858159049a0b6417382af051208bc28087ad092601040c98b7903f219e42288b9c8f5b1d1c5d6804108ba2e5a280c7ad09262c6c5f18b491ed614045ed47ad961e2ebc5a08f6b174e14062f187ac890b1d1c48d8159049a2a3c53a804108ba299a0b6c159051203444a6800b048a1cd43a3833b02b2093402d866505ca0b9c127850123ba05b4317854882db002c17384851782093c122809300b61994144822f02da422c4488542929b25340ac89d8884b475c21249d980de01ac719494d80160d24744493d820a1d72319ce890382394a318ce87072e3a0a316c3150e0910961b383b1127a1522096c3150e5e0d6a02dc05b16fa068404b8667025a18b421281f88333066460e806f184518b6005805b012e0a2419c80d0884b18c421240f981f2366407a8e2c81f303e407e8d68833f03e45fe81cd187d016e02d81590512067c068445786260c443ae438381fa3d9a0cfc05b02b2246c020812d00160a241178093048a067c288834906761d1c1c180651ed618ca0cfc045016e00b4288833b0e8e0e0c8b681bb1f320ee40c8405b80160b9402d891b0082067c5688adb08ba2bc20cfc00b05ca016c48d8041033e2b3c566845915a9067e00582e505ce016c19b891b025a067c1b48457068e38b40368f0c88af04b422b419f95b2118456e405b9236010402d800b05ce18b40cf804914be25341b489d90092067c75685af044e2a424ecc049129a0da4457494d94de118453b48afa1763b5c0378f128c5b04b402d862d025a016c005822f129a2764744806b115e071c71f833924a9276673e8e62929b04b40058347016e06ac6fe805f19c9246e32d867300160a248f286870676069c0fc48af838e32723fcc12114051d1666e805f1be918b60e68ec0833f2e840cf4337a58618b419b8ae88c5b124c2488ad88b2f01846a34337891e2b7a0ccc06b00da318a0cac3c9238504b60058289045e06540ac824d066e06641248de1025a1d1c19d804107073dac2cb412d832a05643fc812c833306540ac862c825b06540ac800b05b20a24096910901a104b600582e7032a056412684af076212145e082890e8a14040688093025a41541c1802d033201721c1c19502b230f2096c313070604b20ccc31103311d1600582e7032a05641268337090a2f04127828901a2143c39a874706761d1444886770082165a448c00b0492024c16c82e7051208bc0b6853b1bbe2e3a19bc19502b20a245e88336870702dc1ad43378512002c173819502b2093424283830cf2475c48d8245066d0e0e00582e7032a05641268bc105b20e0c33a894d076622bc05b889111be136a457c289001606540ac8273115d2536144800b05ce06540ac824d070609cc2578475112222be0688245037522460ac83490a1d0e0e0ca815907060c54144873506b608bc4184879980a3c441c88f088707002c0ca815905120e0c12480d08707002c173819502b209342428bc1049e0b64144822f070605b4189833b14861fe623a850e8afb395c4ec416d86ce08bc0fc909302da006a19bc19103f20cdc0dd4485876e0f1c2574383a1162e3a0cac00b05ce12ac5be81a100160b9c2558097045e065419c913f1ee9065600582e7049a12aa02dc22f00160b9c172819515e61fe42ea805b0e8e09344f88510849b0a2404b80d0826b0914068405b801608bc14482e705ca065457987f9026a0c4c188833b066e21e404b824513e2436c902805b0336175496381bb049a00fc2be80410706377c2428a0720de297a43cc2890016065411782e705ca2bcc3fc80d0826b2bcc17382e5241a48142ea82d903f2414c43c8135016e)) (q (ReplayFast.packedGroup 6 0x2b346388eae99030d8c1b3855d18e631ec640854f13893abe7fd8c49036e0acc1b183670aba273c4e289d70e2a2554757821b11f93abe2f18eae98db0d9c4b785cd0cae088471f42b3836e31b41598eaa842f0f0c1d885d9042e38fa636c3c30c060ec495a4adf87860ec47ff86850cae174a159c3b90c063ac42a68acd078617dc88190970bf21fec1d889cf127215a44db821520062b7c46c895518e20acc6364eb1836e180c74dc36706c640344e24e7d874225c2638c3c307620d9c00983b91e0a1a547ef4acd836e31241e183b9159a31ec6388c810c061fea638c36318e619d433982750cee0f041dc80170a9e271c4e5870d0e2a1bac4e4895118f20d1c16e8c7120a92b360ea81b718920f0c1d88367001a0ee41b18acd066e180c546855d0bb606ac2a38657043a089c7cc8e4f2022395e1b18e570a9e3c1c0318d229caf3c54697c0631a5d393e72789c89ca723742b688d69c9f271c38d89509c9b250c4b9871b12e92b3619b8acc9c7f274c4e7871b12a938b600683b9042e3e62714c9a313a61c644e74e1f93ae1c544e74e1d93ae1c444e94e159c2a118422589949c2b25cc22689649c130ec41b383650d8e41fa6fec3c10772475c26d4df591160dd44404df3832e1592242c063090a02dc6f0c06f1d25372611c8eea9b7f243c15e89289acf359c15982b711c1359e46282c112b935461e183b91a6b19dc13782730cea07f42fe4cef908a21a404388be955f14f45574c499d623afc6df8d671d260d8c0108c49016e48ec0d58063079a354469a8c2d19dd31266e48ebf1b7e359c749800d1eaa38041dc83c30c060d9c1b181ab201a3122566c3c3076207545664ddf8cce109a6e4cd67036e3a4a624c5f9042a31226dfc363072e0e447854db380c234fa6b3c06f1d7d350e0758d429ac325f468f89849a870f5401280d69a3f0d941b18465089a21448cb897899ff105450643eda04644441f64cd9888e117c4294cd786ca005c06491bc99ab12d444c4ccd90ee24a4161895c87f70fec022847f257900be019802f087930561308eee949f00cc60a4a13a07a0ac41648a4e941f283c8b78a12999703ec6ff4cc7808e11ec1194cb58a0614a2651c4f51c71327e11a9194993b028494a8098846b08d404091aa99070f9480e4afd95fa404c6cc4c179ace03dc60b4c67833a3f342fb4c5b88fa46aa62ac47f235530fe20c8da498573b645c58d2e984b3a840e28e9295eb48ec68849cd95ea2bdc3898ae692df151c0e9854083c307844b7856f13990d5e8168356930f0a4c4c347238d2a195439186de9847022c5d44c1d851a089c818421f85ce1cfc142821f24f53066482871b1201305e9368d669817011c01792628f9f467c3e74bfd8eb203025fad03704a92f7e188821b06b5050e0a1805119a12f6e0c2854497a30bac9594bcf841e0bf41994bcd805a010a5e0c28d04420d525dfc28d04420d4a5dcc2fd0659040e8fc81030ef21eaa5d9d0ff070d2ec632c89d8975f003c04c4bad81ea35825d5c0f50205043e069810e975309ec10c4ba7892635825d2c08d011221225d1c0f52011016e337818f00b52e86052906a973f0a1417283548187030c0054b9d8b0e0e820cec5f7033a17ea5c7d2490ac20d9c00d461f8b3e17fc2fb4535815a33fa298c5310c3e14d25c5c1e91d5d2b6615e8a0e9597178c77d4aad955a083c5654ac7958e2b625c4c51d1f112dd6368824503ae46b24c3c193130d297e0eb85d4849f1b6c8ee8a5f049d2dce5e28bc70e362d725b1c50723d92c3e875860b161d2bee32c91c881eb03a407a8dcc95bb012457d40f595fa03d40748db701f62c4405b8063197e02dc6608add2316486c6634b1586964082588c0e900de371a587cda310212bf607e80e91bd201bc6eb80b700c6331257cc38d21992bce6ee81ef1d392bc65e68bcf0e362d8a56fc60322792b768558cc08b5b18d431286a50b5908f6046823c959302342479236958f2b74564870d158d2b7638a871115f12b6657e8acb0e362bea56ac6db049d147623b83c707761472568c39d09e24872566ca8d0bb12abe54681d7098116860eb85a0953f09f454f4aa38cbe1082548c6bd0d922702546c6c50dae2702545c66104a1035e03a846d0836430c3dd87c11ee61db47c680d6899b13348d04a87831e178c377410f860a40bc087877f0f551f9e15682f08fc7106c1af84970fc61f9c3cf87bf0b3242cc8324a8581ba07ca53fc691053529e68138cca94e701a466b4a6f881a0e1a532c28d03f1298e1cd90cc94c3298454b87171505298638a871f150d297e1e290fd2215292690a8130948f0f3c83b8402948b147c8644a438b3e180c90f45778aee1f0a518d04700ad28ae0378e06945304841864a0d804203c4236915e940f1b1431f49f19c2a07346f944a58b3e142c28883f90c02419a250c4a509412766148868493ab0c748544987863a494a3f8c64f059208ea2f0c6591f9512f623f84d087571ca417383548517196c8f342538cb60a2c12940bb81762e221d3c6591f750e9634e8ff10bb10dde21783ab074a0e9c1c884e7130e1fc425e85e122ea449c1bb498787220e943ee9174929b25340179088929b010c0d38f7492372f9463a48df8946108246dc5472179232685692669123055c02b487d97ca320a353c70d0e1e2c522cbc5c70e1a) (ReplayFast.packedGroup 6 0x89c1ac81a303f20a3c142877d05b60ba407080991746225c449870d183222623bec0cb034607e4142828f04c6041c1d5822706b20cdc62488af11ba1df4470870d11c630662f986188efb0d9c1b280170ef9068e00683b91f32068a3bec6c710d2026407c43ab8b221eba065c7af0b22041c19b80cb0efa0d1c457885b06720d0c1a3810718920d9c1b2801711ba234443487130e32238c470867522761a541d586c720561b7457e865f013d1df63be81a3844e4b1a065c107044a077c11281070f5e312442d801707820b6c07082e905ca0ce41128337076216ec2568c190cea2bf40ee80990346032a60cc89711261c6444247af8f5e089c083861d0f5f1ebc469c8d90092223a448c4c912bd1ebe3f087af055e041c62483c106ce005c17282db05d20384714888f1122021404c809f051e05644048c491c52247c4e989cf127226dc386827d0ca2275c3c683150f4a0d6c53f8e2d1fda22d2448cba3068e216e2cb92c68b5f26dc2d78eac8f5f041c3d781ce8ffb0d9c1b18c188f5f0d9c1b1900d1d8e089c30a41cf8f5e088408381cf11b11ebe963877da4c23c720e7c1cf1d291d6e46c89b70b5e274a2ddc5bb0eb626bc38689aa8eb71c4c38c89e28b77276c4ef870f134d165e00683b9112114c61888dba8a5b034c6ee439187223b3218dc31b1fd1131e7b589db0e3e26aa12bc4471319041e2cb88d3020e165c7588c4906ca095c392831f2276273c38f89a3098a264c22382b391be260a12bcc490b4e216c74d81071c1a387c2cb85c706ce3ac41b185ff1ec214b42c98973138e0acc19b85bb151a3ea41ba899511ba26ec1b284c70efa1ebc3c885311eb610f40b8892104c2095a2ddc3630cf231cc1ba8994898f31242d3885b1d36041c7068e1f0b2e171c1b38eb106c617fc7b0852d13be1c5c4d3859312e60c040c989c7066e0acc1e083b106ca004c1dc85bb151a14442848fa9027212cc1ba8995087a131c051826d116e081402681108a5b0d9438a89c311c6272c2c986450a2625dc29687fd0eb63d6c233892510c6117440b898a9c3f0f0c1d885d71d96273a706c1070b2e31242df8e1f0b2e3a6c1b286750d2a246c8034107820e3a6c78d8e0d12b20d941b189550b26250c233884d232e3f3278dc1070b2e171c4aa48df8cbe237a2cbceb1020e3a6c6248c47185638fc2ff85931c9a3c6c4ac859712ba3efc38c894b098a3f3622889469e37312474d8c2b188e3c6c7658fbb93be1c444ed4f1b85663ac474d8c49020e30ac71f85ff1e353ea61b18ecd064a3bfa2cbc95912c2165c4aa4ecb8e361c544f185c713ad372e6248f6b0e361c4467589de988b31244ae89590e1a1c644b08ceb129530ae1e183b10b22162c2e94b8b99ea2e2c7414bed92aa083c47e432997da3b2c1948e2497db0c941938e18820f3a6c1598c2b188e041c0d981d8820f0acc7418bed002e3a6c6158c4705b60f04070828d056631146e5810706723ea40c981fd21da41ca7d4cf1d22ed2f7e1e183b1077217fc2fc85790ba5041e146800d0772382c1ad8bdf01ca0c4c432805d020e33d25f6ce9b05660ee433b826f04e619d462e861f03fe3c740308bec988f0f0c1d885d90b121302615c28d1d360acc6158355188e3ea2706c3c3076216442c585d6985706cc132826f151a0acc18a8311001a0c4c1dc805d185607641e183b10bae14f470688d898570d9c1b185ff0b8e40047dd88d711c622f42f18c2a9f7706cc7064fa9988a2a327c9c28d12a93e1638c894a9ed71c6c38e89a69e4f217c38d884c9e3b00348db4f1b863e41ca757c057258d3a6e42d8eaa983317b42ae421f851a006410f818b22d12c9612f8fa893230d9c1b1900d1395216e42d8c190ace31244c8867d138d26ce1b38363201a26ca4c8c36706c6403242dc56706ce0d8c42d856104be1a2a42dc5671f8e159c60c8c491392216c4e587110fc2254242dcc1913923a6c2b382b3001a0ee442d895113b218945928eae90b731241b283630e3a267c7ce89bd10b6260422489911e17131421c4e9b8ace3a6c60ccc190ace0f0c1d892b51832273c33e8c489ddf19d434a89c09dd725642b4894e983330642b3836312d20e840d44ec19d8224443f8c2790fe13b1e9308fdd01b53b064df856b12e936d646e856911a932061e183b9183a0a340fc85fc835332040d4896a990315ac6404c199b6a30647fd85bf0b860acc00683b91d5e0cdc2f98ec1035e317476792c700da43b470c4ec1989200341dc8ec113b623744ef917704221c3c02b8959134e055c5324ec1989200341dc81af1d8223844f1917704221c4c02b895d1356055c5ef4ec1989200341dc870d0e361c644d7896122ee22445ef4e539ca6231a6dac2b318323fec2df85c30a9a31241e183b91b6a3b042fe92611c1a2b1a760c00d077217cc7574db58ace0d9c2a38665183216fc2e1854d1b6a17cc758c2b3001a0ee4757cf99258d36d62b383c3077217f48b4828d05ed31c64b989750e1a25da60cc5670566186a475cc1911d531b61b18ed90a9e3b32566c6570a8d0ace6368223036e2b341b18367056615747558c7111ae06ac6da4c71856631c2640c56912e531c605b8e5698db06dc19b83c3076231b42e98c711d5626dc2b48fc7139d31c60db82b306ce0d8c2ae89c498db0f0c1d88c49036e0acc63685d91902))) (q (q (ReplayFast.packedGroup 6 0x3364448831b1bbe03a406582f10651377e0e78c4901d2131c66c88910196041c606824906520bcc1228cc11c7d366e30381dc8653073c62480e9098e336444880cb1c7e00342968ceb0c0e0ca40aa8ff28a5b366c38d893b0a5a22da6cdc93f0a5a22e2124c36706ca3da412489dc91230f0400b80e11122037266ccfbb0e361c544f14c0d87820ec41b28afd11c3377c25740e9839e041c62483c1002e2384073822f0cc20b840708eef01ca0bac38a8ad315fa03a4251886308be262a175c0cb189208bc3308eef12c21c4c4a58017039e0f0408382e101c20d941b18afd174603a42518503109a251421c8449128d039608382e1039e032c62480e50dc60bac1228cd907561c5446240e5845e19847778017078203846cd896112521c4c4a584a301360394175824507562312072c94b01ca032460640e59bba034c07288a502aa38926cdc22f0cc23bbc00b83c101c21c54569894109460ad404d8cd91bba14b472588ba99b308bc3308eef05d609141d588e281cf032c624801706c6039c04f80990cbe407c15484a319b22b4c6c0c6750d2a0cdc4e04cd9928e11344a542a9802e027c07bc65f06ca1082073c0cb064e243c02e8423128a117c223884d23ae251a02ecc490196073c19b8d8112c21c4c4a584a3128a023442d8d9305a20aec462892912fe1a6c02e80e701ee35a2073c017078203741b2836302aa46c421e8cd880bb364c00683b91ab60aa407388a500ba35a465685030216366a6c0c6950cea0f041d8836706ca005c36389c10cbe2514254808d1eda364c06e82bb1ed224a2193cc4906ca1c54193865f084d0c9e0e783271b022ffc74dc0f9039e0f0400b8afd01c23046815895e864f073c62483c1076212a46088e9b1b260c9c16382b51ad22494485850312bd3a6e1e0801717fe3db406e8f691d3614b4485808d125914b615a852c9d37228404688a898230d9c1b2885b17fe19d419b86c697ff262c046892490b70d9c1b28c0110b523860e780cb18920d9c1b2801712b2387c47084a3130a1b7c490809f058e02346008bff18211b7e62481cf0196256470f84a3130a041c1e0836706ca005c11782e101c224ec15a86df01d2217c0448c0118231b1c6c940e98cc208bc1b38365221a1b1c60880e918011b7e00b8e9b01350b86330869b05c21b7a74dce1f0782005c070893b056a37e46ee80d3116e392e0aa80e51c4923861b28aa311c137e617582451bf123864e781070dc6073c7568d770d3638b417588dd11c242ea716c017013e38b26bbc985020e1b8c0e78019002e1b747fe86611376248404f808d1c5a0b8c0c588dd02eb05d46bb4e2d8782005c0708afc9c3f0f041d8801715a6269c33a8695066e270432f86610952027c4c28921091e02346cc4e0d86ce42522c2c3670cae16142a0477d80321df26fcc3ab11b9330611181dc98fb268c639c71f139d2b4e56989af0e2a269a569c71f0e2e277a4a8c9d70e2e268a3f9ce3f0f2626fc38d89ba8f2716242a2478786c6163c1d04533929e05c41b38363121e1e1c800879312a21fcc2b485130a65225e32c90328efb3fec0c545af86ca0d8c7854237846e16bc46c4723801a0ee402b8f990be633aa14cc65913120d941b191971f42265c2228974846f0d9c32b8548839f032c0838c4910ee073c3918893046e1c7438b88971132195434a86dc846f1c8c449823721b621ba11bc8850e46224c0e780cb10ee041c1b28017046e09e43be884101322b4c44b86e30caa0abc21486dd228e21fc34d88990ca6406443982990f192b4e11b87231126073c0658877020e31241b383650d521c44569889905e23ab44ee86ad0cb23664045887e8efb1c8c4498f9d0b22223a391c1cf019621dc0838c490782006400683b9002e0a0438d871f0e2a225c4428899111e1b8c8a387251eda1a547568ffd055e197c330805d10d60374432854b013e21bc39181411c951c8e17e813907be083c028832b1982349c65687b508da1e447ad8f90839f032c43b8c4907820d9c1b2800d0772005c0e7872311261c7c38a88851132223c33a87251eda1a5419b805d10d6037443286c713823da4330887310de0ac43be4723819621dc0e7810718920d9c1b2867318e6221438b8899066e1b1c3914c73819621dc0e791f31082128c43f83c107620d941b185b104c210f42248880839f31241e083b106ca005c44b84af0e36224c0d1c5e121b6196404c84268197032c0d181ce9833273c4eb870d13a52e2e38989ce93db197c1b284268a870f0432c854290b72ffc36341a383460d1c06581070782005c4f688d917160b9c16c80e10756091442d4b8b868e306400b80991715306600683b902a63aba5c5c88f11b20d1c1e0836706ca005c5c582dd01c242ec57e8c7d18fe1b1a5c5c8d9068e0f0400b885b01ba045485d8a0293db068c1a380cb0782005c17282db05d203843d7885b911e0f041d88afd10b612b23d7cc49002e026404f81590bc238a20d1c0cb0f5e041c0d1822111b223860d683aa8efb014468c43ab9bf23ab2147c3c3077206c618889ec8347032c1e0801706b2068c17282db01c206c41ad828f111e02645d141b1878600341dc81b08347032c1e1800d0772068c1ad81b186220c5418985fb00ba2e2c47e41a381961ebc08381b10afa2362065c3ab0196041c62483c1002e) (ReplayFast.packedGroup 6 0x1c6c1b383650912107c4ee893b045a0bec0e7809710be09fc0a3810301a622dc6e590b90be6265447580a7031e2ff412c41cf810a0b3c00b8921013209e410c878d0f4a29fc45b81078642055435140e98cde312466c84c7064638fc38d836508423e94333914316f624844ca88eb045609e410c82fd031e1e343cc80a9116e039e19089b881a3312438d832300ba0f041d8836301ce03a406884af130a073c2498da11b5e0e3c1d08e4c81a3312438d842301a2041c49040d19892131c66c83231c7e0b3c38d836706ca0d8c115827904321e340e88f27203e265421386710c4a2dec47582fd20020a4c72780d1031e1e620e8c2cf04f208643ca875918921c6c2638cd906ca051c2139143132a029c06041cf9892131c66c88910cea0c8c71f8337059e1c6c02e83c1076212bc4c284931b2a20740e78d7b155e36c40f78d8b00c21c8c65841cf98920c8c71f81cf1b6218343c041cf82e23124191805d0b4e14ac3f94175936e0da44c140e981ce03a4211805d06c605d40e78da11b5e0e3c7d08c490e3a259c4b189771f3a16bc427844912c9073e02e83630a5e124c078898313161e1c44889631aba0e3c6b1417581ce436c0748423059e0d8c0ba852f092603c44c1898b0af6163c44885af1302258c6ae837512f105d607483231b2a0bdc0ba81cf029235b20e7c05d185636c40f781dc82eb01740eb81d11b1601840908cb081cf039c86d8c490e3601740838175083226120bac3650cce10a2083c3c107620d9447040e7859e312438d832300ba0f041d8836706ca0d8c0738489095a12bc0748e3f19b2248411582790c9e021c793901f132a109c33886250cc62dec4dd88eb05fa40041498e4f031e03443cc87a30f1a20b440387f10a56149c35c86ef0d22177c88b893a81a3028c05480d102aa22da073cc4901ce108c4b480ca81cf1c6c490808d08462612072cba51226021c42840cb9306023448f405d9892041c0e7805d01ce03940ba825b01d23ab406589e30d5a36642118bfe8197041c02e8c4901ce096c0658e1d0b0a073c0ba80e901ca0f0400b87110602248c4df8279058e0a644308147010e35a4328878f0f662bf419580dd022a4a0214cc05d04b60a647e540cb839e017412d817501d203940658107189225744878ead0d5a3664043808d109a17844a242a992a2255212dc2a900ba19540ba8673039e0f041d8836706ca005c2d8825b13821b1c34d80e101ea364c0778d5a8553017432a8175039e041c1e183b107721b8c36e82a115f905d6072805d002e03e604f85e10131039e073805d020e0f041d886550d2a3bbc36e825b0b61039e02e83c10762005c07280f90bc212bc04f80e681f3017407280170132039c074c3c107620d942578659084d039e74d81ce81cb436c02ec1cf0196041c62483c1002e03a407c80e100ba039c072893b045a0bec15a81751c7e131c4ed8ead0ffa1ab4727866f0552303404287230292040c06988b7064233ac2649189026e17cc79380a311d609fc0c7820f1eed0aa6263893b056a005c1e080e106c60bc42968eff1a2e13244ca842f1d3105d607381cf01f2039449d82b500ba005c1e080e11892387c0ba8f6d116e034c6078eef05c2198417140e581ce017415480e5064e08bc3308eee8553039c624871b00ba03a406583631c7e1ff472782a90ad215b44df8b9d1c990aa607381cf01f224fc15a80e91892032c71f8017078203840838f0301ea0bcc1788d9d048a3302073c05d002e073c1e080f901c203a4065810718920d9c1b18959125219ac11680e71c7e25746668ead0ffa190c35586ad0e32393c4a58ddd114a311419081350992177c2f989470e0a23ac312818f0a82253c77585130dde3c2478f880108621882073c0cb12b2017419b8eef0cc2039a072c0e501cd017600b81cf078203e407080cb189214cc4ac89610e1a2574175805d05522bf202ec0cb0a660bac487895918922584386895d0d5e005c251809f00b90bae62480cb0a6625644b0870d12ba039417545339892073c07c80e919b214cc38a8941056a0cdc36f885b0cfa3c0a42dc36706ca1b1c6a6867718f6270c2b489ca8dbf1b7c15483268dbf005c0e783c101f203840728afc8a67312466c80cb0d5e005c0e783c101f20384083893b056a0cdc0ba82e105c637e457e42e386ca2a8c71642e1839e0d9c1b280170dbe128c3638921013e26140468c0082eb073c08380170dc61b7c2518921013e26140468d9281f3073c06581071892005c07c86af02ea336434d82e11a5a027c19389851242273c04682c71aee216c6c941759892032c07c86af039e041c00b895912aa2584386895d0d360b84696890f013e2514324805d011a1b8c7fe82af05c614cc4a7817511891abe569908081f3032c624836706ca27744af832901f2131c4ac8f8512b903e60e7810707820ec400b82e10cbe027c2548afd205603e2194c891063503a60658c4901d20ca44ac895d0e1a1c644b0894b11220c6c0658329189203a44ae81071d5a1ab435783c107623a9c2578e9505e6073c06580e905e20ca44ae8c4912b21c344b081071c7e3ab435786ab0d5a1c644a588911bba2294622832109921c14312810706ca109c1228d9a9bbb24a41e083b106ca034c14d8ddd1bca1eac17884af0ef22eac09d881710990ca662480e9098e)) (q (ReplayFast.packedGroup 6 0x1a4416183052485043602d8227014503a607488690586230a074c2d7058221ca073c1570205028e02d8c49014e1c643358109012e0d9c0068e3f12c2252c086884d050607b4494822d01d2311419084c901ce177c2f985ed0c0e180c7aa8891026e18944758e4f0a82028c181818f129e1e74402914c81d3025c0538c490e32252c086884d03da24a411682830212258402d82090cd622940528305042e03a4182822d1c7e464c3d48223043a359c7de88ea842f38fc2ef85f30bda23ac7278051230d07b6084809712c2257c2628455128d043662480a70e32025c4a5810912c204e40aa88910636041a02dcc49014e1c64084809700b625844a583291892029c38c809700b6252c084896106c6043409a8155128e1154426410d80b6029c09c8107802e0f040718097114a24a43488877199a0a6c06987a90f561e443bc8bab0912124c4a28107109a0a64487842304fa021410c4107860a08b4084809712c2312471f81072325016e62480a70e32016c08688850cd604240ab815910ca2264447887310820c1412d8217045a0a0c05285df0bda21ac4458051031e2e840f68807041a453443488890b12170c5ed410d82120f0400b888502ae0374060889880b73124053871902120f0400b805b021a16ec18380dd018104360ab810c850b0c3c14282d906a9043600b83c101ba0c3c08682ad0d420c9e02488e2821b0c3c16d8fb080b7312405387190212043449889391282055c0ac83151146212c141821711ce096c2f689350092230c5cf890b04560b54043805b0f1a2ea212dc159001a40a210bc3150b2e17cc957410d802e0f040708217058608b4053866b02720424624800d04b616ec0ab81591176218c18280d314fe0a0c05287ab0f4e1d5c3bf818d021a0144298890684b731240538719001a0ee418a8b9f04b638a4183805705fe3f6c47a430786c6054c09a885708aa263217fc8ad02ba0324171425b86ca005c1b1815702b2165c04c900304b60b8c42184551e1622aa171c0d300a203d4650425b802e026444f884711ca034c0438ca100c2355a10bc2c3045a312405387190cd604e4084800d00922344471815702b20c5444e8845060a034c53f8283014a1ea43d5879b0efe06340868dbb00a222f2053c109012e25644ef8315014e085c5cf825991ba01244494217812e25641a3810913be3124449810f1c52055c2cb8891116e3da449d80d3058632fc0288af3042e23f2087c2e31125040e1138e28814f248404b89590212277c62482ff1c52029c1578fdc814f025c4ac892105fe029c081885f021e2ea2081c9a7012e256408489df02720f041d8801702a622dc06e8893095a1244060893b060a034c5d680850205030618a8fe8814f025c4ac810913be0c541e080170f1a1e94053885f02a622dc06e889314fe3fa449d40a78212277c1b180c1014a029c45b8135132903063ca8759124209ec09c80c1021f021c4494109812e312437482590b76306412d870d12b2043c490810905ff04e40ab8159116e217c44980a504f6021c16a821917fa1e52084c22702120c3c0fcc28d06b50426624870d02122994480410998921c3449d822712420af4183868f07820d9c00b83631f7a1e9c41c828d06b60c4c45b80e3200232044e385e31c2e1bc40848dce821f096404b8c4904b61c344ac86e9183216ec142810f03f200341dc82fb9f3230f2171c22500922372087cc490e1a0f0400b813902ae056445b80dd10be224c052810f12760c3c16c8fb0821f1a3c1b283630586043c25984bb08722652170c00d008509361e183c104de0c3c126429986ca205a12dc25913b631243748c1905c2262414c859304b631c214ccc4904b21ba41b182e11312276c006927118e20a6402142e1989209643748c1900ba0d8c17089bf06d20b8c4ba42e184b2276c62486e918320d8c5ce845d18e10966624825905c2068c124805d2452079a170c9d30e1e268a12cc2490b221f82124c09700ba068c4aa89451ff61e1c4a783691285025e02e8c49012e1ba43888cd91c3a1e1c0d18ffb12ea26241b489be812f025c6248249064609644df82e11c9a38fc175c36305c7164c1d042e193b601741b4898904b70d8c233829910c109661918249012e09644ed8c491c9a0d8c12d845d13120a6680f8451132d096e4ed8c491c9a119c4304259849231241918e3f06c62e72124cffb012e01744df81a313120da412441a386ca005c0d142499f4225d20f3c17503cd04fe4bb89c306d2262a04bc097027e25a444741e79f4225c20e8c8f906d223ba0e7c8b106d222a20a3c36706c640044b6413f98921c6c449411180ae0802083c0e90bda17cc727818f11d503a60c68c491c7e0d9c1b185651c9e063c475831f24e50346391812e812f312438d8323002e0b3c068808503a238fc2638cd91122025c04c885f21e2026c124814712760bec08388b7064213248a080e8820f0d9406981030912108204bcc4903a2131c66c8891064638fc04282cf0e360d8c08388b7027e096417f8097203e24840e78995045609e410c893b0ce202a43c6878f0d42257c3cc877b0f662dec25981110656079c4754259827e02141678017013e2614124849312760bec069810283a3005c0e885e121b6027a0e8c01724f903a672780e90cde31242638cd911220c8c71f8085059e) (ReplayFast.packedGroup 6 0x380214bc3c307620d9c11e8657030a0a5a11bc36306ce00fc2b3900d138a15b42b48971136e06ac11b408b86c60d9c01f8567201a06ac4e2808b139e15b42b48971136e08de020854710ba198c22f898281170d8c1b3803f0ace40344e289d3035601743858209002e08f44db856b0c9625c402086bb10ba260c11b822101362554129814d04fe247c164808b17e908de1e183b10ba608dc4e942978bb2150201fc1b7007d06b641382b71fa60cb201fc3c3076200fc2e98ec5007e26dc0d68eaa842b3c8c0d6c1ab1cd100fe1e183b106ce0ee41b182150e16025c02d810912ba278c110821b062a176401f900d0a8217e43128702807f0f0c1dc81ad0af2160401f42159026273c0db89d304120d9c14b8221042a25bc4aa88fd0cca0a6214bc9d307860ec42ec88d90a8a38340b88297123d0a6648f82fd05022a7214bc2d302650a0e1b386410c96190c2a489ba84f7016c38589731256244415e8a9e84b7228c15e88a0849b0b2415b890a84933c340318d26847b0d9c566412d804604b2116cf871c81040e134810284570c7c95f4219862a093210bc7310e45080e22c8d1e83db3fe4704418d879e2b420bdc653047905e6019838482eb0b3457540e5872e03920a2c0212571014e3878052815702ac1df413d8816133209dc3150405016e354805a826b08bc8e6408f81da023a096c1c902f1041e1ea915e8207098477140f987ba3e42074c5170289039e7fc875081cb0f3481f40d187ae48f2056c397092902a67c38f5e814f06fc0bd40a586ce0d8c28d405b814a016c62480a7015238a460e85ba8153034405680a901a700341b18ff3074102b6056885d01a3010405440ad815a04244eb85af08aa264a065c45510b902b605389ce815302a44b880ad00ba0d8c0db8c04815b029408489d7062a016c04b8f9306b502a605380a500b6042462483c106ca0ee41b1828d044e307460a835b13be31c41899207088211444cc40a79f42029c0d180a5021201740549229027d02a602d80a5052204b40068043036e3e72053c0a50522016c084896913ae04b40538659036e2762053c969014e25c47fd817500b9029e02d80a5052204244b489d7025a0cdc18a867307860f041b283b906c6029c3f091970d0e15fc312862d0e06134c2fc80ad0915029e052829122f625a44d1898308b62172052c2491892025c02d89590e32252c28780971892256438c894b014a243c13e822b0212258426284c9128e229405380a9012e25643358c491c7e04244b0836706ca1a844ee911916f6177c2f688eb1c9e0c240c7879d100a4534223894f0cc62512053c8a512b2032c43b40a58212025c4b08c4906ce0d9486d89590e32252c43b80a513ba029c4a380d109922294083813b109a0a64223894481a3025c084896100b6436c4ac8c490e32252c4488e3f01a6034445240d386ca0d9c084809712c202944ee90db12b221dc08280cb827a041a053c36506ce042404b8961014a277486d895918921c644a5887706c6131409a8f59114a041c09d884c814b025c02d90db12b2312438c894b07820ec43338b928147061c2a3405b812e016c05180a51296255405380c19ff6253c02e82970bc225141b489430b1e1a2a053c955109a225c22d8944814b028c04b805b0346251408489610b5e251c1e083b1001a0ee400b8877095e124c05290db1f3a0554487809f0ace015c0468cb100c22b8c6c540a5928a112442640a380b604241e083b1002e0a4405181a302b2165c257809b014e0d1c0608e5b014903061d881a3078212bc08490db131622644928493011a49e2052c34706720abc00b81a302b20f040ab80dd0b2e0a44339800d0b5e02f413b818d1fd2030486d80a48183068c425892d089224ba052c01701360f0406e80a511422124437891301a602245d340a5845a005c04d80cb01ca49e42498851115225e413d80a517520c1406040cb845a21fc432884111020c1413d80a5184603063388f78814f005c0ac809b0782055c06e8673001a07cc44c8315208216bc05e83371061028e02d810907820d941dc8363014609b4132831506260c3c1268339135e250445d84d70cb611044928999057a4a72051c05b0522396c051805b05220d5400b80a701822e7c07c805b0a86005c16d83c101c23fec06580a300ba006400680e701d2152c43f8369201e14da074c49101ea1e02073c5431ff601744ce897d06d2403c4b340cb87820ec425640c18212016c0518ffb0982030486d82f48183005c142877d0afa238c60880c0814f028c02d80cb11b20f0c1d885d9014e15f2065c0a300b60a441aa83c107620b6c5cf84ad0f5e150c06580e9002e0f0407089a3123e24e4073888e81d319cc2ca91d481970a4402e89d915be195c44780cb136e14bc6d785231b61039e4c18fe71169028e11080a300b6029e86d877c81470d1c08483c30762089c2ec805b23c6029c88183c1095a1ebc05140a791c6249416989b081470f0400b80e101d226c40f9886880b73124053871900b6028c07381031c520894086c8d100922212081c1591082217411280491089039e624805b01460cdc0738103042e07b408680a51169085e00b800d017e0cf41a6818d044e306433a82770b5e02f20f6c0a70506016c0518347189219ac073810d1c52306445a88911ed2223c49c80d3045a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee42fe88ed041e2b2a0a0c6e906ca00341dc80571bfa229c7ac896509763cfc77b80691a91044619b8053010a00fc00683b9029e051c0a085df0bc623b41708987022105060068043010a019401f836706c64004029814f12860c0402d870b228a20e43c786e9078600341dc829303b605047cc85fd1a2a018c7764141852620f47e988390f1e016c385833722d2261c0b888a70fe20504488825503060b3446341db828e084410788c711da45a40b8818503063b020a7c39506c630141b1839d1e0d0196084800d007e010c19b83b900ca400c02b81530332261a032c109001a00fc02980850dd20a34021836706c640041e183b91f3217f430b80651efa4b1c60285a700b61d1c3a1868f0e160cdc0a3897311da190c0c785e3029e20e441d87ed10061ad48a682af12d6076c29f821880cb00fc02980850dd20d9c1b1900107720f0c2fe8617001a3e64084828d00b61d1c3a183c1076209ac0d092c703b60d2c03281a90a8e170c3318e53094e30143198967091a258a0d4c1a9136625b42b789c6840b224c445856d10f5076e01f800d00860f041d8801706a6054c82f8bd9095a2a120a7c5e30615021602d805306c602143a187470e66277c4d783a108c225da042c14f00a60d8c0428991074200fc006836312ee010c8eb8c0513320dd47668d2300d23c1a042c05306c60e84103805b0e621cac029836706c6400401f800d0086076c04289c708c2267a042c08512b211844a5408586c602144d389010802083c6028ece810b0d8c2b68ee1041e23d48eb808511e1076e1b1897312ce11644b1901f1c29053e0298337007e00341dc8f990326042411583b9001a015c7cc836312ee010c53e89868213014c9384097812e05340a7894a812f21340a88856810b15b420083751e59014e04b808500b61ccc3a386050c16014c18785930b120d9c1b19001007e0424957827f05b6016c30581438366078a084c08500b6182c01f8204810b025c2c9859112ea276c08487470109014e11e80530bfe06cc66040538b26025c2c881090e8e014c4ba89db010b11844d540538ace164c2c88589012e08f408487470e6608dc305803f010a014c495893b08c224c2029c3410e8e00341dc8143028e25cc4b5896703b6015c45392af00a623b441d8803150d076e0a98465109d050e1a58337001a0ee40a18e811d2e01a40ed8f9900ae048408d819318de413a0edc3631a320e2c68d414385860af4437818303c5021604b87470c1608f42c9828d007e00341dc808506a60c4c18892150abe076c0c1825b04f60af448888e50286246213dc92b1262239c0a1c401028502162b385930b22025c11e87470e160f041d88017055e0b9425680e105360a0c00b83c101c20064006827b010a14da14dc9a71232221454f8085810a2072141c59108021184449814b092238ca11bc9df12ee11844d741098b26025c1468337007e016c08489e30cea08dc818423d812e00fc6238205200616242c9836706c6400411e86190e8e1ccc13fd2c7140606cc2be88c711aa235c47188bd11a214ac2f184011cf108f604b90030b260d9c1b19001066e00fc1e183b90c0a35442fe8c81046f0c544a64205801a0ee47cc921520e61814090805c835b49dc1004097812e181401f800d077206b47cc921520e506b60d6829b0366025c3028591007e0d941b1820f060a08dc13c828104fe2484480885f16fa064c1038205060e37f44c2826d088211144ca4237835a0a6c10780970c0a164401f8237035a0a6c10780970c0a1c2c2c48567007e0a0c4df89050c8a064c1038205062e0c1c33f89e305f224fc45c881f047a1a4c41a8997097619b2141c03f053606b41078305012e181414182c1060e11444784307832649ba141c567012e1c2c0d985910c160a0c33f881f106a00fc14d81ad041e0c1430283070612081c398846111e90c261008906860f06b414d820f012e181401f91f70402227c25d823d11e10c1604b86050b26080447641ad853606cc04b86050c161c2c2c485910b26159c01f81ad12ea25cc14182810cfe209c7e98305029221ea182c28106122f3c17c92af11d906b601f8363035a3b341cb8eda835b0a6c0d980970c0a182c38585910ace0d9c1b19001007e0b640d689c9138e0a0c140867f104e3f4c182820111f50c164e382811392025c3858051177222cc16782c11be906b601f82d906ea025c38585890b22159c0d682fd060a014416088b7060e0c2614083330f6a208c33f86430c8a26fa183c141029a475c421430585fa1c2c4ca8997131e190c140867f103e209c3ff8fd3150e0ccc4cc81510e6226320d6c0970c0a1c2c2c88567007e08f44ca899711e2190c1408193040a0c5c33f82f9035a24ba181cfe306650b66683838b1a150b061b2836320e10a6e2c98299928616444ac8fcd047b00348eb8ff2846f080448040c1a4ee3e6201fc03f044e025c30881ab018248ea04bc09700b62572060c03f044608741dc800d1f32089c1b38363200249c402180c1046e1e4c3078c4900ba3014726423781820f0c1d885db0352022c7278c4881830f0c1d8823d0bb6022c04b80c081170d8c045896b11aa30141d5408b86c633a4031808b180a0e54783408b8c12051c7008e56807f022c1b18367007e159c80683c30762271411b89cf052e174c4db856b016e) (ReplayFast.packedGroup 6 0x36d413e818f02f643cc377410997d22532065c03f18921cfc3a0873b134611644e740afa30a2fac0318c62814b273c223899280cb1fe476b405b82b23dea029c02121cd004e1e18013001a0ee400b8363033a2e3c2fb403f807e0f0c1dc80530212064c032805b0222072c0b881dd062202bc0c281330196029439781fe8267247c16a888e8197016c385836706c6247c4e781330ace403411540af8212077418881cb02e2044406585a700ca016c385819300a600fc1e1836707720d8c3ad8197040a093448f89cf0266159c2a0880918ce188c315898324aa478422f80af10b908163ad817100b61cd4102824d91b20b4c48f420580b61c2c102891f0266273a102c5a706ce159c40489a3139e11644c141dd839605c408880cb00ca016c385810900a60d9c1b181dd0eb6065c3a58f6311b2255448f89cf138a0b3409981ed8ace15b473e41dd8396032c03281090326014c01f83c3077206140ee80a5035a17dc029810900ca032c0e581dd00b61cb418f82e10b4e064c01f81ad03fa04840f6825b18ea47420f6c065040a016a0d6c00d077206b20eec05b06ce0d8c3a58f6304f5072e0f681dd0222032c2d380650212064c029803f07860d9c00683b903c61d6c28081970a8a163431181b90086261c02b81cb06223dd41a941cb86ce0f0c2d381e30eb61404311805b0e96072c18f8f748397169c0f183b50536071c0e5874483db077406585a700a600fc1b3862b0a92078c3ad41dd8196169c0b681ed0212064c01f828d03760c44029800d03ba163413f804283bb00fc02980cb0eb6169c0ee41ed8196169c16c811180a6032c08885a703060b0a088c3c306ce1d6c0c386650a01032e0f6803f00ca014c1e183b10222174c0cb8283049a042402d874b063e064c0068dbb04fe0b04065424d845e08c45f2824d1d2d07b6084805300ca016c14183c3076204442e981970e960c7c1b3875305c2064c01f8365001a07f46dd907309921bcc14a82f113ba0ab433181ed022a142a14ac36706ca08bc75141118506044414a8297050e0b6617b82c3807e077214ac2971d3a0a0c032805b00a60a54143874b2206093214dc8c5059222fa14bc109032600fc14b424d849a36fa141c1110212064c01f828d052e04240c9803f051a06ec032805b00a60f0c1d8800d0ba617642bc858d008607641888193078200341dc801705b636ec83980e10c3e1bd429a41118212064c029803f07860ec408881850bb20a0c14682978536280a141c3b100a60f0c08881850bb2019402d8109032600fc1708a03035e0a0a088c05300ca016c14b82e107860ec42e981710212064c01f83b905b20b0c0c18111014a0a547fb828303f9044602d836706c61d2c7b1811085c319cc33a874a85b30d9c1b18f6102e2064c161818304020a0c14a8110858700640c58a03050e0a0a14bc3c300a60ec42e98109032600fc146829723c20a6e0908c7f05050a5e14683c300a60ec42e98109032600fc1dc87fb20060a0e64a800d0772015c0908fc91dae4714789427f83260f0c00683b91b7641cc3fd898684f705c43ad81830221032e4e780cb132508de4e7822b938a15a44db4111938a25544e789b70222247a0ffc5f703fd0426029810907720f0c2fd814d07860ee42fd89d711fa0ee40068f99007e27142f1822a832f162c14b410982120c5419083b9001a3e64029803f17da23f481d88b48213014c1e1836707720d8c032805b02121cd411b85f9032e15845ef819706ce0d8c2b0858304b615e41dc800d1f3223f44db827f032e0d9c1b185610b06096c33a8c4b04f509fe6928d3b0a5606cc671427b80a2475445a425b934610044b8423780a6019402d81090e6a08dc47e423d80be386a11bc14d077200347cc803f045608dc0318053134600fc4e28237080225c41dc800d1f320f0c1d8836300de3424683854f1a2216342e989b71a2614ac0d98cdc846f0ee40068f9903d333e40f48e868457081c776821980c234f2103c06300de34520a6c36706c637ca084c05312aa014c5f68109007e0ee40068f9906c6381c0a6820705b2019c1c68ece829b381c0a6885d008225c2103cd0900ce3b6a102c05306c61d4c2ca83a08213019402d86e9077200347cc803f06c63a1c08484dd0a0a141c92f8205258e018c6878d0d216e11ac21792110f7508161b18202821300fc02983b9001a3e64032805b1d0e19d41e183630ea602942fc81090407018c684410980a6016c3a980a5138a00fc1e183b102120a5c2e982030a9e31b492e8efc8407018c6884109988216544a6406593a6014e084806500a625d4101899708a61144222886113b6474c4c44203801a475c02141a99ac206a422f845b134d06a642b820310bd05060d48141131a11944ca41a990ae217c226885282ab0f041b283b906c610e421e80b909ad053e0c991a2828f0cec0ef414188aa113c4d341118ad239aa032c05306c60e840324085801a0ee431b813703263e62032c065010a1ba402d805306ce0d8c800803f0782003400b811104c609cc33981bb0e9a010c0a081a9030e06140cc815520be141c17b8a85040905061b18c69190e324c63d838b00e205040aa8c288223014c0428065007e04440a7814683b728c47cc414f86c621e20a3c33706ce0d8c800800d028e250c0a78043130e05020a7c6e90786)) (q (ReplayFast.packedGroup 6 0x6641b383650d820232065c0890016021404b8165184200fc1b38365110a0424504808d821e18fa044c00b010a025c0b28c21007e3124044894b011a03847778fb312a10236442800b02ca00fc00b865f0caa198487880e3055e305a044cc49001602140b28097007e005c04481470136032c32a8661011a1aba065c7170016034c610803f01c23bbc07b889913162ffc06540f787860ec41b38365077208bc1458eef0c7e0a8440e88988113002c0428165012e00fc07b884d10ee005c04d8945091e02246b640cb891e35b2042c00b007e021415780cb0cbe1b3432a866118921abc071808d021b251422c8958811b005c04f8c730e3e1c944c2889312422404247808d041e362a071c00b0d5e00fc4a5888512fa269c48c8149050205ec4d1878f0e4a1ecc47a820f1fc9032e042800b007e032c4a588850292038c084c00b12960abc01f836706ca1c2c368816d0d823bbc33c86770ce616cc4d7898d133e269c1808281065e1ed441180f3133a15042c3845112cd03ce32285690cfd032e01f80cb01c7312481a80e1801600fc6c086ae81a719cc33a86ae8197021401f836706ca1b440b686c11dde0f041dc9053001606640b080af022a09bc13a867919ae454c0658c7919aa2202065c13722a62bf2042c085002e00fc1e0916a810b01040058019001a0ee400b805b11ee21dc4428537033205442008c211c36083c030886b1462332202dc019001a005c06491d703e6221429b844b1101002e02d80cb002e0f0418780e1001a0434042803f0016156c02180e30946034c4c140e381ee005c43f809b03e5002e02d80e3061e0c4c00683b9242a09b4042803f06ca0574005814f0cbe03ca071c0cb0782016c18a831307720994137826d021a00fc1b2836306b21d040848a9109ae11048588869153623440a58e108197016c189830f001a0ee490a826504de021401f836706ca0b9c363818e80b7043402d81f900b6038c086803f06ce0d9436881990d822fa460d819e80b700fc07182e905ba0b9c086808506ca00341dc834b00b6032c0a980570266063e551814f802e0f04070887f1152027c49682e3200623ba099c0cb007e0f041d883650db212a4079c0c9084d032e1a5805d007e0ba4173810d010a0d9c1b280170132053c32f84290db603cc2be854919de2354065852b1812301c36340f3807e021417382e90032053c32f801701320d9421486db06ce062c0d9854080b7016c0a740e3821a00fc0718741051a0d52071c10d210a0434042803f026625f4079898b031e038c1aa418f869e0a446248713130903ce0998627010a21fc086803f001a1ca489d835520fa44ac08c81cb01e504ce099818f032d072e00b908e831f00fc00b8363019202649348270826727b401f405b8cbe0d9400b805b09460264214410f8782005c34d86bf01c223da086c10d06920cfc1a88bbf007e043439f88d2821b00fc19b81cb0cbe3bbc0c78225021a0c9c44c410d821a00fc6248713047e043c0c7410d831e0894099810c831f04cc624821b031e2e2c4d1421b866e00fc0e5865f1dde275a0e5c0850396260a0eec6551ddd04ce0ee813283ff00fc0efc36511bd077601f836511be072e1128085029f21fc02488ca828f03dc01f4133810a00fc088c3650565042613782651522051a071c73f1305032e1b3836517f22fec363401386ce0d8c009855c810b0f0c1b383b906c6032c38580e30222021410d85f9036e4032042c28f051a017401f83c307820ec400683b9002e0d541ad82dd05d203840848193200636ec895811b010a18b409080130bee15e42eb4109851e0a341ad83b907861fec1b3800d06c63e642fc900d0b060422088c413007e04ec0a681cb029e23f40ff84130222072c1dc800d03ca3e640a6803f0266236417481df0b9a08ac0ec81b31df6353c0348f468397053401f813b0442086c19b88d9040a23f40ff8c5903960772102c69b061e0b7415341ff93ae178c4e241dd83563a7a0e5c3c106ce0d9400b82e7068e1b1c04f80e1103a223a0c7c23f007d044601f823f139d038e065870b00ba00fc1b383632002089c7d980e3138e044409d818f13be26ec1b489730b2618542e388dd043e24042f18133841a3a42088c03f1f660d9c1b190011d8e0ba412c40e3807e3ecc113836706c6400419b80cb0e16104c1b2800d02223bbc0718ec71902036c19c8193200636ec89585970236054c8c840e3866e00fc06581111dde089c146870b00ba104c1e08019001a0ee400b818f01c604cc17382dd05d209bc13980e103160d6c0dd90730b263fcc7cc813f02a6056438988f5110a0bfc498418f8b1216fc30a4133819604443858413007e038c173818e81c70cdc01f8eef044e0a343858019002e0d54071826d0266062c005809b1fb1065e006905e8267065c01f4111807e089c38584130032188c32e8661022204cc0c780e30316065e2e381de81c7005c1e082270e160a341aa8313061e038c1dc800d24f63e64592835900ba06ec7f9859302b2032409f86270e2603cc442418f844e0cdc02e803f00320ba4546818b0c2a15f42c988d506d2231a099c22706ce0d8c8008337051a0ee47638c8101b60ce45db4111807e198432e86231f66089c1b3836320020cdc00c813b1fba1c942ef82af05d22a340c5857d11ae22fc45e886911aa) (ReplayFast.packedGroup 6 0x342005c08500b6002c01f8787001a47cc021400b8112002c009805d189202740468017027e1c5404b8984802f022404e8013007e016c0458085066e0d9c00c8365001a005c33a8f6d0e4a085c77788910d8e19847b4809f0146229c476853705c624aa051c05b010a085c01f87251eda0224009805d011a0292045c089013a0214009805d007e028c4c2808b012d028e044809d0016004c02e8c490e2a028c046813e8147022404e8085066e004c02d803f0d2a3db439282171dde450c7fe80a30112004c02e80a586c6073c05280510f150296044801303a20172051c963088e259204ec2eb0109025e4b9836913750236042803f011719742c4808a80170214005803f011a197c4a2801300ba19744a7836905d6250a046c085012e164c0464097811a002c14c8084811b49c4005808b129e004c02e805b007e250c1b481df1289022e042803f06ce2c32042c00b12aa016c0098c49010a273c38a89d70112260c2d780a4811307fc02d4085802601740d181e71ff6004e01f805b0e7a1ce400980850cc2028c046808901160a0438580970602032c04e8332814715341b38567014608da065c7b5104602240458281007e016c39e870b0cfe191c088408d810a022401f805b0e7a023204bc05b007e1c9c39e89d6810b016c01f87270e7a275c01f805b0e7a025c005820907720f0c39380130a9a17dc0428bec812f025c044830101160a04009805b007e1cf43858363013a0ccc3da882303da446a04ec149111d025e02d803f0e7a247a045c05b007e1ce439e89ce8027016c01f87390e7a273c044805b007e1c9c39e870b06ce0d8c4e289d700260c042b38097123e192488d881f1042209c41a878f1fa60274045823104ce24e42b28693110d022e01f805b0e7a247c393867701121c2c1e1836706ca0ee43608a910c7e19744db8f5b11b2022c49c897f0bf6053204ec08900b600fc393873d13ae0c04385868d0dda177c0a64097807e016c39e87270026159c04489d7060219dc140870b00160d9c1b28363045e198431f868d0d361afc49c809d103e209c41a8fd30dda025c2ef8f6117d9027633f86471f4a260a04bc147065902365e880ca8113016c01f873d012d016e005803f011a022462480d30e6e2564005808d0112312401f805b0d7e1b2c4a5836706ca0cdc31f8679089a251a044c08d001600fc19b809d0d5e3bbc32f808912b1027604e80d3811a025a04ecfb3007d023619b803f00b60f041d884a90cbe002c0468eef01c2038a046c05b001600fc1b3836518921b4c36586bf013a036c777863f01a603cc0468529084d02361e083b920a619e46138c1f01ee0424163808d1131042649284b5122903de48c82c7110903ce0a481511109036e02d803f0d9e05b2069c62700b5027601f805b0d7e1b2c369836706ca08bc31f867904c619cc545814107820ec47f5408b84f20ac43fb823b04121352042c1930359016e087808500b60cdc01f8eef00160d9c00683b906c6088c10e8fb320023e6435780db1892183c30885410356022c46a88dd117a235c47185690bc608547a7408b86c60eac6028e0080b7034c005803f0cbe1954086803f0cc2195432f80d300b6244c22c892080b700fc32f80170cc2016c04e80d302a2195432e8641021e02140058019001a0ee40b28223043a062c7cc808b0e3e3124307842513e233ba045c017013a09e4084885f130a224c043876f1591016e0698151007e195408780850446016c624871f04b1016e00c810f010a088c10e83b9001a3e6401f865d0cc2062c00b83c10c1e1844366804122d6022c02d8e1281a7043c042800d0772034c09c821d05f5034e005894b021e021401f80f71232034c3208223043a234447a82fd0265034e005894b04f20cdc104803f06ce0d9477789af0602034c31f869b12620ac419587b50f2203cc2e385bf11a23d6c4ce40f7821e0cdc042800b007e198477780f70c1e183462488190d5d03de0878337007e1984777800b12960214079c0f301c23122079c3371dde26bc180820906ce0d8c38586090c221cdc2a0855d134e267407b899e81a7252c10483670cee19cc069899f134e3124140860f0c220ccc2a087b5133a208c079413384f208241b382c506561ed43c88f5b047626740b8865d0f59043e005895502660cdc0718c490016043c1b2803f06ce16cc36086e50d3624e4042813304120cdc0718c4900160d9401f83670b661b044d18151028e3a5c12a87b113ae20d427391ea828f0ad44474133826600fc19b8eef0cc20d940718c4906ce002c2d986c1021e1a547d78017013e05840a54133807e021419b8eef0cc20d940718c4906ce002c2d986c1021e1a547d780170266027c0a3814b982e223a0a3c00d007e1a5419087091eaa0d9419b80e318920d9c00585b30d820f0400b8c3522d604da099c03f066e3bbc330836501c631241b3800b0b661b0408786951f5e005c04f888f182e04640f940e3801600fc15481dd01c5043e005803f0b662a42084c921058a237207bc281060603ca071cc7d12a903867d986ae8197084446c409780162552044c1a91ac2475c22c8256810b00fc04280890cbe19540d440898196002c042809702ca308401f8eef011221040aa844f110102361e083b90cf2414c61384b511010226044800b010a025c0b28c21007e))) (q (q (ReplayFast.packedGroup 6 0x7541a3823f036a008c04786230c5e236c3fd408f83e2096a011c0d300c6360c75c8f6f0046371473682891ce5008e7b78ea500460e3c6e6808f1d690b0601582c100c60b0e74b80fb1b0508961f082248583034c0318e97058248ec16c8e6d22260b0a16cd11324760b561ca82691d490b0e1c78c36858336a46bc8d971ae20ace1c782698a4e09961ec8052837f0d2c28441bb933610e423b84ae832318043688b14805700ac087c06302dd00c69208287053100ae96380d3005600c474b83d9021e06441728d391a16338c69b8cc3071e149c0e080f100a50646023807922aa06440dd410f85ca34e46858ce31a6e32bc1c78b9a80630f640188d391a16338c69b838f038a043a018c06105aa39847728ee90a4e0e3c958402b81a60dcc0df803101a609940df918b258e18041b983a11f4e09a413a841306e630148d387bb0f8e33e4015806112663b9a0dfd2c706e63a5c0df80c90742428484690e084d309a469c8de705360e54534426980c20b0c6ea8ee91dce0e541f6426587c2034c1b9859f04ca477436d81bd0ba609a4018c0c90742417c850803122aa06ea134c51f23164b1c13482b304e909a61ec826900a603d41618de684d30f641b9838f13fe0b6469c426587c20dcc0ec85d704ca03241d090a101120262132ce97258e06fe01083d904ca34e46858ce3195e0e3c0df85271b9109961ec806105aa0b0c7308ee901f6149c1c78052837317548989128824b1c5454940d3836606dc0698047037217fc2cf83fd0ff600b490a8057024a00b4160422b87c211ec0cf41b985ce09940b7c06f19e1034e11582e70332034c175816f02623a1c134806b1c5505be1fe802d242a015c7cc8037008a05dc0ed8041037242240d6807702de18e404d426984d201ac6db426987b20ff40168057020a01ac14b8e330f2e35aa132c2e719f104c60368a2a81a708ac17e804507fa034c016826904ca015c0cb813085fb0b9c175ca7920f201c40a0422b8bfe167c11582fd258d08ae17f8be50bfe167c18482ff07160bac11582e7060a32f4686846d004203c406d430580de0bfa115cbe507c617fc2cf83e10db608ac2e980af258e147c6d183cd071612b425784dd0826418c1b542eb85fe0b9c2ff859f060a0bf4963838b0616167c2ff82fd258e01bc0108cbd05d63432185c3e1079a03240378021197a337474080ef1c0a07243b180530f7e147c8ab85d308260c1e80280a0860b0bfc5f285ff0b3e0c1418492c6860b0c1417f8be505ce17fc2cf838b060e0c261fe90570ff64a12183c06f197a34346548d431d010c1617f82e704564b1c1c5830380de33746548e810603072461b42ff85ce17fc2cf8cf905fb01141fe802d20ae1fec0bb928485530f8423d82a90ba50bee064883f237e045c20342e780c60b9a086c3cd07164a44086834b09ea3a4a175cc4f05d311b406d42e7836e0b960308e8685bb159c571423d80c208f216cc0611dce43dc6ea42d580c2072473042c380c23622160c17721110ace3318e27084d0aa636a86c316ee45aa150c0f501de357a14dcd390cfa34fa14cc07921c107de0918824826704cc0fb42978382394214ac6950e4e1b82148c04700f2006a147c5f91fee07f2068c16901a21b82141c1bf1ca107460cf81d118b50a060778cc4848b091404c40c1805a030213fc5a1048a032441b427d94c2295213dc6db14bd09d61f091b2824f416c91c8127054d09ce0eb8c2e84e3075c12b421787c2180410b4267883a4172131c11522c1096e0fa82771eea45e212cc22d0a51095e300919c812301d4075809084ab3dd47e1424d845a32d211fc1d522cd08ee4098752846f07246794231823e1d72115cbe501a5089623d90a2843f07943ae421d8d9e3c04587421b81924a22099c3f90265077e190911c826711fc2d2814e81a70ff41f0859f0bfe034c0cf87fb0266368c0ef42178b3e431a10ac00b04ed07fe67080b71cb907e675691531a0107de1fc87fb1f06053a0f6c3992189079e01080e283bf1b6c2e941dd9f1a328a005c00b1815074600583fa839f002c25041cb8016429a0d6c00b13a902ee00580ba8353002c8654191801606420d1c00b0b71067e0058f88826b002c09a4197801644e20c7c00b1aa505ee00590dc82ef002c825416980161a5a0aac00b1f01054e005842a82a3002c7b2414f80160f2a0a6c00b1ea1006e005801a82971bd4285414989ee390a0a3c07f2355050651580b7187904fe898916a8267002c2ff83e11f1214740ec91308223072402940e3882a4a3c071410f8a4e4ac2086c38b0fd1001600283a90b6a05da084c41b092d03de35282aa81e711ac270849881db079449e40e3879e39c2070c0271859036e20a84f1020d035e20791aa81a7167c30683fd03ee1fec2a980d280b3040402c40d38016167c1fe804507c22e2486b40d18c52121a001c76b0005032e1e28a44814b102c20690f902d1028e331881a813b03b406b4097812e3b4420c8d8a812f105420b8d84811b0e5c201408b80de018c72480b719b502261438a26810b0214044806f00c238ac0908cd08113021470d8a291c31021602f806d00d6342c8a98ece803b007407a804a80bb0f7c3c440178592005a02dc34b0ea500fe131826f06a9006627d84f31ce5005e32787f110661ad2009c20b20163d6a006d11f101a) (ReplayFast.packedGroup 6 0x5ea0efc0b71d11077600f846d01e2036a0edc0b71b8d06e6015806f033302dc741417b846611dc1f0859f17060e1c0bd8f05229e174c89e866503b20d0c1784131805602dc098819117ca00ac05b8023033206e41e6806f07fa415c08290ef016e3b7c6e98c5f1ea649ac6c341b9816e01bc766419180da00ac13180b71455000e00f8417000505be409874a805700ac61e415f8046034a06dc39701b5042e69b901b195d040e7498ee51d923b9a018cf371e923b2479f402b8062076c2aa80330056040c521815f258e06445218cc70aaa0fd40b783d90a4e042c14d839b026715dc92c410b80c2149c1ec918b00663a4c6ea8ee70cfa0e6c1f884e908e6042c92c87c30f761d543e884bf085a0e1c2a685728207076c0158cc70062155408192c7026606460ee8ce282673a5c099816f9dd2018469c41338392014c0778cc300c23752081c0311d2e076c0158cc70aaa0cdc0b781df1d4a0f641509113021a040c69c410d80420f6402587630f7e298c0298d7882073cfc6f6810b0a41014e1cd8268805700c40ed85550056040c5f78ce31a7234dc69281331ede0e6c2938d0b0382014c91180f1195e08d4661410380620b940ed8031005609040c883f50b3e180c0ea823f066e1fec08681f110623dd408181b883230f642aa83f50b3e18040c887fb0406155412d8021073601846208ee51dce105423584df020e283407e8dd5051308d46c44203a13a080a120c0311d49080e30081d504060434418402b8062076c2aa8e970056338c69c8d371a4a01f61cd81c905cd00ae0188e9703b61554019802b1ede090403e825b80c23ba203ec07d03bb0184730407d8066149c0e4807d03ba0724293806125623b92120c1db0066155401892c700573a9475c91131ede3a5c015807d0a4e35e41cd8c36805704b482f8389005501f61cd92b1186e3692018c1db0aaa00c4031807d2316290c4fb83d3258e0084037839919ba343c92381ec80fb018c0ed8031198e155412089f7258e0e64037807d1d02337417e8cbc8483018c0ed8031198e2f940b7923b073a096a0afc6db2316331c10b86010a0e0d2c4f9874f0ea6151c7cd86f7170621640af42379ae607146ba41df8c060fd42cf81972526003c0ef80c7023a00ea0efc7fb106105be1fa859f0c061fec06481b5034a4384007801500ee077a018cbe50062018c0b7813383b60fd42cf860303aa08fc3fd8132846b03248df9241107e01e48788117022609045a88405022300f413b403183b600c40318257022208d403e855505b227dc010839904d20a22088c3d3247608dc1cc8ce5198a347429380ef022108de16c802124760e64144823704d10a261748cb884af018c67a41dd8712417a03ed21719be071466e403183b60774031855500fa00c211ac06f1a1900c64fb803107320c0a03ec12d24760e6403e8ce51a3a0c04658407d825a2f941cc8235037a01f211ad223194a0b9c65541dd83b64b1c1e9812d046a018c6938ce11a3232b469881011996105c0ee8764846b04b45f2882900fa06f40318d27195a315c6944031819200c2099c10d03e220c47ba810303b6155410181b882070fd42cf87fb0206047421b85590bea00ec26d800f076648bc36b8132837314248da407d808e180c08683f50b3e1fec01981a51062044c03e81b91c06006a101c1d504ae0a24891925723d1076e0118eb30046018c67b419983823a12069c0d320da3b6a069c06f0405008e11a83fd0046034c1b980b7031e00b40cc81da850701ac74341db8742076a11ec23d19f108d60118c3c84530724134422580da05020fac235044904360fa833d0451008e011810d0506063c62692a68507043467c802303560b94086c02317ca043405b92a700de310a087d0431905043601181ab021d03560318cf080eb11ec8d8911524a9008e01182eb07fa034c1b9826321de415c082830500ea03547308d791cda371473a829707b23d4a06ac3fd20ae041487782631d0e070475283d90a42360c07a82b280eb0dcc069802305d60a0c18283fd20ae04148778263009a0bfc16a806f03fe35cc6e18e6507a63564588810d00ea11cc7a980d51cc606f43ba86db0f7e0db217fc38b072601bc76a42d580de0dcc069802305d60c141fe9057020a43bc1318d7d1d1a3a0c6e38e8b07a6007c58881ed00ea11cc63042838046098c17580d306e60bfc74383051d2e0a0c1508eb905aa394217fc2eb0046098c069837305fe0c161d0920e85ff01bc74082ff162239240e48e8d1d060e2c13442ff9d0236146b98d571b1e35c41c582fd81de09a2175c0b700450b9e08082688513075436892308057444c74b8ea52476405c1348e508047008c015860301a60dcc2cf8289243e08fc0fa80c9066e0e848508f9f16a2026a16cc10101e232fa144c0d300560a2401142c18c4631420efc0c90c0608b40ad81ad03be20c2144c0c906e60e8485081b521c104b606481b50531023e75a8c571d6d000e11c8ccb025a000c3b1402380560cdc011828919f248ec1c983d30c0606d411f83470b3e487c67a82c117ce023a160ccfb194e4a4465d42898046034c01582892476336c1c98cf5194e08dc6bf826885133a5c6928d3919c632bc88980fb0565096e144825b19b50a2607a8ab11955096e11b826919e9008e015833701a6180c2cf82c1243e)) (q (ReplayFast.packedGroup 6 0xba2147c6010b3e174c2ea9021076e27840a642638be208ba0d6c3f50b3e18043fd81f1005606b436481af03420a3c16a826306224054394911c86231b24300859f04c6059480a872722390a3e2cf860107ea06b401581af0ff607c4147872906220d4a147c22f034206bc01983f500ae433c90a818f0256495419a850b1eae17d48a441ad87ea167c30087fb03e200ac8b885d30baa0edc0198043035e06840a681ad05aa0a3c1b3815d0b3e180401581af03420a3c1b3836b02b50dce59e8b29057a2db21b5c735200617ea1b3c2c51f4506b6015817d006605340b981a1035e18041fa859f035a0d9c1b58bbf0e5e0c4618885fa86d7167c30087fb00561d3c37b822f24aa02cc02b43678ea61d2437b8bbe835b0fd42cf86010ff6129428581ad0dea077a1b2c2d306a90b5e0808ed0859b295c52582b114750b2e1fa804702e6167c3fd86c90d7a1f540dc8c3281ff0b5c1658b6716e22d5c5ad856f06d203fa105c36504163a041668a950e2a2a621b2ca5d14b61c3452c420b841628b438d8a2e84573a846128c391436285c50f822b06d215bc792434d9d423094164814d141d0b2644a886d059221d215bc4f509d6018c6a042ad87ea0b144fc4281a20624247d8410382063b3a125caed178d090e5098a33147e0adc51a407b855a032403d860105020fd412185c51faa05a47d2800f0135090e01582810486092c156807b0c0207c41b1803305f60d34284436382ba4a340b2434d8c020cdc0b583f50b3e0c9c01e833f87ea0c9c19b815b065e0a1418d863e867725ec4d2845f10a90cce0198332807b0a94091811d063609dc31f843300790cce1fa85ed1f2a0e1a197c3f5086611f41c385ed09b50c2e82482b285b3378475f4203863a080a00bc917002e26a2140c02b055a0324920859f03e20c2c16a80330132028400a8413031606f482f838905d20cbc120806305b20a02197d2c7065b0f64010922686570f646f88a0d1e790c6e23f855080d70fd42f6806a855b0c6c156431d95e248945e5871116bd0ab603d82ad03e20c74194c82f045d0c9e33c9220863b00ac1218033061208ba101c2031d410ab6156831b83e200cc1fa830da42a08ba156c59f03e200ac156830b87ea48b469a4309866e0fd486780370bde47fa182c9370607254c158891c85d30ba474b42fd872e3c92175c2eb0422083458242eb9556083c56242e980de3a02173ceb900de3a3216ad245254d0ace1598df716890ace15982c9057a2cea159cb21056e2c9a14acb03162e0af457f422f861a08f20fdd1fd10b2133c0ce40c5833a07f42fd409381263a5a018c0311e21025604a90e3166e0ac45a4409596d615a45b4409385663a6203dc3f50b3e1fec015816b03f608bc12580c504da3fdc162829500f60254049863f0dfa17ec188815b05a90b961cb8ed485ab00cc1258043030617741bf913109b6142c8c84295805607ec2cf803304fb05fc0c1801b076e175a131c15d02b61d0414a827c818b07ec01583f50b3e1fec0624241a02e3a5a062c243045e43fc125817f24aa060c06292570bae0edc03b81cb04c507ee1fa859f03e20b9412e82c505aa0b942cf83f5058a07c4120803303f608f2172c02b07ea167c3fd82ad834206bc7979087054f00cc153424187ea167c0f882ad04ba0b1412082d58192056c169c34124f60c5488e427da4f617ea120c02b04fa17540c5801519da0264120804102f109f61fa802b03e20ab4019859f058a07ec0be829111ee0b4c0208f3305aa278413e86ff13f617ec32a8311062e16741da92c714260e6451b42d5911a006a13ec3f50b3e003c4f086ff0bf60c4416a9149090a09f42008a6685ab1444261874b0ba243e2169c3f50b3e3fdc0508c9d0aae3eb432f837f0ba60ecc169850b09fa29ec541845513d10b4e1fa82c50dfe077a162c321063a17ea159c7531d4213ac5b941eb942628f451a8a3f03d628ca156c02b17ca0fd42cf87fb00664954153c07721be03147a680bc85371f5406e4263880a02f212dcb1f14422b6450842418cbe101211acbc9178a1c545ae41df87ea17dc1bf84da82eb077c55c817516560ae459f422b94d628541668a528407080c1158b35058a2d82115c2d3059a2c9a101cab515d20b24561413f827e17520f8c1ab0055077e1919265157101e603c929f013d0526276814881d736240758dd483bb1b5c31f41b9a206242415340ff9e063c6407f8d9c81e70f3c079417b8faa43e2098c0ef1b8501ae2678386805705ec035813103b600aa0bdc13103ba383c0dc802b008a05cc0bd41dd826200ac05b81dd1bf63984739826321de0f746e28e75052e39b4078802103e107760dc81310056076c0ee83d91c1e0704013855504c643bc0ef8f371bda3cfc07881f1809634843b241df9d6a07040ef920f071209a40788dcc83bf0704293901b1b0507760988ea483b702dc74341b98262008c759417b808a08ac9168555005a02dc1fe817a826304c4015802300de2f9405b8e5f0aaa39540dc8e5d0732076c2db80b70aaa30c401683fd008a05ee8a5905721da05ec7cc41db816e39740108dc31cc603c417441b9816e098c2db413180da01bc09841919492015a098c1b9005604c40c880b7145648b42aa8be5005a02dc1fe80452296415c8768f9902f6076c0ee81de82f708cc23c813d055a) (ReplayFast.packedGroup 6 0xcc19382d50b3e06b484d800f04861b142df91ab086601ac12a84c90189035e01581d702d614fc1fa8033064e167c0c381a101ae0cdc2df8009035a0bbc8d581f713ba12f421b863681af00ac1fa8033064e075c0c081a105aa06ac8be859f0bb21b1406b83c71fea07dc74981fd05d50336015800b03ae01ec8be853f035e1a1400b850900560fd40d58033064e0b5419c80cd03ae45f482480d90be6054c4679039041a23ca06cc02b03ae45f48248181030e0fd40198327067206ac16a80cd066e09442df82f502d614fc05581d722fa036464e89a9134a26b4441870d018d03360eb859f0bb2463c06240178056002c0eb807b22fa1424066802b0016075c03d917d209214fc0d7868502e2169c2df818703020bbc4af831d01b225244d489ad0d1e005a06cd0f90d4a035a066c02b0016075c03d917d2092167c2ec86c50302268406b407b805614fc1fa8033064e002c2cf83b7076617042e5904d037e01ec0a384a50a221bd40ce820b0d1203640d88349019a077c0959014841706fc03d802b00160edc1d985c10b9600cc82681470a220d1440980d8828f0fd4019832703ae167c11581b104a2055c02181df02a2495437d8146837f002c125807b037e142a03dc02b0a7e082c344859f07ea170412581b1006641342e583b7064e096c0f8835b0e92060403d425b8056167c1fa85c1049606c4019904d076e0c9c128818124aa072e0e5815c84a306847ba40b1978a02c45e3424b8056002c2e5824383ae08ae0c382f6841706bc01541f3873a0bf20e8c59f0ff6175436b8a0680d70b1437f84da80130fd4219847d09a6426c268800900d506e691681d0835b11f462a41498292139471d41a989de138c719417389fe13dc2758e3c82230cac78b40c78ee2020e07a8d6480f71bcc37b91ab21fe006c03f840d022101e68248b72807b2f245e3871116b9002e015816b03e201ec29f80791026002c30085c30b8216fc05581f3035e094401e8355061e096c174403d805614fc0198083035e09440b585c1015607cc2df85c30c020cdc1fa83270b3e00f40208f33016a090c174403d86c6056c01e8508810700ac01981af0295002e1fa807b0056204c03c8033064e07c42cf8083036205ec00580c7066e4952005c02b006605ec1fa832705aa14fc7ec818503020cdc92a800b03e605cc7e7886710da3f5c1744173884602ec963835d13ce29dc22a8a6c810701ec03c81ad0416031c01580330302010419b81b91e6606a420681730105082e015803307ea0c9c2cf8181066e056c0dc82c5039649520d6c07900f607c4019802b07ea167c0d78337037205440b980b5070e0d9c194417383020fd401983270a7e05ac2cf87d50359035e1fa8033064e05cc00d80d721f106e602381f3111903361fa8033064e3ccc0c080bb24a901e6015807b030e01e4015807b0a7e07c40dc8601019a0d620dcc3f50a7e167c0d880cd02f706bc1a94079805601ec0c3807882d305d417440938616024a03cc033005601ec29f81f100f206bc066814b82aa08ba066c0c9193901e6015807b054e0fd401983270a7e052c3418c9d01920334288818500f2172c7ef81691f4a003c04f4079805606842cf913d245e413403c827705020b144128a410125052e015807b0a7e07c40b583f50b3e32747cd80c901b217342e580ab050203fe52082e881b31d4c0a5874a81570fd40198327008e05cc05540d1886a02f2059cea115da092c5e280b18e1a2f22055c04702f501ee068802b03e20ba401980b100f603640dc81af151609440aa864d0c5208bc0bf801b01fe02ac041826d01660d540ad40ff82fe00cc0d782510cce2a2c906864d05160fd4193828f026a045c06f8285062e056c020822b158e03fc10541b9805603640d080d103e20ba401980b100f60fd42cf818b035e00540088fa702aa08bc0dc81f3048617147db8153148249842fe82d904c601041bf82e705260a8c15c867d14990a8e4f28a3d08aa28e2149c67d143d098e52080431416294413182b9144a28dc106863084c7288c50f87131431090e12d91031f620c5c187834d04162b1a0dcc0150dce120c240850906c605e60208f5902f10366131807b01b207cc06885c70b9200ac0f882e9006602c40d1c1a310da225416487b7057a21c20d1d0f9029a103c07b8083048609b45e0415587ea015c90a830881b303442e385c9066e0fd40198327005602c403d816b008e098c87c87d5084625a433440d180f600ac06885d501b204fe0d78a8a81b3034401581f105d202c41fa859f031606bc00a813f050229041b2835881a300ac0c1802b006602c403d81f107ea167c0d781b90526174406c81f305020344436887110ea0ac417440d18ba200ac0be83f5029a43e420780d1010600d405981a302b608ba06cc02b02fa0fd401983270b3e011c0aa800b02e6053487c925501b20ab4904822e852700ac0be83f500660c9c2cf85d3076641340d681f30502090c17441ad835e002c92a81ad058a037a147c3332206037a131c1830055054e01983f50bda054c1c341b986b20b4c5e041ad83721a84151819d0c6d02c60f883f50056167c30087fb035a00cc0d080411e6617c40588263051e2fa4827428f835a07c403d802b052601040198f3304c60a3c545859f0c020fd435e802b037205ac16581f3059a)))) (q (q (q (ReplayFast.packedGroup 6 0x128c20e800909a600d4816835715163fd47508a4103a608ba01ac3f5002200cc193800b00261b0c36a802b02d618fc2198475032e003c88384a32556134a009c00b0022065c02283e100564634117800b07c24114008c33703e20fd401983270056002c1f0816b0b3e004c01a86d50d9e1b0c36d8f050c7e0d640078011035e0d5416985bf0b8e062c7ec80c300fd00d600981f100160fd4015859f006a00ec30091c10362075c0bd403b87ea00cc193802b00160f840b5859f06b209cc29f908b033e08ba01ac02b001600d410b8185238100d601583f500660c9c005801303e2331c1f0859f006a08cc007903900763f3c0d7835505a612b4505806b03062ebc17481a300de0a82035c8c105d100ee1f08273067212bc256825102ae091473b80bd24a900d600983f500660c9c015800b07c205ac2cf847908ee422c8d585db0fc200d424f9180806b00ac005801307ea00cc193847908ee46ac0f8859f04e606bc1aa826d08760e04189804102b9004e0f88035008a08bc1fa8033064e002c01d86d5005605ac361863f006a0044007801300d616fc2e3818b050e099c545407f883a026a035c3f500660c9c005803b0daa00ac0b586c30c7e004c01a8cc71f6e1b3c1e3800f03e20f842cf81af1f4e020c2eb80a50946086c2088a8b086a49547fb837f03c201ac174807f1bc23d22052c5291fea2a2c1828ea08107002c0158cc71f6e17340c380fe80ff2234192890d0576249a035cee91b1e2c44446403b806a01140f8822f001600ec30082170a0e08ea023c4e71da500ee01a801303e200ac00583e10b3e00ec2ed818305b23e9c0f8895711d2440c17488ff2072083c48682bd12b500ee015853f006a004c0058cc707ea167c812803b0312170c14089d11d420c0c47f403b805614fc81281f10016331c0c381691ed20aac15291df1f62255c31a826d1d2630946f0843b155a226c7a184bb119900d60f883f500660c9c015800b198e0f840b5859f1e0a426c23c84772356174c01a822f032209840aa403580160f842cf83f500660c9c015816b1e0a426c23c84772356176c10b908b002604e40d7868b0306002c66380f7042e07c42d382e90cd2127c20f81eb0566006e00d80ef0105006e27d82a0802f13a427d8ee6802700ac005859f03ae09cc36d822a801700ac0b583f50b3e002c0eb8033064e005c13892350026006c2888035051a06ac1ad8315062606c4035819b065e077201ac02b04e214440eb923507ea00cc193816b006a1bfc035803b0c7e10cc8e5403b83ae091c36b82ef0632066a01ac02b035e06ac0eb923503420fd4019832704ee00d4117401b802600ac005801704e2006c14684ab035608ba00dc02b00260fd4019801b03560c3200dc0ab0056002c00b82710026031428681d7246a0fd4019832702d6167c0d581af24aa006c1c08389008200ec36b86c5231e18fc03f80d12122011c84d84110b8a104c211823508de12140884047890644c40aa812e8077052c2ea401b81720ca2009c02b0016075c00b9235034209c41fa8033064e05ac2cf81ab04fe004c2118fa7035e006c0528f7504ee011c08e803b002a01fc0c581d11fde0cfa052c3f50dfe048c035863f08663702035c59f0d8a0a7c18d404783ae48d40d083f500660c9c7ba8277023a056a009c02b0016005c13f81d7246a068413883f500660c9c0b5801306723dd492a87e10a124124211806b0316011c00a811323620a6c36b920c80d705fc19d81ca808f004c01583f500660c9c00b800b03ae09fc0d092350672108c13885090fc23dd4221803307ea0c9c01581a1246a3dd428482d510b20572009c02b0016005c13885090025006e12386d70cd1004e015816b00160fd40198327002e006c13f82712092004a00dc1d7246a011c00d824702fe1f5409a8043853a045c06f401b83ae48d40c582f705da005436b829d0536044c92a4013815600ac1fa80330016005c138806b018e004c0bf8883003602d41c080410846110a009c02b0016005c13881d700d606ac05583f500660c9c16a8139246a06840b5859f03160044211804300823dd40bc91bb1e660be405280130b8a03345c34013805609c40eb82af0baa17bc0668012808700cc1fa816300864054221837f1f2a17f2066c1f31d7d01ae055802b002e01ac066804102c903360bf803307ea167c8dd8f33016a006c13e85ed0bd501ae055802b07ea00cc19382d50356002c0eb8139002e48d40d082af02d6062c00880d700823dd48dd8f3302f20be4066842d014a171411a831f00264b1c175839700d5035e01580170016075c0c58011002a02ac0d783f500660c9c16a923504e205ac0b1842301ae1b5c362863f01b2171487c840b088503662cf9131058a07ec20840d78baa0ccc18e40cd8baa17b418e40ab8056002c00b82711f4d01ee583870f1611004e5c28b2d169e2c2c13c8013159d01ae6858ee71baa36241f887ee802f00ac03d806b002e06ac01580ab037208ba00bc06b005601ec00581d722fa005c0d581af06b60c4c4fc822e818b05240b981a909f238d2055c18f17d101ae015816b0a7e01ec055800b03ae45f40d78685019a01ac19c80c517ca246c55d8c891826324464c839b09e633fa062c3f500660c9c2cf8251035a495484d811d001e00ea035c02b0356035c19b81a107ea) (ReplayFast.packedGroup 6 0x3a5c3858337001e005c0e4802b1e7e00d413480fb01de369c0968dea806b0e6c79f402b8e160cdc00780130036002400a8e970062005c01a8ae30dd6002400a8e9703921c2c1f0802b0a4e2f5c57b82c10b9a2f8c1cd826901f60b3c6c1822d16dd00d60e48009192e3d1c01a826901f603bc6d58def019239fc07480a9074200cc148403587363d1a00bc0090e160cdc007801307c200ac00d8e791cea3954375801680633a9400dc2dd0012004c3858337001e006c0188035007a00fc0318d48807f00841e9839901361efc3ed922a807b018c6a5403580c6339a018c02107a600c4045401b8036018c694401b8e160f840158d2f0dd6018c00d402b8d3a1c047f8924c803734ac38580178cfa3e9c5f040158e161b6c90f81d5068e48c434e90db1f55004e0db80150e160cdc00780171cea3cd47878f3f002601f474b401380121c2c19b8347002608fa00bc0150e160cdc007801b002e3a5c75a92331d91006e00a8f6f0e160cdc0078f0d1cda005c00d8e96802b002403180151a52352c6a0802107ce027200ac0631ede1c2c1048337001e005c00a802100563394018cae30732043c04d402b80420f9404e401580c63dbc00a82491a32006e00f81c90251005e385833700120d1c11f81b700273efc009802a802b018c0ff40139f8e003c0048013002a006c3f28509001202c410080168037142403c4015801e004c3f08009017a0054284803c802f0adc01881e916361a9c58e401584020adc01881e916361c7403d4013801207541a385d524021c047fd8faa801f06ac16c81ab001e004c06480510d861b6c8ae80af23563b0c10d84a30a520a341b14013801e014436d80c1035600241008013040a0ba400a8fef0946055c0ac923f002e006c5808aa105c62c8a00dc2bb168e2d0422f89ee802f27ac547845f14e900560048ff101823fbc36d82e9040a00544e68bc1062648fc04a801b0069005617480c3038a005a009c083001e014436d80c1035600247f8813f0126004c25192c70db60ba400480150b7a031c0598b29018a0ffc15d803f01122cf2063c325058e32a420c8b2e818b2d941b48b58802b1b6c00a91331481030e5a182b91665020e00780510db603040d580091fe2173404180c31fde0ba40628a1d156e0aec55f40c5818a0b4415f8b22818b292c15c8a3a8187173436d86c30012080405782eb05d24b1c0fa8ca9002603ac90d80e51df1014600780c1035600241008ff1035e4124284802b01862d4c1aa826d062610ec5e48b13154a2ed402884bb19f9030e0eb89cd00922a02060c1b31f8d02ce0498953039d02565408b4305762cca044c08906fa16a2049c23501261c7c38b8be0812708d45b7871316d50056898818b1482005406e8fb681131b6c7db87f504de0aa2041c6db0d863edc3fa847b04de327a01fcb55172a1c545cc4035951e1c4c54940319e76138c7a0402ba092142411a4013951e049452b400f8366004c00783e1005606ac01f8083095e2ec4004803105b21f941d092c7180a00d2041c3e1078a11e423b91ab0ba500c60158013035600240078031164a0f84019818502fa02ec2e981950a3249fa018cb2500120f848f885d5245e176429c90bf0b4612bc0418033070d004e0d582d9001e0f840048fa71f561a741d281850ba5003e015801303560ba416c800f164a00248f0828d06aa0c4c67c8eb50d622aa2007c0090056004c0d5800f00620b6406987e505fe0e8401a4031964a00248f0856306461ee433d89d90a7e17540de80d3258e0ba41ec82d90112040c018821903d2153c58c408985fe0adc049806f0111024e20187df0eaa1f4c2ba87210a9e1ac494580691a8900d65ca8b990e1a2e5a009c00f0056004c7d381d3001206f41ff82e905b23eac4e8870721821a74380826b0d3e158c0a785cf03064b1c01a801101133bdc7648ef2806b025401a4013805600242ea81ab00264304174808902e9004e0d58fa71f563a4c004820105d5003e0158009001e1f943f0801303a608040d790490a120d54059830f03060a540588de103d23d2a009c0090056003c8f885d5249614240d58012801f003c33986751f562fda007c02b001e3e9c0be8183035e0684284809301820c640b040c1842a3ec205ec7070e020974312868481770ebc94b400f805600248f885d50a7214fc0198f5d204a02241c384cb001d00ae01581ab015d00ae05d833900560d0c8498251239d02ee0eb81ab0baa14fc0049025030e068417791191f5643ec05d402b8056075c8f88033064d02ee1758e928057002401581d70baa14fc87283c90a7247c40198f5d14de0542015c1d70bb20edc2ea853923e200240198f5d24fe0542004c02b0366002205cd217046d02d61ea8108815702dc06040a5872e079a02cc3db00b102361e6808c813b0e5c0714025804a0272051d099049d026e1e681ec810719e4051407f831e4a9a035c3d50fc501062ef8b7e80770f74506402398ae367a009c359051a01041b140098046002443e8012806b2f545b2871b17a5004e0f880090046004c01a8c5f00de321201ac3a123a1004e0f8800902bd0046192837280171034005400f8a124124101400b81761102004c555066e002c00881970056004c3678fa70db60fd46638fb70d861b54007804508ea00cc19383e102d6167c31f8433220e)) (q (ReplayFast.packedGroup 6 0x484907811b023e317484483a080574b1c069912d1a190036042800100523a4c013834b07be3b3c0908d0b0056141c8fd805b00b2022429483a71b12293c0068eda80570fc476780211dca11ac26f802b082a3b6c01980711dd20e7c0d9905f1cc20e0c6c440719d9e3b9420a802106be0f7c19b852307361f3c083803b0b3603f46ea82891dd901661d783bb16c500a60008e93004e01c404280590a0e3b3c9638fc100ea02340f18ac1073e00a203ad2c71f8201642838ecf00ea011c0a18ae680eb3b341b08c5d07a20cdc76a802900fe06bc76c808f0342166c2a78dd11f92087c2f240299daa3f040148e5c80b3021403a8ecf1d020f4416b8ed108d6138402c87eb0ed237fc0d98e5c80eb3b3c7408fc100ea00b41e883e51da211ac35984e100b203e47c68d850fba417c1c4840280eb018c6868d1108d61acc27080f9011632a41c4839320be00cc0694071824208bc04980011d26009c04d812107ae0d7c74080211f82018c0388cbd08e603bc025875f0ec61d847f087bf0fb234548bf8d110aaa1e2c8ba40719f82141c03a8071073e050c560407180c60484688839900e101d623d91b11f82048405785071d020cdc069838b087e139c61b842f19522b8403a81e280e3018c7e08121015e3a0419b8d110a4601c4132807501f632a204dc0011d0d024e0008093004d026603192ad15e9024e74381211d020e5c031808b9a1a1acc080808a811f11ec08a92a5234a1d741d790d323dd0006037800080f3141c369834b00b614a43a78253010500060008ea480531494038400180de000200dc4e7003500063fc8001024208f2000c1211b660484013802903660002006c8c915f100060e3806119c600040198555073e34f482f859b001a32ba000c06101a60fa403c878b1f161eec3e38379000226d2014c0290242023c0308bf11a72071c29180891d2e01c41cd8c3704ca32bc07780e7198501c62a28070811f00a4090808f00c22fbc5f88d331a72071c291838f04ca022474b80ef01f6330c03a8cae811f39a42a281c7011201c60f18aee80d301c45394029811e00a403481f8811f00a475d402b87aa1054933838d215d003620c800c805301bc7528121011e009c069808500c234dc014809300c20fa43e380790f161e1401540298242018469b80d3038e025401480938f7642da014c02907d204843e380790f160de2047c06f004e00cc04781c701260484117809580c2338c69b852b0216417c1c489b504ca059c07882911985024e0b680331e1a31dc9638e6d010a0fdc417801f254a4854082811b1bc603c48ed87670ebe14ec3c18f731e221f342929050811f00cc0478121045e00ae0e380611a6e00ac20a84df20be0bec1c4803b1985023e9638085011b2e44417408b9c8a41d407940898a0e0d2c02d8afb23f5020e86082f080fb278403e809e8047008c794405b8a0e1b4c02d40819e6e315c6d4407d9f6a026203dc34b171901e62178d3280a3315c6d64035811e360a015ccaf18ae34da013ce8b1d6e01a467e81211d51006e1cb8b86802f07642ea4015802a005c1418017002a02dc02f8cf8802f0044707801580220892009c4fb011900460088eb70026004403780b71d15004600a801700220f64752401780a2005c00a86eb00261c2c0048fb920b24a8c040911915260b0c7fc86db04ea44fc21386630cb23b0c16d8faa8023009c1af8051002e00ac00a83ef0dd6004c010801b00121c2c1f08e97038a01ec192820903b2373423980ef00961d7c3cf8599006a1c1c86087e51fe2097400887a10ba500d61048b6f035e00d200dc0130e16002401e801500a2005c01583e10db608243758013001213a45e4807900363aca028c017002a004c375870b0012014408a807d21821c0434f80de80fb3ad408a8a9301fa360c86a83bb20ad014675a86eb0e1600246e680f1007a2a4a018d21908e637a2015c013002a076a013cea5002b01bc00a401b837610bc5de4015802e004c3858009002a014400d8031007a009c375802b1d0205c40ec81c915ed00ae1f083cd0db60e5c64187d90f7a0dbc015915680f31c2c417929b1fa2055c1cf825f0d163eaa00ac0170dd6004c3858009002a014400d8079016e3a0401e80e51ae62a4c82c813080f70e9457b40798012004c00b870b006206bc01a803d1d021bac5b78a93056a0b1c1678b4b16722f8c7db869b024e2a2a028c199002500f63838fbf046100560048051007a0054724403d80a200f400b83ef002602dc0528e6280a3075c00b86eb0e1600244818af700922a4a01ec013009a07fc00b8be50dd6004c385800903ae006c1f0801504f647741d28c5d15aa14e429f85a31526028c31f8d85081200f200dc01709d61bac38580090a12006c5e483231fe245445b9403f81fa41a47c780b4802f005c0048ebc807b3ee407a403588ae0d5200bc06f002e004a018c0b70025005e00480b71d21004e00b8cf900c2004c743801780de005a00dcbc90fca2d7200bc01b0012004c00b820707a6018c68380311d020e5c072922b19521f643b087bd1c0a469c8908cbc80630f4c1f086db072e48ac3ec87bd028a469c015c4130a3e396200bc013002e018c0378d0e802f005c009806300de0f940528d0c8037004c3858be5001e018c0378cdc802f4b1c009c2dd0062002400980150036) (ReplayFast.packedGroup 6 0x194018801b0026011c0d980010e1600ac76a867d0076018c0468d06808f004c0189153003606cc0008063072e008468885230cfa15dc8bf40138062004c741404187d603b42f34013a2a6006c00080310026159c0318cdd039a0e5c27d8c53008202640694013805639a40a287c30f7e13643ed806319ba0e8c009404187a20f8c1c590631b7100ee1d08fa7172900c6037801b80363a1a011c023187d006e0308ea522a633e2000c01b000243bc06a806f0035008e20b84151b2d006e7438001002f43bc006400f83263f42005cd8d1b22363c3e48d8680030004004800b17ca00c400d80450f72008c0148e93001e31747698ed91d9a0ddc00b8b0f1da1005e1b084b0801f2f9400785070439003e5f2804500520f4c0078ef11dbe13c420a90b700761f046ec8f8d022a4a949608d8d01fa488c038849c801f00845f280450052139c0078edd08d6105401d80db1ba603f408a92c11b0d003e273802117ca011401483d3085e005c04b800f22ae11a41bb87bb0f8a02fc02391370ed206cc7318d8b1bae332c03d8e80802f139c5f28045005200b41e9920f036616340d3801706ee011c6328040808f0d7c23591d9216d005e77a8c6b082a005c01d8dda80834a140204045a45a4a1a00dc03100160f4c0008009008a0f840118e930056015428386cf23de006c0238ed51da63b646c28dd1243a1f2423987d91d9a1dcc868882e8037022428383e10d9e47bc00480551d223a2c0108e8100560f4c273921d0036486c3ec83a11aae1d8404680ef0172012a022c03100160004004806f005601f404b8039008e3b447908ed31b0a11ac07e8a468073025c015802122ae1efc3ed80391df23bc40c68ef68073008404b802b22ae1efc3ed83d322e900c6005802301a9005e0648016804701bc0054017a582490408b81130661002e743800100b6002c011801712363c5c63b8b0e802f00040188ebf0366141c1f086cf23de3c040048079002e3a5c28f81c505420dc42098419094e300c6d14031805a0114064920f22ba05dc1cf858d0872204464d928502b6493c22b90888047002c02d80011ede008c7a18c8d191e3c3c79a80311b4e108c01c83f7105e06cc95281051cea37ac90c81c1105500e620a906f1e56488c35b82111d2e0d2c5ac4031a41e06cc2c6928500ad008e752800b00b6000400480311e96412479e83ef082a00e41958389241e008a01cc46b022a4b049528dad00a20ebc07e81bd00d500c601c8075004706cc018802d00fe0e241c68023245a0fdc417919b242a046c31e908880ff01fc6d28e7301ea10640e0832c80ff008420a84df0076041c07a8d5e80eb00b4022920f02ee06cc1cf858d00ae04149428c8b225a321202bc02d0083015c85e90f5017500e608a92c1036604544178f6f00463ad4217838d0042105426f86b708d23a5c05f807a8047008c0e08e6e8017016c000800900723d0c7878f3f07b200841cd8041001601d2020cf0f1e7e0e6c79a807d082a369c211922316f207041d0808d1ce900e6000805b011e00b4004804107c2022c78b85070d9e022402a91ef1d2e365c6f18473007201fc417808d020a39b400b90a50a3e1ddc3c180a680ff3c441f783a11e0e153c217807f221e2e0201ccf1107120e5478390cf011a00e2045c00100120f64010800b01023afc03ac5070112015474b82a1038a01d2040c3892536301202ac5070d9e3c0401680450192483c2948177074243ac408815d06820d3c1fb813d0a2a2eca005d21308f60fdc875800a8083000402d800900823c3403e8d97084603f420b8a7480833dbc000805b011e00840208f4920923cf4005839b082a0fdc952832a8083002402a807d010202341d08c0503422f3402081c504223a5c1a58b54810302040e08e551ce637141cd808a810302041cd810d01ea36946af808b882a137c01d407d805a032490783a1245a0fdc867882f242a064c08d8331014201f431c8f5d070d015608a92c1254a20bc1d783bd074201545e681a1008206f40e2808b0bb10106040804100450156016811522da0152047c0091e963d0478a8f470736023c79d850707c21b3c04491ef1d2e37bc0e280ef00e9023e78a802108d6105426f803b020e37bc07e8115258236aa045c6d11d2d00e601c8f97002d003e0078ef480ff01540f292a117862a9c25c84b70bd21f2c874400f9b224aec77c400b9932326c7a18f171e6200247a58f49071e153c0708e7b001e0114016803d035e27f40d0857117ba3f2428f8aa700ae42f425d814d02fa002c5dd40758d9e0f8425680cb04c901c635481bd23e1016e743800d80c233e2000c001001a3a3a01bc1211d0500ae1ce82e480530e5c1c840279dc20e4c1cc8ecc801b021401380011d2600a4006834b07a20cdc01586d30a0e47ec02d805905c21d3c20986590a52022461a816502c20e9c2138681017e0c84527863504ee1c2401b80d3258e0e2c217802109ce11a2015c34b07a200ac0388075024220bc04681151b0a04149288f531ba101d603183d107ca4b1c6868ca906be11ac27080fd083600fc24b85ab075901c601980c920be0e7c0388121011a2e347688ed51cba15146e8852501e22a22038c063258e02b4686402b80c600ac03881211da236144578c5680e3018c96380d31a1a4aec654402b86960cdc94181050056))) (q (q (ReplayFast.packedGroup 6 0x5401686eb0cfa25a4111804b95ba2a5a021c04b05ba010a02cc07703de004a021c043009700040308e0680870cdc02c8065009609d489f801d08f646c40218830809701f402580671c1501f6042806700250196015803f00b601fc0e480fb010d0166015805900ca00740ea86db07c20d1c91882f30b5a46e40ad80cf16fa3f147bf406580ca01f47178d6f1c8e106407a8f6680cb0214033806501ea203c035405980b200aa03ec0671ad22e8c4078e3080cf0e6c7004059803e01fc04489f500b2019c03e8ccb083208e43b1876b0121022603f81c91aaa021e0298012810b019c0f7807881070e541bd400f801e0902040c00f191501fe0078e9680fb003c6d4407b801e326a03cc00f1e8901de0078eba80eb003c7674071801e3ce2037c00f1e6d01b60078f4280d7003c7894069801e3c3a033c00f1e2101960078d9680c7003c63b405b801e360a02cc00f1bd9015e0078dcc80ab003c6e24051801e3cfa025c00f1c6d011e0078e86808b003c75a4041801e3ada01fc00f1d7100f60078ebe8077003c67c4039801e3af201ac00f1cdd00ce0078e6c8063003c73a402d801e39ea015c00f1ca100a60078e72804f003c6bc4021801e30ea00ec00f1c1d005e0078f0c8027003c75240119e2e003e03680110056003c2b3923a802302dc0008140801f003c00880b700da0004016800900de388a008c00f00c600b40048d02801f01bc036800f0002381a007c3e700c602dc01a800f0022029466940118356018c05b839724760f341f38011019206d40528ce517e6496401387c51a3a0a643b48016802300b405b83e700c602946588ce501ca486c1808d471a82347428283510061003e0078063016e3322007c1ab004200b41cb83cd001e032400881d50db6004c8da4011801e03241cb802d004206d4500868b003a0e8401483cd21c20a6403b8011005e137490e87d90f7a469c1b68413006500be06480b70a52057419e81368053140c23a8028802300b40648a01016e018c1118221196a0044682401d819245741e6802d20be428401790e108c6075436d801389ba084c1b6400f805a018c05b839724760f340078ca524b21efc3ed922b22ea32dc31d8cb2801f00b41f083cd016e018c866921b0f8a1efc3b487db243a1374009909f186e00740078e98804f03240168009068e009c01bc00d236900d605b82568067032418340318c1e399c368823a805b00b40189153006608240008068806700cc0189153005a019c6804033806600b40008e2080633ab4016c02d00620214019c02d22a642aa018c1ef000100b6037806d00c600b470c80b7199d00b60318001016e33d2015c001045d00a61f98033064e0cdc8b2816309a60cf421b8830804f0cdc011c34722ca4a0a00bce051989003600685088027075436d9231236a2df48b9400d83aa0034368860f02de399a007c50302321a64822820502c1003686089030da20bca005cf7502c500060068e8300620024011800f00260f340188009004643bc006800124be00a4005802b0c16009c749400b8016004c0188009004643bc00683a1241e00e4000801700620024011802d007d002e01180310012003c009800b001a0004018860b1d26008c01590ef24be0f340048029004f13ec20187d90fbe1f5c3de88150fa243346c68d871b220ddc020400b8062002400983cd004643bc00683a1241e002c0138001002e3a0401c83e10d9e141c01a80fb21de486c77b82291cc900c600680370047004c00680d480273a1c006c06f1d4a01bc0098031024200240068001007600ac29e802303ae1b6c0d092050155008e0468e97038a008a01dc013001a00c409083e10012000400b85070d9e00d60d080ab077612b2016c3e10d9e141c19b81d7231646a45b182f3218211e423b920d0e9a19cc8d5400d807601bc01680330026000419b800d024201141fb882f00120f8400b92990a0e1b3c1c3813d095900b60378ea5005a004c018806f0242002487780010c1600f41f0802b052e00d436d81bb07b23acc75e8ebf1d6e360c6de86eb071a10bc274832d24b62b9407a808725460b7c5984035852e00040158e9700473acc0118d82805b004c01a802d22ee00fe00080170da60d2c8fd8507066e43bc2948165227e033c8e98b7d21da020c3a6402d802600d4000801700621b4c1a591fb00b2141c0168121254a48540b290eb16fa11e43f34035806a00ee0378ea4806b004c0ec8001002e141c018812107c21b3c8f7806f052e3a5c1d08c05241e46bc56b84ad156603dc15e8abc806301bc0064023871a30da009c06f1d4a0004009870b002e003401590ef066e01140d9829700463cd483792231b4d00ae01680c91fe5008e75a829709c611ac01f8d82802f1874004861a80273a947b78001066e008c009812121de011430585091e8641247988f3d085e44b41c68021082a11a408280bf02b9004e01181b30002008c00980170c1636ca00bc01714060864030859b0386338a00bc01700c21e2a011c00d0062000409080090c3600ac0e28e9723520a5c0468b750742108c0118b4c805743bc015803480630484004808080570484004920f0742003e00790ce802f00cc5019153038e0252009c6051b65000600b80130002004487780d51d0e005e03780130002005c008401b8cfa14945e940138062) (ReplayFast.packedGroup 4 0x1fc08081c9010d00161ee801f00ce01ac031859b039a11c4292807f00ba008c405806908d600147b84007866e00ac00180110bbe005c0f78071010203240db81b500de001c1a38023006d001e03f81c90532003c0294003803a000416e800100220cdc005803f00b63564022842300060d1c20b80fd00260d7c1cd90c324464adc3e087c500ae1db47c686f9008204648158a0500e6013c003400381fa0f7403f80030a4e004a005cd591caa00a4013841707ba03f4019839b21861eec3e087c70eda3e340419163006a00c41f9800b00fe0d1c95b8055023240ac880815a801700a486187c11f1a458c01884170042009400a8055005a046424083510a0a126c0d2800a802b00a400c8e388023004400a82dd045d005600081b700230074021800100c2177c0648a0100ca004400d805115c6032450080650bbe01b441f9257005e00f433e80150dd6089c111815b19d6012a036c0c9140201942ef806d0cfa00543758227044614a40ad84a319d62b1c0248a9680db0324500803c80a30144034806d07b20e6c293867d0265006e1f080c91402462c2818cb5049a411403f82270276088403d81c9139900462ef80850a8a184c0338011003601aa032c819137a0282030c5df1caa008401980c904b209341168067140200c40ad802d19d6)) (q (ReplayFast.packedGroup 2 0x1402f801c800700e402f800300390016002800b009a000400381ef00ce01e2005c05900e9000e02681390005001e2b38ae30001000e00181ab00010016104800080070074000802b0006004419b800715c6001400581d50ace003403182c116a210542938adb009229c2006c5df068e008c00685288017) (ReplayFast.packedGroup 0 0xa000c05b80012551001600180b7008d000e01d80030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28648 : (runProg 6 (evenMask 217) (s28648,get4 s28648 0) p28648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h44 h56 h66 h68 h78 h84 h85 h98 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u70 := (R u6 Z247 6)
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s28648 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1197 u85 85),Z5033,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u8 Z2029 8),(R Z6196 u98 98),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2887,Z7407,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z450 65),(R Z4160 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),(R (R Z5174 u56 56) u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),(R Z6564 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3096,(R (R Z7567 u21 21) u85 85),Z3096,Z3096⟩⟩,⟨⟨(R u6 Z691 6),Z4412,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u27 Z1560 27),(R Z5517 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2464,(R (R Z7104 u21 21) u85 85),Z2464,Z2464⟩,⟨Z3258,(R Z7691 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R u84 Z913 84),Z4604,(R u84 Z913 84),(R u84 Z913 84)⟩,⟨Z1813,(R Z5764 u56 56),Z1813,Z1813⟩,⟨(R u84 Z2682 84),(R (R (R Z7217 u21 21) u85 85) u98 98),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3491⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3859,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z1238 84),(R Z5100 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6318 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),Z7431,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z4204,(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨Z1483,(R Z5243 u56 56),Z1483,Z1483⟩,⟨Z2358,Z7037,Z2358,Z2358⟩,⟨(R u121 Z3144 121),(R (R Z7587 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z759,Z4460,Z759,Z759⟩,⟨(R u91 Z1598 91),Z5591,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2547,Z7127,Z2547,Z2547⟩,⟨(R Z3290 u56 56),(R Z7761 u98 98),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z4658 u56 56),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5796,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u101 Z2732 101),Z7259,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3578⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R Z4052 u78 78),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1345,(R Z5127 u78 78),Z1345,Z1345⟩,⟨Z2222,(R (R Z6402 u21 21) u85 85),Z2222,Z2222⟩,⟨Z2946,Z7477,Z2946,Z2946⟩⟩,⟨⟨(R Z586 u4 4),Z4322,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1509,Z5452,Z1509,Z1509⟩,⟨Z2407,(R Z7058 u98 98),Z2407,Z2407⟩,⟨Z3188,(R (R Z7620 u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u8 Z785 8),Z4512,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1642,(R Z5676 u56 56),Z1642,Z1642⟩,⟨(R Z2588 u98 98),Z7158,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3306,(R Z7810 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u6 Z1107 6),Z4690,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u101 Z1898 101),Z5841,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2791,Z7304,Z2791,Z2791⟩,Z3637⟩⟩,⟨⟨⟨(R u8 (R u6 Z356 6) 8),Z4116,(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,⟨(R u91 Z1381 91),(R Z5150 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2240 44),(R Z6462 u104 104),(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u121 Z2979 121),(R Z7504 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z669 u78 78),Z4364,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1533,Z5481,Z1533,Z1533⟩,⟨Z2437,(R Z7085 u98 98),Z2437,Z2437⟩,⟨Z3207,Z7656,Z3207,Z3207⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4552,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5736,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2644,Z7182,Z2644,Z2644⟩,Z3373⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4730,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1939 101),(R Z5870 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2817,Z7349,Z2817,Z2817⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1201,(R Z5066 u78 78),Z1201,Z1201⟩,⟨(R u121 Z2100 121),Z6224,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2894,(R (R Z7412 u21 21) u85 85),Z2894,Z2894⟩⟩,⟨⟨Z472,(R Z4168 u78 78),Z472,Z472⟩,⟨(R u91 Z1423 91),(R (R Z5179 u56 56) u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2329,(R Z6606 u104 104),Z2329,Z2329⟩,⟨(R Z3102 u108 108),(R (R Z7572 u21 21) u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z728,Z4422,Z728,Z728⟩,⟨(R u27 Z1570 27),Z5541,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7109,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3263,(R Z7737 u98 98),Z3263,Z3263⟩⟩,⟨⟨Z927,Z4616,Z927,Z927⟩,⟨Z1818,Z5771,Z1818,Z1818⟩,⟨(R u84 Z2686 84),(R Z7230 u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3539⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R Z1251 u72 72),(R Z5108 u78 78),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2168 u98 98),Z6336,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2933 121),Z7440,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4220,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1496,(R Z5308 u56 56),Z1496,Z1496⟩,⟨(R Z2377 u78 78),Z7041,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3158,(R (R (R Z7592 u21 21) u85 85) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z768,Z4472,Z768,Z768⟩,⟨Z1626,(R Z5604 u56 56),Z1626,Z1626⟩,⟨Z2558,(R Z7132 u98 98),Z2558,Z2558⟩,⟨Z3294,(R Z7770 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u84 Z1026 84),Z4666,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u37 Z1883 37),Z5809,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2758,(R Z7268 u104 104),Z2758,Z2758⟩,Z3593⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z4072,(R u8 (R u6 Z261 6) 8),(R u8 (R u6 Z261 6) 8)⟩,⟨Z1352,(R Z5132 u78 78),Z1352,Z1352⟩,⟨(R u44 Z2227 44),(R (R Z6414 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2950 57),(R (R Z7489 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z602 68),Z4334,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1513,Z5462,Z1513,Z1513⟩,⟨Z2418,(R (R Z7069 u21 21) u85 85),Z2418,Z2418⟩,⟨Z3195,(R (R Z7632 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨(R u8 Z791 8),Z4526,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1647,(R Z5703 u56 56),Z1647,Z1647⟩,⟨(R Z2592 u98 98),Z7163,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3311,(R Z7814 u104 104),Z3311,Z3311⟩⟩,⟨⟨(R u6 Z1112 6),Z4704,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u101 Z1903 101),(R Z5849 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2795,(R (R Z7321 u21 21) u85 85),Z2795,Z2795⟩,Z3645⟩⟩,⟨⟨⟨(R u8 Z363 8),(R Z4132 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1385 91),(R Z5154 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2245 44),Z6480,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2998,Z7510,Z2998,Z2998⟩⟩,⟨⟨(R u6 Z676 6),Z4378,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1541,Z5492,Z1541,Z1541⟩,⟨(R u44 Z2441 44),Z7091,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3211,(R Z7663 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z859 65),Z4566,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1726,(R Z5743 u56 56),Z1726,Z1726⟩,⟨Z2649,(R Z7192 u98 98),Z2649,Z2649⟩,Z3380⟩,⟨⟨Z1158,(R Z4914 u78 78),Z1158,Z1158⟩,⟨(R u37 Z1969 37),Z6122,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2831 u56 56),(R Z7371 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3817,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u8 Z1215 8),(R Z5090 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2112,(R Z6256 u98 98),Z2112,Z2112⟩,⟨Z2903,(R (R Z7418 u21 21) u85 85),Z2903,Z2903⟩⟩,⟨⟨Z484,(R Z4178 u78 78),Z484,Z484⟩,⟨(R u91 Z1427 91),(R (R Z5188 u56 56) u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,(R Z6614 u104 104),Z2345,Z2345⟩,⟨(R u57 Z3112 57),(R (R Z7576 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z749,Z4432,Z749,Z749⟩,⟨(R u91 Z1584 91),Z5557,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7114,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3268,(R (R Z7744 u98 98) u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u91 (R u84 Z964 84) 91),Z4632,(R u91 (R u84 Z964 84) 91),(R u91 (R u84 Z964 84) 91)⟩,⟨(R u44 Z1823 44),Z5778,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u84 Z2691 84),Z7236,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3875,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5114 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2181,Z6356,Z2181,Z2181⟩,⟨(R u121 Z2937 121),(R Z7450 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4232,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1501,Z5432,Z1501,Z1501⟩,⟨(R Z2381 u78 78),Z7047,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3174,(R (R (R Z7596 u21 21) u85 85) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z773,Z4488,Z773,Z773⟩,⟨Z1630,Z5631,Z1630,Z1630⟩,⟨Z2564,(R Z7136 u98 98),Z2564,Z2564⟩,⟨Z3298,(R Z7775 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u84 Z1030 84),Z4674,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u101 Z1890 101),Z5814,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2774 u56 56),Z7280,(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3614⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4088,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1356,(R Z5137 u78 78),Z1356,Z1356⟩,⟨(R u44 Z2231 44),(R (R Z6434 u21 21) u85 85),(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u57 Z2955 57),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4344,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1517,Z5467,Z1517,Z1517⟩,⟨Z2429,(R Z7074 u104 104),Z2429,Z2429⟩,⟨Z3199,(R Z7646 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u8 Z797 8),Z4536,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1652,Z5711,Z1652,Z1652⟩,⟨Z2616,Z7172,Z2616,Z2616⟩,Z3315⟩,⟨⟨Z1132,(R Z4714 u56 56),Z1132,Z1132⟩,⟨(R u37 Z1908 37),(R Z5853 u56 56),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2799,(R Z7333 u98 98),Z2799,Z2799⟩,Z3665⟩⟩,⟨⟨⟨(R u8 Z373 8),(R Z4142 u78 78),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1390 91),(R Z5159 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2290 37),Z6512,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7535,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u6 Z680 6),Z4392,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R Z1549 u78 78),Z5496,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u44 Z2446 44),(R (R Z7095 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3237,Z7673,Z3237,Z3237⟩⟩,⟨⟨Z883,(R Z4576 u56 56),Z883,Z883⟩,⟨Z1737,Z5750,Z1737,Z1737⟩,⟨(R (R Z2670 u20 20) u56 56),(R (R Z7202 u21 21) u85 85),(R (R Z2670 u20 20) u56 56),(R (R Z2670 u20 20) u56 56)⟩,Z3441⟩,⟨⟨Z1181,Z5006,Z1181,Z1181⟩,⟨(R u37 Z1973 37),(R Z6140 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2840,(R Z7376 u104 104),Z2840,Z2840⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1231,(R Z5095 u78 78),Z1231,Z1231⟩,⟨(R u44 Z2132 44),Z6276,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R Z2909 u104 104),(R Z7424 u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R (R Z506 u66 66) u78 78),(R Z4188 u78 78),(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,⟨(R Z1469 u21 21),(R Z5192 u78 78),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2353,(R Z6626 u104 104),Z2353,Z2353⟩,⟨(R u121 Z3137 121),(R (R Z7583 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z754,Z4444,Z754,Z754⟩,⟨(R u91 Z1591 91),(R Z5577 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2525 121),(R Z7118 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3276,(R Z7755 u98 98),Z3276,Z3276⟩⟩,⟨⟨(R u91 Z973 91),Z4648,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1830,(R Z5785 u56 56),Z1830,Z1830⟩,⟨Z2700,(R Z7251 u98 98),Z2700,Z2700⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1324,(R Z5119 u78 78),Z1324,Z1324⟩,⟨(R Z2217 u108 108),(R Z6371 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2942 121),(R Z7466 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4248,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1505,Z5441,Z1505,Z1505⟩,⟨Z2392,Z7054,Z2392,Z2392⟩,⟨Z3183,(R (R (R Z7608 u21 21) u85 85) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z777,(R Z4500 u56 56),Z777,Z777⟩,⟨Z1635,(R Z5649 u56 56),Z1635,Z1635⟩,⟨Z2574,(R Z7148 u104 104),Z2574,Z2574⟩,⟨Z3302,(R Z7805 u104 104),Z3302,Z3302⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z4682,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u101 Z1894 101),Z5821,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2779 u56 56),Z7296,(R Z2779 u56 56),(R Z2779 u56 56)⟩,Z3620⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4098,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1377 27),(R Z5145 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2235 44),(R (R Z6444 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2975 121),(R (R Z7499 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z657,(R Z4356 u56 56),Z657,Z657⟩,⟨Z1527,Z5474,Z1527,Z1527⟩,⟨Z2433,Z7081,Z2433,Z2433⟩,⟨Z3203,(R Z7650 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z822,Z4544,Z822,Z822⟩,⟨Z1656,(R Z5721 u56 56),Z1656,Z1656⟩,⟨Z2632,Z7177,Z2632,Z2632⟩,Z3337⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4722,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 (R u6 Z1912 6) 37),(R Z5863 u56 56),(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,⟨Z2803,Z7338,Z2803,Z2803⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z4150 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1395 27),(R Z5163 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),(R Z6552 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7544 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u6 Z686 6),Z4400,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1553,Z5506,Z1553,Z1553⟩,⟨Z2451,(R (R (R Z7099 u21 21) u85 85) u104 104),Z2451,Z2451⟩,⟨Z3247,Z7680,Z3247,Z3247⟩⟩,⟨⟨Z908,Z4592,Z908,Z908⟩,⟨Z1787,(R Z5757 u56 56),Z1787,Z1787⟩,⟨(R u84 Z2677 84),(R Z7207 u104 104),(R u84 Z2677 84),(R u84 Z2677 84)⟩,Z3456⟩,⟨⟨Z1193,Z5021,Z1193,Z1193⟩,⟨(R u101 Z1998 101),Z6178,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2855,Z7402,Z2855,Z2855⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1198 u85 85),Z5039,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2032 u56 56),(R Z6202 u104 104),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨Z2889,Z7408,Z2889,Z2889⟩⟩,⟨⟨Z455,(R Z4162 u78 78),Z455,Z455⟩,⟨(R u27 Z1404 27),(R Z5175 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),(R Z6570 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3099 u108 108),(R (R (R Z7568 u21 21) u85 85) u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z694,Z4414,Z694,Z694⟩,⟨(R u27 Z1564 27),Z5525,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2465,(R (R Z7105 u21 21) u85 85),Z2465,Z2465⟩,⟨Z3259,(R Z7693 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R u84 Z920 84),(R Z4608 u56 56),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1814,Z5765,Z1814,Z1814⟩,⟨(R u84 Z2683 84),(R (R (R Z7219 u21 21) u85 85) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1240 84),(R Z5101 u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6320 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),Z7432,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z512,Z4208,Z512,Z512⟩,⟨Z1489,Z5272,Z1489,Z1489⟩,⟨Z2367,Z7038,Z2367,Z2367⟩,⟨(R u121 Z3149 121),(R (R (R Z7588 u21 21) u85 85) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z760,Z4464,Z760,Z760⟩,⟨Z1606,(R Z5594 u56 56),Z1606,Z1606⟩,⟨Z2553,(R Z7128 u98 98),Z2553,Z2553⟩,⟨Z3291,(R Z7764 u98 98),Z3291,Z3291⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4660 u56 56),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u37 Z1873 37),Z5799,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u101 Z2734 101),Z7261,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3579⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4056,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1347,(R Z5128 u78 78),Z1347,Z1347⟩,⟨(R u44 Z2224 44),(R (R Z6404 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2947 57),Z7478,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z592,Z4324,Z592,Z592⟩,⟨Z1510,Z5457,Z1510,Z1510⟩,⟨Z2409,(R Z7060 u104 104),Z2409,Z2409⟩,⟨Z3192,(R (R Z7625 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u8 Z786 8),Z4516,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1644,(R Z5689 u56 56),Z1644,Z1644⟩,⟨Z2589,Z7159,Z2589,Z2589⟩,⟨Z3308,(R Z7811 u104 104),Z3308,Z3308⟩⟩,⟨⟨Z1108,Z4692,Z1108,Z1108⟩,⟨(R u101 Z1899 101),(R Z5843 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2792,Z7308,Z2792,Z2792⟩,Z3639⟩⟩,⟨⟨⟨(R u8 (R u6 Z357 6) 8),Z4120,(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨(R u91 Z1382 91),(R Z5151 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2241 44),(R Z6464 u104 104),(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u121 Z2980 121),Z7506,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z670,Z4368,Z670,Z670⟩,⟨Z1535,Z5482,Z1535,Z1535⟩,⟨Z2438,(R Z7087 u104 104),Z2438,Z2438⟩,⟨Z3208,Z7658,Z3208,Z3208⟩⟩,⟨⟨(R Z828 u72 72),Z4556,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5737,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2645,Z7184,Z2645,Z2645⟩,Z3375⟩,⟨⟨(R Z1147 u70 70),Z4732,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 Z1959 37),(R Z5871 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2824,(R (R Z7354 u98 98) u104 104),Z2824,Z2824⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1203,(R Z5072 u78 78),Z1203,Z1203⟩,⟨(R u121 Z2102 121),(R (R Z6244 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2896,(R (R (R Z7413 u21 21) u85 85) u98 98),Z2896,Z2896⟩⟩,⟨⟨Z475,(R Z4172 u78 78),Z475,Z475⟩,⟨(R u91 Z1424 91),(R Z5181 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2332,(R Z6608 u104 104),Z2332,Z2332⟩,⟨(R Z3103 u108 108),(R (R Z7573 u21 21) u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z739,Z4424,Z739,Z739⟩,⟨(R u27 Z1571 27),Z5544,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7110 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3264,(R Z7740 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R Z934 u66 66),Z4620,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1819,Z5772,Z1819,Z1819⟩,⟨(R u84 Z2688 84),Z7232,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5109 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6350 u21 21) u85 85),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2934 121),(R (R Z7445 u98 98) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4224,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1498 u85 85),(R Z5427 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2378 u78 78),Z7042,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3160,(R (R (R Z7593 u21 21) u85 85) u98 98),Z3160,Z3160⟩⟩,⟨⟨Z770,Z4476,Z770,Z770⟩,⟨Z1627,Z5606,Z1627,Z1627⟩,⟨Z2560,(R Z7133 u98 98),Z2560,Z2560⟩,⟨Z3295,(R Z7771 u104 104),Z3295,Z3295⟩⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),Z4668,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u37 Z1885 37),(R Z5811 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2760,(R Z7270 u104 104),Z2760,Z2760⟩,Z3595⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z4076,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1353,(R (R Z5134 u56 56) u78 78),Z1353,Z1353⟩,⟨(R u44 Z2228 44),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u57 Z2951 57),(R (R Z7490 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z603,Z4336,Z603,Z603⟩,⟨Z1514,Z5463,Z1514,Z1514⟩,⟨Z2420,Z7070,Z2420,Z2420⟩,⟨Z3196,(R Z7633 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u8 Z792 8),Z4528,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1648,(R Z5704 u56 56),Z1648,Z1648⟩,⟨(R Z2593 u98 98),Z7165,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3312,(R Z7817 u104 104),Z3312,Z3312⟩⟩,⟨⟨Z1113,Z4708,Z1113,Z1113⟩,⟨(R u101 Z1904 101),Z5850,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2796,(R (R (R Z7322 u21 21) u85 85) u98 98),Z2796,Z2796⟩,Z3649⟩⟩,⟨⟨⟨(R u8 (R u6 Z367 6) 8),(R Z4136 u78 78),(R u8 (R u6 Z367 6) 8),(R u8 (R u6 Z367 6) 8)⟩,⟨(R u91 Z1387 91),(R Z5155 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2278 37),Z6488,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7512 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z677,Z4380,Z677,Z677⟩,⟨Z1544,Z5493,Z1544,Z1544⟩,⟨Z2443,Z7092,Z2443,Z2443⟩,⟨Z3219,(R Z7664 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z866 65),Z4568,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1733,(R Z5747 u56 56),Z1733,Z1733⟩,⟨Z2650,(R Z7194 u104 104),Z2650,Z2650⟩,Z3415⟩,⟨⟨(R Z1169 u21 21),(R (R Z4917 u56 56) u78 78),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1970 37),Z6124,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2834,(R Z7372 u104 104),Z2834,Z2834⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5091 u78 78),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2117,(R Z6262 u104 104),Z2117,Z2117⟩,⟨(R Z2906 u104 104),(R (R Z7419 u21 21) u85 85),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z488,(R Z4180 u78 78),Z488,Z488⟩,⟨(R u91 (R u84 Z1428 84) 91),(R (R Z5189 u56 56) u78 78),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2348,(R Z6616 u104 104),Z2348,Z2348⟩,⟨(R u57 Z3118 57),(R (R Z7577 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z751,Z4436,Z751,Z751⟩,⟨(R u91 Z1585 91),(R Z5568 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2490 57),Z7115,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3270,(R (R Z7745 u98 98) u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u91 (R u84 Z967 84) 91),(R Z4636 u56 56),(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,⟨Z1824,(R Z5779 u56 56),Z1824,Z1824⟩,⟨(R u84 Z2692 84),(R Z7238 u98 98),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3879,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5115 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2207,Z6368,Z2207,Z2207⟩,⟨(R u121 Z2939 121),(R Z7462 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4236,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1502,Z5433,Z1502,Z1502⟩,⟨Z2382,Z7048,Z2382,Z2382⟩,⟨Z3178,(R (R (R Z7597 u21 21) u85 85) u104 104),Z3178,Z3178⟩⟩,⟨⟨Z774,Z4490,Z774,Z774⟩,⟨Z1631,(R Z5634 u56 56),Z1631,Z1631⟩,⟨Z2565,(R Z7137 u104 104),Z2565,Z2565⟩,⟨Z3299,Z7789,Z3299,Z3299⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z4676,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u101 Z1891 101),Z5816,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2775 u56 56),Z7282,(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3615⟩⟩,⟨⟨⟨Z345,Z4092,Z345,Z345⟩,⟨Z1357,(R Z5138 u78 78),Z1357,Z1357⟩,⟨(R u44 Z2232 44),(R (R Z6436 u21 21) u85 85),(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u57 Z2956 57),(R (R Z7495 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z621,Z4346,Z621,Z621⟩,⟨Z1518,(R Z5469 u56 56),Z1518,Z1518⟩,⟨Z2430,Z7076,Z2430,Z2430⟩,⟨Z3200,(R Z7647 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z809,(R Z4538 u56 56),Z809,Z809⟩,⟨Z1653,Z5712,Z1653,Z1653⟩,⟨Z2621,Z7173,Z2621,Z2621⟩,Z3316⟩,⟨⟨Z1134,(R Z4716 u56 56),Z1134,Z1134⟩,⟨(R u37 (R u6 Z1909 6) 37),(R Z5857 u56 56),(R u37 (R u6 Z1909 6) 37),(R u37 (R u6 Z1909 6) 37)⟩,⟨Z2800,Z7334,Z2800,Z2800⟩,Z3666⟩⟩,⟨⟨⟨Z406,(R Z4144 u78 78),Z406,Z406⟩,⟨(R u91 Z1391 91),(R Z5160 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2291 37),(R Z6536 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7540 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z681,Z4394,Z681,Z681⟩,⟨(R Z1550 u78 78),Z5500,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u44 Z2447 44),(R (R Z7096 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3239,Z7674,Z3239,Z3239⟩⟩,⟨⟨Z888,Z4580,Z888,Z888⟩,⟨Z1765,Z5753,Z1765,Z1765⟩,⟨(R Z2671 u20 20),Z7203,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3443⟩,⟨⟨Z1182,Z5013,Z1182,Z1182⟩,⟨(R u101 Z1995 101),Z6148,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2841,(R (R Z7398 u21 21) u85 85),Z2841,Z2841⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3835,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u84 Z1232 84),(R Z5096 u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2135,(R (R Z6298 u21 21) u85 85),Z2135,Z2135⟩,⟨(R Z2910 u104 104),(R Z7426 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z4194,(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,⟨Z1470,Z5214,Z1470,Z1470⟩,⟨Z2354,(R Z6628 u104 104),Z2354,Z2354⟩,⟨(R u121 Z3138 121),(R (R Z7584 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z755,Z4446,Z755,Z755⟩,⟨(R u91 Z1592 91),(R Z5582 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),Z7119,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3277,(R Z7756 u98 98),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z977 91),Z4650,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z1832 44),Z5789,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u37 Z2703 37),(R Z7252 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1329,(R (R Z5123 u56 56) u78 78),Z1329,Z1329⟩,⟨(R Z2219 u108 108),(R Z6372 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2943 121),(R Z7467 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4252,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1506,Z5443,Z1506,Z1506⟩,⟨Z2401,(R (R Z7055 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3184,(R (R (R Z7609 u21 21) u85 85) u104 104),Z3184,Z3184⟩⟩,⟨⟨Z778,Z4504,Z778,Z778⟩,⟨Z1636,Z5656,Z1636,Z1636⟩,⟨Z2578,(R Z7149 u104 104),Z2578,Z2578⟩,⟨Z3303,(R Z7806 u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u84 Z1037 84),Z4684,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u101 Z1895 101),(R Z5828 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2781,(R Z7297 u98 98),Z2781,Z2781⟩,Z3632⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4104,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1378 91),(R Z5146 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2236 44),(R Z6454 u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2976 121),(R (R Z7500 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z665 u78 78),Z4358,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1528,Z5475,Z1528,Z1528⟩,⟨Z2434,(R (R Z7082 u21 21) u85 85),Z2434,Z2434⟩,⟨Z3204,(R Z7652 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4546,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1657,Z5723,Z1657,Z1657⟩,⟨Z2639,(R Z7178 u98 98),Z2639,Z2639⟩,Z3339⟩,⟨⟨(R Z1143 u85 85),Z4724,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1913 37),(R Z5864 u56 56),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2804,Z7341,Z2804,Z2804⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4152 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1397 27),(R Z5165 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2311 101),(R Z6556 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,(R Z7545 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u6 Z688 6),Z4404,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u27 Z1554 27),Z5507,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2452 44),(R (R Z7101 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3251,Z7683,Z3251,Z3251⟩⟩,⟨⟨(R Z909 u20 20),Z4594,(R Z909 u20 20),(R Z909 u20 20)⟩,⟨Z1788,Z5758,Z1788,Z1788⟩,⟨Z2678,Z7209,Z2678,Z2678⟩,Z3460⟩,⟨⟨Z1194,Z5022,Z1194,Z1194⟩,⟨(R u101 Z1999 101),Z6180,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2856,(R Z7403 u104 104),Z2856,Z2856⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1199,(R Z5064 u78 78),Z1199,Z1199⟩,⟨(R u121 Z2093 121),(R Z6204 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2890,Z7409,Z2890,Z2890⟩⟩,⟨⟨Z459,(R Z4164 u78 78),Z459,Z459⟩,⟨(R u91 Z1421 91),(R Z5176 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),(R Z6572 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3100,(R (R Z7569 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z724,Z4416,Z724,Z724⟩,⟨(R u27 Z1565 27),(R Z5538 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2471,(R (R Z7106 u21 21) u85 85),Z2471,Z2471⟩,⟨Z3260,(R Z7696 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u84 Z922 84),Z4612,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1815,Z5768,Z1815,Z1815⟩,⟨Z2684,(R Z7228 u98 98),Z2684,Z2684⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1242,(R Z5102 u78 78),Z1242,Z1242⟩,⟨(R Z2166 u108 108),Z6328,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2931 121),(R Z7434 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4212,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1494 u85 85),(R Z5294 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2369,Z7039,Z2369,Z2369⟩,⟨(R u121 Z3150 121),(R (R (R (R Z7589 u21 21) u85 85) u98 98) u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z761,Z4468,Z761,Z761⟩,⟨Z1621,Z5596,Z1621,Z1621⟩,⟨Z2554,(R (R Z7129 u98 98) u104 104),Z2554,Z2554⟩,⟨Z3292,(R Z7765 u98 98),Z3292,Z3292⟩⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),Z4662,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u37 Z1876 37),Z5805,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 Z2740 101),(R Z7266 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4064,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1350,(R Z5129 u78 78),Z1350,Z1350⟩,⟨(R u44 Z2225 44),(R (R (R Z6410 u21 21) u85 85) u98 98),(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u57 Z2948 57),Z7482,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z593 68),Z4328,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1511,(R Z5460 u56 56),Z1511,Z1511⟩,⟨Z2414,Z7062,Z2414,Z2414⟩,⟨Z3193,(R (R Z7627 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R u8 Z788 8),Z4520,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1645,Z5691,Z1645,Z1645⟩,⟨(R Z2590 u98 98),Z7161,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3309,(R Z7812 u104 104),Z3309,Z3309⟩⟩,⟨⟨(R u6 Z1109 6),(R Z4696 u56 56),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1901 101),(R Z5847 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2793,(R Z7312 u104 104),Z2793,Z2793⟩,Z3641⟩⟩,⟨⟨⟨(R u8 Z361 8),(R Z4124 u78 78),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u91 Z1383 91),(R Z5152 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2242 44),Z6472,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2981 121),Z7507,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u6 Z673 6),Z4372,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1537,Z5487,Z1537,Z1537⟩,⟨Z2439,Z7089,Z2439,Z2439⟩,⟨Z3209,(R Z7661 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4560,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5739 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,Z7187,Z2646,Z2646⟩,Z3376⟩,⟨⟨Z1148,(R Z4908 u78 78),Z1148,Z1148⟩,⟨(R u37 Z1960 37),(R (R Z6118 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2829 u56 56),(R Z7356 u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1204 8),(R Z5088 u78 78),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u121 Z2106 121),Z6252,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2898,(R (R Z7414 u21 21) u85 85),Z2898,Z2898⟩⟩,⟨⟨Z478,(R (R Z4174 u56 56) u78 78),Z478,Z478⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5182 u78 78),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2341,(R Z6610 u104 104),Z2341,Z2341⟩,⟨Z3105,(R (R Z7574 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z745,Z4426,Z745,Z745⟩,⟨(R u27 Z1572 27),Z5545,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2485 u104 104),Z7112,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3265,(R (R Z7742 u98 98) u104 104),Z3265,Z3265⟩⟩,⟨⟨Z936,Z4624,Z936,Z936⟩,⟨(R u44 Z1820 44),Z5774,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u84 Z2689 84),Z7233,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3873,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5112 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,(R (R Z6352 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u121 Z2935 121),(R Z7447 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4228,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1499 u85 85),Z5430,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2379 u78 78),(R Z7043 u98 98),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3172,(R (R (R Z7594 u21 21) u85 85) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z771,Z4480,Z771,Z771⟩,⟨Z1628,Z5610,Z1628,Z1628⟩,⟨Z2562,(R Z7134 u98 98),Z2562,Z2562⟩,⟨Z3296,(R Z7772 u104 104),Z3296,Z3296⟩⟩,⟨⟨(R u84 Z1028 84),Z4670,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z5812 u56 56),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2762,(R Z7271 u104 104),Z2762,Z2762⟩,Z3596⟩⟩,⟨⟨⟨Z300,Z4080,Z300,Z300⟩,⟨Z1354,(R Z5135 u78 78),Z1354,Z1354⟩,⟨(R u44 Z2229 44),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2952 57),(R (R (R Z7491 u21 21) u85 85) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4338,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1515,Z5464,Z1515,Z1515⟩,⟨Z2421,Z7071,Z2421,Z2421⟩,⟨Z3197,(R Z7643 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u8 Z794 8),Z4530,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1649,Z5708,Z1649,Z1649⟩,⟨Z2594,Z7167,Z2594,Z2594⟩,⟨Z3313,Z7836,Z3313,Z3313⟩⟩,⟨⟨(R u6 Z1114 6),(R Z4710 u56 56),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u37 Z1906 37),Z5851,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2797,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2797,Z2797⟩,Z3661⟩⟩,⟨⟨⟨(R u8 (R u6 Z368 6) 8),(R Z4138 u78 78),(R u8 (R u6 Z368 6) 8),(R u8 (R u6 Z368 6) 8)⟩,⟨(R u91 Z1388 91),(R Z5157 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2285 37),(R Z6494 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7523 u98 98) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z678,Z4384,Z678,Z678⟩,⟨(R Z1547 u78 78),Z5494,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2444,Z7093,Z2444,Z2444⟩,⟨Z3233,(R Z7665 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u65 Z872 65),Z4572,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1734,(R Z5748 u56 56),Z1734,Z1734⟩,⟨Z2655,Z7196,Z2655,Z2655⟩,Z3417⟩,⟨⟨Z1173,Z4960,Z1173,Z1173⟩,⟨(R u37 Z1971 37),(R Z6132 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2837,(R Z7373 u104 104),Z2837,Z2837⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1228 84),(R Z5092 u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u44 Z2128 44),(R Z6264 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2907,(R (R Z7420 u21 21) u85 85),Z2907,Z2907⟩⟩,⟨⟨Z495,(R Z4182 u78 78),Z495,Z495⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5190 u78 78),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2350,(R Z6618 u104 104),Z2350,Z2350⟩,⟨(R u121 Z3132 121),(R (R (R Z7578 u21 21) u85 85) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z752,Z4440,Z752,Z752⟩,⟨(R u91 Z1586 91),Z5569,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),Z7116,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3271,(R (R Z7746 u98 98) u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u91 (R u84 Z970 84) 91),Z4640,(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,⟨(R u44 Z1826 44),(R Z5783 u56 56),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u84 Z2693 84),Z7242,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5116 u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2211,(R Z6369 u104 104),Z2211,Z2211⟩,⟨(R u121 Z2940 121),(R Z7463 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4240 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1503,Z5436,Z1503,Z1503⟩,⟨Z2388,Z7049,Z2388,Z2388⟩,⟨Z3180,(R (R (R Z7606 u21 21) u85 85) u104 104),Z3180,Z3180⟩⟩,⟨⟨Z775,Z4496,Z775,Z775⟩,⟨Z1632,Z5636,Z1632,Z1632⟩,⟨Z2567,Z7144,Z2567,Z2567⟩,⟨Z3300,(R Z7803 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),(R Z4678 u56 56),(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u101 Z1892 101),(R Z5819 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2776 u56 56),Z7293,(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z3616⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4094,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1363 27),(R Z5141 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2233 44),(R (R Z6440 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2973 121),(R (R Z7497 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4348,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1519,Z5470,Z1519,Z1519⟩,⟨Z2431,Z7078,Z2431,Z2431⟩,⟨Z3201,(R Z7648 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z810,(R Z4540 u56 56),Z810,Z810⟩,⟨Z1654,(R Z5713 u56 56),Z1654,Z1654⟩,⟨Z2626,(R (R Z7175 u21 21) u85 85),Z2626,Z2626⟩,Z3326⟩,⟨⟨Z1136,(R Z4718 u56 56),Z1136,Z1136⟩,⟨(R u37 Z1910 37),(R Z5858 u56 56),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2801,(R Z7335 u104 104),Z2801,Z2801⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z4146 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1392 91),(R (R Z5161 u56 56) u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2304 101),(R (R Z6538 u98 98) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7541 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u6 Z682 6),Z4396,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R Z1551 u78 78),(R Z5503 u56 56),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2449,(R (R (R Z7097 u21 21) u85 85) u98 98),Z2449,Z2449⟩,⟨Z3245,Z7676,Z3245,Z3245⟩⟩,⟨⟨Z901,Z4584,Z901,Z901⟩,⟨Z1773,Z5754,Z1773,Z1773⟩,⟨(R (R Z2672 u20 20) u56 56),Z7204,(R (R Z2672 u20 20) u56 56),(R (R Z2672 u20 20) u56 56)⟩,Z3445⟩,⟨⟨Z1183,Z5014,Z1183,Z1183⟩,⟨(R u101 Z1996 101),Z6152,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2850,Z7399,Z2850,Z2850⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3854,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z1234 84),(R (R Z5098 u56 56) u78 78),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2150,Z6304,Z2150,Z2150⟩,⟨(R Z2911 u104 104),Z7428,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z509 u66 66),Z4196,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1476,Z5215,Z1476,Z1476⟩,⟨Z2355,Z6664,Z2355,Z2355⟩,⟨(R u121 Z3142 121),(R (R Z7585 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z757,(R Z4454 u56 56),Z757,Z757⟩,⟨(R u91 Z1596 91),(R Z5583 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2537,Z7122,Z2537,Z2537⟩,⟨Z3280,(R Z7758 u98 98),Z3280,Z3280⟩⟩,⟨⟨(R u91 Z980 91),Z4652,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z1835 44),(R Z5792 u56 56),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u37 Z2714 37),(R Z7253 u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,(R Z5124 u78 78),Z1330,Z1330⟩,⟨(R Z2220 u108 108),Z6388,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2944 121),Z7474,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z560,Z4316,Z560,Z560⟩,⟨Z1507,Z5444,Z1507,Z1507⟩,⟨Z2403,Z7056,Z2403,Z2403⟩,⟨Z3186,(R (R (R Z7610 u21 21) u85 85) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u8 Z779 8),Z4506,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1640,(R Z5659 u56 56),Z1640,Z1640⟩,⟨Z2580,(R Z7150 u104 104),Z2580,Z2580⟩,⟨Z3304,(R Z7807 u104 104),Z3304,Z3304⟩⟩,⟨⟨Z1095,Z4686,Z1095,Z1095⟩,⟨(R u101 Z1896 101),(R Z5834 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2788,Z7301,Z2788,Z2788⟩,Z3633⟩⟩,⟨⟨⟨Z352,(R Z4108 u56 56),Z352,Z352⟩,⟨(R u91 Z1379 91),(R Z5147 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2237 44),(R Z6456 u98 98),(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u121 Z2977 121),(R Z7502 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z666 u78 78),Z4360,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1530,Z5478,Z1530,Z1530⟩,⟨Z2435,Z7083,Z2435,Z2435⟩,⟨Z3205,Z7654,Z3205,Z3205⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4548,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1658,(R Z5734 u56 56),Z1658,Z1658⟩,⟨Z2641,Z7179,Z2641,Z2641⟩,Z3341⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z4726,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 (R u6 Z1914 6) 37),(R Z5865 u56 56),(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨Z2805,(R Z7343 u98 98),Z2805,Z2805⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z4154 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1398 27),(R Z5171 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),(R Z6558 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u44 Z3069 44),Z7554,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u6 Z689 6),(R Z4408 u56 56),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u27 Z1558 27),Z5508,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2453 44),(R (R Z7102 u21 21) u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3252,Z7685,Z3252,Z3252⟩⟩,⟨⟨(R u84 Z910 84),Z4596,(R u84 Z910 84),(R u84 Z910 84)⟩,⟨Z1797,Z5761,Z1797,Z1797⟩,⟨(R u84 Z2680 84),(R (R Z7215 u21 21) u85 85),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3463⟩,⟨⟨(R Z1195 u85 85),Z5026,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z6184 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2858,Z7405,Z2858,Z2858⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3792,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1200 u85 85),(R Z5065 u78 78),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2096 121),Z6222,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2892,(R (R Z7411 u21 21) u85 85),Z2892,Z2892⟩⟩,⟨⟨Z471,(R Z4166 u78 78),Z471,Z471⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5177 u78 78),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2325,Z6588,Z2325,Z2325⟩,⟨(R Z3101 u108 108),(R (R (R Z7570 u21 21) u85 85) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z726,Z4420,Z726,Z726⟩,⟨(R u27 Z1566 27),Z5540,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2477,(R Z7108 u98 98),Z2477,Z2477⟩,⟨Z3262,(R (R Z7733 u98 98) u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u84 Z924 84),Z4614,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1817,(R Z5770 u56 56),Z1817,Z1817⟩,⟨Z2685,Z7229,Z2685,Z2685⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1245 84),(R Z5103 u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6332,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2932 121),Z7438,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4216,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1495 u85 85),(R Z5303 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2376,(R (R Z7040 u21 21) u85 85),Z2376,Z2376⟩,⟨Z3155,(R (R (R Z7591 u21 21) u85 85) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z764,Z4470,Z764,Z764⟩,⟨Z1622,Z5601,Z1622,Z1622⟩,⟨Z2557,(R Z7131 u98 98),Z2557,Z2557⟩,⟨Z3293,(R Z7767 u98 98),Z3293,Z3293⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z4664,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u37 Z1880 37),(R Z5807 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,(R Z7267 u104 104),Z2753,Z2753⟩,Z3591⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4068,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1351,(R Z5131 u78 78),Z1351,Z1351⟩,⟨(R u44 Z2226 44),(R (R (R Z6412 u21 21) u85 85) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2949 57),Z7483,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z596 68),Z4332,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1512,Z5461,Z1512,Z1512⟩,⟨Z2415,Z7063,Z2415,Z2415⟩,⟨Z3194,(R (R Z7629 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z789,Z4524,Z789,Z789⟩,⟨Z1646,(R Z5702 u56 56),Z1646,Z1646⟩,⟨(R Z2591 u98 98),Z7162,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3310,(R Z7813 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u6 Z1111 6),Z4700,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1902 101),(R Z5848 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2794,(R (R Z7320 u21 21) u85 85),Z2794,Z2794⟩,Z3642⟩⟩,⟨⟨⟨(R u8 Z362 8),(R Z4130 u78 78),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u91 Z1384 91),(R (R Z5153 u56 56) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2243 44),Z6476,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z2982 121),Z7508,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z674,Z4376,Z674,Z674⟩,⟨Z1539,(R Z5490 u56 56),Z1539,Z1539⟩,⟨(R u44 Z2440 44),Z7090,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3210,(R Z7662 u104 104),Z3210,Z3210⟩⟩,⟨⟨Z830,Z4564,Z830,Z830⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5741,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2647,Z7191,Z2647,Z2647⟩,Z3378⟩,⟨⟨Z1154,(R Z4912 u78 78),Z1154,Z1154⟩,⟨(R u37 Z1961 37),(R (R Z6120 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2830 u56 56),(R Z7362 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1209 8),(R Z5089 u78 78),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2109 121),(R Z6254 u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2900,(R (R (R Z7415 u21 21) u85 85) u104 104),Z2900,Z2900⟩⟩,⟨⟨Z481,(R (R Z4176 u56 56) u78 78),Z481,Z481⟩,⟨(R u91 Z1426 91),(R (R Z5187 u56 56) u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2342,(R Z6612 u104 104),Z2342,Z2342⟩,⟨(R u57 Z3106 57),(R (R Z7575 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z747,Z4428,Z747,Z747⟩,⟨(R u91 Z1580 91),(R Z5555 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7113,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3267,(R (R Z7743 u98 98) u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u27 Z954 27),Z4628,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1821,(R Z5775 u56 56),Z1821,Z1821⟩,⟨Z2690,Z7234,Z2690,Z2690⟩,Z3564⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3874,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5113 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2175 44),Z6354,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2936 121),(R Z7449 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4230,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1500,Z5431,Z1500,Z1500⟩,⟨(R Z2380 u78 78),(R Z7045 u104 104),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3173,(R (R (R Z7595 u21 21) u85 85) u98 98),Z3173,Z3173⟩⟩,⟨⟨Z772,Z4484,Z772,Z772⟩,⟨Z1629,(R Z5621 u56 56),Z1629,Z1629⟩,⟨Z2563,(R Z7135 u98 98),Z2563,Z2563⟩,⟨Z3297,(R Z7774 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z4672,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u101 Z1889 101),(R Z5813 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2771,Z7279,Z2771,Z2771⟩,Z3613⟩⟩,⟨⟨⟨(R u8 Z305 8),Z4084,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1355,(R Z5136 u78 78),Z1355,Z1355⟩,⟨(R u44 Z2230 44),(R (R Z6432 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2953 57),(R (R Z7492 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z608 68),Z4342,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1516,Z5466,Z1516,Z1516⟩,⟨Z2427,(R Z7072 u98 98),Z2427,Z2427⟩,⟨Z3198,(R (R Z7644 u98 98) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u8 Z795 8),Z4532,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1651,Z5710,Z1651,Z1651⟩,⟨Z2600,Z7168,Z2600,Z2600⟩,⟨Z3314,Z7849,Z3314,Z3314⟩⟩,⟨⟨(R u6 Z1115 6),(R Z4712 u56 56),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u37 Z1907 37),Z5852,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2798,(R (R Z7330 u21 21) u85 85),Z2798,Z2798⟩,Z3663⟩⟩,⟨⟨⟨(R u8 (R u6 Z369 6) 8),(R Z4140 u78 78),(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,⟨(R u91 Z1389 91),(R Z5158 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2287 37),(R Z6496 u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7531 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u6 Z679 6),Z4388,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1548,(R Z5495 u56 56),Z1548,Z1548⟩,⟨Z2445,Z7094,Z2445,Z2445⟩,⟨Z3234,(R Z7666 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R Z878 u85 85),(R Z4574 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1735,(R Z5749 u56 56),Z1735,Z1735⟩,⟨Z2661,Z7198,Z2661,Z2661⟩,Z3437⟩,⟨⟨Z1180,(R Z4998 u56 56),Z1180,Z1180⟩,⟨(R u37 Z1972 37),(R Z6138 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2839,(R Z7375 u104 104),Z2839,Z2839⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1229,(R Z5093 u78 78),Z1229,Z1229⟩,⟨(R u44 Z2130 44),Z6272,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R Z2908 u104 104),(R (R Z7421 u21 21) u85 85),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z501,(R Z4184 u78 78),Z501,Z501⟩,⟨(R u91 Z1430 91),(R Z5191 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2351,(R Z6624 u104 104),Z2351,Z2351⟩,⟨(R u121 Z3136 121),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z753,Z4442,Z753,Z753⟩,⟨(R u91 Z1590 91),Z5570,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2523 121),Z7117,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3274,(R (R Z7747 u98 98) u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u91 (R u84 Z971 84) 91),Z4644,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨(R u44 Z1829 44),(R Z5784 u56 56),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2694,(R (R Z7249 u98 98) u104 104),Z2694,Z2694⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,(R Z5117 u78 78),Z1307,Z1307⟩,⟨Z2214,(R Z6370 u104 104),Z2214,Z2214⟩,⟨(R u121 Z2941 121),(R Z7464 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4244,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1504,(R Z5439 u56 56),Z1504,Z1504⟩,⟨Z2389,Z7052,Z2389,Z2389⟩,⟨Z3181,(R (R (R Z7607 u21 21) u85 85) u104 104),Z3181,Z3181⟩⟩,⟨⟨Z776,(R Z4498 u56 56),Z776,Z776⟩,⟨Z1634,(R Z5648 u56 56),Z1634,Z1634⟩,⟨Z2568,(R Z7146 u104 104),Z2568,Z2568⟩,⟨Z3301,(R Z7804 u104 104),Z3301,Z3301⟩⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),(R Z4680 u56 56),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u101 Z1893 101),Z5820,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2777 u56 56),(R (R Z7294 u21 21) u85 85),(R Z2777 u56 56),(R Z2777 u56 56)⟩,Z3619⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4096,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1374 27),(R (R Z5144 u56 56) u78 78),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u44 Z2234 44),(R (R Z6442 u21 21) u85 85),(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u121 Z2974 121),(R (R Z7498 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4352,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1520,Z5471,Z1520,Z1520⟩,⟨Z2432,Z7079,Z2432,Z2432⟩,⟨Z3202,(R Z7649 u98 98),Z3202,Z3202⟩⟩,⟨⟨Z813,Z4542,Z813,Z813⟩,⟨Z1655,Z5715,Z1655,Z1655⟩,⟨Z2630,Z7176,Z2630,Z2630⟩,Z3327⟩,⟨⟨Z1139,(R Z4720 u56 56),Z1139,Z1139⟩,⟨(R u37 Z1911 37),(R Z5859 u56 56),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2802,Z7337,Z2802,Z2802⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z4148 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1393 91),(R Z5162 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),(R (R Z6540 u98 98) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7542 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u6 Z685 6),Z4398,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R Z1552 u78 78),(R Z5505 u56 56),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2450,(R (R Z7098 u21 21) u85 85),Z2450,Z2450⟩,⟨Z3246,Z7678,Z3246,Z3246⟩⟩,⟨⟨(R Z906 u20 20),Z4588,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1786,Z5755,Z1786,Z1786⟩,⟨(R (R Z2673 u20 20) u56 56),(R Z7205 u98 98),(R (R Z2673 u20 20) u56 56),(R (R Z2673 u20 20) u56 56)⟩,Z3447⟩,⟨⟨Z1184,Z5018,Z1184,Z1184⟩,⟨(R u101 Z1997 101),Z6168,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2853,(R Z7401 u98 98),Z2853,Z2853⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3858,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1236,(R Z5099 u78 78),Z1236,Z1236⟩,⟨Z2162,Z6308,Z2162,Z2162⟩,⟨(R u57 Z2916 57),Z7430,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4200,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨Z1477,Z5221,Z1477,Z1477⟩,⟨Z2356,Z6680,Z2356,Z2356⟩,⟨(R u121 Z3143 121),(R (R Z7586 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z758,(R Z4456 u56 56),Z758,Z758⟩,⟨(R u91 Z1597 91),Z5587,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,Z7124,Z2541,Z2541⟩,⟨Z3283,(R Z7759 u98 98),Z3283,Z3283⟩⟩,⟨⟨(R u84 Z1016 84),Z4656,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u68 Z1854 68),Z5793,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u101 Z2729 101),(R Z7257 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3577⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3891,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1332,(R Z5125 u78 78),Z1332,Z1332⟩,⟨(R Z2221 u108 108),Z6396,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2945 121),Z7476,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z565,Z4320,Z565,Z565⟩,⟨Z1508,(R Z5450 u56 56),Z1508,Z1508⟩,⟨Z2404,Z7057,Z2404,Z2404⟩,⟨Z3187,(R (R (R Z7611 u21 21) u85 85) u104 104),Z3187,Z3187⟩⟩,⟨⟨Z780,Z4508,Z780,Z780⟩,⟨Z1641,Z5661,Z1641,Z1641⟩,⟨Z2585,(R Z7151 u104 104),Z2585,Z2585⟩,⟨Z3305,(R Z7808 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z1106,Z4688,Z1106,Z1106⟩,⟨(R u101 Z1897 101),Z5838,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2790,Z7303,Z2790,Z2790⟩,Z3635⟩⟩,⟨⟨⟨(R u8 (R u6 Z355 6) 8),Z4112,(R u8 (R u6 Z355 6) 8),(R u8 (R u6 Z355 6) 8)⟩,⟨(R u91 Z1380 91),(R Z5148 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2239 44),Z6460,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2978 121),Z7503,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z668 u78 78),Z4362,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1531,Z5479,Z1531,Z1531⟩,⟨(R u44 Z2436 44),Z7084,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3206,Z7655,Z3206,Z3206⟩⟩,⟨⟨(R Z826 u78 78),Z4550,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5735,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2642,(R Z7180 u104 104),Z2642,Z2642⟩,Z3372⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4728,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 (R u6 Z1915 6) 37),(R Z5869 u56 56),(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨Z2806,Z7347,Z2806,Z2806⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z4156 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1400 27),(R Z5172 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),(R Z6560 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3074,Z7562,Z3074,Z3074⟩⟩,⟨⟨Z690,Z4410,Z690,Z690⟩,⟨(R u27 Z1559 27),Z5514,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2455,(R (R Z7103 u21 21) u85 85),Z2455,Z2455⟩,⟨Z3257,(R Z7688 u98 98),Z3257,Z3257⟩⟩,⟨⟨(R u84 Z911 84),Z4598,(R u84 Z911 84),(R u84 Z911 84)⟩,⟨Z1799,Z5763,Z1799,Z1799⟩,⟨Z2681,(R (R Z7216 u21 21) u85 85),Z2681,Z2681⟩,Z3465⟩,⟨⟨(R Z1196 u85 85),Z5029,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2009 u104 104),(R Z6194 u98 98),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2886,Z7406,Z2886,Z2886⟩,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28648 ok28648)
