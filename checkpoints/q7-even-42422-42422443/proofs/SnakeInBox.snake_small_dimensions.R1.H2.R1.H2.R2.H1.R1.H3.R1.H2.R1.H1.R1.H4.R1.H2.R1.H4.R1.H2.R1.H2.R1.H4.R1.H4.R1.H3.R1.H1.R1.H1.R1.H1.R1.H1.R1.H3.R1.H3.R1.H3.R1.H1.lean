import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s39033 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816699) (lf 9445777885523826507802) (lf 57349)) (node (lf 122608365609119) (lf 3506547) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575599) (lf 102264782405656) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714698912) (lf 8855301945472603127860) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 92369178402948) (lf 70927023743041) (lf 130853695766576) (lf 92369178402948)) (node (lf 15503515783) (lf 16644137080) (lf 15503515783) (lf 15503515783)) (node (lf 7047012361) (lf 123156980039726) (lf 7047012361) (lf 7047012361)) (node (lf 136904835916005) (lf 114358336749576) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1237015) (lf 3293455) (lf 122059079008326) (lf 1237015)) (node (lf 62126769446953) (lf 1035935127954047016) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150867) (lf 8412426952121298173980) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332299202606) (lf 129751768203276) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 33537051025429) (lf 3375425) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622809) (lf 1008913531800387648) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766869) (lf 954857690277511208) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445818464107209818288) (lf 127553281785876) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1204363) (lf 141304224768189) (lf 108862389141536) (lf 1204363)) (node (lf 53328528793629) (lf 3473789) (lf 53328528793629) (lf 53328528793629)) (node (lf 35737953509409) (lf 125354795368476) (lf 35737953509409) (lf 35737953509409)) (node (lf 13134604257418583777378) (lf 9371981940512506298464) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 1216014782356905990) (lf 141304359002337) (lf 120958896275516) (lf 1216014782356905990)) (node (lf 828759099802173576) (lf 1144021517937393688) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925327) (lf 105565599039546) (lf 1925327) (lf 1925327)) (node (lf 7449976939) (lf 5682263784414951669772) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642887) (lf 3293467) (lf 130856648556636) (lf 14429642887)) (node (lf 864788446912544936) (lf 123156845822019) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 120960574963860) (lf 1080958479038808092) (lf 120960574963860) (lf 120960574963860)) (node (lf 9372026984762097385646) (lf 8191147080333092323342) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 85837127663781805736280084) (lf 3293521) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 1117009268907638868) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 9150611973642008690728) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389599349) (lf 6493974574551758274586) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 10000375941) (lf 9445872513900345000124) (lf 129753110380576) (lf 10000375941)) (node (lf 106113677910169) (lf 13087506460) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197728441) (lf 136350046027806) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407277777095) (lf 76974940848136) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10109185061857406386195) (lf 141303956119745) (lf 1704016) (lf 10109185061857406386195)) (node (lf 129754184654988) (lf 963877533110681628) (lf 129754184654988) (lf 129754184654988)) (node (lf 6376005711) (lf 138551351017536) (lf 6376005711) (lf 6376005711)) (node (lf 1639378441600868458) (lf 6493974566855176880140) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 101715094446217) (lf 3195179) (lf 9445804943405474496604) (lf 101715094446217)) (node (lf 516153) (lf 1026927929101942830) (lf 516153) (lf 516153)) (node (lf 122060220809366) (lf 9371909845535072895004) (lf 122060220809366) (lf 122060220809366)) (node (lf 70926084186193) (lf 122055320911886) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 121506840682637) (lf 3277151) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399665325) (lf 1135030264486920288) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699579551) (lf 1008908582655885370) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980549813) (lf 103364428267546) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 11208351879) (lf 140204578693311) (lf 114361021104176) (lf 11208351879)) (node (lf 160532187643908) (lf 12886040640) (lf 160532187643908) (lf 160532187643908)) (node (lf 680003) (lf 11678351406) (lf 680003) (lf 680003)) (node (lf 7584161895) (lf 96766150443016) (lf 7584161895) (lf 7584161895))) (node (node (lf 86321931657363) (lf 3514795) (lf 130856648556636) (lf 86321931657363)) (node (lf 131403519221927) (lf 1008913529518686238) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845519) (lf 136354743648356) (lf 16040845519) (lf 16040845519)) (node (lf 8855504637150434525356) (lf 8560136003903971360780) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10404369013426366930962) (lf 3522869) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639541) (lf 878307492936286266) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 9298275991627431346204) (lf 16846151899) (lf 16846151899)) (node (lf 132507192074417) (lf 8117288049742616723476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 52229017165847) (lf 3260781) (lf 52229017165847) (lf 52229017165847)) (node (lf 9298023808194401697964) (lf 1135039060579942512) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010313249) (lf 1144037462198173792) (lf 70925010313249) (lf 70925010313249)) (node (lf 136905574121656) (lf 8707755000186771390490) (lf 136905574121656) (lf 136905574121656))))) (node (node (node (node (lf 548871) (lf 2072701) (lf 96767761055776) (lf 548871)) (node (lf 122608365592731) (lf 3408249) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 136349643374616) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214430625952) (lf 9150539925943575281722) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1155085) (lf 70926889590849) (lf 8781641067768174051376) (lf 1155085)) (node (lf 3288670217) (lf 17046790270) (lf 3288670217) (lf 3288670217)) (node (lf 876623) (lf 136351119769646) (lf 876623) (lf 876623)) (node (lf 136904835915945) (lf 122054918258696) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5838675991) (lf 3227925) (lf 140750776959046) (lf 5838675991)) (node (lf 1369155863667154990) (lf 1144021519011135528) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14430134419) (lf 6641584557038233780252) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 8560280119092047478796) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 51131384569883) (lf 3547567) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341787) (lf 1080971125838446656) (lf 4228341787) (lf 4228341787)) (node (lf 139103322218701) (lf 9297942731852075089960) (lf 139103322218701) (lf 139103322218701)) (node (lf 958563) (lf 108861583835156) (lf 958563) (lf 958563)))) (node (node (node (lf 1597587) (lf 141304224719085) (lf 122056528871456) (lf 1597587)) (node (lf 35736342732825) (lf 3408255) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268288241696) (lf 139648446742556) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1099008067021611234) (lf 9298276029010826690656) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 96217938911367) (lf 141304358969537) (lf 130854501072956) (lf 96217938911367)) (node (lf 8560118009301034123400) (lf 878294296783290396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925339) (lf 126456320278586) (lf 1925339) (lf 1925339)) (node (lf 876643) (lf 81373255860236) (lf 876643) (lf 876643))) (node (node (lf 18143619768329) (lf 3178785) (lf 130856782774366) (lf 18143619768329)) (node (lf 1080969475564880040) (lf 131952939196528) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1761367) (lf 8855220867485170778140) (lf 1761367) (lf 1761367)) (node (lf 70926084202605) (lf 108861181181966) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 103914654638235) (lf 3391829) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221977629) (lf 1008923977362178134) (lf 35738221977629) (lf 35738221977629)) (node (lf 105784551419033653416149022) (lf 9150620980841263448104) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389566565) (lf 8117288053041151606810) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1543577607) (lf 2089087) (lf 8560280130087163756576) (lf 1543577607)) (node (lf 123705863938201) (lf 13087604776) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115288670369) (lf 95668786282536) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 8559928836122088685576) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161207443) (lf 9482770506747171569856) (lf 129756331606096) (lf 14161207443)) (node (lf 1433647) (lf 1080971123422527516) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 131955623329876) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091627) (lf 8117288045344570212364) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 828750302635278484) (lf 3326251) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1396149973103722518) (lf 1135014320159031342) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1794139) (lf 9298167905236374257692) (lf 1794139) (lf 1794139)) (node (lf 70926084153393) (lf 8191345238716696985614) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 121508719730837) (lf 3490145) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 1035953271707844708) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161129118) (lf 1135012670757371968) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2039929) (lf 8707709964190497603610) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7305658333200028598407) (lf 1153061709118423230) (lf 127555160834096) (lf 7305658333200028598407)) (node (lf 1368103) (lf 14362435670) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 14228488276) (lf 1859779) (lf 1859779)) (node (lf 7047274537) (lf 8117414143935113560072) (lf 7047274537) (lf 7047274537))) (node (node (lf 86321931657349) (lf 3211529) (lf 130856782774366) (lf 86321931657349)) (node (lf 131403384938639) (lf 1134993976845107230) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096337) (lf 139653412798566) (lf 7584096337) (lf 7584096337)) (node (lf 1957999) (lf 1146892) (lf 1957999) (lf 1957999))) (node (node (lf 120409073885339) (lf 3473719) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825541145) (lf 1035935129162006586) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 810742501530304542) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303419347177) (lf 96766955749396) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 34636696870927) (lf 3211631) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 1135043454868357240) (lf 1564735) (lf 1564735)) (node (lf 12987084341976316379168) (lf 1117019162968784998) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 8389615723) (lf 120956614574106) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1138821) (lf 70926889492541) (lf 103364830920736) (lf 1138821)) (node (lf 8191075032088930599054) (lf 3506553) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 92369446043676) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 9371954901322555981888) (lf 15772475619) (lf 15772475619))) (node (node (lf 147336437276676) (lf 70926621089889) (lf 1540156) (lf 147336437276676)) (node (lf 89464347826477860678582280) (lf 878294296514854936) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486246157188972610) (lf 105565196386356) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 136905372803241) (lf 8191345235418162102280) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10268893331) (lf 3375385) (lf 120960238452816) (lf 10268893331)) (node (lf 132503030849709) (lf 102266125246522) (lf 132503030849709) (lf 132503030849709)) (node (lf 51132995624981) (lf 8855193845887406506012) (lf 51132995624981) (lf 51132995624981)) (node (lf 131407411994799) (lf 84671925010446) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 33537319477261) (lf 3162443) (lf 33537319477261) (lf 33537319477261)) (node (lf 104466222637210) (lf 1135014321366990912) (lf 104466222637210) (lf 104466222637210)) (node (lf 8265136760400524181660) (lf 7822257249148155150376) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2056437) (lf 127553281785876) (lf 2056437) (lf 2056437)))) (node (node (node (lf 872488965) (lf 141304224653501) (lf 140748226822176) (lf 872488965)) (node (lf 10625612834976808796184) (lf 3178881) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115691421873) (lf 98966650126366) (lf 106115691421873) (lf 106115691421873)) (node (lf 134156258181349) (lf 9150621013826612281444) (lf 134156258181349) (lf 134156258181349))) (node (node (lf 927837191354310794) (lf 141304224751857) (lf 114362497499206) (lf 927837191354310794)) (node (lf 163834346553390) (lf 810733699330375708) (lf 163834346553390) (lf 163834346553390)) (node (lf 14832771277) (lf 139650460008506) (lf 14832771277) (lf 14832771277)) (node (lf 16846266603) (lf 6936669403027247153164) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330320810210796666888) (lf 3178789) (lf 140753058660456) (lf 10330320810210796666888)) (node (lf 11363716799950966136852) (lf 138550008963196) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1540282755446358038) (lf 8412553052910864777244) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 62129856913489) (lf 122055320911886) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506572230805) (lf 3424599) (lf 121506572230805) (lf 121506572230805)) (node (lf 11658630518499585720348) (lf 1026943873429831776) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 140202833862875) (lf 9372062974519473537064) (lf 140202833862875) (lf 140202833862875)) (node (lf 7852564533) (lf 8781370839695903424538) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2617368583) (lf 14093889002892771967038) (lf 8707863089876363362336) (lf 2617368583)) (node (lf 1008894837821505688) (lf 11678081070) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7121298999747529801888) (lf 116559507521576) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1071984270166769830) (lf 6936669400828223897608) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 29138736029715) (lf 3162371) (lf 1818718) (lf 29138736029715)) (node (lf 7449485359) (lf 1135014318951071772) (lf 7449485359) (lf 7449485359)) (node (lf 7449731087) (lf 139652339056726) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091621) (lf 9445453618654073847820) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269787) (lf 3211569) (lf 1269787) (lf 1269787)) (node (lf 1564839) (lf 963877534721294388) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 9150611967044938924060) (lf 6376087579) (lf 6376087579)) (node (lf 111225898279995991999184944) (lf 9445795893325266255886) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 8117414157133615939732) (lf 3457381) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557073053) (lf 1144039662764933220) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690051153) (lf 1117009267364134996) (lf 53332690051153) (lf 53332690051153)) (node (lf 1693419988130267192) (lf 1261594) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 9740061028098481635332) (lf 70927023841401) (lf 108863462883376) (lf 9740061028098481635332)) (node (lf 11342766243) (lf 15033983072) (lf 11342766243) (lf 11342766243)) (node (lf 127008023044231) (lf 15436447846) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121032805) (lf 1114120) (lf 8121032805) (lf 8121032805))) (node (node (lf 117110136316053) (lf 3244301) (lf 140753058660456) (lf 117110136316053)) (node (lf 1071953480082833550) (lf 878297596123529256) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123159329751244) (lf 138555109113976) (lf 123159329751244) (lf 123159329751244)) (node (lf 62129856897071) (lf 129751768203276) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8043618171440365453450) (lf 3440955) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622761) (lf 1116999922454822970) (lf 12416622761) (lf 12416622761)) (node (lf 53332555767837) (lf 1144008873956327454) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303419347121) (lf 103364025614356) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88521357615255) (lf 3375473) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523358271) (lf 1144052853146370172) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490641) (lf 1135043457082949752) (lf 141302345490641) (lf 141302345490641)) (node (lf 8523833403) (lf 130852219371546) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1138823) (lf 114852675792889672658419772) (lf 8191201133424225517600) (lf 1138823)) (node (lf 8191210140077751713934) (lf 3375485) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222010401) (lf 102265050841116) (lf 35738222010401) (lf 35738222010401)) (node (lf 1876069) (lf 9372026958916594040896) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707914) (lf 116061638510497148659695712) (lf 130854501072956) (lf 918828892453707914)) (node (lf 101716705222793) (lf 1008913529116033048) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925325) (lf 131953475846196) (lf 1925325) (lf 1925325)) (node (lf 1117020816129425576) (lf 9445732839631948070920) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10671546515) (lf 3162395) (lf 8781650092559614853200) (lf 10671546515)) (node (lf 106114751766697) (lf 107215270019136) (lf 106114751766697) (lf 106114751766697)) (node (lf 1531287651155091476) (lf 954857689472204828) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 9372026984762366017742) (lf 87970459942926) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 51129237020685) (lf 3342667) (lf 51129237020685) (lf 51129237020685)) (node (lf 137451705688218) (lf 1008922877850550356) (lf 137451705688218) (lf 137451705688218)) (node (lf 9298167940976408625308) (lf 8855392010868080934952) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056403) (lf 8560280123490093989908) (lf 2056403) (lf 2056403)))) (node (node (node (lf 106501) (lf 139104664395965) (lf 114359947362336) (lf 106501)) (node (lf 10625756967207516209176) (lf 10201686040) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197744817) (lf 117658348077086) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208337187768711561254) (lf 9298276032309361573990) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 1812111379) (lf 141304224686273) (lf 127556637229126) (lf 1812111379)) (node (lf 130304007577741) (lf 878304192388087836) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738445) (lf 125357211287616) (lf 14832738445) (lf 14832738445)) (node (lf 1941613) (lf 8191048000041778364428) (lf 1941613) (lf 1941613))) (node (node (lf 84122774184073) (lf 3326245) (lf 8560289170271767347292) (lf 84122774184073)) (node (lf 134153036562613) (lf 878300895061114926) (lf 134153036562613) (lf 134153036562613)) (node (lf 122609976631447) (lf 8412670146501176623132) (lf 122609976631447) (lf 122609976631447)) (node (lf 62129856716849) (lf 140747018862606) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521223348365) (lf 3277149) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187765) (lf 1080987068958376032) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862815) (lf 864790096044884020) (lf 140202833862815) (lf 140202833862815)) (node (lf 16712114389) (lf 7674638252865355120666) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 10134560903) (lf 141304358887647) (lf 8781713116566119088160) (lf 10134560903)) (node (lf 1008911880453062808) (lf 13087703092) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933327044768) (lf 131952670539816) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66527500755045) (lf 8707556831907562078216) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801155093) (lf 3293443) (lf 2097280) (lf 46732801155093)) (node (lf 4228243471) (lf 837756401438113822) (lf 4228243471) (lf 4228243471)) (node (lf 14027448463) (lf 136354475212896) (lf 14027448463) (lf 14027448463)) (node (lf 139104127590573) (lf 8781442889593360089100) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 32437673615379) (lf 3391797) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515577) (lf 1080971125033140276) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 9371981903129110954012) (lf 14832853203) (lf 14832853203)) (node (lf 132507192107217) (lf 84672327663636) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302559) (lf 3457383) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 1144040762276560998) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332689952801) (lf 1144031964640034902) (lf 53332689952801) (lf 53332689952801)) (node (lf 141303956185273) (lf 129752707727386) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 83572078723204) (lf 70927023808625) (lf 120958090969136) (lf 83572078723204)) (node (lf 11745419427) (lf 15436636262) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575395639430) (lf 17047060606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 129751499767816) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7822230220957885309074) (lf 3162383) (lf 114362497499206) (lf 7822230220957885309074)) (node (lf 1450033) (lf 954870334661230632) (lf 1450033) (lf 1450033)) (node (lf 131956429430988) (lf 8855301930079440338968) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826438291503) (lf 114358605185036) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143888236557) (lf 3195197) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 954870336271843392) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 9298194927933650157598) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 132506789224625) (lf 114359142055956) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88521357582479) (lf 3359091) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228243487) (lf 92369177608216) (lf 4228243487) (lf 4228243487)) (node (lf 123709890896033) (lf 8265006131814288850990) (lf 123709890896033) (lf 123709890896033)) (node (lf 16980599003) (lf 8707854079378573721626) (lf 16980599003) (lf 16980599003)))))) (node (node (node (node (node (lf 155653) (lf 16846250171) (lf 8781713113267584204826) (lf 155653)) (node (lf 87421577519247) (lf 3539315) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575583) (lf 105563317338136) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564941984) (lf 8855301948771138011194) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1155211) (lf 70927023611969) (lf 140749300564016) (lf 1155211)) (node (lf 8486285992611741450374) (lf 16644595832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094281) (lf 125356003328046) (lf 7047094281) (lf 7047094281)) (node (lf 128108608659625) (lf 8191291192222633558024) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1677910035) (lf 3326223) (lf 127556637229126) (lf 1677910035)) (node (lf 1369129474381430824) (lf 1080971124227833896) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14698586323) (lf 9297870667660967264284) (lf 14698586323) (lf 14698586323)) (node (lf 132507192090855) (lf 130851279847436) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 51129237069845) (lf 3408193) (lf 51129237069845) (lf 51129237069845)) (node (lf 9150449853405299277976) (lf 1026927930309902400) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053766813) (lf 1008900885806055464) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445818464106941382832) (lf 129752305074196) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1335435) (lf 139105067180253) (lf 114359947362336) (lf 1335435)) (node (lf 35736342749209) (lf 3539325) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862469153) (lf 131951865233436) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307766132963) (lf 9150666047623862812768) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1216014783430647814) (lf 141304359002305) (lf 122058407919676) (lf 1216014783430647814)) (node (lf 1044936280432255142) (lf 711654512359882780) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1695883) (lf 116560715481146) (lf 1695883) (lf 1695883)) (node (lf 8255283307) (lf 5903624713299868942348) (lf 8255283307) (lf 8255283307))) (node (node (lf 7895918115861830975622) (lf 3326235) (lf 140752253354076) (lf 7895918115861830975622)) (node (lf 8855301943827497320616) (lf 123158389948512) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 134154714497172) (lf 1116987276057837596) (lf 134154714497172) (lf 134154714497172)) (node (lf 9372022478413690945710) (lf 8781442890692871716878) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 85837127663781805736280076) (lf 3342673) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 1135023663659057236) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451359) (lf 9298185926231953539112) (lf 69825364451359) (lf 69825364451359)) (node (lf 8121131109) (lf 6936696432321592819738) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 81373256810629) (lf 9445872513899808129212) (lf 130852622024736) (lf 81373256810629)) (node (lf 123705863954585) (lf 10604339230) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557105825) (lf 138549069316126) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 6936615357632695353352) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10134659219) (lf 141303419248833) (lf 120960238452816) (lf 10134659219)) (node (lf 1062952877965025420) (lf 1008913529384468508) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449747535) (lf 139650862661696) (lf 7449747535) (lf 7449747535)) (node (lf 1639378441399517284) (lf 6936696424625011425292) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 101715631349897) (lf 3244331) (lf 8781713150650979549278) (lf 101715631349897)) (node (lf 466983) (lf 1035935128356700206) (lf 466983) (lf 466983)) (node (lf 118211594469526) (lf 8412724189696705167388) (lf 118211594469526) (lf 118211594469526)) (node (lf 70926084186161) (lf 127552879132686) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 121508719763613) (lf 3293535) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021045) (lf 1144037459983581280) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 1080966176693944378) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16443547861) (lf 103364428267546) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13355835527) (lf 140203773386943) (lf 1441840) (lf 13355835527)) (node (lf 160535408967720) (lf 13087801408) (lf 160535408967720) (lf 160535408967720)) (node (lf 811075) (lf 12081004596) (lf 811075) (lf 811075)) (node (lf 62129454243881) (lf 8191147077034557440008) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 99516071190675) (lf 3547567) (lf 140752253354076) (lf 99516071190675)) (node (lf 105015240155279) (lf 1080950781316562974) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972559) (lf 138553766936676) (lf 14966972559) (lf 14966972559)) (node (lf 9298240007368015970476) (lf 8781496932788888633356) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 87421711769747) (lf 3359031) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543145) (lf 954865384912748602) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 9372062967922403770396) (lf 14967070875) (lf 14967070875)) (node (lf 141303419363537) (lf 9445453623052120358932) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 52229017165839) (lf 3309933) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401697948) (lf 1144046256076603504) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010214945) (lf 1035953270164340836) (lf 70925010214945) (lf 70925010214945)) (node (lf 140754200363192) (lf 114359544709146) (lf 140754200363192) (lf 140754200363192))))) (node (node (node (node (lf 548883) (lf 70926889607277) (lf 8117360113933724549152) (lf 548883)) (node (lf 122606218043535) (lf 3424633) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 138548666662936) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 8855446067257749012544) (lf 6913040483) (lf 6913040483))) (node (node (lf 147336437276676) (lf 70926889525345) (lf 8560289146082511536176) (lf 147336437276676)) (node (lf 7046832169) (lf 17047249022) (lf 7046832169) (lf 7046832169)) (node (lf 745539) (lf 138550143057966) (lf 745539) (lf 745539)) (node (lf 136905372803301) (lf 127552476479496) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2080563219) (lf 3277077) (lf 8191345269503022563398) (lf 2080563219)) (node (lf 1369155863667154984) (lf 95669055479854) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14698569875) (lf 8264898035527627112476) (lf 14698569875) (lf 14698569875)) (node (lf 132507192058031) (lf 81373390077966) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143888187405) (lf 3162439) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751533025091610) (lf 1116998270033264704) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 139103322218653) (lf 8264952085320225423400) (lf 139103322218653) (lf 139103322218653)) (node (lf 958547) (lf 114359142055956) (lf 958547) (lf 958547)))) (node (node (node (lf 1597603) (lf 141304224719069) (lf 127554087092256) (lf 1597603)) (node (lf 53328528777241) (lf 3441023) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228421268288176160) (lf 92369580261406) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 129757943210210) (lf 9372063005305799114848) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 783713206178758790) (lf 141304358904033) (lf 140750105870396) (lf 783713206178758790)) (node (lf 1044936280432255112) (lf 94568469520412) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1794187) (lf 131953878499386) (lf 1794187) (lf 1794187)) (node (lf 1007723) (lf 8117234002149041668108) (lf 1007723) (lf 1007723))) (node (node (lf 18143619751945) (lf 3211553) (lf 140752387571806) (lf 18143619751945)) (node (lf 1080969475564863656) (lf 131954482970736) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 52232641470535) (lf 9297942725255005323292) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129856946257) (lf 114358739402766) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 121506840682651) (lf 3539285) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311925) (lf 1026938375871692886) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664121374) (lf 9371981909726180720680) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389566549) (lf 8191075029336124031002) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 2617319431) (lf 70927023726687) (lf 8707854082677108604960) (lf 2617319431)) (node (lf 123708011454621) (lf 1409163) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 98967321215016) (lf 141300197695665) (lf 141300197695665)) (node (lf 1071984270166999238) (lf 8707502788712033533960) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 14161240211) (lf 9482770506746634698944) (lf 130855843250256) (lf 14161240211)) (node (lf 3288719399) (lf 1116999920441557020) (lf 3288719399) (lf 3288719399)) (node (lf 5302181903) (lf 138552693194836) (lf 5302181903) (lf 5302181903)) (node (lf 132507057873069) (lf 8560009903114404757516) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 828746454143238280) (lf 3440943) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564857) (lf 1144021519413788718) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 9371954881531346681884) (lf 6376104027) (lf 6376104027)) (node (lf 62129454063665) (lf 9445723835731228196878) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121508719730829) (lf 3514795) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138605) (lf 1080989267981631588) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918370892693662) (lf 963886880033259604) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1693423836756607080) (lf 8781496940485470027802) (lf 1693423836756607080) (lf 1693423836756607080)))) (node (node (node (lf 1122313) (lf 1153061708313116862) (lf 129754184122416) (lf 1122313)) (node (lf 3154452519) (lf 14362894422) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 14362706006) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 8560136001704948105224) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 99516339658901) (lf 3227913) (lf 140752387571806) (lf 99516339658901)) (node (lf 131404458745999) (lf 1135014319085289502) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271053890756686) (lf 136355548954736) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 69826572574827) (lf 120955675049996) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6862900449933387776138) (lf 3522871) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 1080966174479351866) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 954857689606422558) (lf 1810525) (lf 1810525)) (node (lf 132507057856721) (lf 8117360107336654782484) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 52228882915343) (lf 3285391) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 1135043458626453624) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212113) (lf 1117024660526923888) (lf 123710025212113) (lf 123710025212113)) (node (lf 8389615707) (lf 122056126218266) (lf 8389615707) (lf 8389615707))))) (node (node (node (node (lf 1204357) (lf 70926889361469) (lf 7305757417884556427296) (lf 1204357)) (node (lf 8191210140627843104918) (lf 3539321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 11544002588) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 9371981922920320254016) (lf 15504007331) (lf 15504007331))) (node (node (lf 774704907278172292) (lf 70926621089857) (lf 120958896275516) (lf 774704907278172292)) (node (lf 97318121824393) (lf 94568201674776) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695949) (lf 123157382692916) (lf 1695949) (lf 1695949)) (node (lf 1117024664621465828) (lf 8707854069482969071624) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10671562903) (lf 3408153) (lf 122059750096976) (lf 10671562903)) (node (lf 106114751783081) (lf 107214867365946) (lf 106114751783081) (lf 106114751783081)) (node (lf 1531287651155091538) (lf 9150341751067296202780) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 140203773485231) (lf 84671925010446) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129505521677) (lf 3195211) (lf 51129505521677) (lf 51129505521677)) (node (lf 137451705696443) (lf 1144019867797536832) (lf 137451705696443) (lf 137451705696443)) (node (lf 9298167940976811344028) (lf 8265006128515753967656) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2007267) (lf 129752305074196) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1409359877) (lf 141304224522429) (lf 108862389141536) (lf 1409359877)) (node (lf 10625756950164884652056) (lf 3309953) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115691421857) (lf 102265185058846) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 9150666049822886068324) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574514024582) (lf 141304224751841) (lf 1622086) (lf 7600842271574514024582)) (node (lf 19999309882) (lf 878300893853155356) (lf 19999309882) (lf 19999309882)) (node (lf 15906513101) (lf 116561118134336) (lf 15906513101) (lf 15906513101)) (node (lf 16040943843) (lf 84671790792716) (lf 16040943843) (lf 16040943843))) (node (node (lf 10330428900450345598996) (lf 3195173) (lf 130857722298476) (lf 10330428900450345598996)) (node (lf 103916265447573) (lf 138551552737404) (lf 103916265447573) (lf 103916265447573)) (node (lf 1540278906820018198) (lf 9150422815860589019164) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 62129856913457) (lf 127552879132686) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 103914386186381) (lf 3490139) (lf 103914386186381) (lf 103914386186381)) (node (lf 11658900736126696767516) (lf 1035951072684589152) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 123710025195679) (lf 9372080988917983051816) (lf 123710025195679) (lf 123710025195679)) (node (lf 7852433461) (lf 9445453626350655242266) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4764852231) (lf 141304358985967) (lf 8781650066171335786528) (lf 4764852231)) (node (lf 8265006124671624773784) (lf 11677491246) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933595545776) (lf 123156577386536) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1071983720075411622) (lf 84671522357256) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 46732801122323) (lf 3195139) (lf 1900648) (lf 46732801122323)) (node (lf 26941189316623) (lf 878294296917508126) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448519) (lf 125359358771296) (lf 14027448519) (lf 14027448519)) (node (lf 132507057823917) (lf 96766418878476) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 32437673631771) (lf 3309873) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564823) (lf 1008913530995081268) (lf 1564823) (lf 1564823)) (node (lf 8255135771) (lf 9298185919634883772444) (lf 8255135771) (lf 8255135771)) (node (lf 111225898279995991730552880) (lf 5903651739295679725588) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 8117414157133615939724) (lf 3359079) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472877) (lf 1080990367493259366) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329693) (lf 1135023665873649748) (lf 70925010329693) (lf 70925010329693)) (node (lf 1693423836756508728) (lf 120956614574106) (lf 1693423836756508728) (lf 1693423836756508728)))) (node (node (node (lf 92919001325703) (lf 70927023841393) (lf 114361021104176) (lf 92919001325703)) (node (lf 11745435815) (lf 15301959780) (lf 11745435815) (lf 11745435815)) (node (lf 1035945575865442498) (lf 16107536496) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500738601) (lf 120955406614536) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117110136348821) (lf 3260685) (lf 130857722298476) (lf 117110136348821)) (node (lf 1071961176731410574) (lf 878300894658461736) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131955422773452) (lf 139654620758136) (lf 131955422773452) (lf 131955422773452)) (node (lf 69826572574767) (lf 130851279847436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8043618172539877081226) (lf 3506491) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 1135009370007896122) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057693) (lf 8855220868584682405918) (lf 68725987057693) (lf 68725987057693)) (node (lf 132507057660081) (lf 8117414150532183326740) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521357615247) (lf 3441009) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341807) (lf 1144052856904466556) (lf 4228341807) (lf 4228341807)) (node (lf 123710025113761) (lf 1144050656337707128) (lf 123710025113761) (lf 123710025113761)) (node (lf 8255266875) (lf 140747824168986) (lf 8255266875) (lf 8255266875))))) (node (node (node (node (lf 1204359) (lf 114852675792889672658288700) (lf 8560136014899087638560) (lf 1204359)) (node (lf 1318945) (lf 3391869) (lf 1318945) (lf 1318945)) (node (lf 35738221944865) (lf 105563585773596) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315693667) (lf 9298276011418640646208) (lf 7315693667) (lf 7315693667))) (node (node (lf 7527046286980775231620) (lf 116061638501487749844697152) (lf 140750105870396) (lf 7527046286980775231620)) (node (lf 128105521225897) (lf 1080971123154092056) (lf 128105521225897) (lf 128105521225897)) (node (lf 1679499) (lf 136351522422836) (lf 1679499) (lf 1679499)) (node (lf 1117024664621465768) (lf 78074720927756) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 14429642899) (lf 3195163) (lf 122060555403356) (lf 14429642899)) (node (lf 132503030833321) (lf 116559776407636) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510330785941) (lf 963864888726962204) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372026984762366017710) (lf 96766553096206) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51131384569877) (lf 3178833) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 1026937276360065108) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 8855446054063609479208) (lf 1826911) (lf 1826911)) (node (lf 1859795) (lf 8707863083279293595668) (lf 1859795) (lf 1859795)))) (node (node (node (lf 172037) (lf 139104127525053) (lf 120957017227296) (lf 172037)) (node (lf 88521357631641) (lf 13087473688) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744801) (lf 123155906297886) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208364209916567142438) (lf 9298276037806919712880) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 5570207763) (lf 141304224555201) (lf 129755660517446) (lf 5570207763)) (node (lf 130304812884109) (lf 878307490923020316) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480269) (lf 126456722931776) (lf 15906480269) (lf 15906480269)) (node (lf 68727060930667) (lf 8559982881516640485388) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 88520954929289) (lf 3375401) (lf 8707863122861712195676) (lf 88520954929289)) (node (lf 1098981675520925844) (lf 878304193596047406) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 118211661586583) (lf 8855392004271011168284) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926084186217) (lf 108861181181966) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 103914654638229) (lf 3342685) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557187757) (lf 1117015862219309152) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699612375) (lf 1135006073687605300) (lf 140202699612375) (lf 140202699612375)) (node (lf 16712114357) (lf 96767358402586) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 11208302727) (lf 141304358887615) (lf 103365904662576) (lf 11208302727)) (node (lf 15235080355) (lf 12483387450) (lf 15235080355) (lf 15235080355)) (node (lf 9445602263833815416992) (lf 136350717116456) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047274597) (lf 87970057289736) (lf 7047274597) (lf 7047274597))) (node (node (lf 46732801187861) (lf 3318163) (lf 122060555403356) (lf 46732801187861)) (node (lf 7449468943) (lf 864777999202385950) (lf 7449468943) (lf 7449468943)) (node (lf 14966972615) (lf 138553498501216) (lf 14966972615) (lf 14966972615)) (node (lf 130307497500845) (lf 103363488743436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10404224882845128286226) (lf 3424565) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543157) (lf 1116999922052169780) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 9150666010240467468316) (lf 16846135515) (lf 16846135515)) (node (lf 132507192107185) (lf 8117261028144852451348) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18144022454287) (lf 3539303) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971869) (lf 1117024658312331376) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329633) (lf 1080987067414872160) (lf 70925010329633) (lf 70925010329633)) (node (lf 140754200461544) (lf 130852219371546) (lf 140754200461544) (lf 140754200461544)))) (node (node (node (lf 92368171745412) (lf 70927023808609) (lf 122057602613296) (lf 92368171745412)) (node (lf 15503515811) (lf 16107266160) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 98967723868206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161833) (lf 130851011411976) (lf 7584161833) (lf 7584161833))) (node (node (lf 7822230218758660702340) (lf 3211535) (lf 8191291226307494019142) (lf 7822230218758660702340)) (node (lf 35737416622121) (lf 963877533915988008) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 774706007795548188) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567834702) (lf 120955675049996) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 33537319477275) (lf 3309885) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711688377) (lf 963877535526600768) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 9298239963929923944478) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303419117745) (lf 1212436) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 122606352326807) (lf 3391859) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341871) (lf 11543969816) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474209) (lf 8855446057362144362542) (lf 141302345474209) (lf 141302345474209)) (node (lf 16980598971) (lf 8560289133987883630618) (lf 16980598971) (lf 16980598971)))))) (node (node (node (node (node (lf 548869) (lf 16846119099) (lf 96767761055776) (lf 548869)) (node (lf 105014032031887) (lf 3252619) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 125354526933016) (lf 17114341567) (lf 17114341567)) (node (lf 9445746397716005126304) (lf 8412670162993851039802) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1171595) (lf 70926889590897) (lf 8191345257408394657840) (lf 1171595)) (node (lf 1384489) (lf 16912572540) (lf 1384489) (lf 1384489)) (node (lf 180326886932550) (lf 126455514972206) (lf 180326886932550) (lf 180326886932550)) (node (lf 136905372803303) (lf 9445669789237164769288) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2080579607) (lf 3522835) (lf 129755660517446) (lf 2080579607)) (node (lf 11216124835161333678120) (lf 1116999921246863400) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14295916691) (lf 9371657643955939688476) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735787) (lf 140746884644876) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 33537051025421) (lf 3440961) (lf 33537051025421) (lf 33537051025421)) (node (lf 1531963) (lf 1035935129564659776) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 1026915284315570216) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445818463007429755056) (lf 130851816718356) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1597579) (lf 139105067180221) (lf 1310752) (lf 1597579)) (node (lf 53328528793625) (lf 3359103) (lf 53328528793625) (lf 53328528793625)) (node (lf 96716463925156082222497824) (lf 136349911810076) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 134706081112293) (lf 9298240000213807661152) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1216014783430770703) (lf 141304358969585) (lf 127555966140476) (lf 1216014783430770703)) (node (lf 1044931881915957384) (lf 878288799225069596) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1794243) (lf 123157785346106) (lf 1794243) (lf 1794243)) (node (lf 893035) (lf 6936642381429482881036) (lf 893035) (lf 893035))) (node (node (lf 1253401) (lf 3490077) (lf 127558247841886) (lf 1253401)) (node (lf 1080961229026328744) (lf 125357413204068) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1098999269653364884) (lf 1135001674567352348) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1974385) (lf 103363622961166) (lf 1974385) (lf 1974385))) (node (node (lf 88521223397525) (lf 3342675) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723570860085) (lf 1135023667417153620) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 9371972902526925963304) (lf 69825364418591) (lf 69825364418591)) (node (lf 8121131093) (lf 87971265249306) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1105927) (lf 9335178535360133824700) (lf 140748226822176) (lf 1105927)) (node (lf 123708011454623) (lf 13087522846) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197728433) (lf 139648580960286) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108608413863) (lf 78074452492296) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 9482770506747171700960) (lf 122059750096976) (lf 10403094675)) (node (lf 129754989961356) (lf 1026927927893983260) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465167) (lf 123159530176596) (lf 5436465167) (lf 5436465167)) (node (lf 1639378441600868452) (lf 87970325725196) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 6789122479188201341064) (lf 3260715) (lf 9445804950002544263272) (lf 6789122479188201341064)) (node (lf 466967) (lf 1080971124630487086) (lf 466967) (lf 466967)) (node (lf 122060220711062) (lf 8855446047466539712540) (lf 122060220711062) (lf 122060220711062)) (node (lf 62129722499121) (lf 129751902421006) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 103914386137229) (lf 3318163) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399599773) (lf 1144037459110920259) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265145767599913156766) (lf 1116994973712973882) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16443547829) (lf 8117414153830718210074) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355901063) (lf 1153061709118554334) (lf 120958090969136) (lf 13355901063)) (node (lf 160535408869380) (lf 14228217940) (lf 160535408869380) (lf 160535408869380)) (node (lf 1630403) (lf 12483657786) (lf 1630403) (lf 1630403)) (node (lf 8121032807) (lf 103363220307976) (lf 8121032807) (lf 8121032807))) (node (node (lf 99516339626131) (lf 3383707) (lf 127558247841886) (lf 99516339626131)) (node (lf 131404458762415) (lf 1080971123556745246) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714383) (lf 139653278580836) (lf 16040714383) (lf 16040714383)) (node (lf 9298226494919463764140) (lf 108861046964236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 102815008792731) (lf 3408183) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 954870335869190202) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 9372080982320913285148) (lf 14698569883) (lf 14698569883)) (node (lf 141303419363505) (lf 96766955749396) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 17044242358287) (lf 3342701) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298023808194401632412) (lf 1144046255204073539) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 12987084341976450695248) (lf 1117018063457157220) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056315) (lf 8117504225823265783834) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1161964988953313284) (lf 68727732019293) (lf 8191147090228696973344) (lf 1161964988953313284)) (node (lf 122608365592719) (lf 3449251) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 139648178307096) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 9150593972437638709312) (lf 15504023779) (lf 15504023779))) (node (node (lf 17985282052) (lf 70926889525313) (lf 8781650074967428808752) (lf 17985282052)) (node (lf 7046766601) (lf 878287699444989976) (lf 7046766601) (lf 7046766601)) (node (lf 876611) (lf 139649654702126) (lf 876611) (lf 876611)) (node (lf 132506789388457) (lf 129751499767816) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5838725143) (lf 3293461) (lf 9445723866517553774662) (lf 5838725143)) (node (lf 97318524526761) (lf 107214062059566) (lf 97318524526761) (lf 97318524526761)) (node (lf 8043744303020015894674) (lf 8412471988117571960860) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735759) (lf 81373390077966) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 33537319477269) (lf 3211591) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559963) (lf 1116999922857476160) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053717661) (lf 8855247895680004816936) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007715) (lf 120956211920916) (lf 1007715) (lf 1007715)))) (node (node (node (lf 7158066364012550996100) (lf 141304224719037) (lf 129753110380576) (lf 7158066364012550996100)) (node (lf 53330676293661) (lf 3473791) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268019740704) (lf 11544018974) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134155989721314) (lf 9372081019704308629600) (lf 134155989721314) (lf 134155989721314))) (node (node (lf 927828394254614662) (lf 141304358904001) (lf 8560280145480326545468) (lf 927828394254614662)) (node (lf 19998916654) (lf 107213927710748) (lf 19998916654) (lf 19998916654)) (node (lf 1925259) (lf 136351925076026) (lf 1925259) (lf 1925259)) (node (lf 16040960235) (lf 5903651734897633214476) (lf 16040960235) (lf 16040960235))) (node (node (lf 31338296188949) (lf 3277089) (lf 129757942218856) (lf 31338296188949)) (node (lf 1482805) (lf 136350985707640) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 8855247889082935050268) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129856946225) (lf 1163278) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86322065875085) (lf 3359063) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 1080981571400237142) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424395685918) (lf 9150666016837537234984) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8389566517) (lf 8560009910810986151962) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4764803079) (lf 14093889002893577404478) (lf 8781641058972081029152) (lf 4764803079)) (node (lf 123708011454617) (lf 1409091) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 102265856147496) (lf 141300197695649) (lf 141300197695649)) (node (lf 1071984270166999206) (lf 81372987424776) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 945840594210685075) (lf 9482770504547611443392) (lf 140751448047696) (lf 945840594210685075)) (node (lf 4228259887) (lf 1134992877333479452) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 123159664394326) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639781) (lf 8707583855704349605900) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 828750302635278472) (lf 3522863) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515687) (lf 878304193998700596) (lf 1515687) (lf 1515687)) (node (lf 6241869907) (lf 8486529180390187106332) (lf 6241869907) (lf 6241869907)) (node (lf 70926083956785) (lf 8707863079980758712334) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 6936696433977169445004) (lf 3375461) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557138589) (lf 1117018065000661092) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 1008922876307046484) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 13872528070710125199416) (lf 108861986488346) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 22541666164743) (lf 1148555359906676926) (lf 130853695766576) (lf 22541666164743)) (node (lf 6912548903) (lf 15033524320) (lf 6912548903) (lf 6912548903)) (node (lf 6912925767) (lf 15033794656) (lf 6912925767) (lf 6912925767)) (node (lf 7584161893) (lf 108860778528776) (lf 7584161893) (lf 7584161893))) (node (node (lf 117108525703317) (lf 3178765) (lf 129757942218856) (lf 117108525703317)) (node (lf 855780697969049742) (lf 94569275416616) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 132506252353741) (lf 138554572243056) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929839) (lf 122055186694156) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 8043492070650799079562) (lf 3359035) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 1080971125435793466) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057755) (lf 963864888861179934) (lf 68725987057755) (lf 68725987057755)) (node (lf 132507057856689) (lf 8560081965106489327636) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 52228882882575) (lf 3309935) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592303) (lf 1144050654123114616) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490653) (lf 1135039059036438640) (lf 141302345490653) (lf 141302345490653)) (node (lf 8389615675) (lf 127553684439066) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1335429) (lf 68726792364093) (lf 103364830920736) (lf 1335429)) (node (lf 8191210140627843104910) (lf 3187075) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356162593) (lf 95667980976156) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 9150666030031676768320) (lf 15772442787) (lf 15772442787))) (node (node (lf 918820095354028164) (lf 70926620958785) (lf 122058407919676) (lf 918820095354028164)) (node (lf 128104984289447) (lf 783709902542848024) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679555) (lf 125356405981236) (lf 1679555) (lf 1679555)) (node (lf 9150666052579048063144) (lf 9445723832432693313544) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10268893319) (lf 3424537) (lf 130855843250256) (lf 10268893319)) (node (lf 132503030849705) (lf 105564660129856) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531274456545771540) (lf 783720903631814684) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 140203773452463) (lf 8707556835206096961550) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51131384602653) (lf 3260747) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126004373065261210) (lf 1144021520621748288) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9298167940976811278492) (lf 8855301938875533361192) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2007251) (lf 130851816718356) (lf 2007251) (lf 2007251)))) (node (node (node (lf 73733) (lf 139104664527069) (lf 8117459193125526880288) (lf 73733)) (node (lf 10625756967207516225564) (lf 1138755) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197744829) (lf 105563719991326) (lf 141300197744829) (lf 141300197744829)) (node (lf 61029942616135) (lf 9298240002412830916708) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1204243) (lf 141304224751809) (lf 120959567364166) (lf 1204243)) (node (lf 103915728511117) (lf 837755301926486044) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432077) (lf 117660629778496) (lf 14027432077) (lf 14027432077)) (node (lf 16846282987) (lf 84671790792716) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330428900450345582600) (lf 3227941) (lf 140753327095916) (lf 10330428900450345582600)) (node (lf 134702859460757) (lf 139649520590974) (lf 134702859460757) (lf 134702859460757)) (node (lf 1540282755446259734) (lf 9297996768450533867548) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 70926084202577) (lf 129751902421006) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 121506572230797) (lf 3178845) (lf 121506572230797) (lf 121506572230797)) (node (lf 11658900734477227950108) (lf 1080987065200279648) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 140202833862871) (lf 1080959579624177710) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980582645) (lf 6936768489915630878746) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4764917767) (lf 141304358985951) (lf 9445732852826087604256) (lf 4764917767)) (node (lf 1008911880453079196) (lf 13087653934) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595545760) (lf 125355600674856) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 84671522357256) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 3227907) (lf 1933420) (lf 29139004497941)) (node (lf 61026184060943) (lf 94568604327966) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966989007) (lf 126458870415456) (lf 14966989007) (lf 14966989007)) (node (lf 139104396091597) (lf 96766418878476) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 32437539397651) (lf 3326257) (lf 32437539397651) (lf 32437539397651)) (node (lf 1368215) (lf 1026927929504596020) (lf 1368215) (lf 1368215)) (node (lf 104576584825608357357961242) (lf 9371972895929856196636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 132507192107241) (lf 6936669407425293664276) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8117414155484147122316) (lf 3408231) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 1117019164512288870) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051105) (lf 1144030865128407124) (lf 53332690051105) (lf 53332690051105)) (node (lf 141303956283625) (lf 122056126218266) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 92919001325701) (lf 70927023841377) (lf 8191291214212866113584) (lf 92919001325701)) (node (lf 11342766215) (lf 15302418532) (lf 11342766215) (lf 11342766215)) (node (lf 963883583311200390) (lf 16644407416) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047258153) (lf 122054918258696) (lf 7047258153) (lf 7047258153))) (node (node (lf 6641530511650192507012) (lf 3293453) (lf 140753327095916) (lf 6641530511650192507012)) (node (lf 8781505959783715618958) (lf 878304193193394216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080987069898670284) (lf 139654889193596) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 69826438324327) (lf 140746884644876) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1286173) (lf 3522875) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 1135014320964337722) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 9297942726354516951070) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303419314385) (lf 8560136008302017871892) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 105014166282395) (lf 3457393) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341791) (lf 85772107743256) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490593) (lf 1144052855360962684) (lf 141302345490593) (lf 141302345490593)) (node (lf 17114833147) (lf 8191345245313766752282) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1335431) (lf 141304224768237) (lf 8707709967489032486944) (lf 1335431)) (node (lf 18144022470681) (lf 3416479) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862567473) (lf 116558702215196) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315726437) (lf 9372062987713613070400) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 141304359002361) (lf 108864268189756) (lf 1171471)) (node (lf 128104984289417) (lf 1116999920173121560) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695939) (lf 138550545711156) (lf 1695939) (lf 1695939)) (node (lf 1117024664621449384) (lf 78074720927756) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10671546503) (lf 3244315) (lf 127558113624156) (lf 10671546503)) (node (lf 132504104607917) (lf 117659288035414) (lf 132504104607917) (lf 132504104607917)) (node (lf 134705007206549) (lf 1008900885000749084) (lf 134705007206549) (lf 134705007206549)) (node (lf 8855513644349823500462) (lf 7674638246268285353998) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 51131384569869) (lf 3211601) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026805) (lf 1080980471888609364) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 8486529186987256873000) (lf 69825498701911) (lf 69825498701911)) (node (lf 137455329886418) (lf 9445777882225291624468) (lf 137455329886418) (lf 137455329886418)))) (node (node (node (lf 9463472261) (lf 9445872513900345131228) (lf 122056528871456) (lf 9463472261)) (node (lf 106113677910173) (lf 10470121500) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171377) (lf 125354929586206) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777123) (lf 9372063014101892137072) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1812127763) (lf 141303956250849) (lf 130855172161606) (lf 1812127763)) (node (lf 103365905588364) (lf 954848892238331932) (lf 103365905588364) (lf 103365905588364)) (node (lf 1695823) (lf 131954281152576) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 8707556834106585333772) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 88520954912905) (lf 3457321) (lf 9445732885811436437596) (lf 88520954912905)) (node (lf 134152768102548) (lf 878307492130979886) (lf 134152768102548) (lf 134152768102548)) (node (lf 122609976533143) (lf 9150539909450900865052) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129722695761) (lf 8191246159524894654478) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121506840682645) (lf 3162463) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557187741) (lf 1117015865977405536) (lf 106115557187741) (lf 106115557187741)) (node (lf 122610245099679) (lf 864793394579767354) (lf 122610245099679) (lf 122610245099679)) (node (lf 16980549861) (lf 8117360110635189665818) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13355786375) (lf 141304358756543) (lf 103365904662576) (lf 13355786375)) (node (lf 15167963299) (lf 12482797626) (lf 15167963299) (lf 15167963299)) (node (lf 1597507) (lf 138549740404776) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 96766150443016) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83417800140907063963435012) (lf 3326211) (lf 127558113624156) (lf 83417800140907063963435012)) (node (lf 91277957943850287122137102) (lf 878307491057238046) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040714439) (lf 139653010145376) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007368016167116) (lf 103363488743436) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10404368998033204142098) (lf 3473717) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825639465) (lf 1135014320561684532) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 9298239962830412316700) (lf 14832853147) (lf 14832853147)) (node (lf 141303419363561) (lf 87970862596116) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 52229017165851) (lf 3178861) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905906333) (lf 1117024662070427760) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313297) (lf 1117015864433901664) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153058410180968632) (lf 140747824168986) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 756688309476966532) (lf 70927023808577) (lf 127555160834096) (lf 756688309476966532)) (node (lf 11745419399) (lf 16107044931) (lf 11745419399) (lf 11745419399)) (node (lf 7047094343) (lf 102266258800686) (lf 7047094343) (lf 7047094343)) (node (lf 8121032745) (lf 140746616209416) (lf 8121032745) (lf 8121032745))) (node (node (lf 7822230220957683957892) (lf 3244303) (lf 8781587036667273412678) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 1008913530189774888) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933395) (lf 7895918118056491204636) (lf 5704933395) (lf 5704933395)) (node (lf 110620845065368920025317422) (lf 122055186694156) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 51129505521691) (lf 3326269) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 1008911878976176192) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218715) (lf 9372080983420424912926) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445818464107210014896) (lf 120956211920916) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 105014166282383) (lf 3424627) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341855) (lf 95667712540696) (lf 8523341855) (lf 8523341855)) (node (lf 141302345375905) (lf 9298239972726016966702) (lf 141302345375905) (lf 141302345375905)) (node (lf 17114816747) (lf 8707863086577828479002) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 155655) (lf 9372081034554964132026) (lf 7674638256163890004000) (lf 155655)) (node (lf 122606218076303) (lf 3375481) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 131951596797976) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564843680) (lf 8486457139288823463994) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1269899) (lf 70926889590881) (lf 8560280138883256778800) (lf 1269899)) (node (lf 3825606697) (lf 16913031292) (lf 3825606697) (lf 3825606697)) (node (lf 745551) (lf 131953073193006) (lf 745551) (lf 745551)) (node (lf 132506789404841) (lf 120955406614536) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1677910023) (lf 3178773) (lf 130855172161606) (lf 1677910023)) (node (lf 1369155862660497448) (lf 1135014319756378152) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14698602707) (lf 774711505353768988) (lf 14698602707) (lf 14698602707)) (node (lf 132507192090799) (lf 8191345237617185357836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 51129237069837) (lf 3522881) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094124059) (lf 1080969473014235200) (lf 4094124059) (lf 4094124059)) (node (lf 123709890928797) (lf 1035922483570327592) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007733) (lf 140747421515796) (lf 1007733) (lf 1007733)))) (node (node (node (lf 1335443) (lf 139105067049149) (lf 120957017227296) (lf 1335443)) (node (lf 53330676293663) (lf 3383707) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288241712) (lf 138548935098396) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1099008067021611234) (lf 9372026976508780085344) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 9961593105864873598982) (lf 141304358969569) (lf 129754989428796) (lf 9961593105864873598982)) (node (lf 1044936279962468488) (lf 756690503801831452) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1925315) (lf 125356808634426) (lf 1925315) (lf 1925315)) (node (lf 909419) (lf 81373255860236) (lf 909419) (lf 909419))) (node (node (lf 18143619768341) (lf 3440927) (lf 129757271130206) (lf 18143619768341)) (node (lf 1080969475564880044) (lf 126456924831846) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134155184283796) (lf 1144008873822109724) (lf 134155184283796) (lf 134155184283796)) (node (lf 62129856946281) (lf 103363622961166) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88521223397517) (lf 3375445) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860061) (lf 1144030866671910996) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664186958) (lf 8855473075661373751336) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8121131061) (lf 87971265249306) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1006706695) (lf 9445872510601273245884) (lf 8191345248612301635616) (lf 1006706695)) (node (lf 106113677893785) (lf 11275427880) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197728417) (lf 11544100904) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407143526599) (lf 78074452492296) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403111059) (lf 9482770506747171700928) (lf 127557308317776) (lf 10403111059)) (node (lf 1062952877965025420) (lf 1035935127148740636) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989319) (lf 126458065109076) (lf 6375989319) (lf 6375989319)) (node (lf 132507057873125) (lf 87970325725196) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 720660063086346376) (lf 3309867) (lf 9445804952201567518828) (lf 720660063086346376)) (node (lf 319511) (lf 1116999921649516590) (lf 319511) (lf 319511)) (node (lf 999917328870719638) (lf 9150593952646429409308) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926084153425) (lf 130851414065166) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 121506572181645) (lf 3342687) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100906021037) (lf 1144037463741677664) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194654) (lf 1135009372222488634) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16443416757) (lf 8560136011600552755226) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13356032135) (lf 1153061709118554302) (lf 122057602613296) (lf 13356032135)) (node (lf 160535408967684) (lf 14228676692) (lf 160535408967684) (lf 160535408967684)) (node (lf 1728707) (lf 12886310976) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 103363220307976) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117108525670547) (lf 3178761) (lf 129757271130206) (lf 117108525670547)) (node (lf 131403519221903) (lf 1116979578335592478) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 138553901154406) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 114358605185036) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120407194837147) (lf 3424567) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705081) (lf 1008913531397734458) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 7822176178857304195102) (lf 16846119067) (lf 16846119067)) (node (lf 132507191877809) (lf 7674638249566820237332) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52228882915351) (lf 3162479) (lf 52228882915351) (lf 52228882915351)) (node (lf 9298023808193998979228) (lf 1144046259834699888) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12987084341976450695200) (lf 1135032461966671972) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8523849851) (lf 8191291202118238208026) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1106053) (lf 70926889492573) (lf 8560081971703559094304) (lf 1106053)) (node (lf 7010483411371519295630) (lf 3473785) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 86871887822876) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 9298167925027583557696) (lf 15369789603) (lf 15369789603))) (node (node (lf 17985404941) (lf 70926889394241) (lf 108864268189756) (lf 17985404941)) (node (lf 57727649128457) (lf 711652313336627224) (lf 57727649128457) (lf 57727649128457)) (node (lf 876635) (lf 102266661453876) (lf 876635) (lf 876635)) (node (lf 136904835899561) (lf 140746616209416) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 84023517438318590189256710) (lf 3227927) (lf 8781650087062056714310) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 107214464712756) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 8486258964412544385052) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 6493947546356924235790) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 51129505521685) (lf 3375433) (lf 51129505521685) (lf 51129505521685)) (node (lf 138001394393243) (lf 1135012668542779456) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811344076) (lf 7084387486198430908456) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1666398940121808978) (lf 122055723565076) (lf 1666398940121808978) (lf 1666398940121808978)))) (node (node (node (lf 1089541) (lf 141304224653533) (lf 130852622024736) (lf 1089541)) (node (lf 53330676293657) (lf 3539327) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228420168508112928) (lf 95668115193886) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 134156258156770) (lf 8855473108646722584676) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 927837190347636870) (lf 141304358772929) (lf 8781695117560772362300) (lf 927837190347636870)) (node (lf 19999309870) (lf 878297595318222876) (lf 19999309870) (lf 19999309870)) (node (lf 8634058124478226382986) (lf 138550948364346) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 15906726115) (lf 6493947545257412608012) (lf 15906726115) (lf 15906726115))) (node (node (lf 31338296188937) (lf 3326241) (lf 130857453863016) (lf 31338296188937)) (node (lf 4094074901) (lf 136352529481848) (lf 4094074901) (lf 4094074901)) (node (lf 52232641372183) (lf 8264979100320919928860) (lf 52232641372183) (lf 52232641372183)) (node (lf 70926084202601) (lf 120955809267726) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 103914386186389) (lf 3408215) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810909) (lf 1135024766928781398) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025195735) (lf 9298239969427482083368) (lf 123710025195735) (lf 123710025195735)) (node (lf 7852564565) (lf 8707583863400931000346) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1543626759) (lf 14093889002893577273406) (lf 8560289137286418513952) (lf 1543626759)) (node (lf 864779649745649816) (lf 1597612) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197630113) (lf 105564391079976) (lf 141300197630113) (lf 141300197630113)) (node (lf 1044962122311188646) (lf 81372987424776) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1220629) (lf 9482761497348356702400) (lf 1802332) (lf 1220629)) (node (lf 3288719375) (lf 1134992876326379548) (lf 3288719375) (lf 3288719375)) (node (lf 6375989263) (lf 138552827412566) (lf 6375989263) (lf 6375989263)) (node (lf 139104127639725) (lf 8781370831999322030092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 828750302635262088) (lf 3178801) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1515671) (lf 878307492533633076) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 8855464061865049227292) (lf 6241869851) (lf 6241869851)) (node (lf 111225898279995991999184976) (lf 8781650056275731136526) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 8117288054694580748428) (lf 3391845) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139101174472885) (lf 1135032463510175844) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 1080980470345105492) (lf 1843297) (lf 1843297)) (node (lf 1693423836756607032) (lf 114359544709146) (lf 1693423836756607032) (lf 1693423836756607032)))) (node (node (node (lf 2751668233) (lf 2105473) (lf 140749300564016) (lf 2751668233)) (node (lf 6912598055) (lf 15033172035) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768159698950) (lf 15302230116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227497) (lf 114358336749576) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 99516071190661) (lf 3195149) (lf 130857453863016) (lf 99516071190661)) (node (lf 1071961176731410598) (lf 107213927809064) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1080987069898670284) (lf 139654083887216) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 69826572574823) (lf 127552744914956) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 8043618172539944263818) (lf 3391803) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 1116994971498381370) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 1008900885134966814) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303419347153) (lf 103364025614356) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 86441664369572614550798358) (lf 3342703) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592287) (lf 1144050657881211000) (lf 4362592287) (lf 4362592287)) (node (lf 123710025212065) (lf 1144046258291196016) (lf 123710025212065) (lf 123710025212065)) (node (lf 8523833435) (lf 129752707727386) (lf 8523833435) (lf 8523833435))))) (node (node (node (node (lf 1597573) (lf 114852675792889672658419804) (lf 8117414157129253093408) (lf 1597573)) (node (lf 8191210140627843072142) (lf 3219847) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 70922862583857) (lf 98966515908636) (lf 70922862583857) (lf 70922862583857)) (node (lf 8634112179769926238370) (lf 9298239982621621616704) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918828891447050372) (lf 70926084087873) (lf 127555966140476) (lf 918828891447050372)) (node (lf 128104447402121) (lf 878307490654584856) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794253) (lf 126455917625396) (lf 1794253) (lf 1794253)) (node (lf 1080992019110461608) (lf 8560289124092278980616) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14429659287) (lf 3490073) (lf 140751448047696) (lf 14429659287)) (node (lf 132504104607919) (lf 105564659540032) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308438262509879316) (lf 837764099160358940) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203773255855) (lf 87970459942926) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 33537050976269) (lf 3293515) (lf 33537050976269) (lf 33537050976269)) (node (lf 137451571470490) (lf 1008922874092453972) (lf 137451571470490) (lf 137451571470490)) (node (lf 9298154428528259072156) (lf 9371810772940340330536) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2056419) (lf 140747421515796) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1409392645) (lf 139104664527037) (lf 8707755003485306273824) (lf 1409392645)) (node (lf 10625756967207516225560) (lf 85771235647516) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115691323553) (lf 116558836432926) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208364209916567371814) (lf 9150666050922397696102) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 1543675923) (lf 141304224686305) (lf 122059079008326) (lf 1543675923)) (node (lf 130304812916909) (lf 837755297094647836) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906611405) (lf 123158187999296) (lf 15906611405) (lf 15906611405)) (node (lf 1126030764565946594) (lf 8117261023746805940236) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 88520954929301) (lf 3309861) (lf 140753461313646) (lf 88520954929301)) (node (lf 103366442524820) (lf 139651064365182) (lf 103366442524820) (lf 103366442524820)) (node (lf 122609976631495) (lf 9371783744745506291740) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084202545) (lf 130851414065166) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 121508719730843) (lf 3195229) (lf 121508719730843) (lf 121508719730843)) (node (lf 11658900736126696718364) (lf 1080987063388209219) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 123710025162911) (lf 837768498280611892) (lf 123710025162911) (lf 123710025162911)) (node (lf 16712114405) (lf 96767358402586) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 9597689991) (lf 141304358985919) (lf 9445777888822361391136) (lf 9597689991)) (node (lf 1008911880453079192) (lf 12080734260) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595480224) (lf 126455112319016) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129454243941) (lf 8559982879317617229832) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46731190542357) (lf 3252619) (lf 1949806) (lf 46731190542357)) (node (lf 3154436111) (lf 878300893987373086) (lf 3154436111) (lf 3154436111)) (node (lf 16040730831) (lf 131956428636256) (lf 16040730831) (lf 16040730831)) (node (lf 139104396091565) (lf 8117360102938608271372) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 50031738724379) (lf 3375413) (lf 50031738724379) (lf 50031738724379)) (node (lf 104465954029718) (lf 1035935128759353396) (lf 104465954029718) (lf 104465954029718)) (node (lf 14967087323) (lf 9150620974244193681436) (lf 14967087323) (lf 14967087323)) (node (lf 141303419363565) (lf 84672327663636) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8117414157133615890572) (lf 3424615) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103915996946589) (lf 1135033563021803622) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329681) (lf 1008923975818674262) (lf 70925010329681) (lf 70925010329681)) (node (lf 136905641238713) (lf 127553684439066) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 756688309476966532) (lf 70927023841345) (lf 8781587024572645507120) (lf 756688309476966532)) (node (lf 15503532199) (lf 15436177510) (lf 15503532199) (lf 15503532199)) (node (lf 1035941177349128326) (lf 16912842876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121098345) (lf 127552476479496) (lf 8121098345) (lf 8121098345))) (node (node (lf 7822122132367603810436) (lf 3326221) (lf 140753461313646) (lf 7822122132367603810436)) (node (lf 1071961176664227982) (lf 878307491728326696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131956429430990) (lf 6641530511643681980440) (lf 131956429430990) (lf 131956429430990)) (node (lf 69826438324271) (lf 108861046964236) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18143888236565) (lf 3178813) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526441) (lf 1144021520219095098) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 9150539910550412492830) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141303419314353) (lf 108861583835156) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 122606352326811) (lf 3482023) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341883) (lf 86871619387416) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474257) (lf 8855274920576303972398) (lf 141302345474257) (lf 141302345474257)) (node (lf 16980599019) (lf 8560280126788628873242) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1597575) (lf 141304224768221) (lf 8781496943784004911136) (lf 1597575)) (node (lf 35736342749213) (lf 3441021) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862567457) (lf 123155772080156) (lf 70922862567457) (lf 70922862567457)) (node (lf 7852630117) (lf 9371972933313251541088) (lf 7852630117) (lf 7852630117))) (node (node (lf 1215997190170861574) (lf 141304359002353) (lf 114361826410556) (lf 1215997190170861574)) (node (lf 128105521160329) (lf 1135014318682636312) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794255) (lf 139650057355316) (lf 1794255) (lf 1794255)) (node (lf 1925227) (lf 8781289767206029213708) (lf 1925227) (lf 1925227))) (node (node (lf 14429708439) (lf 3277083) (lf 129757136912476) (lf 14429708439)) (node (lf 132504104607913) (lf 123156846174304) (lf 132504104607913) (lf 132504104607913)) (node (lf 134155184283858) (lf 1035922482765021212) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372026984762365821102) (lf 96766553096206) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 85835946946058649289785356) (lf 3260753) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026781) (lf 1117009265149542484) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690001951) (lf 8855464068462118993960) (lf 53332690001951) (lf 53332690001951)) (node (lf 2007157) (lf 9445804903823055896596) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000343173) (lf 9445872513900345131196) (lf 127554087092256) (lf 10000343173)) (node (lf 123705863954589) (lf 10469531676) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171361) (lf 131951999451166) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608643271) (lf 9372081028500401651824) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5570256915) (lf 141303956250817) (lf 140750776959046) (lf 5570256915)) (node (lf 129754989985965) (lf 954870333855924252) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436465223) (lf 136352327729216) (lf 5436465223) (lf 5436465223)) (node (lf 1639371844329750628) (lf 8781343810401557757964) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 101715631349909) (lf 3162411) (lf 9445777921807710224476) (lf 101715631349909)) (node (lf 134153036538004) (lf 1008913530592428078) (lf 134153036538004) (lf 134153036538004)) (node (lf 122060220809414) (lf 8265105201110486532124) (lf 122060220809414) (lf 122060220809414)) (node (lf 62129722695729) (lf 114358739402766) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 103914654638221) (lf 3211615) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472891) (lf 1135030260728823904) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699612319) (lf 954865387127341114) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980549845) (lf 8191147086930162090010) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 10134610055) (lf 140204578824415) (lf 108863462883376) (lf 10134610055)) (node (lf 6778429481) (lf 13087752250) (lf 6778429481) (lf 6778429481)) (node (lf 581699) (lf 139649252048936) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 7674638242969750470664) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 129757136912476) (lf 83418980732527781374738436)) (node (lf 97318524477583) (lf 954870333990141982) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 131956697071716) (lf 13893165199) (lf 13893165199)) (node (lf 9298240007368016167084) (lf 8117414146134136815628) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10404369013426501156891) (lf 3506485) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825639449) (lf 1144021519816441908) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 9372026939125384740892) (lf 14967070931) (lf 14967070931)) (node (lf 132507192074449) (lf 87970862596116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18144022421519) (lf 3195245) (lf 18144022421519) (lf 18144022421519)) (node (lf 7084401006900703232156) (lf 1135039056821846128) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332555735073) (lf 1135030262943416416) (lf 53332555735073) (lf 53332555735073)) (node (lf 140754200461496) (lf 108861986488346) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 92369178402950) (lf 70927023743073) (lf 129754184122416) (lf 92369178402950)) (node (lf 15503581351) (lf 16107724912) (lf 15503581351) (lf 15503581351)) (node (lf 5436399625) (lf 105564793733166) (lf 5436399625) (lf 5436399625)) (node (lf 132506789404901) (lf 108860778528776) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7822230220957885309060) (lf 3260687) (lf 120959567364166) (lf 7822230220957885309060)) (node (lf 62126769446959) (lf 1026927928699289640) (lf 62126769446959) (lf 62126769446959)) (node (lf 102157552558725185994768402) (lf 8264852999531353325596) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 110621361578709332567638062) (lf 127552744914956) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 15944730714125) (lf 3350935) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622825) (lf 1008911876090257472) (lf 16711622825) (lf 16711622825)) (node (lf 123709890977949) (lf 837764099965665320) (lf 123709890977949) (lf 123709890977949)) (node (lf 8892402629997261095088) (lf 122055723565076) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 122606352326799) (lf 3473779) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575611) (lf 98966247473176) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564942032) (lf 9298276001523035996206) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17114816731) (lf 8781650062872800903194) (lf 17114816731) (lf 17114816731)))))))
set_option maxRecDepth 524288 in
private def p39033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b452b8a6506b61ecc198922d084d29de841888d10ee222478781d9004a0064251929114f62a2454085b508ea477c53490710d0a11b453b4a73a5624acc2f69083252222344448a7b15020e048ef87df0d221a2c3dd8a4714e6097c52b52b3a5623efe5218f0f810e02147878fbf03b63c82787c087010a07740f18f0ea563086c043808524ba08442f6908310ee2a22957d24317154ab61bf87dca55715440f5815ca553092c22b52a781720572952c087010a044c075820f14ae10242018a5b22962982951c40308b20d3c10752a182ba4a7e8be88eca53b047c2808542a53700440108259079e03d294cc40d05da0d541075297937a28544cd4987930e262451152958436021c0128023002200642518085252608442e08411041e478c536822f14714a4e521822714d94a4652182231471256e506895aa51f0364198496d944e25b2946c40d05d94a069408b34a517162c936ca3d24da290a944c1871ead4a1e3439278a50b021c1e1920aa5072984540887d15114a0658a887d165949e613b864e92b3100493c48df91be2564198527f8c461e7293ec0d91f0149169228330a4f70dfc91349f993f20cc293cc27306260bb293bc68f0fb949d62018458a4e7103c38782f784e60bda7b0c37f0f6a1a443ee4bb5881e1c725c3cf61176a2f6c44a8b869ec33d84939889116f949ce449889517692f0e1bb8405063e114a293cbc30a4d26b63d2916b0fa249844d652518f820cf25e1d251178549c60cd8eb6a4b32214594496188164962471c8e312c149be3fa8864a4db087c530526b941249a650e89a8a4cf060c7d25265810e020c12583cd0399498e1e7836f0f820cea930ca27140d2f7e5ef8889110a2e1a5efcbdf11262e3a925c36b2495497e542888914c124f64fb893ca4bb021c042925b8b72084292cc08710020e6292bc6d710852f0e5c98895178549564c28a0b941a282a929c7bd108123864708a10a4a321ec43e8b7ca49f021c919524d8fea20fa925c2910fa224f44fb8a0ea4930dbc19d5247879e0f6458a8895163d49169158a08a487490c5df888916f9490e4438895171d490658f888716610856208820e842308441a98214a47f060c756523d91de48ee50b892aa4731ef43688627243f1e5c41e4f738822487a7aacf55030e3dca91bc7c1108148d647189869e133fdc7848179209124565068914a4670ffc1c8521f810e021408f921e93b327dc4ec52318f760dd43ee49f9a46204ca489ca1d1225239647289f90f1d48c69158912a45f1834327522d930648ae50e8958a3272004434496391ca258c1a449d3944e274a488c1330692464c488522984fe1c2c32852278f6a1f724fac9f713e93d4e0c98f52a44b1f1419e522393021092910c7f5107a0adc4204f619716225c5dd4917830e05e47b048e191c2245a90fc5c104314876400879ca43741ac4079064a4332fa45f68877171545864009160a42f223c5f4521588da39b2909c6a50d81484651389ac85e71fd443342f185e20d44179520f837a0962485c9eb121548362808522908f15740b64843908e1e44421520b8ff60e5a904c7b723c9481e3de88450f2e18a2318c7bf108918ae1f6842d0692464c4c0445b84f6184c326414f8c561e4c3184147829e0d3c0a3445788b60d2c22b52059c22389c4498e2aa4070d2c1a882a69c77385471d88771c7948063e18626a3ff22bc8fec40510d147ee0a6814b23f306e48fa51f781da47d60418041012947ce225843906ad47c61a88452a3df12e402081c7012947b61bd87e292970b741a4894b141a259a23bc46508ed47ae1bf87e28a4f2fb45dd88831715148629087950a4d47a63c887990a3d479e08b814c855709dc32842a5854a0d3415551e586fe1f828f1c11302221714255802ca3c303c429151df87021f8a8eec3810fc1476e04280aea3b309fc306864ca3af1edc3ed51d58072474e04691d1860e473e4778a1712a1473604280ad015e01ec03c811f081a0df48b15173810645ca8e5ca15127d47260958f96a38f0dbc22a51c5833a205404791c38af2470647989b993d626e28dfc1db128f014c26580a091b7236c4a351bd8d5a12ba8ddc77309e924de4e28936a373157c3ce51b789ae136417b51b5906a1e728d9d179055d46c650b8940a35f0b5405151ad814645e68bc8940a357136427951a98ac612ba46bc03911ad469e26b875f09e546963b586e0a3471a9c16882aea3431ed43ef519f803a00548cec29d00f5466e03d807923330df4151493586f2116246bc265126a235c478808c931728544c551978e5a1afa8cac6a50d7d464e5138962a32304ac119518f927e2854476518d80a6028a8c5c4b30eb2462626b84f2a2d310443fa9168a30f028c8c2c489055d460e4769181942a23e28bfc13b06ad45f650a8918a2f7246c8bcca1711f545de16d82aea2eb278c4e288f4a2e712d404b5171940a24d28b7c4d9015d13e630e86be89ef13dc24984f8a2db15bc3d5881a9393272c4e4516b89f614c28b4c5b9114221a28b3c0e101d200b28b2c4e10e41458e13b8356a2c3102c1cc515f881620041ca515d89ca02ca8adc379048e05228acc3ef044e10b28abc71522ab09fc3295153a2a638dc3378da8a2a7195c32e8daca2a309dc326514f822e15028a6c29b052a0d5a8a5c35b073a109a8a4c60b0c6d) (ReplayFast.packedGroup 6 0x1acc3ce532b83fe4b2a994c08501614bbe20d8234a21f4bbc1c38945123e057a87ec2c318cd43ee4d490fd099a43ea4d4c4c30982443a489c91313514c9e05c80dca60307049805325805212ba965c5f525954c8e43185c8a64312c42fc84f0a63f1d8c98ec8590e3d4c6e3da8844a6331fec1c9531788d21e7298ac03d01294c4e4a88941942e25041575311859e0c224bcc951142e25e2987c37908a14c362e98578a5df1224977530ba3962772984c5fd17254a9e24392a6a60f17f427a5305827a01e2981c8f5011d4c0615f8098a5ff0b2415752fd80ae476a97dc5f109e923de4bf88f6a5f3108c11a492d93d624b24a9c9c512a64bc249fc93f142a253a97bca17136d4bd64eb8a0d14554bce2e3855f0a854b7e04292df001e02b2978c28906154bbe1c382b0a5db155c42c85ed0b914bae3df883ea5c7020c97152e9810e4b9e0628846a5cb021497152d780624b5a971c05701594b86062856302d94b7e25c808525bb070404a52db8062023296cd2b513414b5e24492c4a5ab126424986410ec21c72969c7d70f39247e4f5891ea5a31d9438f52cf830a023c4768a1512320e1c0af52cd8bbe4092965c8590b912086410882d0f394b1e14591d4a58b4b0404652c3902a06743609175011d113621d844d06ad4b068ba86c0a57f11041ab52bda236177c81e52bb828601e28e9c031051e474a95bc8cf0e1e232295ac9c512a54abe14f814100f94a9601b818b01154a8e03d807906fa052294cc1f903fa0d5a94ac26d2291278e01b809122ea1afa2e5c9c513c5171e2e5849f0b8d4a2e25084a90b891c363ff88ab0b622192382c70d0e0a12ba936c11b0a81464e2059192a4870f1c3fd883ea4330f0419c4bf18fce21cc379884c97d303ac5efc37306752f6e0438f1e97271d8c27a4b8fa4322f6c5c7887117252f6e43e888917e12e2e5ef8b8b17d222345ed521785ae18aa47cc8f9142a239a5ddd2af2486485c5dd525f869e0d2c10c4ae9a4be2a02573cadb15d2222457352618bde16524ccc99909213ed647b897f13453c7e20483909daf10142294a579622054c56a4a27944e021c7da9083150a295c12582451e3e28f4521843f08663b5c52d896107322a243c888710fbe2a0276bc08702a63eea52bca851f6a420c51384ab0936021c0418011004229b4930887506f62a244b0840508a64b0c2ca8a3d0ae63b5c7de817f14ae3dac5258241079603d2475ca0511d54986540888714d93efe0f58a429f6b289c2238083057a292a78fd24f14b6021c1258245147a290c1d381531f6929ce176827f0e31295e5218a5b02a64b0c51e4a27a01208565138a8514ae085410d83d514e6115a52bd2bb042a086c78f8a5714e729cc10a821b114628bc7df4f1fa56e29ce5138a852576085410d88bb14af29cc5214a2f8956128c2e492bf0b8508565138215150928969308a248a4f285c4ef4215842a086c52b92a31e3e149c10d8087010a12ac10884a30b86047c107840907d2166c9518a6d14c22a2452d822d045e1fc451e8a39109e052451792352549149e43791a10a4d3c7e5138a8514ae086c78792a3042a12b4251926d210622dc38f8f1f14a149b643791a125053c3e04380852531295e10a8a5714c2420c5138a8910fa4a4454092c91509295e10a84ab09464b04530929110de289c10d808701063efc521926d150a17b41f781cf03a60f2445980cf01da03ac1cd8a5b1502299452b83670f4a452c5bed22d066108569458a2704364ad492e8215150a22845be421584364ad492e8a27042a22842f88f0f15d14a2e95a821b24ba4a4453042158436085492e92c496fb086c9458608842b212410d8b7d258e420c2f085db0436021c0428227045a107c44a907b20f2417495e92950292072410a8aa2a52b0e049518ae696fb4a545be52c987024682963d2c725762b6a963c087010a044c539820f08222e4a962d2bb14853c7e0428f1ea58317247df4f1f9e3e0b6c84052bf810e0214201811f041d4ab634892aca56b4a545305293880a22b422c4a27944e29b494992bf256a4b1451c52b59f7e4afc9498a2704364b0495a4fbf8436021c04282111f7d4b1610d822514864a8c201845125870f4452552c186f24af40768148a57f289c40492b78956126c51e8595256d4af6012802300220064251811723c54ad65138a6d101212ac24d858f14ca15bc83c5293944e086c5368a61111e4a54949822f045a4a8c51c8a3d02264ad40a44a27944e4aee04380851e3e076c7dd4be390e222145f14bed97da21cc5ed4a27944e290a95bc08701064adc75781931f794ae60a9838a944f289c10d84ad010e128c042925d25722a2453084031186083c53d835505da294438f86f321014ae610d8a2714e62982951c087010a29de1a7834b041d29ce04380852545289e10d8a27210621dc539925d151129ce53b8a42944f21bc53b8a730436021c041808514864974108859b15121f9c95c83f1109e28e4512822906ca289c51e898103a60e6c21352b995121f9c043821b010a08442cd80830226083c1a583e90812052452d92b5109e0e8451e8a29143a25bc1c592b782f205f476b52b5810e0214089820f07d208442cd8a89254a1f9c42792b393024ac65138a2494ef29cc209821b010e020c0ec83ef14ee21bc948926d03a6073c1cd80cf01d6)) (q (ReplayFast.packedGroup 6 0x509e46788cd284b1fd4436542388162004436527f8c4a49faa10c2cf231946168c292eca83f134416d92eca83b124c25086e0a83727641a45419a31e0abaa0bc0ad00be0d5aa0ac5010a81504e356875b0dc14f4e26893d28923247c24854118d5a1d54370540f8a9615da8bfc14322fd048e29e8122a81b23dc045540b8f7e2102a04c5050199501e02e8078a80b21642e154038172060c0ae540186ae046408e802ca7ff460405053fd923e23fc05053fb8e4a0a1419453f983ea05c49fbc39326321e649fac79127e7148c2cb53f1a366029a9f7c01b00f14fb63208472a35313848d453eb901e1d0c36053e9859e4f9c47d80a2a7cf46c49f2c6a5059e0aba9f1c6a511bb23744cc53e18f8a4f7e1b98338a5370b3c8d6929aa7bb124c04a53db801e02b29ecd3d5055d4f5e9c58076a7ab25244cc53d3808e46ba9e8c2c506554f3e0d293aca79b1e642a153cb853a0ca29e4c42912de260a9e3c52908dd4f161718392a787137c03182c901654f062a7815ea77f066401b8090a77b1b042478578a777158c4fe44ff8a2214ac05d84fea773216446553b782762fb29d8d17d0a9e4ec40ae53b5920a28aa9d9d17d0a9e05849d8c00b121d4ebe2a79332a75b03140b653ab8062022a9afc13d26bd4ea617391daa74f453419453a589ba4e8e320871ca743154450b5357808e0282995c137027e0d5a991c4dd08e94c7e173930989ca4ca2976c04701454b9e4c3881aa597137c03180b2a55f190c14152a1811a0004051529b8d4a0b3c15851e39002102c1c951e185aa46328e6c1eb2556452e00380a0a1f71a8416a86fe9f47190423b4bed85260a641ab4be389be018c05640b189ca02c2519c0572399287608a91e2943706ec94d4a17806e4a8250ac86f0fbd283626b9308940b13849954a0389c24d5a500c03f255d27fe270931e93fb138496549fb89c24c8a4fbcbe317d9245e0bf891693cf1f1c8f0446f88be11ba4e8c3eb2295272e0d292e69323264487d49a989c63e8a4c8c4bf1351262627092ec818326240604975931225d24a6c989129925fe5068990920b283448248dd92fe23724bec97f12f925264bf8948927325fc49c492392fe248a481c97f1205259e50b8966801b285c0064933942e24ca2aac9cb0aa924964e58924939f27dc4e849c5943a27ea4deca1d143526ce50e89ce92df28744b749a5938a28ca4bdc9c512f5043e502810e91ab281446a490f942a243a468ca1511a1265e50a89e6932b28544de478f94061e3a4c9ca010f1d26464fe878e92d327fc3c745559366155227fc9a509fd12464ca849092cf264c2484965932e1242487c99109210d264b48348920b259c1a448d392ca0d22087c90f021d030648280c0801b234c00648dd91ba003246cc8d90019235646a800c91a32344006539f810e0214108539d834e025424b816ca31b132c8c64bf187f62fc2936c50924d949de1bf9276978722b45e14847810e211a0b7c08702dd05ae043816a82e3021c0b84173810e05ca23dc46508f511ce232847281570214055515d810a4572059c085016505b6043816c8a1b119c28640998106026204dc0830135024e041809288f3119423c447588ca11d230bc4690c2d02b604280aca2df02148b740978106025a04ac083012902be27280aea41313649724f6191623d828f7c68f241127ae04191ee938327ac4e052a182fe02e49508090a737137425751198ab64462973c08525cd4e66249849f0b214e5e16f835693db27144f653958d4a278a9c9c84b0dfd4e46173871ca71f1874362538b80b24e2a9c6c43705ca0ca29c5c05b06ad4b7604184b925b94e2627085570bde171298ac0830972070498a5387933a23bc0454081853a01fe03f800f01014e1625885f709e94e0e40a857892ef443c17f8976a21f121c88740af810a018417480aea7030dc407a537f8a0615a29bec20306ad44662ac879ca1f743ec26384c922314dee14f8356a637236c490496b869226244b5523b91964c6c466491b942e246a4dbd23b136d4de634e869b0c1a194a9bbc92b04714d063ea88ce9b830e1c6e04fa3810a158c10393409d873e8c7618eb102fa3b7a7d1cfa302f2064c7e24fa3a02e061c7d148ef942e23ba9bac423101e33029b9c467095d4dc621190aaa137424c407909aa5c3021c970536f97022e5443d8b8ca6db155c2c8536b86ee09629a0d34102d93ae69b58f0703123ae29b5c185033a3fd2973c1f325cd4da63ff8868a6cf2054360536580620a3c04691cf06154cae995849726ad4d8e8e78308a6c3015c9afc03f00ed4d7698c8594a6b710241ca4ead9d5a06440bd81951d6d3ab69ad819d03123ab29adcec9030a3ea29acc813223d4d5e2f88b92a6ab12d427a5353998632dc43d8cbea6a30afc8b940b181621c3c2e4534f8bc215e29a6c79d265a11a4257534b869a0bba9a4c41b06114d1e3ec88cc93af28344eb495592fe25524fdc9fb0f1d4d161c38977890e25da9a1c041035a031407e5341803602b24bbc3b302be45f44bb533f82264a8a99ed2f71339277e4ef8a1713394cee479892d04714ce63af84eea66f170c99ac11f0a8524265028908a66702e40b049b1941a26c2998c27305dd254e047895311e94c0625c80832601246648c8a15125149862ab9260a65f015c01e807a925f25fc497532d8d6a) (q (ReplayFast.packedGroup 6 0x4b422d6c1d90a5216b2af0c2072411577e39686c0abbb0b244ff55dba2960572aecc1870a9e0572aebc03d00f157568e08576aba7017423a45998a9613044b345938b26125c2cc55d1881a0bbaae7c4b5012957364a895cba362539aae4c179011d571e2e78232ab8b12d427955c3823a044c03c519980f201ec1399198ab8300f4a6955bf89b213c2adec84b0b5556ee0e582b5013156e60098094a5834b0404855b788860c9aadac1ab108d56ce8bf9438a807153ca0155b189ca4b92ad7c44704b1248e49189baab5b04fc2248258ab5704f401f843708861124a2c938b018650e2ad4c1f30159569e05582df22fd569625d91f4ab473ed427553f9a7f205b2ad0c141066603d2acfc8f51202023400080a0a9931a9415940df825605dc05c80df120e46048be94c8ab3b003c00d855d036a05c4423809b0b2a10241e39318a7bb00f49ee92fca9a712eca69559b89ca4bf2373c7a30f951b7e36f84990dcd5666385959784fe1932acac06f0cfa492aac9c56302dd47fe2da91ff0f32453aac8c02d04f20d5a3fbc7f70ff212baac7c3fb1099563632c9148ab170bacac4c1fd26510ac616882b0ab0f01747d15585897207042c8552180721874a905583896217e427a55818f4e1f42abfc7f1071555f63d58575103555ee03184df23b555e63f3884caaef1eac1b283ab251d55d644f840f0e1e0bcaab9c8772ae30fc4214556f87de10a2ab6c70510cd2fa61ed8be8aad71f045f4556991120d9c3e792550851559e35686e2aacb1fd4434530d8a964c32a84c1eb0aa2542405055638aae1384257556180720232aafc0010115459642c9164aabb1044436555b8a1a516aaacc69f10121b8aaabc1b501315176286945caaab243c4ee86c0aaa7128494585c30822219aaa8c6ad0db95366a6c93aca8971d84a25554f89521b82aa6c55d0b21552e02f91f2aa931f3492a8426aa8f17b4a025545816a211aaa1c041038e026aaa0c563035a4eb2a9fc0312a7b064c045553b838251c2a9cc55d02e15016270940482af46c447786a512ce023c0ab82b2aa6f06940fb93aca8b71b9c37087f728b551562b19454aa6b138c0ff80acaa6707fc12a5531905e17ec2ca84a90db954be48189a2aa5b02e42a793e2aa57076c05055298e7a1a9430e86bf04ca549e49c89e4aa4b20bc2c7544f8d5a1d6c17384e5015e513c370552389c61712a90c6bf22ea0232a8fc54f12cd54760ff931eaa370c1c0529519a302253aa8bc5ed0b2954563228356aa27136c23b551186e60522a87d181128d54362b18216aa171ab438f550992062662970c20725c1541e3e28338aa0b52fc186811326c1540e2488160aa030b44a7f43958ff60e52a7fc6a527b153f61f9894aa9f70a1419254f9a72e53de10580aca9eb18343ce54f38d4a243aa78c6a512cd53be971840d25f953b6271820d25c553ae2d4852908e953a616a80a4a9cf1a94157547b82e251ec0b64a3389be017423b8a3308e946be26891aea9cb12e40da8094a9c70d843e654e186aa0bbaa54d4a9108d537e2ca85910f7e1fdc3ce54dd8172527a400c8010816219aa6dc413065153662048170a35b46b48bb54d789c6081c97154d5937a2062a69c2b9012d534616d93f0a99f019c3268472a91b078c2ea948ca99b240c4dd54cb85b645dc8bc918ca993011c953533fa67e01e2a63c1db26ad531613d861304b952fe02b939717da52faa61c203040a2fb4a60c357297f05049b054bd823e15128cbc6a1232d4dee14b937aa9771544a5cc4cd121d4e5e056939723b552de2038392a96b0ba41758356a967146ca2e54b1841608341ab5397881a4e5aa57c5090a85503e2ea940ea95b06c4a55c0c502e152a610294a7895e05c44018392a94b155c2c745398a721432a51c38b12ea1e3aa50c34b0425527e0ee949d8aa20572a4dc6a7055d526627280aca6fb017c0308356935f08149be453189f614c428b9269135d525e48c8232a92b153c0ed93fd02b9524e0a0938a9277258c49d82908cff1c7c33f8722a9231a94159918f011d523e8bc80a4a8e71194a39548da906522e1199489925a23faa43c06706ad520e2679482a54f076c95380a0a90b02e406f548383c60282a40c0530996076c0bc947f8142460c045547d896e20d428e8596a3531ab404391a8a8f7102498c547986e605327d1c4dd1f45461e1679186a8ef00f404a547584c2034446a54738d5a4e6aa38c4bb05720262a37c08b1217242c479546d8f7603faa35c1eb142d51a626781eb0149519e07a87c701ed4d6e3fd935aa8cb07fc27192e4a8c71394057929925c951862fd8594a75313949d4545f91f623bc046545d8d62516e357879ca8b303d407b87c70671515e3e2833ea8ab07dc0b651778d4e45da8dac4b7095e165435891b4a8a744643ce86b1095d5146326879b0a81513e917871ca7471ab426e8755274523e69e988f900e1510e267944281ff0dd43ef40f981fe004c07c544d8aca1e72a25d31f05ce02bc0fe81f9253245342248328a89312dc36e9373906a208c88c93730f39511e0f993cea88b101c98c544383d60282a20c8ed23025082a1fc4e525c547468e88090a87b1bf44f4943ba362468aa1ccbed00ed50de25b9435905e1b72a19c039012250c68c791a2a85f23bc047542d91a250a2a15c1d90826095aa14c8ed0121) (ReplayFast.packedGroup 6 0x494b0484ab09365bd40ba81831df65bdc93085951dfa090c7df56f787b2292ab7aca4b07ae28f2b79c083010e27f475a832d024a58241b981491d8e044c0ed8a4293fb27f492355c790761b8a928c2490b1d491e0438fd09f1f021c255849b0b2a1f041ec88331fe628de3ef9247165927f619681252c120dcc255849b28de3e2c26289fd02ea05e40c281871ebe3dc47c6956111ea23b446d9181146e3da42218f8f1486090c92885949f1f07640f58f8f0bde095251bc2cf014a054c15649fd93fa287601c808a93fb0cb4092960928de0dcc50e89fd146e3da24fec373065a0494b04946f143a23b48e68f8f11de26748c088f511b63e2c26284ab28420b3c7c48a4b014a4bb40ec8e4f23460ab47ca83872b0e27f47b88f911f2e48c41e583d90e922eec2e784ea943b23b48e68f8f11e624b409280250046004425181491ebe045c50e81db2b8d28de19681252c1251bc47691cd1f1e23dc7c584c509365bcc7c986a514965bd41ec83d7146e49844cc854f1f195bd67b8838729215bce1b98a4b056e0cdab04c087010602147868e9d1e2651be01b80b902fe51bc06e556b86e658225d1d2550f9d2b3607584ab09360dcc0e1833b2ad61f1c2c74abd957a15c42b98ba2957b2af42b78accade312ac24d83732c121642b77c46508ce58e2b76ca7114da00b276bc37b11523b5ab75c1f3034e4e7404a801b092602b2ae1c40d00f201ecae1933f028209cc1ab56e98616473c047569f8f724772955d69f0b5145ee48189c6814f07ac955917b014d5b9e2a7838702c24c6c15856e586fa0d5ab71c3d108ad5b86052951906115b7e0c9808ead0f00f4b4356dd860e0d8c18456db833a023a41cc8390f395b562ab84d52da95b6605e810502b95b5e0248070adab17ac2e456d3835a47d2b66d3d305aa5b32b17c4cf2c5d5b4616796cfacfe5b36a8c8306a65b1e7499684692ac55b2e1678306ad9312d48fc56c78bbe13aab62c4a70e455b0e10280c5294d46460c7919085631a9c15856c189be018c5f1847503b214a42d456bf8be613c296fc4e303fe4b7ab5ec373066d237e46987b111bd5aee12e802cad731a9c37e96a5055d1c0603189a10e0227b424786faad6f017403d56b580ae4f7411d80aaa7670e1c35393b2ad67049411c533da67a15e2b58c7990f22148ab57c4a700595ab685d90f32d570b9cabd56a9809e077c05056a7a8ce147c07b445b803a116c23b56a5929227bab51c4d32d43017423b569f938e240c050569d933a13aab4dc493012d5a6602b916ead2f00f48b9569580ae0a64149929901551236245800b091a05841c3969392425a4646d82b2ad1f06fc15a809282c30e1c0c48160ad1b12e40da9476ad17031c0f8816cad130dc419b5687837e024ab42c19525dd5a0e0318fa2a5c306bc9705681830e0572b3fc2cf014559163539644acfb138c056567bab464efa380c4df1342266c4f689950b56169c0ec8529016611ec16486330e0159e611f8be2acef1744b3ac4c109d559ce26184c121d1553e24b954eace3205435092c0acdf0dcc078814aacdb09b431cc60b0c7159ae1e98842acd31394031864708ed599e261872b09d54c960438567071e4c92277c4ef0b6a4fb2b32c76b096613cab31c6ad096e558c9b484aeacc328ac427565f8d4a0e1c4b288db2991597625d82bb0131596e20d830aacb3153c0be815ca70706542ea854b2705595e3a286a509d659564ef86bea9d7152c4ca91810baa520c0f1804529d5594e2f584f0aca302b412b805f00c21132b27c11f0a81593625a84f0abab01e423a8117254550362bc940d1375549625985f10ede13baa7ec1ff17c545ae41886de8f17155c2f695248a3357540474515a9fa0aca1a2c5190f16145209ac10d22d504c609a83450261592e1b087ceac9312d4a3b548780ca521aaa6c1b52a99591e8e688ecac8b212c37d5643870e3fbab20c5a50a61145e27d8516ac7f100c109834f08a94e6e232939a99ef0cbc67b563d80c6137c23a53ed89ba4fb2b1dc37908a958e608b8542ac6f0d4c1a5814c93671f444d98a08ac6b097c1db5325a64a05c2b19d1cb055958c65fa8c1701b23072b17c1eb26ad58b626c80acac5712e40e08098ac531e943e756278b0a1efc41e56258b72588e208886aaa273cd430e8f32a68312e40e5809a9b93150ca8985409b7b0db408289049b7720ac9a04db983860f926dbcdb71b9236ec1ce8dc69b6f36dc6de83a51b7136de1d083ab1b6d5886859961f88fe4302b0ec59f0a615826078960882230454088802cac37131405156198386585e4198592ac2b0a2c6cf51cda2fa460426791ccac271d5cab356118c464462b07c4a9093e1d7431e871cac1b191c23d560b923e23cc04856098f8e0cf2b03c1190059581641587c30b25580e023809eac031f9cabc881b137a28a2315c2fb04d618aaaffc4c5014957f63a58d10814f014c26580a6abf743140f58f2aabf312a424b87570db9538e3d394e2abef282c4f955f592da2862af9c6610cee19ec6d455f188fa4302af7c06508ed57b639f91d2a1f357b487c84811d0143e687c95ed88fa120c73f55eba2f64aaaaf4c47d2165579eaf395e90cf619b46d055e9abce36b433a8e32abcf19dc33e86711b3d2e4e26b8b92abcb1a84261890eabc71d1427553ff808e4ffc47652d190b2)))) (q (q (ReplayFast.packedGroup 6 0x18ac50a8f0528da05545324a15810601240438eb50956126c2ca8efb03123b740be8ec713fa56ba315c0490106021474e89fd1eb22854782844704a607643158f0317771344a4791768c57020c3ab87650eba0b0431592b71615285650a815517753d66041808500923a7416782db1daa3c0c22187651e0a51b45dd4f278f4255a25edc40f2ac905561e583cf02a92e8e2a79681253e023a5cbc4ab093620cca8b4b879066165255ec7f1109d2a060f18fea94db2e8c2164a6986e24892532c86f28da2e1a528c7f10b42213a521c7bb0c5503fe437888f112a2cc459687c101fd28de0278051120928d62018454943723b48c088f511b646124fbc2b30d4e44ca4b0c375067518ae1ba87e0820f041c315453186ea1eec19c43698b0a03da0aad241165904c63b39582809304c44fe808502aa012479383871496296c2988369148d012602496f48c570414b6c8487014114c6256849b01060dc415e82c506720c6c3e287c10db90da651c8369010e2584927928517b60e442038a8914c22a149488a4314a221dc082862a82b327f41c38a5b249e4a145308531150905560248a3d14960f5c098808702aa0e1c52d8391072e0d2c3c8833882ab020c0248a3d14960f5c16282bd146a04c44fe832d095a126c00880190072024447a88ed126e236c8c0826104ce45dc1428619215201dc3ad8e670dba011c3e0928511a20ce452d815906de580c16483288263021c0428f13009227f401180110032008451c8a3d14960f5c7e1813102aa29842988a850f82162cb76822f1f4e06f419f453194720d9404383a114b625845ed8391080e2a249488a4314a221dc08282cf242d05560988087009228f452583d71f860cb4209853114ca023c47a88f312f624b40aa83b68a631f1c079924882ab20241b784130ad628f41eb89fd147202140438f130956126c28787ab0b1e173c932824b019e3e9c11a810503c63fac29885ed14d24aa47f985b5063a27dc3dd87de8263021c0248a3d14960f5c7e1832d0106008c0088019004207547f481d301e6299404788f512f604c4209824b076e15bcb764131809228f4043808307ae07540798a6503a63fa47e18a6102622a142b78813074229b47f98a5b047e17d44b08391072e290c7f58a8906a61e642d2854114d104c64fe8a3914c20d9447a88db009228f4043808307ae07540798a65010a3c4c008801902620dc41ba8077148e2a0416282bd1caa0a343d287d10d721b5c8bb82f9141e29ec4fa88930ea104c63e08049147a0f5c19c404993fa021c008802102ea286c51b80491fd206640ce8f591f86519c1998a3914960f641e583c1150a4a0c5308a5b0fbe0d941f587ed10de4f241c540499436061ca378185214200e4199801113fa00840ba946702fe021c51b8a39146a292c1ec83cb07824a0c5308a5b0fbe0d941f5815510de10a44c2808d122a23b409981310092234255aca371f4e061c81d4a3782f2064c7f44a1b946e021c50d8bbf2de128de5cb808714365bc41998abd0f8e05d4255849b156a3e3c2ca817907b220cc51b9044956b2e5c0438a1b2de20ccc9238abd0f8e02142c28ab51f4e5bdc9cf8f4114855bde2f687df25055bc69238fc302f24052923c18503223e9a50dcabd0f8e05d44fe8087010a086c50d8259049e16142f785fb248e497c3ef818515d242ac941ca61150a292c54087a1078255a41f58a5a94372e5c0ba89fd0956126c008802106de4a0c50d5609802227f4010836f0956126c50dc59514365162941cf5f048a58249234f5f8772493a5cbcabd0f8e27f45cb9249177f0f2c5254b97810e2b340ba808504b2093c2c285ef0bf6497c3ef8b9702fe2ba47f94b9795d23e5a55ec17513fa12ac24d80870022008407b85970f82498c55e8acd959a05e40bf8f5e959b3d640c58fa6957b05d424d84ab0b2e1644010801101ee021c042824f0bde17ec8b4925f0fbe2af40bf92831fe52af69418f9695472af45df8575172d27f6b788aa30106021c75a89fd01d603c4255849b159a3b741c3818914b63bec9428596959b27f452580f114ca5bc45518083010e3ad41ec8acd150a15d477d56f193fa03ac9238a3d030e2b34867560994b6054c5214acd959a27f407580f106e612ac24d85910b2e1f04942833910660f3c1ec87df1622054c56a916904864a048224f0d93be1b02566c0831dd22a8c55ac08702f23f42551c9fd01d628f24fed6f1010e58247ac8aa3159a2ad44fe8f0d1fd2066451e56f1810e58247ac8aa3159a2ad41218a3d03325bc47f4560995462b3455a9609048628f4b78946eac1327f45518acd156a3c3451e946f82fe061c7c64f0d8956126c2fc859524c60952551cacd156a0dcc0a481132c123c345518f5f02fe28f2786c32d024a2ad45669609010a51bc7864aa382f2076c5515609810e3d647d3818b14792b367df808701062b327a0d6091e3207747a0560983d6076c81e4ab586e6021c04180851d523a7475a8ab52c120524763811302ee076c55183d715a95bce3b39188ac13020c0438eb51d5227f4b04817503063bec2fc96f0ac1328f455a8fbf87ae292a55ac083010e3ad4754837306763b743c8838703020e5c55a8acd839a092456681d493fb0dcc043808313fa3ad47df833b1dba1e441c3839714b53efeb798083010e27f475a8ea9065a) (q (ReplayFast.packedGroup 6 0x13349c957238f7a18b2b90c43d06555c7e26c9664ae3b04e49b0571b89b254dab8cc84b19dd5c5e0898148ae2b3ed4b6346ed89121bb229dc11b0a754ece0c493b289df134c277542d807250b2a84c4cf2a114a9e0bb92a6a92b05f4a4a40b1810a02c2573c30115cd4a8626292a097770b6c5dd4ba3830e2e8ab22c4cd2c89567625c959ca8d71544a355531896e54c227fc45f09fd43ee39690faa60f12d498341618a9e058256cc88515b1037e01980deab4300fcad057138ef64e12091c0650245553625d954c97bf100c5ef4a2f8cae28ba50ac3f114292af61fb8abcac9b134cb26566d8cba59b2b88c4d52a49583626e960cac3317ecb0c55bb897256eab87c4b5013156061b09580aaff0fdcabf558b89ca562a9ddc1f727754ebe0c193aea52b197494a570d89c6083420780b2aa8712e4aa14a93879e2a4ab85c8b325912fa63e08be8a4ef1edc93b570989421b8ab83c9e90dfd5c1635382b2ae07173c2ca570194021f7ab7fccf31986222467a55c7896e571ab7ec44306555bee2699664adf3044c10b56f789aa17cc8dd56f589a613cab78c55d03561652b6cc42306115afe41d9602ad4f277436156818a9616a294bc4d32a6d1bde02e93048ddb152c2e886ed0dee59dc94b85aa8a77045c29d96a6976b2ed438c564b89a64c828a8c60d0d064542b04c5dd09d54ba60d892e89217242c06e56038aba06dc2cb55d583520e340fa816aa76f575403c93b700f5575602d80592b5f45fc5f6807eaad307dc2b181a902d9553615d8096a6bb12c42f5935caa9317ac27a553789661dcc2795305807e4c12a96d2092ba25a62a94c633278e1712a81c2d523a953763ef87930f6e194c34b54a987021f7aa47d6c71f6a5b7aa42c4d308e951be01e805d09a657529ffc4db095d4f269f3899ca78b05b424f80aca73f45c44a151bb896646ea99cc0e3005915f62be84aea62f011ca4152ab8a9615e294fc8e51432206a948c4af250b119c98b528389ae4ce2940c1b50aba12d404184d92b9e49960098017295149760bb94dca4b304ac0bb9484a30b00d48c2524f8f721f6a924c45f0a96131c48752418ace4ca49e28b8aa42f1c7438d84110d6a16e44345185851a54a27dfc5632a6d3e3e26794ea9ee712e4aa64f5f83c6133c2ea854b255523a6020809a91cf239c8c088e92362461a7acc4d509e93be63bc84f69dbb152ca5c4ec380ae4ea274ec4d52d7d029e05c80a697bf0904b1d4721878e511238dc72109421c6a5dfc4bb01352e5e1c386a72a052e3eae784d927b52e2e062816a8e2f1c4c38b84ae96e71fb440d4b6f8f521fb435e881896d71ec41984b359d5a3b0a09ac59f02692cc63e380f117bd28be13786f12291128e25584a3145e09042e44b2d86d61f3258fc36d2c5129461fb8a5094e712b4251808514e60bc258ec11f04312c6e47a808c962b463ca734ae9943e282c3e74ae786c619e43d388932a912b6e20382ec95b31e8433c87cc95ab1eb41984aa38d2247aa549c36f151f1f0419c4a89916a0dec8d04a8581d60522530c0eb0399296e3d3964a94af1ed43ed4a4b8de622043f8958e947b1fb41c54a39881e21aa50ac87713fb1f9c427491587c61f4e20383988c57101c38f44298f6a48821b4c4c502b34ffc9d54155a562213207fc03b2a59012607f839b0106021c0248eb5010a056474e40ff81fe020c0248fbf1db903fe51e8083010e012475a815506d203fc1e792631dba05ec0c48ec72c123bea07fc36902aa020c04380491d6a27f407f817b04b23b1a07fd2850106021c0248eb513fa3b741ec8a93163e2c545888365045a03fc0a983eb1e0a10a456a8833130a260477d89152562060c2b88133163604040848b1d1ee6140459a85410b362af21b4c155009227f4041862b06d23b743e983d91d8e2a4c1148b1486d30554041808700923ad44fe8011004206040c48ea906d23bea3e9c21b250a020c04380491d6a27f476e83d915262c54588836502a60fac56a9169142a3c142148831116e22cc2fe89851e022ca45968ef914161cf43e94a1590de51b4940462b82aa020c04380491d6a27f40088021079e498c76e80f70312161477d41558106021c0248eb5010a3a7424d81550c5621bca368a1502f606241c38ec71df6498477e81eb15d23d7c1228ad8942b18ac437946d02aa020c04380491d6a021474e8edd142a3b1c0ed8bbf171e49745734a158106012476e8155010e3ad450a8f5f0796091452b4a158c5621bca368ae88c5718ac0aa8083010e012475a8f05154622f450a8edd151e086c941462b82aa020c04380491d6a27f43158f05142a3b745518a8f0bf63bec0c18a39010601240438eb50c563c142fa8efd0bf63bec2a7821b14c2020c04280491d3a021c75a81eb1dba3c141b284cf0b9e2a1452592830782229c52d8a8907d655cc4c28915146e04cc08492aa951f020c04380491d6a021474e89fd1d8e05f40ed8efb172e4e7c56d8229151d2a8e0418049010e3ad47828a151dba27f47af88c10796111c5988a93165a2c44763836d0f421fb40be87cf103629964de8a08942b05ec0c48ec70bf63bea315c083010e012475a886f28da2e2c7af862b07963b741c38b6b16de22145b9462b9662496459641558106021c0248eb50956126c2ca8efb030606240be8aa31d523b7476387c70666) (ReplayFast.packedGroup 6 0x5d863b69760b12f078c4a35493807e01eca49807eb12b0e040a45893880a1c7ac48c81f1195623e1628324b10f0b84c43588d835e4eb2c45c5f109ed62260ec8946b10f0b941ab4e698322064c73458858ef25bd2c41d14d064962061468264b0ff12c4279587da3421f7c3dc8596887b10f41945549896255229a3d1f3268d61ee3ec94b0b0f30e1ca6458779022107c1db587590924d4c43e888319b14f2e2278777279561ce0d4824eb0e315a4257586fa9720674a14586dac4239fa121c7792412020412184f6b0d719049f695ef0e322ed42a0879910d161a640797d6b0cf16d438c586583860f8a23cc05d08f1618e3cc883cb0c3521c29e847ab0bf17e425885948263135c098585d8b9e0962c2dc2c90c661552c2cc49f092e13cac2bc6430e3561563949670b0a71ca4350984cb0a317cc27b584f827a0202c26c811032e4b02bebc7292fad612e1648320b08f611c12c5849a76223b2c23c11304a960ee3bd9832b0731ddc26e8641307657bcc1c914cb08b5a2c8a658438d421cac36046bf8d421cac35f5841a8320232c1dc777307560fea268172b07b2c54046520f827a483ab38c19d2ce160ee26e86411f461a6caf780670fb20d5cc1cc2e510b61c6ac1bc69d0d3618343175633870e0614b199428b06b1ddcc19c5fd09ed027e16481d9013d60c624e849509e960be25885f7172560b60318474b057064c9a757a982f20774bd4534f901e4d3ac14c55d036e1652bcec1b12f39529625885eb294952ee0bf94bb28514aae2ea92aab04f0e1cb19577b8ac65dea80ec18502f24072b0bc1c92c2d609616494e6afbb030cbee5823877e4c62c10c1bd0b25582e0d5855d2edd527e0cc880f258108e60bc960b293d08de2ed8423046d04b60968238adb31d0cb6c581f84fe1942a4fc179293d60763de862eb02b289442645558986605205dc0bb01721552c0dc4411199244e0e185928a2f04cc4898516b0330dbc1ab56eb80c6137c23b957b04fe57429e2d3c52dd5605e2f7855713f50ac61c382b0b02b1a8437e56818a520764b4053c5801e004c0f981a72789604e3cc85430b9960462a79554b01f0b44c06c6a727b1602e26f847717c619140fe81f92ed34decbb4580992ce27a2c03c8a305e560160f995b4b0072cc419d87c10b25600613982a2afff100422957fd88020bba993c17b02560cbc99357fb8d423b72bf0c17b2fc22464be057f982563e2abfbc6a10992243abfac6a10992259abf9c8c308ad5fc640a95549327101443545558aaa264a996c81f10564cb2bf7c5df20f15fb63529248afd7200c1cb57e9870e5c12bf3c1dd0aa216aabf2c64908f55f8e0bd97e1870e5d4abefd03b102a4052beec0c50425479e93680fd01ee0dcc8f357db8a525e5abc7d78f0c6611daa8bc5572a2d5f66320847aafaf1a8436053bd902a06549de57d590be201aa55c1ad29555f4e2db8606afa3153caf254e186a65382be7c2d1190d5f362ef9084af97000cb2c57c9807a12e4a3b80970a5f072c15f42cb838a024a093c03f0272030c07b410f8e9a5b6205bc2cb059a234a02ac0b700aa049c297810eaf8f1a94bab57c5835e05c2be1c11306ad5f060ee97b4af7f26844f6978eaf7b153cb2f57bb8bb24af2a8aca012a2a11dabdcc40705dd5e3e353978ea7870c240ec93c2af6f1544af257b582f64bbabd9c20d05d64b2aba2c4e3040e5d140b957b1a4da00b2bd7c2c92af55eb635282652f57549c36155558d421cb4aaa497d92fa2792bd4c4230bb608d2bd3d249136a4e0abd2c54f2d8e57944cd57a3ad8e4ec44cd57a1818e05cabcfc1b52f3b15742cb579b831a08e2bccc17b070e0ac498d9752af2f07742a885a8af2b149c4a8579392de234abc8c0c5035a03dab9ac5632e6957465f195d12af550f635382d128795e3e16886fcaf1b100c228578b80ae00f497195c325f95e260d98212af0f06b45c5578588460c2ab2ad6552ce926de0ca85d5270626dc9775783832208d2b61c55d2d8552b62ae94acaf0317847d4c41f04693d4e171932908060c9a48bc9171ea6062c0cc8fa89ea7245c7a98f5aaeff075cb9a81d2a9ef017ca7b577d8a9e061c2bc577b840e4574bbcc01b02e55dde22183e6aeeb125c25486e2a72f01849cb577385c64ca2bb8c06317c607e49cb576f83e605babb6c5010a3d4fd60f989cb0aba06ac423816f0036032cbb5839326324fd2bb5c2e303fa02aabaed57b05c60b7cbae9769a2fe01fa74cc5d10bba3a62bb3c44905360caabb2c13d26c15d8e15b976190761b7a82ac5d10bba4152bafd75d2af60b8c26f971d297d5d76abd82e317c6137c02b829908ee11d408f9162aeb70adcae35453896e514aa07c193281d5c262499708aeb31304babc551121d52e62a586a729713f9e2a7854b1fcd5d56271805729f15d4e2a881dd02bd5d4602b803f23395d3e2ec85e322795d3638f88490b555d2e2719749840e02b2ba3c1ab03e6211cba2c01b015951362b3944cae87015c98256758bb259d2ba0cfb501195cfe24482b2ae7b2674b3b573b8bb21304ad156c3810a4ba40d896c2ae73568c045573789c607fc9945735818a05cab99c3e103520e62b98c7910f2e18b2a0bd299282d5cbe03184df08ed5cb664b86ef193d5cae3038594ae53047c1ab572787c205941f35725896e20ec0e19260a727))) (q (ReplayFast.packedGroup 6 0x21741ab4dbba3e617b46dd879d10aa6242b8ad7152a7d636639596751d116356a0a8596b18b1844326587b848639c4860987b3187120c869587b848639c486096211ef661ec77458c1831e3baac3dc12b00c6137c39584c30d424a940c588f511e623bc4f6892d133a59d427597210b9e11dc31986450aaa1bec164884925960764118841321b243443bb987b119962fe4ce987791de5582b08c6252c21616e24f85968597010416553f7897206d4a72855d002605b40b8840927ed614e121980d88fe39c2c01c81530855f4673997d11ca55de61b99802a9f3138ca7c55238ac6081ca91575f896e6312baec1dd24ba1544c6a46c5831a0cbc40886c4a9230e14a4857558bb21baa743d6c71d0d5d461c28172ac3f539ca6482c9070a5de405951e5ac3e4792b90c5e30e6a13aab5ad14d2e415a5605c838711aa250cb8255f191b65fa2ad7c563040e05b2a82cc632d7a2feaa61c385040e5cd2a5fcc172d7a2fd29dbc0c52f894ed62a7817d269d4cbe40a90aaa4cb5ef472951e5848639c2761c4b9010a53942ae81b524c925f615a81b32e1d1b16c3b897d0d8931c63e0833e93c71de4ae2441988324ed2121c2431d86435a190c54f091a597a121c32104865d7c85946eb8aa207740bc84cd0472022c00588ed11de2654bac899d0b561bacb3a4321848600fcbaf80571d860c84b4c920909b2467416482df05c652fca828651298653dc4f1863518e1278e264845f1fae5ad48724321abe2090cba890d28487015c4f1976b048600f4b4a832100ed090e02b89e32ed6090cb4c920905be07e4ad74f5b8b3a1bea121cf7b265e3ba402b89e328ca090cabd80ab03b207cc85b93a11f99090e164803b13c6090c8f28f5aa65f57c499751e580ae5dac9db801328ca3b0c0f980ab05be45fc8f2807eae772f8cb8bc1d927415ad62a8980cab97162cb8454db8dae165299fd5cb13394796189831523c94cbe12190d293c7278c01e8057267e570cc6c49e3a65e13644f1953721a952ee2f184eaa7a301dc1a69716a65f4cbc774969b31be55ea997d0c104864cbc777847d1dc94cbe86084c30486015c9e891db09c64cbc398847d1eee4084a5d90b6a65f015c05581d923b6138c7c0902b265e43940c592a50e4a17649d088f31fae24b41028203046a2fb4a6d53d185924f4423e8f77317e4082ad3c66d0cf60992a5dd73b25494f467778f81317e40aa997ceef1f0240ac87292a50bb2568a4f1c2431dd2434c81289e31ef534b66a78d1104be34b28c7cb0f04be2c9284ac799107d278e30e98c2864345fc16f96b484870a749978242822f045c2a242439dd2278cb4d824306423deca32805721a23d6c16480ab03b24e847e84f5ba31e3f42190c44300ae5dac0f995a730e5090e4f180572ed63d6c35c969b053a4f44121917f05be0b14190424380ae090cbaa975d28ca0a7403b80131ef61cac35090d930a6527c84a908f2126117cc0294bb1f815d567bc909f30a643329e8c29d089e1ddc9e849e393c63ba258ac97d30ed278ec608f7b053a5a6c7ad807f0e561a84c2d98e509c65d5497e837306222c540c58c63188e097c4f158e5a04a4a94477899d31a359d4868585ba04a1cac350818b254a278c47a861913da616a58ac05709c65d2c97e8fa5059205fc58a58b58c0e389ac2dc29d00fe1cacc5a985b0d2d3d6ec688f5b21a9638e1c396938d4e5a4c9994f5b80ae5dac7ad82df22fe02027adc76d053a3d6ac68d8d121a963861978266b1a33ba4b4d98d131bf0b2441c808cb18363048605721856e5c82b4dc03900763a9a165c2b505955a561498299007a015cbb59695282e0c34b4d58dda636056a192c2b50649636e0e885eb042553de27194f6b1b300f402b80ad0926025c186807aa67f015c99f80aa9eb73d6c04058d788d2125425386e32e461b82c6ac91b137e16aac69d8bd03ae05b2c68c29d0eda62d403f549b8592526ac67d6bd00fd3b86770817b1d95633637186df0d5e18b2c5bc17f1f895c9eb9381cead6362dcb589398b0e707ccc39518f82fe463a7adc057015609041944f559eaa06140ce8f5aae3b212c66e54c1ae3a5302c65d507151e1b7ac64c11304250c8602b80ab04820c828f2d80503e602b412b849f0bfe63240b987910ff6508c8f288c6b19305cc0b681a90725631e3cd864cb18b20ecc1458c38d421c9c0c589e2b1835a6416f84d92a6e48247619751053a1de403f84f7022662549bc9837305a1e542db8540b17f20e4952518f812220e68c7949a904f209c41c58bd82e605b41de83c506555d3e2ef974eb1771e4c35b5019a032427ac5cd5a3011962de24f849327324bac2ca4b15962a024268dcd1d19f6167c68d58b580ae02ac194811306f20522c59c17303a962c66118c1b110230a2c57c7c30a3e1e6c316501d82be123c1594fc9a03a3f240c88faeb15b48043cd8522aa1b54340b8565987ae03ea8a5c1db22965962c55c3bd02e5521602e9484b1530d541a68148b14f097c63158a58196148a06ed59104fa0d5a036c261000e01b406e58a3a5922a2412c4e998f6a2102748ce991d22175c74a5019a156178c2eb9018b143204c986589f856e45aac4ec4a90b2d626e1ff8328a9bb13dc25885f7234e53749bc536d8bd64db2aadd54f2ab5576605a95d8b1330e1440483e4ab7b13442a881eb2b79) (q (ReplayFast.packedGroup 6 0x1d4a4c3c88d0742109c4c38b6eb2a31fb440c95f5abea0e2aa12c7970f32151c1aa8652a6b30dc4547525584e665427d9c3871f65476638a91d89bb30dc41ab4dd78806091410b442f881e5092215c42f068210aa6b8cd6f214e203c8504d6f90224d62594c7a7248a538a585c42724aa538a576cb2915da0bf45854d6d9ada375c6b785a51bc135b66ec8d6d0b3a35c26ecc59f0b423762cbfc34d06aa0532cbed4832a5e59d2cbdc289051639aaa4bc1dd292d518625b9460b267135cc995761856e5d8202ac1e100a95eee10d97baa0ab177c82a44ff8a9613fa87dc4d121f556162f79584b25f0decc975937896a5bcaa6cc0c529b1594e2589652b13f12ecc9b554989aa5522c0bc771313d08061009816b2bb003ca724ad986d62b62a57c11f32b9046e08d94aeb2f300ec468535d8aae4d72a53c087294d1c062668700a9bf12a4a6f555f8ffa12ba6fdcdfb1472389aa75c4d32d4612d401e84f30d0e5ada7afd4eb1ebe23b4aaf597783e62f8aac2c5572b0965d62f99916b2e7133c8c0890f0012520acb8d3ef28b165be27280af2b16505aa4bd25d0bb205dc09594968aab1cac2aa596d8be2428aa8ac05d2a2965ae4ca96c0afef117cbfb52d189c24b42c41c2c923c61c7a8c3c001230d4aee02b92bb28c5452e4ce914b13355ec631197b0924f191ca0441ef924e07ba33fc2c90cfd3d4e9d4805f05ce1d847a99882b2d326742b69666a89f4ea4031944eaa974ea4057954ab2cf1e6c31458f98e6663e2cb2cbb505d9658e320947332c31c645da9368abbf1a84aef57858e925e12a74c4d70ebe560a063c4d129d1019603280c708ea047c423541588e657bca0a595f89b25d1acaec5b72829656e3ba9832b2b3203c99753ef80264fba94cc3712531655e1808c46b2ab04f40dd824ea38706648e193bea0df41bc87690f50e9241aa837d95520d21cec83759558e861cfc87859538e1e103c433521f8f7a487c3174e3f8026006c03d4e3bb23e0bba70dd6ff1c3638ec71f99529c3721e444088731c3538fe449887d1c7d654e43c88711c2d38fe4448e3eb2a31034b94594f86260ddcbff594d8c3a43526f1cde30cca379218ac3153001652e25d98fcb2930b3ca8c967ea91b063ca4659478aba06c42c847118e2209fcc6257c58ace5f12a30c82f28c160f6167983cb28b5dfcac953ff8ac6021c23293feb2870aec9a05941af6a24ac494914b923646048a5593fa56a0c22c9ec1b3135164ee0e291f4b2735d2c103974500c25ee4994565389aa594ab09c2070b914ee62fa93b8a9eb157c2b084a909c221643ab96130dc21c6441494f4a77b177c3a296c7133a4bdc29393bcb26f0aec4189612af2b5b7c47a88f30b9626e49f5848f30555b6616793eb2f2a5b62c9acbe32b7e16dcb1e59338eb213d2c98c739098613aa3c5c4b70f15184e13d86130c9d64be45f868b0fb964b633c94e2b24b0dec3db88c10fbd3b7e34287db0fc61e4c1a6864c9d631a2c8eb4e2bae121c7a70ecd5f1ab621ec6a24e119c22387470688811c55387643f88971c393846449889110f2384208ac113022a02b2752cedf1d4a060c7585117b24a448c2e89116b25721f4c94c8711981649ec3a8cdcb24b174c2eb9110b24744ac88985dd22355026357861681cf04640b180e72811581e12e960706ad648626c9712a53b155ca02929d1311647e8ed840d0159647625b882f2c25646e0dc9476aee3137cbb85919830e022ac8bc4b51eb11426284811b0199645626c84f4b2271ee43ef591198b2313c17f8c4892932524159590f880a055e1ff8806800b23bc046800502ad252e084894ab21b12748ed590ba8762672c84c4c525d9641e270931cb14f311cc538c6e922720ec4895905897647e2c81c1bf2cb9640635684b72ac563fe1518076b1fb069ca3b58fb81720582adbc2b72b6d63e68d182d131ef24fc18358f58a8258f24aec9d912b963ce1608c72a54326744cd88ef23024a82c78c2cf190d63be03a8073005963b696c810eb1d718b436e58e985120992c73c74b258d5466a8c8302b1cb011cb3f58e196b20e745b658df807a025ac6cc03d2a99634602993f0b17f0a24623587b8512313abcbd17929cd5d4e6488ca1074a3302a87d519269126c647695608dd700ecc7046bba5ee13142ef817d0a9e5b1c4b386bb0af114cea8788ec84735d2c0e640bf896e51ca05ec55103ba176426080310dd608e40bc800b017e02f49d588ed11e623bc8be89952eae24b44ce97532f2e16ac3f982352cea0fac440884d08fe28ac4d88532b0db0b9c27286ad0eb61c72ba2c5632e892df61ce8b7d13a160b615d8bbeafa302e4a4a545b896e516c41a86dead77018c26f8465010a60b423b926d0c8a5aeabd8c62528a536ee8f28dbb048661b26ddcdbb2182090cbd1d8c31ce15c5603184df08ca0214b8a574189063bbab8ad82d08b65ec2747c48321b93a1e0be97a29b7761ec8608dbb1dd139a600495e49b77090cba097151b763a1c4ce899b11de39a4970808d000a5f42734ce69011d3a1e39584c31d0d36eeb8a98bf00c6137c26182432e4236ec74757158e56130cb8a90cf317e018c26f84c32e4243646ddd82d08ee1ddc29e85370c7e19146dd5741ae8262fc12198d8ae8300c4395974131a15f16062838f2f895d2603184df2e91624646788cb0fb2) (ReplayFast.packedGroup 6 0x45543778c968f132a3c1a6834b236e13ca3c3c6e922a911c6421886f195629fc2258c990f822a3c422834d069646dc3fb444b86ce112a1acc1ed06ce27ac165804129a6210c3bd886f096a5b4c90582f9019e4d641ac8cab089632621acc2cb26b207b41b389eb0082534c421886f096a5b4c90582f9019e0d6432a866b240e329c64a844b8f4e2df21acc2cb26b201048b9830d03da27aca6988430ef621bc25a96d324160be427380cf08960d9c1ac83f316520e7465886f318f90fce63d86f3193d0d663a989f313e2282c95887cd29c61e1c63d958f193d07b64f582cb0082534c421877b10de45cc17c84e703da0c3418c935918fe32f46488359197e0fcca718a0f13ea1d4c3798cc30897228427b43f38caa19ac9038cb886b3210c16ec8b309ed07b64f582cb0082534c421877b096a5b4c905917309ce0b740f6835906d60d745478c9b116a324216ec84310de0be46278c59189a228c18788b518be312462d83f70fe21bcc21686550cd6481c62a41ed93d60b2c02094d310861dec43784b52da6482c04a82f92d92139c04181ed197a328419482dd197e19e41f98a07141e4ac44fa844b0ea6228420786e9322e509a225ccbd14c621bc2738cc3119a0fdc3f885f1085a1bbc65d94c5157a048465a85a5186a084420680a92fba00b2090d26d005a11c4090854487e719e4c9687cd19221e940798cb285bb32f4421886f096a139c44e88b31986645c27a8cb72476135c26c84d30f2e08448aa8c351976294433186ef05b907b64f582cb0082534c421877b10de12d4b69920b22e65b24451830f11762a4c45a844b322e13d426b84d9042207b46758c4119e6322466c86f30b423d3c7ff81db20a507b6c8b84b52da65b2427a84d9042207b463e8c87185e320463d8c8d14a22894c9641ed85f2139c0f68cb11956323c379867916de64b20f6c26b322e12d4b6996c909ea136410882f909ce0fcc0f68cd7187e33bc5288a2b141636f4b148c0723ee33220f6c3f304d619e40f687f10c771bcc216c84d05bb1d4c4fa8a2c83db19e46228c9f325a281c5078963127a04040828291181a077e035814c81cb01048b989eb2d92077c67881ed0ef233b416e80e510de22443c48cda85bb0d9c1b58cc106323172072c1ed0ef233b425a96f50caa077c6788041012a5b4c8b982cb05f25b242738905140e283c4fa87530dd20394660830f0632322c62e82dd0c761bcc1358caf19ce33d41f9840512c604044a58c43023a04344369425199d039617c84e703da19543bc8ced008212d404a81df19e2241450789f50ea6284c91a893d140e45cc16580e519ce1bc43778c8b19ea0c348f18c5d195e09b44e883eb12c60a4464e842d02525712072c2f909ce07b432a877919da010425a809503be33c44828a0f13ea1d4c3748a13246a5bd4b69917305962534645830d22aa0b743c98caf13a20fac64e8427085a03ac19c8c0b0696088c072494d88261ba467682f905921bcc1948cf5052a0a6c8f18653195e1e4c4e89990920b1f34a7187a5193a03cc665463b84de1bc431d4789823a180a31dc75313e6275c50586370f121f32072c0e518850fe6855838720010b761c88407313507b60ef8cf1008212d4b6991732d9264dcaca8ced09e6135426c84d30422310c0f68c5d05ba09a4136865119cd0b760209173096a02540ef8cf1326e565467684f309aa136426996d32d92084462181ed1bb231720f6c67705f2139c18683190556322c6608ce707f20d9c449826f0de207b20efc041096a45cc16594d30a623274c9b81df1f66317418d830d23de33b42798c8b19c6134c33682ab19ce079637890ee83bf0b2c2988c9d008212d4b69917313d60be4b6484e70caa1de4b7a8ced09e613dc26a84d90422310c0ef8ce30d1e1a0462e8ce706ba09b40f28c8b061e33041f7860310de229c67a86ef03db1d4c31d89f308da241466781010a89079616499250651077e26c84d50422310c3bc8ced05f2097c62e830d06321a246458cc119ce0fb41ad826f0de228bc4ed894d12d60b740f281df03da3eaaae2c0eb1815565602091730622322c25a80950636317413587791bb3534c17c8dd9193a3ece12f814f19c5376607980eb1996302c3d29594823b1354ae240e5896a5b4c020839b072232bc54380952d92020ccc98cc1073a32740728531023a33c4109820f332a581c03080a91f6637641944fb399821dec3b38fb33256225467a962519b5581e26a9173096a020c01691db04f20c4412e99170c2a16cc257411d869e0d5408e83390f26581acc9d17305f20e6c041831d061e0c646458c5d04d60fcc4a5811d332645bc10899978be2645a4a5cced0426083cc8b809d0be216e42db8a3517be33d4667835918161bcc4a559958b360e6c1ce841f193a03cc07585311996302c678822f163e336c50385b925622af467a5993950e0e6c1a78355023a1154b038cc10f260e74cc8c339193923a60e288e8b31f0d441a582a0b30725244f25527aa4e4652948c8230d9220d4948598189aa17cc0ff94f7265213d4cc099830a85663638f871904fe193acc5c1f325c966262948f5f899e064c7af5987896a3a72c99c4b33265661602980fe8a0b1414281817091d312ec15d88e8b3071e642af99530b9166062e285c70ac2654a31dc7530c76275c4f94b6fabee))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c6f1865b0ce237a2153c373054e01cc32784651a6d28b61b985312a0e28b4af34d37a98a367a516c31d145a379433e8d84945b19d46234359ad7a03bc07583732a0e14c40718b3108962a4c19c87931d2a322c7568359063a0d447a88a2d1a6e19643398d869a6f37c469183a71b8928b618e8a2d049a608422790ab0c3a429c3b9909f1a6e17748504d379b0619cc6ee4a2dac761dc45164d339aae19746894d2f9a5e34cc43d8d369ea30d6418e8c6e9e9754340b54ead84f63d2a74ac351092a1294253859702e23a5418f831917da1b748fa8f51164a28b47568a409ea31194126983121f13a56015801f1d2a0a0c18b83589d2b007c232865504fe192c74a876700f643e274ac4a7092a1b7474a4f4f8ce619ac5814f4d960a2f743378bcc9d2b47d4c47444b86e60ffc74a833886b30d648a98e33089638c27a5c2811b3d35062ba8573198934fe40a8d249a0b367c25293ad1fd133f667e8d051a7e16946a54d058b42167c6a04cfd99fe33f42ce8d049e830184b1642df80c20b7c0554f1581c603bc5988d9f2dda299c5208f138ae2428274ac791072537666de8c1f0ade30726decc27199615c466d4d1d9a3a34942b78d189b3f03bc99c4c8b84ea322a6bec7f125620b44ac74d7580fe4fbc9c0997099d31c3c1774713895217349458713081e17c44334ce5901e4c32671c4d92b0533868c1948299771dbc8534cb9976a5592650c7db23ae1ed436e4c9f89b246ea64dd53f03264cea64bc4c52792578a35dc4c503b65254050800b11f646044cd86ba992b078c0634c9189ca015c057807900f6647c08a96e4991b0e6c40c4c8b84e200b2644c5850a412146379887907f61f345128850990b1ff4432473189861cc4b6342f584e60bd2640c08509ca46f2606c85d081a17222a2cbe3015a017c2a24a819e823e9c5408f1296fb0decc3e4a4b8b160f5442149f78f4e538ca6a8a08897b00d403843f38c3a437208ed1b130f10396b64804129a60b2c4f580e514962df425e8811102a27dc1f99173096a0e1ca64894322e2303408e877b0ef20c6c886913f2d6e18744828e94981b30348858c8909a62dba1f9c0411496039425e881513d632044fb96c929a60b2c5be8811190a1dec3b38f4b2282076c26583f2990327dc52580e5097a205440896c90082534c16589eb16fa090c6408c850ef61de474a8481227d32166428c0d22353226606913c990b665c8914c819496039425e8815102201044f591731902320e25a91aa99031dec188957b221930361c397e3263653224fbca4b01ca12f440a89eb096a5b4c7f444bd8082534c25a96d31fde0104a6989eb096a5b4c04a817501ca292cb6482cb22e62df425e89f7181a447a63dd1790559312635394d0981b0e1c25a88130a9e31240af892111b65c1460684f2989312d40ec81db18924ca418884f298933d343c48f50981b1dec3b3914693ef292c02094d313d612d4b69809502ea0394b6482cb16fa12f4bf1891b137e248446d855103ba0e1c6b8911f226a17544fb82b3109212242d549f78ef65c1415682b322660b2434f871e897b136426a84bd181a27dc0ed8f4c981b3ff40f18f14897b134c26c84d7097a30347f090031e2a0fce35383f2981b136426a84d7070e27dc89d91431e9a4f0498d917693ef0e1c26b97e31242236c4fb4b7dafbe41025b7c77b09e5292e1659090945b187485349f3a1aa18744f8d09713b70e1c7eb496b8c3a434a4adc60f04b925362db94bc92971e6c3cb8568920b00d4c4047898ef6665a3a9c3871f4918ee2f085db223518566bd8d750de635f2238c02b04ba1e6c3cb861530e1112e3318da085571194155442f83c6076c7fd43f385b663421acc35907e6367c32c8da687e719cc3338e2e86b319e432f866b1b390aae26984ae83db256c5b540e5896a5b4c020917313d60b2ca6982f92d92033c04180e51086482c437877b03da0d641f988450fea0aac53f8ceb19de1fdc45984d509b2335c6558211187e168429890a3073a3262155c2f9108621bc1f988450ef6112c18682aa87e71ef43da8753195a338416ec35b08e10aae42187970fea0aac16e83f308ca134c3fb42dd8fea1f943cb890510de139c217863b15161fdc26982dc885f1fd43f2879709ce295464687f7085e134c3c4490587d60fb463e42dd90de139c3c4842f05ba33ca3c4c7890c7632242168c848f1333cc674842d8d1249e21f9c84310de19549039279085a195c6548c8507e633a2216cca7190633941f9c9d12566292a155c7f50fca4d64421886f09ce31ec52c83f3193e0fb4ac787f7085a28ac26b84d30caa275c1559207192e28bc64a444b8826210c3bd82f90652112c3a9884505ba2a0c64d87f7151e0d341a591b68ea71ed43e08c9a88e327441ce922d16d5112e1ad82c9108621bc22589d1073a2614853895b16d6539c35291cb2d4d112e16e8cac885f1bbc216435983da104c4f582cb0082534c421877b10de12d4b69920b05f2033c0418359065210bc2258c4d04be329c3de88450f2e18ba217c0cf241611c41b3842f07d60fc46478cb10f821fd4422442f908621bc27387891896296433c8905108a1e543cf87930f9a283c4fa87530dd21adc21784f5095e17c42b4442f8dd21354269842f22aa5cb2482ca5909ce1e5c3f287f50fee327c26b84d3085a) (q (ReplayFast.packedGroup 6 0x448a512c59b022e33f20f3ca85089a298425198191f563794153844b049a34fc22b886f118230541b98b3107d2541c69581e71aaa34e46a78d5117e2367451241e79a6a308a0f0c26b06d62cb450392b112c627f4abc81e103ce0b447d04d3586e60fa4a838d2b18522fc45158a0b0dce3092695cd351aca34ac6a98d5d1ac21fc4379884d1456282c3734c3790f630da6bec4a3150a11345308c129a33309c61488711849341e6928d191a4e345c68a8d231a0e1eac4388d7d140e2cb26cec7a50f563582512ca250f9529861238a60889b36742268ec1049a27acbbc4ec1889a27aca884eaf86d658a2226c373151e128c6f282a7089a115c1238b31183a115c123824d184e51b460f856f2246358e44388751ac51136542844d01d63abcad282a701de0afc0494de9a13e399423f908e9a07352468185a11ac9344e6f48d129d7f3084612867318213abe1b9844d029103ae07581d0999b31d43388c6e950b0dcc6668247150936162ea85d1200d357e32a864f145934fe12697f2981f307c60785a1185133362259819080634fa61bc7cb0d33289455e44a3b032100c225837302ea128c12686991716052234ccb3109460a9c1268457117605d4666849906e637947d588c30d3230da666c37316620a9c6f28fab0946093422b88c3117630dc0ba98191b0a541c6de8d5f199936f625d86dc9b0b0dcc59882a71bca3eac251824d08ae230c45d8c371b0a0a9c35c82be9abf12e4a3b9636986f05d459a84391a821c7c61b9507286d3506249985a986f0b0c61b8d5f1b7a3afc6a08eaf03223e8275fcebf03223ec26dec17b030a3b046a08ece9abf41746a08fcb203e05e47714d418e5a0b446da4c379abe429a251c44b3032100c0ba8c371716128c59883450b2630e2666cccd214e06540c48fae99a35eec81d4ccda14e412c0bd8ff89873333461c902702f63f4a666d0931f8205f48084c39832a06247d24c37aa22128e25196bc8f2705d46a08dbc8947112c6f29819080610ec3c9946d02ea2e2c5988c390946171cb778c45199a30dc6688eb9246e1e643fb84db0a853ae60ba8caf1b7a054c7f44cd18ae633441d38cad1a6f221c8914cd18ae642ac7e2888702a632b2666c5c728da329466c8cdd199a17242b0923719b60e9c69b4ccd86e6136c7709638988b124c24b85c8987305d45c58c3921463344ad296c910863d2c65283a719b530e62cf914f0f2a1e644208c39194a331461d8cdb02a615d41d38fc4987330dc2d08cb119ea054c1d38fc2986f30dc6208c450ae221ec891459f999a167c622859d1871334675c90a28f2705d459883730f25167e2cf85a119a13eae20098189ea30bb4a4c82ee9e9f090420182129e9b100413e98189e97445cc914dc584823712770c79506713b364388d4a9d77019c26e97e49d4b01240164dad81d65af26c3c77b09e936160ba809301de5af26afcfc91b0d355e6c28d571eaa0664c5b4d579b0a3a9269fcb8b2d791e4e54785928d3347d4b5e434586e62a3a153c373067242441a287bb0f8a1e4cb5e80ef063a03ac04980e30f221e5418f844b06e6304c6ab98191a7e2cd4153824d0482113c3b086990c8a219cb1c85c71ada3ae269fcb8b02e209046d68dc4854f0d143c996bd054e03ac18e8d3f1825356e8498edb1a7706647b74793ad7a1f1459887bb0f821e4c1a2831f063a0a9c225837301de03aca5689eb0b260934461963b06a2304c71b87610d32194cb5b814c88731264c4e4345854e112c598837327be1e7c3e087bb0f8a5af406780eb087215aca568593049a27ac75d8ecd1ab634ec6ae834524d228243e5886f10e258ec2028d5e9d9b3b3418c8c129d9b15ac0678c11183a30946138ad924d60d1275dc593049a38dc34e829d029910e69ef87c52d7a03ac3dd82a71d7613dc21c84372b563a5475ed7a3218d3a568a6869c9a7f44747f68189214910e675d96bd01d603bc9ef87c50f761f04153844b06e634fc21c8e2f9d2a053269fcbdf2c762e2c2028d3f06321a747178e1d21e134fe20286df012634fa75dd3df0f8a5af407780eb0f761f042258ebb0d3a0c648a686df0126101421c8d3f9aae34fa75dc24d2d7a0dcc75d80e5029a093474a84390c113aee153824d0b9e104c09290dd212e3bbc815819d2676287274acbed2925333666e8ccd0b4a30ea71bce371dc23aea71bce371f8e06447d64e37830a05e480d4e339fae425c0c28eee9a7f210c69f8e331adf35bc84d90a69c6735746b088791ac934fe42190ab21c634fc87a4e1d9c3a38cc44588731a9538ce6b088911a9138be717901b1f8e05f48564e2f9c5e3eb40c490489c6339dc85c847f218d38be0ca817b1fed36b624f93969b4f36b4af986650cfa369a6f8c6e32eea51726e2c4031b8937a6332867d1a1d143628688070f39379620298189bc7100413f98189b5b57cc71b86691b5937167a5820e9aaf100c21b8b8b1669344e68986691aad36a6126814c9b4318647a78f4c9b3b03ac8ad4d879d7a05ec7664d859b0a361c75081891d55361e0c092709b0b065c7aa4359832e3df2153c04906b20a9a69bc871215528b6516865b0cea19c46d44a2d945a19943348da0945b367433e8e308cc328b43308e2f0cee38c2330c6650cc238ca516c65b0cda19c471b42a786e60ce43c985312a0e5af432a8a2d0632) (ReplayFast.packedGroup 6 0xf2c521886f115e345c6918d251a4e1e843f683f71582281c958884d17e21bbc68a8de31a3d2b0669186770f950cd6c0c8281066a052230ac1e7079e0e6c1fb87f112ea55fc55e884d02a2166c7a786151af6378c3778d788c5319f45964117849a0dcc0a481e7086a29943e2837301de038c08b80831a0a2ba46d441179a0e079c45788c3086a093407883cb079a0f3c1b984390bda0534ae381e7079e0f345608d410872038c0778a650f8a0dcc5749119022e18a2665d6ef1995341e0f380e301de0f2c1e683b906e6093477d833b156a304a682c8e90c5d340e2cd91fd1ad933362008f4d2b21332e23484951be218ba662c6ad1c55328e6378ec531823a9a48bc91719463adc75581771d9132c627182a6995b3acc77581831d4d2996ab58a64920f46044834ca98d4a5b62652cca524ce3d72652c17d031e3d5a4d7d0f91c610cee5c593b71b8a26bc24f84a50675328e651923f1d45328e0c7817d1d4131f601e809298df31bc7be818b204d31be0c981991eb929960f383cf079a0f2c5328c77182615d46344a73880610040554a6594e6290c0f383cb07720f3c1cd8373049a333463a8c6f18ee31a43d18a6510e2221463c8c7323fe4a4c635831f09f6311c289836b24d228243e84a6594ca31d2539ca4303ce0f2c1e683b9079e0e6c5768ccd18ea31bc63b8c6d110e29965398a650dcd310e30d88e494871eec0f3837314861f7c223843502920534c0c829729252dce25a809a95db34745b98aed1bbd2dce2ba85731b992d8e63b8c75089a34dc6364221a07631b4609822118592bb62b88dd294e731dc6328c750f422dca513ca2714e62bb219ac1e7066a038c07783cb07720f3c6f1981904f62d8c2568807250a3ab4619caed144d12b625696ae96c712ac252802c83c3318463b8c75185a31e462387a110e20782286c40316c6083a08bc1e7066a038c07783b9079e0dcc5749515022e1432607c4031bae2d8e1218458966340ac0c58f8095d311a4c0c938b04b600b2560c49b0956165a40bc817154b0934a3c481783ce0f341e7956b0b251e4e683908a8bd309746cf40f186e603c40a444a39e123fb40be81871d950cee030833a889b1e4c6ec433b86a20cea225d0471e0e05e47fa4341892a129c372433b810a56448ed42759e96167c13a8c1e854f018405642758f26446a138c49b092a322a0f3c2a706e6079c1a88451049a0904123833b068a5af4598859304e209d406780ef01c614c41a087931d4a12548fa80251df634140c28f148683012464596ef157e2a945688ac3158236742b7810d2c390cee1b98a8f0a620dcc15381e706a21144123824d1662164c225833b068232bc2258cad089a112c6268373054e079c1a88451049a112c652844b054e0dcc0f3835108a6114410d82410aea30cc3d5886f1d5e281c5048a1113a626f44e485e90bce168483c8373054e079c1a8845310de09a42258cb1115a32ac33c874505fa1ce440b8c7d0f1a378c31b8ca886830cec1b982a703ce0d44228844d08a621bc12084a30aea1eac1d387ed150a287c50c8a0b12da25d41a082a706e6079c1a88451048231024bac3f525710d06757962906820e2c0a98c2a89470dcc15381e706a211441208c43089a112c153837303ce0d442288241048e093459885932d7a2e2c75c433b9662332c1b982a703ce0d442288247049a2cc42c98cc5089a0dcc15381e706a2114c4378451048e09042258b310ae6128c6bb8e0907ea054c1d387ed07163f144ba8b8b14460cec3cf8a84894711342b98373054e079c1a8845310de1144120844b16621e84251836b181e19cc3338b6315d22a125b1cb3106e62d945b18e051c0e1f14756833a983b16841fe89fc981f21bc2b987a1165a28244de8ca3150b0e9c5b944a39ace36441fa8153074e1fb4afa8b72889b0dcc15381e706a211441238b31183a0dcc15381e706a21144123824d1662128c40485930a621134229886f0482086c2258d9d150a22b460f8c250ade1f2c5048a11137a27242f48c1918461fb440b874520f12a1660f8c251012367460744a38a62113415381e70896128a530c7a5186d128e1b9835108a209042298247049a2cc461388a3183e340c695444d8caa290c9f08373054e079c1a88451048e3afa0f3c1e70caa290c0f382a7089a19541b982a2889b079c542844d14c2128c9f08ebe9a0334046998d509a03340468686591a1d340633386731a991ebe24e96c483cf0dcc0f387c11a021ebc542844d14c2128c5988d03983a1e946124d01916a1f7a67ecc451eb102ae02b80aa92171bccac747af854e079c48587af150a113453084a33032100c6f2844b183e303e6078cfd1831242e12688bb08ad1ebe2518a85089a298461241e79662112c6f298190806128c542844d14c20dcca8381e70a621ebc6988d011aaa34e46a88d430b42367461b47af8a62079c542844d14c2128cc0c84031bca112c59887af121634bc6818d359ac63b346a347af8f461ebc69e4d2b9832303c6128cfd986e30a2485c5311bca11346be81e7054e33f4485813d058e115c462876921a5340e6818d6492172a142268a611662079c2c984a330320dcc092832d029210ec4854d039a06352461b8d6092173fcc7828f97224602e401b890b277d33f6542844d14c22cc42c984a330320dcc0a6843b1bb2))) (q (ReplayFast.packedGroup 6 0x5f0a619c7b92951303e1ed9236973f01241e583552d7a4cac98749618f7625825b1c1651e3d2cb63dd837506790e561e4839495db321493786e295d3130c39a960895b30a74b5b4ac18396597214bc29700b60164bb4429780f201ec14b917e954b2024a064a658b0a147a521c6a709922662512c2b9283925c6076814492b717cc7ac493f90b248ea49ec6352d71205e32f8a7e8fdf09140564793a2ee45e4a0f469b8072023447a88db22ed18562b697f68c1f6094abd45e985de4ca22c9c4c92a0114362d995be89474b6c8ba91968937014cb67444b8dae21c45c84431898627744cb89e512aa460416a90fb235e029418496dd07e239a42d18a370fde59821f4c4c323020b5487d91af014a0c24b6e87e707e239a42d18a372cc10f3622f9554860b24fc18243b980a6132c16a96ce867745e4b0d4283859e0c1c4a8894f11de46c48c08282866b0b3c9634283a30e023213dcc5b18ae196462a427588be132ccc24221837e0afa0f3c5272425078664e839d195d053616797972841045e2e08411023e21a43cc854681e317742f0902280eb1c74433404980920dcc03a814c81df336466d887119b901d60f3844700ea01240788a4307960f341e7966f16c501d640b804994ca0dcc024813d244901ce8068d85201501260f38073086a29943e283cb079e0dcc0718049271601d2071c469094e18b431787690c5101d65328373244a038c07781e7079a0ee419d837314ca489407180ef005a183cab580f103ce01ccb0b83cb079a0ee41e785e904f201d405591db09c63d3a03acdc5089a0882039ca650f8a045c31681e707720f2c532837300ea09c408b83cd244a185407180ef2ad601cc0788a43079e1e6c23487970c1a183c19d850d03c210142188ea500ba58e42e382751a2628943c941e1b0324e2c141411786e6079c1dc83cd14ca4894071807501de290c0398271022e116419d840307d24a4c32a83cf0796078213ac59315da340c2254269900e4a1208bc431066901d61b98a65244a038c077956b00e603c452187c503ce0f2c1e683b9079e01d421881170d366064665938b04f600b4256849b0dc624f208bc1e707720f341b98a65244a038c1e783cb0f8a290c07880732ad603bc03a87c50c5a10c40248ae880eb164c22c8351080610142008b8b186601d430a811700ba48bc6d384a31c3a113489f411786a22e7a03ac3510d3618343178cc52d6e4de2039ca650f8a079c1e583cf06e629a403a807315b255ac56080e3022e09a4341829d08b209d431786e312b612b213ac40303ce0f341e780f12ad6164c6f284f70f3637242e3827484d363340a7411795822b640398075181d03c653287c503ce0f2c1e683cf06e60934078811704d229a407780e3158225c4552807315b22cb4607c49b173f332c4ad802c965b165c304860309aa13ca56cc351052611624b8c97114ca09a453480e301de1f140f384ab094a322c317860f303263bc218998e92e3079c1e783cd07960934078837314ca045c1348ac1087225c40f383cf079a0f2c12680f106e6299408b8269158210e4b8484f30c112b0618f868d08b20d441514a858ac64eda513cce708da333a50ccd990aea36ba4b8c4b30c1124f6c1b814e8de721c462f4629892a1b8c31744398872571a30ac8e9029d0cd6717814884d3079c1e583cd04d2304a138c401062e1162134c1e707960f3c63b8a4303ce0f2c63a81e707960ee4632826903ce0f2c62387ed0f56079c1cd827112ea25c4505836b0cfa1f42138c1e707960e6c138833518f109c608b81e707960dcc1388c2c866b1fb43d588712afa287c505862884d3045c12680f11486079c1e583b907360dcc6c08dd11b7e0dac3f682691baa21c419a856b0c2a25d4abf8d6b02fa061c0c184031da23d8c16584588c2b25bc5148abd0b36180a134c24d01e2079c1dc83cb1b7e045c1cd83731bca47fc13882691b9635ac1fa8975021a5e4a19ac24d01e2079c1dc83cb1b7e1fb45218dd10f42045c1e6839b06e62a1450c896d12ea05240a68d6b01c6303c28692e11b890a463e2862e84e3101412685b9181e21a47a797c50289045e19a8117158209c42ba8b2d115e079c21a886f049a03c452183cb07720e6cc0c8269154a01ac6c08dd51ba236fc56c836b0cf21f9c3d083f7140e283c50492b1127a26f442682910e5a206219ac24d06e605341b981e7086a458c08b8ac104e215d412680f1198e079c1e683cb18fa299453480e301de0dcc21a8117158209c42ba8b2d0ad6230c12680f114861f141dc83cf30324dec665833b1916128c32f8b9e84e3079c1e7824d01e209c41e58dd284e3079c1e583b9079e371c45781e707960f3c6fa8b2d1582045c45788c303ce10d4437824d14ca0f2c1e6839b07ee1fc430a8a070de62134514896f2afe05f40c383353032289c534827301de038c38d827101363b3a513c1e7079e0f2c46188af086a1114513824d06e605240a681e701c603bc45788c3086a09340788a650f8a0f2c1e7837315d2332c6828ccd0e363b3a19ac8af1186079c21a8445049a0dcc8b183348de7290c0f383cf0de61bbc6838eaf1bfe378c71c4d0783ce0f3c1b98ce71bc6458c6c4461592da4ac430a4b2d9582045c46181e7049a03c41e583cf1b9e15d46f64ac19186079c1e583cd1a42079c1e783b9079a) (q (ReplayFast.packedGroup 6 0x5c00f802928f605cc0d281f103b208fc11e81f503ee07cc11d914d2872559419482c9055e12247fd832f076e31c4934cb5311062d7a933cb37165621e45975245a48a22044498beea48f491c440888d17e5491e5f3887717c12aee8b4977e95531294bbf8abb06322aa2922cb9510f22e32920d241172222145c65241912622345f5523f91262ef2917d0d9245b2a0c4428a86a45343645ba8885111a2dc45b0920786f634f28ffc4a5005205d40b89246a3ef1274a9b51f5a3ea22144468acb04962e328facad117d6092c4498b90a3cf1294014817523ce51ec84991ef830e3f028f3c4a5005205d40ce818528f63f4a51ad0d9094a2cdc5568b1910f25dfc51a837b165d475e0f1947ea37b132c70e4d89894e12546c88d88a36f14fc53551a58f86299a8c3c49508d2119c4139602a307199c5415175894a1274b7785cc8cdf19542349175160219bc33c8bc922962f528bcc495093a13ca8bac4690cbe198c32b8b0522962bfa8b1c65f0cc62c128adc725094e127438e8bd5061a454e33c8b00a2971edc316514784ee194a8a2ca790dde2a2a6cfc4a500522aec1d78d9f172103b62c380ed0a41450600f801700f544f65e58aff0cf22f3289acb19073a2c3a6d6cdad14b1446e24a8017012e0f4404a511994b229d412f8a48a22f177c71c510d94b20e7452f510b94c62a1c1d58a58a1f31274253875b08d2005c00f846500f649e487c4da7894e125415b8da6a1f31c7418698d6a00312943c89000a1eb0a140928076a12b11944d750538e961ce48a2504b837e573a823c495201b1274278500b803e005c7d28029027a51621d3cabb16c20e9c5c85007810e157405f50038f2a4252800c4b70f32208c9f94fff898e014c0f180a129124bba7fbc4b30ede3fda7fdce4d02b23c2a0f8c1f12f413fe62a093ff0a853fde2fe99149feb1d1c8414dc59b8a4a247be4ff39d4648bc38c4deb916a33326eed7a32181376e6ed8deb1bc221e46ee4df3a0da0b3c79b4deb90fe22446f94ddb9bd637bc43d8dda9fc3655c6394fcb86a2193c5da4da981f636a42984fc9899e4fa27e3c72d2a05338667092a49f8b1b5c45888429beb0df46fa4fb38fea1ed444e883e9f630ddc18f92929f5f21c43f3957c9f5b104c3928301322110c6396843130853eae3fd88449f4b0d2c1a6834f2b653e863e198ac9f2f2d244448b469b67222443e8db29ec7227c1794f598ac6138cb0945038a06147a7a9c40308024ca21f7c10507de258a7a7c401062611624fcc35f01aa1eb41d789f89e9b0c4c69f4f158d4a3612784c58b116e495a318c58d0c613c1e1be811131de052a1cac16508120e52771c3d926b13b861e28b629aeb00fc6ba4ed1848e4c3a228c37706321142767c3ed084d3b361b783cb08a13b2e93b86de9d931edcc974ec58aae1652760c92512e53afe25f805332913ae61448eb7808e1314b684eafaabe55b20d0c1a11b96068a756d37d01652aa65548ab304be2b12566cacd1dd123861bd87de8267560447081329d571e9c06a92452b013a961b783cb08a5012609b804894ef29dcbc64ea38e3209fc38f4ea1856a5a5a309c6130c9e11a40164e69814a45ec2d54e39898a452c2754e318d5a1d5438c451b8a3614749a64e2f87e6437a715c41b03225ba270ec2cf307a1a9400082af22f259fa704d94d1ddd381eb4c82732a59381624f849709e137fe2558c809beb09cc6574439907610e2699cfa327da003c8f34439ab8e34cc21c4df1898a62e26f6ce231c4a22247054b878bf62e1a6ecd4610ed237626f2d5a32ac1378e0468fb52bc5377e22393b89bb35844a984dd78eaa559a6eac9e92725374e8c086a1121e00248d74dd1896217e4adf42818ca248a4140916e9b9b0b3caf64dcb82fe3f426e4c75b2acd371e3cc8791100a4fca6e2c17f03323fa26dfc4b3234936be1a7834b042d0cc606d83309b53596407b44ab8ab212ac24f97b09b4f36443714d9fa8f6482a594c361165136763df851e9b33207441492849b23209441b92849b131d643714d85a6260c1a6c0c7f725d5345e25c809a99f733ec78f8d168b7b16f4b274d7d84de1be48a44d7b8806085a6bcc3ed1e4d35de20e83089adb4bdc4b395590af135ae4078c0a99c74b74671962b1acf003c18891da9acb158c0b64d638aa202e49f14d618ec20a749c682969abb1a8416d98410002355619d94e69aa7594c8514d51a32e27744f2918111ee46bc000808c9a9f1744b3d4d4d80ba01f26a4c2cf31cd348e1448d229a8f511c0f981a5093e49022ddc5070b7615a26a1c5bd17c535063f689749a7f0ddc13982a09a7b0f4422a4d39abd658ba66ac63519a934de26a855f095d3416259876b0c4a34143714d33895251f4a594d31b23e084a697c0670c9211da695c6352879349ec7b91a287731ce41dc4d258c825052691c72d2d99348616a874513ba27942e58431132e25544d090fb0612220cb334d1f896a469a68ec1110291345635293669a2713947a94d0f8d5a1d6cbad4d0d8e3e18443274d07ab8602b2682c8250f39340e35686010c12162627087572639145e6088c230602306a084c1090c0e17fc10d856b0a2d15f62c4857c99cf0d9c10f956e999f08a47934ccd86f61f72460c37b1182644a665c455146a0ffc0b74cc7845a15cc9739572998b1034a004caf881a) (ReplayFast.packedGroup 6 0xe40ce90c730de287456390e511ea5bdc46d81d322ee5d2c799489b8cde19ac93d8bd48ccf4364085814131ae1194234864b0c5a1b643db92891ff60c648058383076219bc5ee8bd30853199c58143b1a1de0b6c7994383968a2d1c4428b48828328d408590d9094e1274232875b17be05041c18ff31552369c944879123fa101422a96f721f226ba1c1c14102162f7c55d8465217228d484b849d094e1d6c86c84a5092a11a4012801f00521b84a2486dd0572437454788091dde0d748f38a1d11ea23b4479897b230226e4935930d065e43947c083830c9e0d4498c84290766276cba5817331123cca1c1d0d9094e12745da871d0e324c64187889b085222445c6414182162f7c55d8a35212e1274253875b21b21254234802508ca0d34327871d27221c641648f331b4e3fec55493730f821b8415c830f061a3bbc1c1835d23ce0ec450e832f14363e040a08e769ff7129c24a86e3061e4a226d3c4a7092a11a494287f531d52f7e253875b092a32823eec4a7092a489c3ee87b70db92aee24e84a70eb62aec319871d17be198c32f8b05061a2cba5efc49d0eb62aec31984a70e3a2f743338b03061a2caa58dc243135d2aee232810b146a2aec24e84a70eb62c6c5ef8aa91fe52f7e24a8469094e1d6c23286e122b649e4af34b1ba1b2042c9168abb8eb611a42328bdd17a649e433e8b029553129c24a8469004a12749b987f524a528d615b8a4e83e307c45eb493b965e1994593486180f626ba340caf711122c120f8cbd511122e12085c76d1b4e47dc00b810b03e2534c77341f182161db4253849521b207c415c88610dba29fc2328ee5002e007c34092890d1e01ec23f8e408d031cd477984a7093a0c3c38e86812459218608590d903e20ae476d84a7092a1db42348025093a4dcc36c8eeb0bba0d7439a8ef310c20c3c18c950b24421ed434e48619db6129c24e886107620cbc753889b0e3e1c84186842915ee097c5c1489b894a005c01487f523c6502c21480fb01fa2e041248aba90c3436491b85310fea49121d8d0d91ff62d3a1aed0d917960d745c483b117ba21f45f387f523c648dc2148b58876314c43da8b59250a1fec214435d86322a4c581832d84be2d620f8c76d1656129c24a876d0dc6119c370927f0fea127439a81f11c621a0451a41f188ca3bcc85e95c108fe39ea085d1f721b207c484f8465211e12fc2538495007212942348025003e1274014810b10124dcc8f390930122177447a88f311b626e498685792efa428c2478fc105665d2c1c28f2502e6014c0ec947e8217119425384950eda195436e86191bd200e4232908f05f2117403582431e4a014c04688d711ea23b449b918111a2099c8c6894702160d7416b82d9127507c601c8b1b21b247dc0f8849d092a11a4253802507624dcc078876d12f60cb429887b5250a1fec8ff926b085218245448b80865b0cb414e90d923ee07c424e849508d2129c01283b126e603c4404876d146a1b648f38609177a2ee45d88afd112658d2196d0d923ee07c424e849508d2129c01283b126e603c401c876d08ca226c51a832d083e218472d4a35894e125423386e124ce26963fa927e865b0234479892d11ea25ec40480890db2479c1db83b317be0cb41c281d91551226e86c91f703e2127424a8469094e00941d8937301e2202401c80890eda1f2429887b5250a1fec3fa91ff012223d4479897b134a24b49358429113628d436c8aa903b22f7e11a8bdf1cb503c607890c30bc6409a5efc4652f062186810847f20450ec60f891f70eda129c24a90d908ce1b8c36e862524fe0ec4430833f24a24a2c8854861a1b2129400b8467003e12742329207053a5c0455c8607251201dcb1c963b17be21842e65207a1b2005c014846524a214c490387df06960e0407a81b10722588491483871ca54a2e25384a506f6643c22a520797c22d641d283ab075e2db45c48ac907fe481a944d24117c22f744448b88a017007c24e830f23b50ec686c900b076149469168a7ea017436400b84670052182428f8ab9295236a255ccab9177a2f044428bb88763022463781d7067e2b445598813065e3df20f8c08923ee1db4253849521b2129400b8467003e00a40f886dd0c4a49fc1d88c0f1f4a0a7403b87df027a148c805925102e23714565cad1159222145655251894a00a411d98b2a017129424a92512001303e73884652c412ae655c8be111222faa55cc88b110e2f721d8d1f708ca0ec40ba819d032e2ae486190b51efa402c23f8e7295731194800900b076b588473843b1876225ec98143b1a1b21db4253849523c6491c1c286dd0072007c24e83b30762204c19783b5157240040d5839101225dac20388f51e16542c46d91771f092ae686c91e3248e129424a81bd0b2a367c5be867fa3ea2b221dac039094e127404888f511b65c14156867f21c107c601c849d092a11a4253802526e6479c04888f512f6236c404876d094a00a40f883850ff6478c98c8397076a5c14203947b034a0cbca858f8483e300e48f3809111ea25ec46d81f1181e49c455c4c0f9012303c9358429076649c61c38fd0885343641ce8b1316da22044498b7708522dc2935c80921b22c3c1db8b591ff722044498b5f08522d6a607c80921b20cb46078a930a620edc3fa81f5a48a2f9c43e8bdc83e3479c40490d9094a)))) (q (q (ReplayFast.packedGroup 6 0x1024578cbef10ee2faa0e9c10b07062b4c33190d9060a2b14944875503a52b4e1c183050cc601d435c90d908d2119457b8b07076219ac446888f22ae2c0c57e8b010eaa1a2cb128a3915fe2b4c2cd85b50f52182c57d862108da04344e692110a690e0e18286630216436400f849d07062bdc5788b47160e19ac446888f16062bf43aa962516792d1e86c810b0cc60c141c18af7168e1ed45aa8b0311022a3c5844b5587061b5c5774b4795e22bdc00f849d07622c1444a887d11262bf45848b0322d21d5459ec0b315752cee253849508d2009424e87fb26e63a62225cb8d248a2e542258b888813222443e8bf30dae2f9a1c1c3050cc6436420483831b222b143334383881236441c14b1b88220bca1c1c3050cc6042c86c801f093a0e0c5628abb01662b1c58d8beb112a21f45e0962517e52c6e86c8675111221dcb128bee958f43645c88b8d10e2221c5ca9625170110261828663021643642048383158a199c3388aba958b129c24a86910d1e1b7255dcdf305b60b4478d4669a0ca0b3c7974409a1b2042c331830515761254234801f093a119456291e326321fec9058409331e4a14059966531fa1ed49228ac70cd22e2459e8b950eaa4a1c6f986f917092b1e232905b211e404484f8f2508463afa562d0d90216198c1828abb092a005c563809726b2042c86c86d71636298c334841d158a225cc704ac5892a005c04a91f9047e2b147b24b1ba0b6298c53f90d911260bfc5a38b1386fe4682563d359003e12740598ac70dae2c4c82d8f25059e2952589c01f093a02cc01484a502e6129c531841d16263edc34483870e3a2da459d8b6d0de237ca589c41d1f6e0e1c5b8889316d92b1e5868b13226a416c1678f249577007c24e82bd158e0d0458c8b2f26b2225443e889316462cdc8f19169162602cc89a905b1e4a0a0c76d4aaf8cd2416c21190108cd3107420f90048867222454143058cc6042c524837715760d04182845308ae125400f82bd331e51dc12395d6860b00a43318a4915760d041dd84a507a205c40858465060a417c7db8433070641b433486711e3519a626486a700a60b6c9f88b3b02a62aba219c377080209cc7a782ed1a7e518c9984383894e125424e87550e3a1a0c36e43058cc6292455d834107760aec1bb84130216436425384a5092a119c00f849d070611647a784050806201c059927f0dba1c943aa83048707129c24a801f093a10cc1c187550dba1a3c3418ab90e3a09141398f50870710cc1a082bb0826129c24a93310ce219a418287250dba1a3c1c14305860a3bcc1418f36860b468c16883048683129c24a86e30d1a0d0255dca4906ee198c0858abb1b22114a563c4a7092a1a4434786e09577042c00f849d0802101420180b315762a2486c8a7f150621e45454ac5865e2d4a55dc46908ca1d5436b9287164e2cdc58686f91be519f64438b808ceb22244478bbc8ce3007cc86466380ea434a0e9c40f266101d6085865500ea074c33186750dae2cbc338867c8e131c243254aa9869a47c23eec46908ca2e1493c8af68cfb1b4486c846908ca2f24325864f0e1236441a6835117a2114c43e8b828ceb198c3ee8aa90cea19f45e64aa983a6198c3698b2f0cfa1f7633181d300ea195486c8a7908d21194325846908ca49e43848b05160e21c458446638caa11a423286630c9e0d343f1472f802e00a407e8b9b16aa2b146e280db1d4d19ae58388771611198e03a8a788cb716d429f41d38caa129c24a8ca121b229fc32a807508d211940e99289248a3644554842924f2368455d8b8288532f543358bc883a7195408590d914fe1d24397906d08521d1c830807508d211940e9834d06ee193c8a98bd48853129c234849d08ca3f2a0e9c10b21b2129400b802908b2114c8258d911b123b4c55c8ea507760f448fa824d0bf205c407a8dc480eb196c5ef8663158e436432a865b17be198c21486330216129c24e80750e92197c0e98b8d0e3a0ddcc0040758caa196c5ef8663085218cc0858bcb17ba2e241bb87dd21b2129c24e8be110e25cc41518be706a209cc03a47dd8db22caa214d16308522f72331c6550fba2c6c1bd8b890cc62bda5efc65b0caa129c24a8ca10cb62aec563c6590cae2f7255dc41321b22b1c55d4b1b86fe1f7255dc65525122aec5e64ac78826195486c87c911264a245e58abb8db2635a547c7f5250928d65c68659170524eeca78bc30f5d19be59786591649196e337865b14ea1964541489b894e12747d8837704e21c8a32dcaa30cb619be32a866f02820d7241cca8715062224531466fa4ee1b4c319893a8cd30b446f946679f2e2cf20e9c46520da18d482f410b83a6042c3698a4e87631a04583435da30629220a0c4692295042e0e98465021611a40a0864b07620d745e48667063619d458046678216119423481410c96074c1d8835d164d0ec63b9846516360ec4527831114a90d760e984a7092a0d74372831b0cb7196c3348afe86bb074c36b865b1649074e0858a3502821194234864b094e1254012849d0cce1b84a2486dd0572074c1ae866f1796196432e8bdd24f62c0a337c6570cde197c93d8bcc86bb425c87790dd1dde0d740ce86f1107228720e9c4a7092a042c51a81410cce1b8415c86dd21b2009424e846928921194325845d003e2f4c5e4889b212e43bc86e8eef0e6a) (q (ReplayFast.packedGroup 6 0x43641bd837906de102424a801707aa026c18e440996662cbc4428b2a863b11a400b846700520f544138aad01ea328a080c101149d0c6604a82c28203040418e8075057d040603a831d22360b0207dc07521b2129400b8029082e446c8f680fb0202110c3c28319149e0f2c1dd83d302e2617c823824d01ea14d218fc18721b90c661e883d504962cbc59988871645040620b810107a2293a080c07501f647b420b911b06320c7418f814f02022cbc577867316490c6607d91ed082e4364527911b094a00a41e583bb07a605c400b802915062a1c5208871159a2a2c07a8379252503ee53f8029082e0c641ea84a5077e05c407d911b00ea4364837844302021cec778902d1fb205e45204319a3da436491680fb1655055e2dc919281f747b420b911b073601d486c84a508d2005c01483cb07a20eec1e9817115722b2c20480cf01ea03f41bc824d24021b44837831902ae03ec77746d1a1b22ae45ac8be117ba2db45e5887106c22dac5f38957080a25b422c8d412016496c5724409a23612940858acd30be102453f45358216290220bc4170a6a0c74527467188d21194384453580ea105c3be85350e1e5ffc1bd86710ceb0b0c527467188ae436424a8017012a4b7495488430ce914d623484651552193c20b80750efa14d4253849d0e463b5c338867f86ba29e2338c075082e14d400b801f094e12743be846908ca2aa43278723080a114c1bc807720d239dc1448a488a6b11a4232927912760c7c3be441780ea436424a849d14fe13cc204c4090e761d048634409a1da1d1c864432d960e2f3c12f8b5c83a7463c57741579b4244f2085cdc5195904067778aad01f740ac598817903263f5c86e97c5230e1474942407580ea055c0e982852316005c00f846510c101d60ab80fb020201d4877810b1e660b5452a410b803e643407dc07502ae03ec08081d3050a042c200832d05de0d3422c8409051239da204c017093a4b9412093d6865b042c178415782ae0cb43aa810b082d055e2048157065a1d5407d810b0a6a19c4200934b04e114d686c85350cc619d633a867f178e21c45e0467f90f6221c5f9467597d62fbc43a8bbc8cc7007c24e87ee8a6b007ca9a899288130cb407d81d30dae1b44549918e82af0cb407d81d31d92055c36b8d910a62463a0abc0fb06f6074c1968157250a1eec7648755021614d4bff86711576102229ac02901f60cb476484a7092a1b941dd84a507a205c415d8157250a1eec3dc8b7d0e5e074c296c25f14b1055e19680fb1d92129c24a86e506f61d5408584a5003e055c1dd88072526264ca9a841785e22aec52a432d81f6129c24a832d0dba1894470841682af0dec25384a51dae055c2294417894e125419686dd0c4a03ec08584670a5a49fc86c8ab90a6a115c19c824d082d14d625384950dc60eec1e883cb21b22ae42528807080a116410d824d048a48b45f08b5915362b24572810513f114b625384950dc603ec08590d9002e1274014837906de4a1420b83d1057610fc99280f5159a2b2a20bd0d91572129424a80170052115c954824502da03d404a90011aae19fa196ca4f01f62a2408580fb07a62aa40e982850db24364234849d08ca1a5419686532a161004752841704be2f445e588791799112e3df8524882f2d645ad887916bd0cb60e986d901f60404085846908ca10148ab8ea508120bf41968bca88132d0412f8b38870711a4232870b22a90d1e84f83871f9d03ee07d8a62860b054c7e042f384da492a080c10b20c503ee085906305e6436407d8a8710ee2a2a07dc1d3060229fc07d81d321b20bcc182868b0202223c5e7825f28da2d72080c2f3150e03ec0e982f3060a1a2c34290d9082e0bec1b180750d72119c2328347167e2ecc5d8995304da1ea430587e50c4227344e9896311ca59b4080852d0a862ea21a3c0fb03a61d5417d810b2c4a007c24e80ad05e22952182d0d908662a1a07dd0d90846074c17d82f3082601d4085902b060a03ec3339289081e1c3c43587830be60d0e33a8beb112a2f0207dd23123be2964918924f00ea005c01480fb1f02299c06c8a3a860b01d486c81d306020bcc00b8029248e0c145789231068621dc5af924f23be03ec5d3927d15410d0e5998b5d0da6097c5e7430590fa102459b42f39b22424408590d9083a418a0fad05b051239920e9c1d303ea1ed417984a7092a11a400b8467004a127401491a128da4b241bf8a911b224dcc5798b3b0a3e2bd457c80fb073a03647b741f583a60e0c331846908ca07d4182957522ae1a4a182d0d90d7201d433182f303ea0c14922834303a61b5c234838308ca1d548aa8b2f06ce21f45e88bd90f46182c4d986208687129c24a86e108122f720fac2f303a60c1486c86d103ea074c331846713490bce18282f316310d0623690b285e70c1457b81d321b21b5c5c482f316264912179c30503a62bdc7718b4f0db22e0c3d886d717120e0c03a86b921b211a42329157081e2e1417995650c161ba431089cd13a618dc1a1834706822c4c5c643418b36119c4488b810b6a2dec4d68b790f7e29920e9c383060a198c03a86b921b211a42328ad306822b1494487550d1a4a1c0f881d3171a112c5c18b91158e28e43d4860b110e2b742cd8621170227342da921116f611b4086853483a74364182866315a62b14920834103a6) (ReplayFast.packedGroup 6 0x2904123858b01f601d42348467104e0ebc44a8b5b04be041459783bf86360b1c0e08aae875f43641a08b53177a0ebc12f8afc875f55d459f87f5250a1e7c03a90d908d211949438bb30cb209bc1d783bf0ece1d7c84b841d20d10efeaba8b3f00ea129400f80291ec649bc58d840b2e1a05cc5b389f30ef22aea1d7c46908ca4a1c5d9865906b61f4450389d32b1a1ba4591831b0f010d061a08bc710fa2ef21a0c89511062fba082cafd112a2c12059c30f048e290403a90d90166162c3da810506823ecc1d792ad15fa220c58443af9482091c2c5830f21b22c4c581889715f90d06123832d88d2119c413410581662904123858b01f60c3c03a90d908d2119c4138fb304be49a2059c0fb0c3204145ae832d0f620c3c1ad82470ad6290486c846908ce0ebc2c38ba51546491c1a08baf09f6144c4d588e3166602cca54921d153e2dd41ce928e875f436425284951782163c44b87b9255a2f82082c1050a5a03ea082c0fb0f520c3c86c888f111a091c2b58a4108ca04149238b5917722c0c1a08587175a2e7427d85131356238cabb8a9b23be0efc859410581f61ea418790d9111e091c2b58a4100ea43544058aa315fa19ac2c3834115f22bec27d85131886269a07dc30f048e290403a90d9075e11a42c580fb303a2ec444a8bcc81f711a423381051762220c07d8bd0875f29d403a810515060d4686c830f062722245434247848e0c3e0248a62848f290486c8075048e35bc18783d7062610cc86c4313a1b201d41a8888f111a20242348465020a0c4c9238bb917962d641a08bad04be2c0c1df9279075d0efe34483af88da2f4a1a8c4652176203c85a434188ce119432d431380ea041486c8877111e2024233846521aa203c85a8aa3062638bc342834104be19ac57e8b0108da196c57d434188ce11945a98b5f16ae11b432d8b508627119485a846717622f4457f83130d0a2f24236865b17550c4e00b801f21ba477c14680771ce50c3e86c888d00ea0c3c082831316564354348880f07e62c92189c075020a2bbca36918e861f43644448b2e848f290454380751086074e1ee8a4e8167005c01487b9174a04cc54f8da9016504ce1bf846708ca1f8cb1c8689175e0d045eb410588d21edc31741018f6a1fd441e40fb904e3eca059c0d91ef50126059804904960efc24a8017012a01d41628a4e8093040486c804901f6074c123810502662ee45f3858d10ea2f82123c0fb03a60efc080807521b2210c6b78be1178221fc5f941338166012411e84a5093a03ec0e985c9048e0efc08081bd12c204145dc8ae515362e745ac8be701b216847bf410581f6074c24a849d020213d403a90d9075e105a07dc10101660124123823d077e086c07d865500ea436455c8843037a16349318133061e2ef45a98a9915c204145cc430f91222a0a099cae515362f745ce8b59020b04141b080d90265074e1df80751f660dec24a90d9094a644c2c78d6f150d01261df81d306de00a41a880b30092005ca2c41d3a1b201d424a849d020213d40e9841706a202cc1df8017005203d407e831306f230cc3df883f0fea0efc08090d90a6a0c3c2294351877e01d4252849508ce0d444218591079f1efc291430f893a129c38f830f1bb50ebe1df849d0202129c38f853521b20dec229830f164621fc59b4351877e02cc08080fb00ea436425284950056005c00f849d157216541bd8961012a13d41d78351082e5a2c29a835708a60a5417092ae875f2b245f08b59075e356a1dfc0b3020201d486c84a50052110c0e98a4f07960f441dd83d302e20c4c88d84a5092a0d4412683bf0b2e230491643bf86a2042c5688acb15662a3490d88c10e862afc06c8f8286a3129424a859502162b444458ac28627436400b802901ea03f41268c33157102ce05981d3820229fa059c10100ea0d4405981d306260efcc188a4b063a01d416243bf80ea210c08090d924ce1bbc20285eb2ac90c4e0e98351020201d486c84a5002e00a488d83d3077e0f541e7817124ce1bbc55687f5159a589c07e41d395120d42059c3510166040403a90d9094e11a4233849d082e14d436886d306f61ed422a928507a6209c3fa871f243e0c4c0e946d386a2436423484670da60f4c41386090ddd1b4e08090d900ea105c29a849d094e0d4405980fb08aa0d3c369830f0e3e1fd441f87bd1d291b4e08090d900ea105c29a963b06a21b443698a4b0ddf2c8c4488b2e8da7129400b8029063a51ec07a8acd15591b461e791c686a30d44a36922e8a6b129c24e840131250d4686c922d06a202cc080807521b20dec29a8417149e129c24e8d3d061e624a29ac10122f1105e20b87410e52432a20bd0c90e6a43ca204c6bd16490d4686c8351002e00a420480fd186648b2204c0b301f6005c00f919d028d0d4618e807521b2129424a8017005203d49178351159a2b445598a8d11162b0c4608597157e03647be880f1f050d461bd831d094a1254014817119960eec5be8ca315590c7624a8017012902ce08090d9094a005c0148457063a5b8c1e583bb07a605c4059845906f60de456580f522362b32059c4a7003e1274200840508061c7c0598abb168a2d2c4398b48863b040403a90d9094e11a400f849d08ca0c7422c835108021014201871f01662aec3298b4516962d0c377906d0e8643ca18ec4570202))) (q (ReplayFast.packedGroup 6 0x1d404d90d9009203f4187924701f64354059817501b607c408484a50052119443b83f116ba2f3c1ad83a9022e2a7c11480d51eba3ddc5b5895f245624944c18433084a05440b681f3033e46f4785411780ea026c86c804901fa0c3c92380fb179e04245ae813304be19aa07ec0fd01361ed406d80b302ea129424a8469002e119c0148095250a209c3fd8171020b04146e58edb03023aca082cf6f1eae061475340fd81361ed406d80b302ea01d42538495002e1274421883d264a0d4206dc109013602cc0ba80170052036a024c109013602cc0ba80170052012406dc0fd186603d2024c049022e036c5a78b91013602cc0ba807521b211a423381f11ade0f8c90e87b916f215d4082411781361ed454740db813602cc0ba8075094a125400b80290212045c619859701fa06840598175002e0424014809b022e30cc07e8495094a165c5ae8ba501b63df42b88bc102ae10ca08bc117016605d404d8109002e00a407a81f100ea06860d090d483e3129424a84670b2e1ee429141a1a1b2203c05983ad021205d40248075213611541f38ca3204e0ad4211921a822f02cc0ba8109002e00a407a8049092a2a7c5ae822901aa0ea47b78f5d07c6464cab4926108650426a36809b9506026c0848117043a0c143e08a8e822f026c18990d88137042401480b302ea129404d8171067a012403a90d908d211945c6824725122e441d390d50ce21e84405880f110e07c45c081a115ba2b1c20881170b721ba43878b7b10d2199c3c8826f0c4e2e0c51a860b229242e487289d50a562712123c049171a042419e8a8f0f7a1f045c183cf0ce619643ee421d821202cc0ba80170052144c07e87bf151d042601480b302ea129404d8171009243641238b8d172a21c45c8831d0212087427d810a843b01241238109169e2e3486c8b9510e22e4410e80b302ea005c014858501fa0e8a084d0d90092091c18e8b8d172a21c45c8851302110c7618e80b2848f4364059809b048e0d0443e8b77073e0d0c196909086870d0c27d8304868700a40598175094a026c0b8831d0a26042a1a0d0d9048e012410e80b301362dc41cf8341065a0efc2338d9d075d0d06059817500ea005c0148843081616145ad80fd1742036c7b7409b816605d4024807521b2005c014809b043a0d0412387fb0786589c07e830517422d6c06d83a907620cb47b74341a1b2012404d821d016605d403a801700522e345ca887117221fec1e19627169e03f41d18843078e2c6210ec34126dd026e02490d908d2119c90e9193043a026c1a18b8d0cfa2e4204dc0b302ea01d42528495002e00a41e187bf01fa164442183c70136042cab48ca2843b02cc0ba815722c106865b08175094a1254233815312ea3f047e9897307c6165c49281a1043a279c54b433da1b2035c024883882af1294014817102ae05b2123caf1111221f45f940d78caa02cc0ba807521b212940148247079e1f041e18171151e144c296887d06820c74085833d0b0a2a845d380d71ef50c760ba831c8a5b1f040598175092a005c084809b07b20cfa084c04921b21f045478b9510f62e0401480b302ea129403a83c302e2119c232810b159a0cf42c285f90bde2a5c5bc853f06da1e9406b810916f5144e03a80b300924364296884307b2144c43e8b188a5b298c3e08a8f005205d400b887d0682161407b83730672144e3e08a8f07b22cda1e7c0b302ea012486c801700520f3c07e87bf09f616142898a8f0681144e5c0887b151e2e5227dc0b302ea005c01480fd08a71efc225c4670a3d0f3e059804900ea119c1828b4f06c21e9c1d1884307365604504922b0662112c5bc43a3a1b201240598175079e2e5443d8b810b0a2de406d832d1ede0e8c6cf8b60879f1fd40ba84a5092a11a42338029104e4a143df8b790b22036c8b48f6f02da0e8c8af8b60860b4364233887d079e0c142294455816605d42528029086605c4ab4919288a702cc0ba8495002e0d4403a8843016605d42528495002e00a40b8838d078e026c65195692aca2cda219c175092a005c1a84305816605d486c84a5092a164419683051ede107c1d4839f1eba2d7c5a685ef23250c160ba84a500520fcc8b4816d22be10cc1828b4d01b62d92182c39f060910ce56b80db15bd0fce5d380db16bd091e059817500924364234801708ce00a45c6824707e616145d0840b16b603f41d480db0865102e86c80b300922e341238585174201d4234846707862dc41cf840b067a2a7406b8433904e3dba19ec7c106e60cf2205c175002e00a420580f687871f043fd83c3107d102e1b987c1077e0ce21f9c4671b3a01d442180b307621fec1d783bf87b22cba1d7c175002e00a407e83ae876301d442180b302ea005c014883d0f8203f41d783c7165d0ebe0ba84a5092a005c014817106a30254085424782ea129424a801700520d045de87f5250a1efc3e0859101fa2e845ad8571020b036c7be40fb88d21edc34586268167091c52080b301f614c40e48b2c81f702cc1878247148201d486c8a8311122a1c86c858b07b61f04926834081670c3c1238a41009201d486c80fb01660414944835117d62d6c59783af04be0efc1d843af83960ebc12f868086a304141a843af86360b02082c0b3061e091c52090d90b1604141d7923f17710ebe44b889517b9041686c830f0166) (q (ReplayFast.packedGroup 6 0x100400b801f0852144c03c44298582293a1b6c273003e37d47a8414182820db45ee442794ea1af453f436d82822f4c32c8bca828310a432b865f179903b63f880e3b02a538a06ac2f5093a129c076871f07ee07945438a8b14aa29fc53c804910e62fc451589d7141628bc53a810d118e231454187a10cbe1f34a71836d14b228ec3e2824d01c60354766410d8d1e0502076c2f501da1014024885d084e229c543810d14c5109e076846908ce101402488570f3a216c543853514a903b617a8a87009203b445788a9084d14b616882db1e39109e024886f003e00ac00b802914aa29fcb768a830f4214b41fb842714f2166c42a865f0f96281c50889d3139228bc53a84e9009221bc23484670bca1e742b791a48a5b1e8453f804910de129c234849d08ca1ba438e82770c9e195434187cb14ea283c27486bd13ea1d3a213c7a1009221bc234886d0f220fdc53c86f10cbe1f2c5038a0f13a627d45178a750c5e1ae4274874e87ef11a4232914681db2a1c02482f503ca129c0158017003e12740148a6314aa29fc17f852d01da043408b88a70e3a29e4c1896ed0de241dc2ec908c821b295453f82ff07da012443784a708d212742328a830f420d9c086871d04ee193c32a86830f9a57dc2c2410d86ce1e84024886f2846297c1d08987084e29d44c29151141629e432f87cc81db298c17a8a7f009211a400b8467003e166c42c885507ee1e7429a88a70b7216d45418a4514d6303c1b3821f021a01e452080ed0cee26b4533452d83ca295453182f514fe0bfc543804908d2119c296885910aa1e7429a85f5201114d653182f514fe0bfc02481e5094a12540158017003e00a446796ed022e1ee453c858f14ce1bc42b790888a5b295453182f514fe0bfc1f68049093a007c0f284a7094a12540158017005214b429a8547119e5bb408b871d14f2508c3788a5f20ee42341d085d120ba13bc8444547809221bc4538a830f420d9c536452d83ca40221fbc5f130610bd654382f508d21194943804907ee22f45418a790cca434a1fbc495201a0fda236c46708ca047c2a343f787ee0bd42348465250e21242538017003e12742328a79212a01e42368df50e46295437c90ef217a11f4865446d94f221242338465148a45d48a78a6b08da169485b4513892a005c04a911b1da10fde02483f70a26012417a846908ca4a1c0f2852d15162294455927307fe298c10d804910de00ac00b801f005229e454196ed14aa0d9c3d08665044e08b41f690690f9a2914520841b140e1044089896d041e05440b28a3d14bd0ffe0158017003e00a41ff452d8a262a2c9398049114a005c00f852d00f22a0c5318a551af20e6c1d683ab1b5a2902296c2f52129144e0f2849d003e476c139851315150ffe53196ed045e28ea17ac52d05ea01241fbc8ad15150bd62968a8700921d7443783f707fe1a3432a846908ca4a1c0f287e70b220bd453c8a7514aa35f437c92f52b1d16460f2859087ef14b41bb868d0d2219542348465250e012443788c3115a2a2c1fb8bd717d62f3c5ba8bc10dce281c4e992b11afa2af45288b490b3a2bac92a8bae87ef1954348868d0a5a0ddc02488c3115a2a2c43787e708d21194943802b002e007c0148a79150629d452f96ed07ee1b9c50389d3256235f442783ef14aa1674522925514d5164600f849d23b6647c998875d009115d671d82f08a5b01243ae81e5003e127429691db323e4cc2296ca6300921d743b4886f0d1a1a4432a846908ca4a1c0f2802b002e007c0148575150e29e45418a750a5a0d9c3e68a0713a60bc452a826f07da35f48a4863915160b5423688ab14d65bb42c88a45044e3c9c78c839b075609546d682568aeb07942cb8a6308d211949438a7903ca01243ae876910de1a34348865508da2a1c5418a7514d614b41b385750b221f34cc78a45140e284c17a89d3246a29546be9159151622ac538459788ca417a2c8c46708ca4cd22bac017003e5bbc03c44099666102459545358bfa60c20f2c53503ca0a742ba8c0e8b0b195453f804910de11a42328a750d261af432986e90ea115d62b8917883cb1194234853524f229e42b88a7f03ca197c32b8a83028229d20f2c53508ca11a493c857103ca0c3452741e594f229fc253849d14aa1c740f245718636293a29ac049092a127429a8777228213cc6074535802e007c2328861092a12745b742f38f92292417c846908ca1d943bd864b212a29e433f806b05e514b6234879f0f521e843178bcc8a5712a4aa94513881e33a206ac40501a913ee1218e0689df070c5c343318f660cc222ac4671a6d10ce1af928e885b117c521442589b2361a205c2431ccd0fce6e58f5487df21d460e43cf87ba3c221dfc4d92b510ec6258936c875f0104bc843a78f6a37aa1d1c5070b790d6e26e8d2e86a31014c034343a2e251d2036c00100d90d0611f98da867b1374c35432d8e565e9218ec5592e550c4e24b94f4861f00dcc264305806e527a134c34f30c1091e24c94de843b17b494e41f189865c820d0c035264d067e22f97f482af0654bc041338ebe13ba08bc46908ca10b2084c1eb1f4d03f623387b90a49036e1378a5481ab129c25283ff04d102ce1f7922281370f148f14075815a0bc2024d0d900ea02cc0ba809b0092042406d80fd03e2435406a8bf3101e3df429083f281ab) (ReplayFast.packedGroup 6 0x225486c822d14b21f0454788cd0ee21ddc3138a750ae21e8c179422d804a298c5418367112a01d452d8a13246a45644e88a4514be0e54520822d075210aa0aac39d13a2427c85389810e560552198c7451b32429a18cc07514be29fc39082ff14a90bd61c38fb881ab00ac00b801f00525bb45418a8b14be035452c869914b503f61f883eb16ed03ce07980fc84df0fc450392b101aa213a0f2c3dd24ad026e0f2809b03a70434538409b813601d40e98a4f21b201d46cc82c283cb01d43da81e5150629c486c8025112a298a0f2c075105220b433a4117804a298a06bc7a30cb21f3204dc09b005600a400b801f2dda035c08690d900ea11a42338820821b0094531807511062a3c54540d7804a298c03a882d0f6a436444a8a82813701d4252802928f6026c01280750056005c00f802904aa4d6c52f8a6314825bb41cf84531e26299a04dcb351481009606b80750136299c3df810d022e125400b8095094e11a4012849d08964dcc33a40d781ae01d208bc495002e043404a809b00ea11a42338049089e11145338a410f7e1e7425280290ff6207c0b88b34821b01d404d846714ce1efc2c6851e81fb119c2c6852481f711a423282f50c9503ae3da8a8281af0f4c527409b8092026c03a802b002e007c01488b9114622ec45a8a7f15165bb4541867906d61e9406a8851186e295452f8401304503562048352813701d4524809b07ee035453f8049117660c403a802b0052005c00f88bb2dda0d448a284e92229035603a88b90091026e524807508d2119406a928711723d8444d90d91506035c04d8a8e81af2a2c3d7887b12b2198c53840d5949201d425384950056005c00f849d005229fc06a82f50e32045c27980d711765bb427490c081ab01d44518048813701d43e087bd1ec211a4232928706a22f0caba86e907360f541e98b27161e2c345568b250cde0d84137833112ba452203ac0d5002e007c03d804908da109c08680d503ca00ac00b801f093a00a44378a49150e151c52a838314f2026c45e88a5117e03ecb768a8b14c629d41b187a9149e03f451589d7252a1ba407583ad074201d452040eb81fa28a44de922b0fce331c0758a4081fb0fbc29a8a1481d7206c8b6856b14ce03f406780f315aa296204dc10d084e03545248a870a8e29541ae886f08da00ac00b801f00522a0c1b587a10f9a28245088a13137a272491a831914c6026c52083ad19ce291420680eb2dda4adc464822d0ae6206c2f387e50b3621b2075c3ad10de1e843e68a13246a28244de846711562a2c3f383f11f5e55c440d8ccf14ce063c51d8b2913ce296204dc0d51492109c236835d021a2a1c2a38a550632298c527886f15061e841b587cd140e4ac40f2801f093a026c53888ab15161f9c1f8884d0dd203ac1d0807594be3b8403a40eb94e222ac545854714aa0e0c53c886f0f420dac3e68a0725621f9c1f8884d0dea28545278a13246a28244de872508ba55c440d88191dba27744cd91972cea097c52c83d7213e1dd484b409b81aa2924213846d06ba0434543854714aa0c645318a4f10de2a0c3d0836b0f9a28244de81e50b9e4adc46485750136173c5318a8314be1fb41f5916d1e4e03aca708a6704360ffc1a689708aeb0e6c1d091e314bd0c664378a83150e1e8406a8a4906d61f3450392b1021a07940158017003e00a445688c315165bb41f78a4508122af452f8a4f092a005c18c454790de00ac00b801f00520bec53188ad118622fc54596ed15060fec1b587a10f9e281c95883ef13fa14d62048a4486bb11b4086846908ca19541ae909514f21d8c325431987763b8418c446d821a01243b4876f212910a62b6890e884f04340f2846908ca012460787750ede1d8c3258a7920d20d7606a8a49021a19741ae80fb14e910262cd859d08da29aa126c24d12690db63958ed886a71684522410d892a1274279810c85eb129c00b8025003e127401484651d46184c38c42ed949229fc1808a62821b035400b801f00f6303a075c01f093a15d206ac0d506a61ae40f2867501aa0d4c35c81e5092a005c15f809681ab03ac06a8f4d03ca100400b801f06da01e2075c353150e0bd4075810d084d03ae214804905ea233c17680d5118e103c075827303ca007c1f1823f1ea10bb6204834f085203ac1f080d505ea0124463840f119e0d4c35c827303ca007c24e82ed015a16e42c2442986a61ae40f28547149d102606a827303ca0a8402482f501aa231c207827303ca0bb406a8017003e127468340eb85ea0d4c20480eb07ae1ae40f28495002e14d2148c46905211026253846908121f1431440eb86e20d4c35c80d504e6079424a8017003e5a2415082c7323627acb69809501d601e21a9c1e505ea129c24a83530dba043421480d50092231c207801708ce007c998885324fe4664152451387d665421a9c4290092035413982f503ca007c2898353069e0d2c1bf8371118e233c7a885b9149e16160f2854705820f8c0d981bf04250d4e52780d504e607941508513092a005c00f82c1012a07140df807925460d4c1b64547892a005c1e28535812a0b02289c1e5057e293a214c0d504e607941bb82a30caa3d342008a87009221bc17a84a7092a005c00f84290dc62b145418079173e2964289839b077627dc3f68a5e8a27100400b801f00f2144c15e44299e9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196e06294d90955195e2e497290b8518e68f082d52a1d0e761ce86093019182e1e283228c13570477443d589760ae4689944e873b182c8678ee9204a6034869803d0976177c83183d5073a424479681951ffe43442b78fd1237e076c47f892d2d090f563aa84bb09ce627c15d982d0c1243646eb83d50e9a108c705460ba19e40942ef90630c16435a31bc73905d918c631e9408873b12ec1d6839c8c5f106c9b84629831e06547ba4615a912055a309c4e123721272305d90b3261179ec8584ea876f0cbc40983b6875f00f46484345875e0d149a145e590761b722dec32f102a16866138c71182d167628a8568802f005c7574597802e3c1a2c8c0171b0115f600b857c8b1b005c66240dd802e03722c2c0171a3915d600b8c8a8223005c0884571802e3202090c017024115be00b91a88adb005cc804553802e5ec22a3c0172d8514d600b94528a63005c38b4525802e598a28ac0170fed13e600b9562895f005cac844ab802e529a253c0172369129600b8704893b005c2574495802e459a016c017005911b6350872b0072558496288ed11de65a4bfb4469a58a185447644678d4a539c985842688cb61a44ef8ae888bb12fc22f91a3301e236c8e589a113ba578c2b6984288a74e2c957411d823a23ea225c9df1a2910f62b198ab1ac910b6164963286a3005c3aa84b7190212ac1a8442ba652017c2088212884f1cf427c436b8d4a0daa204c2db12791006af5944285630b3c15843ff8bae35dc96c84ea85630e1c63d946883d31a9c16a82b111b6472c8d8890112ca253c4f480c7235e51a42a983092dba1bfc0f48a37083a5982006c03b00190fc6167838707e10fde35382d10a9e12349ec43f198f650821f7d3fd2781098e1d5826287d7005cb4684e529de015c01e943f015e020cc808213069e045418698fe875b005ca1f84bb1902059ca3b439fab3600f402b9198873b005cacd84e529de00f4a1f80af010651dc0e894c1053e52c42388cc4872b20141cb438b8a9617442bc4383853610f21b5d7ab0dd50c3600b86ad097632043aa84e50106640418684ab0c7a36f4a1b8cb91c610d9e353854f070e25242164363856a4d021b0c76d30da18f4186435da9623ab21a9c5572a8d0d4615e954e867710741854339883a3652198c6a50a2a539a18cc741101e177496b84ea861b005c35684e5010a12dc6ff944885e70b6c19d917685db0b441448d26852306945c5426f8d4e0b44c049392845b39c41218f2c83e307ac267818728fd074e83c80e51df5068e0e395430aba05560628041295605b4a6c82171b5e044ca33921901e9054e43b887d19e1050602984cb292a000ca404135aa5e325208bd38703e104360a981a31d8225d207ec017081e037207dc01726d2557c43440f385120a3484540ed851241a2075c447119d038e39f936481b71d1483140d79576155206ac19323ad026e39590d680eb15bc86740499d1a41040958f9280570d7c7554029836660b2012c54b301d007e3f683eb0715005e024801700ea11a4233886f116e228408b801f0c6600941b380290f8229fc545914507e236643ce87e5109a28ac50580d7052100a600b807511422a2c012801f0c66045c00b8075114222dc43783f10052293c18c87f114fe29648a2865f01c500a6012801f00ea005c45b886f005229640158a2b1416205ca71402b822e0fc4012801f0c66005c03a88a1116e21bc53f914514be197c42694e30f1a281c4e98a4f0c6e1c8406d4029822e0fc4012801f0c66005c03a88b3116e21bc52c836708d20e7458586552e460502012c01700ea22cc541401f802e01d44598a83003e01d400b88b714fd007e00f8a790052009408b801700ea228423484671516296452483f115ce44343fd879d0f7a4462012c029004a005c03a88a1116e129c2348467093a0fdc38f8821149e045c03a8721061a443482e4025822e005c03a88a1116e21bc01282ed149e0fdc18c8a8b14b21ba41f580ec8053005c03a88a1022e1f0423484670f3a1fec07e87e510de11940148a0725622a2c485884d0f0e2952014c0750f8211a4233879d103e045c1b3886f0f9a1e948f48a66803f005c03a88a1116e195407d8a78802f0094531802b002e007c01496ed013601d4086889501d5026e86c80750136207c4159284813701d400b84950136025c04a83dd094a00ac233801f093a00a423296ed02aa074c36b8fc503ca2a0c437889f01e6296406a8a5b0ff60e545038631148a17249088a67026a46da079c09b02aa074c03a8495002e025404b81e5113e2a2c0128a6307ba3f14541886f0dae00ac014801f2dda1f045f480f3108a28ec53387e504de2c7a0e9c02b0052005c00f96ed092a025c04a80753062074c52c8be91dc601dc60741d3804a298c53f889721b201d400b8495012e02541ee82f3045a1ed40e942f380ea005c24a8097012a0f7418c839d0662427a0e9c02514c601d4234846720ba1e741ce87fb14bd05560128a6300ea005c24a809b012e02541ee82f929a60bcc29888431f661ed47e28a5910de2a2c7d58845306229fc1f88a5f0fca055204dc02500ea11a4233809b05f2298c17987b503a64364458889d306229fc54583f10f3a366441087e50ff6297c0aa8a5906ea0ce2148c29114e90bce0158029002e007cb76802514c60be403a84691506) (ReplayFast.packedGroup 6 0x12dc2b794811fa11c5e3a687168e431d042eb8df08e2f178c6f847058c664f1c2e646678cce418a35ec19d3141162635685888d1f00e43a685dd1be1199e2de863981b63ba22ded4412ac1112e96e8013097256ec2ae93f8859b371c1c940db88fa036c044980d262a0b3214fc901059e64fa06dd0cf011211f4166847f053e036c22586391cf2640c2de4639ab8243522dece791c9a0ae4390444b88fe0a7c2de968f056a06fc01e8e4d0896394c0c18c1288970ad40df8099092e5a3c01e84e708d626bc0098443278a5754b458639229a612c22545bd88fa0a7c3338f7b007642442de81a721a6090c01e845f1e5a014c6b0868e8b7b066c2de466788fe0a7c25f84e708be11ac7268de9065e066c40a85a1034e499206dc08908fa0b3435e80db0cce1ec4382803d1e5a42447e892bb06ce435a333c0db0d7a0224235847d059a11fc14f84e71cf218e425d9903278a37a47298e4d08be0d9c3a78e7a81b71af4044847d059a0a7c33390d30e5e036c38b472f837e51dc249803d1e5a53bc14b47179ef63cb48489465033620543d790d08e0b4f14796466788fe0a7c25f845f1cba393431c93c50e0a5ef407f8667008a1744a9a8e748d7b022423e82cd053e117c02986bd301a00f43978f6520d6652c3848fb70e2e4172397c72f0f63640c86a472f853e4354ca587b121221cbc7e847b19ede0fc47ab47af8a96174499e96768f4f39d49dd8e7c8f4b149c3d1c6a5084d1e86add953b214d1e360e594768f0f0d8449f475191b2123cb48474f865e00ec1c385712b1615241c886ef191e011419f95350f2a1e442b4472f8076117c0298671091e1bba391c12528551c8673b8e650eda5d9c19798cb18c51c5e2a7803b0ddd1c260df982c8e0b11fc72946f9aa9a074237ad4651e591bc601e84bb2a9a074404a46ef830202e41c388d5123a4cca200c05308010a7e4f5829e8dcf05ec0ed91bf070e1b4e34988fa8da3076c1c3817b20391a6697f97368cd7069ca2a429f853e11f4869452f857e637a1e5c28b2cb50ee6a3b81750a5d0a7e0448655059a0a7cc06991b0976435214fc0890caa0b34c06984f053e022432a82cd0372603463e8041027a12fc6ba93ef01ea0f2ccaa825903b2173c4a391811336578c831429f853e022432a82cd0372603463e813d00825d0c6ba93ef1e360e6c07a83cb30ba199a14fc0890caa0b34c0683b91e5e518c14f976486c313841b0445d8ac212721dcc0890caa0b3422e83b90cd6646c25d91328773117423f80890caa0b340dc83b928e20b2c853984f1d260d9c72c93c50d32392a1dcc45d01121954166866b323604f425d974300fe41ac1dc8f348cd7117423f866b1cf1117686b847f01121954166845d309e39c222ec47f0112195416690cf0d321174ba18e708d33014c179445d88ba3c6a1dcc285077119d684c97bd1fb519ae0448655320a0b3231cc47f1c8917963b291648b0b1044a85452f934624bc4d092b509ca19d21b0c5610d6a12721a8c12b1d510c3625b86ad0eaa0d842b883512c221792166cee9059a40942c2852f061a18e402990d132fa11fc3a2866b20c518e631c830d8a5e4094186809d21a243542ec81e3312e23fc496847f1ce200f4ae0994320c6424497797c1031a3f440d18f7a861b4354796830d21a514be812852f0d321af423f866b9ce25a34add8fd10cd6424235ec14d20c519c633894208d7711fc116452f88fe020c2b6852e8d33020c2b690d48d27246c8d8901c8d171ab4a1a4585859a161486b94cb0c7311fc35c852f9ce212e411698df0a5e51da2c2c2cd0b0a014c31c82f3226518e61668585204a435c23f86392b8239c231cce71007a650c83190910e7218e22c2c5850d163d1427391e50d2612e415f81cb28ee3a32349c4b931be3a32345cf4509ce44cc8f2863720fd161623f869305760ae48128e711e5a5a342c2868a8d2712e4c6f980c8d23468c831468fa1ae42447bd96951fa11a363179083083e41722c2c03d010653b427189eb00ae4bf41779331069a09e42c280768d17434486b909120c65e647e846818972020c33fc55709c6127233ec87719dd114653984508cf3525c7ed467780765a521cec32f02565412166c39d059a3ba2332c741101e3c34b63436d8e8a0db2225d79723190dae0ec974c864b62549bc42cda1a6435481290cf301a12fc1668325089619e48488195065a1c943a0866520c6434401e8815053a020c2b186770cfa3dec1b58619233e01fc34e87d90b0919f640a8f8710860cbcc678c9c8cf319bc831444ba04a0b3402986bb1fa10cb622596c6864b40942ef8c96859b01ac1668325065a19e42a584bf08be090c35297a727b2417416481b327b90cb6192806b065a19e61168f1a8cef06b4062947b184d0cb612194d720cd0c9625f845f064a090c33c8fb70a960cb483686772b350c9625f845f1e363c4414e854f065a3cdc3b086a52cbe4f6479282c9064919e625f845f04863edc833854f09c64bf433bc2c929fd0b362ef84bf277a0b3233ac03d00ae4bf497182c903b20c1c87a82328ce74deca604671859e46ca337c2b5036631f2335c11d237d199e25f82cd88be1d14af182cd13391996c4b94cd2705153640a836a859b46c429386a5232a484ca7394f12992547c30d861f101a0b342a694a28cc7204c66d465d835a)) (q (ReplayFast.packedGroup 6 0x4468780c31dd2434cb92812321a1030e41d81c32e4a401c29f87570bf6111cb0288cb119e18b48ee885b2c1a2c7412940118fee0b8400890072b0e030c09d856d04020e4415e8b1103f749c4848413b82763f5c71990e52c8e558209dd0d10fa2048e40580391be2175c86c40c39dde3b6c7598ed30516009c776856d040213fa013c74b098a07ac010c2cf2a3500463fb82e10022009c803969b020a3ba404588ed21a247347e8401180ba15b410080210022030c09d81fb0245030e5f6807a804f137402e803f027a06f49af8fa505265164010802701861612170cf2d1dd20fcc3fb958705c2434c6a4906285c3561c3ad82b72b6e5bf421b82e122fe2fb42c6875b056e5bf422184fd23d63d2c2ff8cd9196e335c44990d887e71fdc77487fb1e5a0fccac390cf21a600e404688ed21223f44831819d239a639c34790d105921fe62c490d887e7561c02e875b0d5a0fcc8498fd321ba00e4ab0818511da473486d87f9100d0fce982803907e6022c476917d21223decc7d8fd090171d2c7fa47fb9dd21fdcac387fb1e5a00e48698807a19e43642ee87471be11feeac393bb0072023447a88ef126e267486990cf21a2569cb3b458d89ba1ab413481fb0a7a191c38a81230b9a008424b9775106e184a27ec75b056e10dcb7e84fd0b1a62bc53481bb024d13fe15e839109fd1fe621699068fef1f3c85947f58982131479e47f380ae647c1a7811505464f5a21bc2e5086e0c9a3f8cfcf218a4e847bc47ef9da63d947db93a120cd0c4e35684e1062612722c6c443056e605c41897312e665dda2c2c13d007e1d6cad5824f0b1a1614a1c47518eae20c46ef45758aea0a8a229c4b70aba15c201dc03b070e1bbc05c875081030a748cf8081271a04ec0a1917f310e114a3f2c55f0fc91fae2ed8fa887df132c02983ee8fd310048e6800328511a0e3aa86ad093a11c43fc87ff0dba1a0c38c47e586c249fca0843eba62a0faa3eec457186904260f181088fa30af4c8e4343851259fc473834311f91f3e02a90c08c270d843094343868601c23e6c4230bc208d2354c3ad0de200f438484bb0d5215c23e5c1bf28e10fbe0ed83ee853f0a7cb3f41ed83da0982397c72f11e9142eb9887c888e315a4238850b00591f264a585690f2a18b23d8c087018a00b21dbc28b03360cec20e8979076d1e3ecb2871c8e5f4ad4bc247058baa5f8219dc74906751aeecbd905c8d57317462583a518991aa6272808500ae566c971803d28ee0ba40b381d128ca07e4238802d0a1603320b5c01b02d5172642c85f10b911a463a6913e8d17357486b46678e9644ba31cce3b23b5188625b96be8a3b1474a59461b8d5a1d5c38c453f896e1d5c345416f83520e3c0b7445d8d62117228cc5070a7d0dae272830705920dac8ae44ff870e2c4223ec1f32b61015623e805489fb1d5c8b5446d83b2153c50b435d8ab61272133c5ff19ad015602a8638818323b4b6f405580aa434a05dc5dd0e8237c202ac47f00aa02ec27f90cf00a600e425f84e708be023473888ed2302262c8c689470592076413390250326177ca40948f312e5aa47e8872521a2158c1ae90d501821ab468184e12a521c721aec725097e11b43a090d721b2138442c87050e35099e04688ef133a0a749e590d90bba2ba46f890d70e4a35849c68081233e003c957917e81a7158cc4640c18072023447a88db126e0bcca168fdb21d202d42b18173070a0acc24786a90d561464a0687ab09fa1e3c47280c1139a034c133429589c60a5414d835c8177186c812803900aa0234476918101761ae435d8053312e1cbc30fc2f321ad02ee8128039011a23bc4ce88ed230223d42e5856b097e117c86a87bb21b21aec0299481312e251c7e890d103b24ba44c48f7b0176435a30dd0d309fe015423f805308be39c4ab0829d309e23b471f8f7b2302251c0ec95b51fa202e4cbc45e3ac663c4227fc47f045a01521c4c0b9080108762cc973c8177579435f98430fd6186c30f80bb32f1015631c80552ac223d446d8690825b3cd4a3290e681b70cbca82405580aa435a03ec05700f902de2ef81932e7101f6c8f829680ab418c31c80db097e11ac05b803908fe558447a88ed11de172c46d917d133a0154738856b09ca1ba4869830d21aa1d146f1807d21a2519481285e321b21d744c4821d10b207641038fd1058205e480e8387071237bc6e792130f56580203ed67509fe409202ac0b70c7211fc73880572ac223bc4ce88f3137223d446d893709ca021425f90d3219e1d3c86c812d21aa0154868946510b216248128e310592177c0c994c50a223dec01f8a01005a030ca5a40558c7202dc25f956111de267409690d521a61d3c86c875d00ae23cc4dc892d11da23d449b803909ca036c2e8967724921aac35484ff204a064ca07805525561eac7bd8809007e01f413286190c421b7c4e782bd1442323227fd98b25ca5d0c7e881d905ff4e847bd412d8e8a1ec4b3b902528ca434205bc6671e590156ab088ed24921aa447989b903264aac3f4940f0f5624b447a88db126e23dc47884ff00aa14444e282ff025a02da3ddc7412975099e31082668a2300e415682af0fe6123c354940d0aee1eac288897f12d2287c4e788190c421baa3d8c745291d01f614283012d6601f23a7c74d2c1110a6352842924251cbe86890d50072) (q (ReplayFast.packedGroup 6 0x1494b08853e876f15b4892430d89ba021414984b70d5a008c18696692e5e58f42418571006a4b6c47a8937076e512430c98e920d10ede38583a32595008e80380351a1e5aac01182e527460b2496d88ed230264242f18f2485cb401c24192db11da4604799962f1fd9008eb558d0f0eb6401c01a83b70ada006401182e507e60b242418fed2c6642421f9c42f0ada00642ab84dd0d5a12dca85871d10be191c1f988350f86163c2da9322885f15b401180190d5a12dc36e88351046249c1f9c79d0a6e4c8a172c4dd0eb64e8c32082e51c6209a423d885f229a621c29b927f0d2a18c496943b7aac223b48c084831e62642416493a322490a4e867842f076e3ba400883f30526174401c84fc852700e474482930bbe13a2149c039052637c43a3847089d31774238ce5b1cfa1e9c2c4875108a7394c16496331cc90fce1db83f30022391a217c7f707e60edc77480390022391c74593a31f460b24022945f2c350ede2418ee90fee13741db85d10a96434c3208e311092130496d88ed132a0eb49f643b79dd20fcc3fb842f08a614442ee85df0b9e00e41db8f43098a011c83e82892ac223d447688f109d24ad48c088eb06164d5c3918070876f415c807904f0b120a2416483b688a70fcc008842f1dd21fdc22984710a234e8c1648f2d321213fec3b88fa88e30a947a1912520fa0a243478c530bea44c2229cee907e600e43fb90d327460b24812953d11da4604c848f2c885f1fdc26e875b085e4e8c32082e51c624fb4af7914d0d2e434442f853724fd10be0088ebc87e71fdcb4183eb80225e8a1dbc4e923a90eb629485a6873f066cc5042ad8f9e39fa06ac04701a902fe02b824309ca02bc3f9810e802343040088243017e0e7cacd82e904860fac35484e529de00f41d684bb00ae0214a60867329ee1a0a05fcee9017e00443fb95870796434cab088ef133a23d495a98e70e960a2c16496752f0a1fe4868410f9a6202b205fc011017e519481240bf9dd21fdc008810f085e558447a88db07e6561c815958700ae090c272808525ca518c8ed90dd05920ab405f838507460eda217c0110797090c831410f9dd21fdc087801107960fccac390d287e75ebcc7343cb8072015c12184e5015e476c056991f200a3edc8bf82c903b2061c3f7963301225d9401f905d11da4a640dd917d2bb203d21dbc0bf0ab212dc356960d08f614d49b995990dba559c3e282bd087e61921b5c7cf1ded043e1db801108a6090c3e786b906d6081c98482c90796561c1f98eef21ba41a4ab085df032623d447992b5126e236c4dc810f0a220ab4a618f8087e7418c3a5828b31ce36141838eeb091216121e5c4530d7242d4772905f0bbe064cb6f98e711ea23cc95a893711b626e40878511055a530c7bb436b876e0044229805704861fdcac3836b1dde439486e9561098217642a5996b11d90dae22981510d720f2c3a5828b06d600e4ab088f511e623bc71592b511b626e44ce830b2f0a59d486d85df0326523c2438489281a15dc3d5851305650dae22983cb05161d2c3568eeb1dda177c260854b2cee26844cd92b5132a0dac3ab97851de90f2e833906508e23b4a1dbc01108fa4092131c05d07e508560be81db099e175401097c0802300448604021925624a448d91812bb5004679687f7042a020c01e95c12b0e00441319007328615b401083b720d23f5c84b90e5085e05ec2ec91cd12525ed21dbc6ad0976020c9cd856d007a650c80384c50a92570402e93230a52418c3a583cb03b60edc851841b059e5b821dbc1db09fe271c48183b687973f541e584ff132a253a084c5d921a10086262902b200a40a4145874b02120082131c4c5042a57043fb95870022409413190dd20d2177c2c68fd703b638e43a690f1313e650484b458d8bbe561cae0906909761374014856f21ca425c0f1819525de3e3c49442638022085481295c104c6627c014880b1fa2445c86742e18bbe38e47e842638022085481295c104c63f4486782e120c50f2e3a583cb1f810b862ef82e084c700443fb8215204a131435684bb01064e6c2a495c100ba15bc991852904c6428c86d906705161d2cb2d8585a5b25b1a131c4c503c613fc4df89c3138e270497b8933256a24bc4cf82630e965b1c1e5909284c7176482e9065032a59dc95582350cda19ec13144ff898a078c2ec85a8842b085479643f386b6466a10ac4c50fee13fc803958707e63ba42c2856d042a3f5c0ed81790072567c04888db11da46048be95ff0da20b3c84b8d0f20d108562c68d0f042a1d2c53d875700721c5c86c458daac223d447688db22fa42443688fd08b0b1fdc27f83f31dd25584476858502f247348684585a00e3f4227fc4ff1e5911c60c980390bbe1304045973908e223d227fd0cf0fee0fccac38ee90526434a27ecdf10cda19ec46b4471926e569a1f9c01120490ede16795fe867763b43a742e18e9638e2149c039011a23bc4ce88f5126e1314ad396c6805300f4014413b8d1a319a091cf290246417a008c011097600f4384991b262a652cae080830fee561c09d906305263f4c84990dd21c619a4145833b304e253a149d09121a63dec1db90d88277561c02e813b2332162209dc7570d5a4e6c26e850b0dba207423885690a0e3aea091d08f1f9a0ac485b40c38516235a008d0c11e5a1fdc170958700ba) (ReplayFast.packedGroup 6 0x220466e43f5997a19f4676431386260fd4449888119e50fd6675887d19dd0fce6768ceb111232f21d2ce031c020e9470b401986b600621f5c50900590f562ee85d721b50ede8f1862b07210eae6f683ab1c52224c70743ab911a222c4428e0c82a75bfc0a99929197d0d7e62e86f318b50d1620880fa86871584bea43399a6a309a189ccbd197e21e46614293815e505a0f0d75303c20e841d58c8e81e738449028e2310fa382a00cd729290e4c8a008d0c10fee006404180110ada12ec26e94730ab20fac07985530a7d03b60c08c18804f0e1c6c74015900a0e4a008c0150022006415d83eb09761ab404184e10fca1272008c0110f9e03b4736801101da39cc0088019002a009c076989f010612eca3980f31cba39f473a82933206396a149ce770e9a59dc4d092b505165e12076c0ed2c41096e0958047291903b600c8015313e020c25d947301e63a3c00c80153206006400a989f010612eca3980f30022181407640f389ba1ab43aa864132c103b6c4f9055004e0aec15283d51b05009e04184bb28e61374c4f82bb0d5a1d6ca098dc932c220dc32086470c59005600a82932c4200560088313003212ec00a856f004e03ccbd140278032005404184bb28e6350cb1e401580220c4c00c80ed04b603cc1528015004e398419c828b0e9631643ab8e910bfe314a013ce431cd6428c82e8e510d76009a079c083097651cc26e86ad27461d54079425b81da0c4c00c83eb010612eca3985650ace137435687550c82658493f825b1b790ce67248e970562395a12fd1e30c560e4a12dc82904b65132076c019010612eca39963d07462f8a00ac011002a1d54bd14015862600540768019010612eca3984dd00221ab412f97a284fb019c3c7406d926e2424036425fa74603ce32080f304fa1e3a0b4d2bd0ba23342076c0ed2af61c2cb9740ed80220c4c00c8083097651cc00a806301e605a4a7e80ec82d3020c25d947300c603cc26e86ad0a1636f428a85690a0e58f2079c4dd0c8238c423d87ff0b7503b6bd9839101da0a941ea845718b2313c626880b155e0fe2076c019010612eca3984dd0d5a216430d86470c2620a46de87b7118a16bcb1e4015802a1d543ab831301da1c942418f3321e2425c83484c5008e107414f40f1808206b45df40ed80220c4c00a8755054a1d5c00c8083097651cc2b193c50c0a115c1ea80f11b261a345579030802b006404184bb28e615942b380ed002a49fc07987c50f864d0c0b440f381e6006404184bb28e60054189944d0c1a12ec04194730ac6137435685650f1e0d542a08eba81e700441898019010612eca3985670aca005493f82a501da4f1419c87bd0f8a1f0c9a183d501e6097c1a1874b14310d0e82e819520090ce600c8083097651ccb34944c84bf409c849818d1ef9005600c831301da13743568083097651cc2b18dbd002a096ca2688290f7e0d14cb18169890603ce84b90dd03363e0200ac6ad003236f40ba8083097651cc2b1831309ba00449e2801510521efc3e0834508e2181422b82a501e60a344058d951b3636341d4901881e7115c079828902d244fc2178339215905a631490552036362c1d48d9281e7421c82e819b1ed903b626e86ad0032020c25d94730ace158c07686e12eea1ef4404944d2cd20fca076c6ad0032020c25d94730aca158c0a883130d720044076825f076e0a9436c835f0c8e51343cf87b70f8a1f0c9a183d518ba03cc0b3816918b631646158c4d0d5622141fa995081e70f5407984c1154e344468483430e9641741978f64868700d479990691f02011c1a143d585120a34834435f89ba1e3c1aa8ff91d75097e076801909ba1ab404184bb28e6158c18980111b7a096ca2688290f82658c152835f034e181412f80f1ae9e03c4818425f9926314c12f8cd286bf34b440590f10e9a41a212dc4dd0c8e185c12d878e81db006404184bb28e6158c18984dd00221ab49e2835f07aa1b6400a88290f8218140768471a746190417593691c6103b61528d2d101610bc82a80ed1a1510be4058691210d0056a2686470c2e005404a43d58032020c25d947306be1ab418980111b7a0edc1529669289a120c3e287c3212e41a49a182891f020cbc684435f82ce2f8a079d0e520ce03ccafe431380320044217947101061374356875b09760ae4a3997750a2a1b843de884106260f541af84bb2eea1b843de81a7035a059c19f8e651cea391472d8e4d03c60cbc6b4442f803251c40ba801901061374356875b09760ae4a3997750a2a1b843de88413072006404184bb28e61374356875b05725dd428a86e10f7a210418983d51012142c1f9c6ad0aca513493f860d0e3a0b241f984c5008e028c47d92f7090643941c590dc87e7120c799435fb0721f2216cc4112ac9040e1678a1a81a30e6c023803525b623d447688f1143624dc46888eb05920b6416b94fb006a235c13084bd01a20d7c08188de876f189431186db289a51ca186c387057a0e446bf401980324302172c81302ae107c0ec975107650a4e3e780111cfd008e0f181910fd5006600887cf004639fc26e82930d5a00641f5402380460dac14986ad09ba0064ba08023ac420a4c35684dd061a008c00c82e480470a4c011801109ba1ab424183b700331d543208fa31c622ed400c83f2876f0a941db80ed148d0fce35684b7093a)))) (q (q (ReplayFast.packedGroup 6 0x23bc4ca85a70c2e018c26f83a50b5a1c0230bd08f1cda06449d545a7896e169a309c3a50e0226542d6c2c90c664b2c2d6847a863b40bc73d80312e7206440c590991f0a0adc21c40bd8e6a1d1c1ea8085055a12dc2eb802f10de0044817906d21de090c02a8e7b217a02f401884df1fb60c7484c8547083e06447c2808b02564cea18ec4b710765d8c0db831d0aa50f561ea85d7098237922d3c011056e2bb4c5a45898c0e5d7a1eac7350e8e0ab4017886f002240bc79b906d21de0f5484c8023032211fea17892a87ab004425b883b056e5d6cbb184390d6249fc7c2831d28d606dc7ed42ad805e21bc30281890bae1cd466b41898022435a065c5d719ad00be15690c5005e06241ea89cb002221bcb058801300a032c2c4847f055a0154b75910088ff12dc9fa43d5855a00bc00883d50b4e11fa2ddc185070e58cc04882c911ea23b405588db22fa076480e447fa14643a47ea90670e6a090c73a838708fe32ac34b90b687ab0ab4017801107aa169e3a6859980aa59cc87490b70b1b50ec03184df13d25e3a1eac189002218ac156907a83130ab48898011005e0ab40c493c51dda436c1ea90a30b1a419cb6d8fb50b4d163612199771cea11fc85b43d5a1d21cd42cc990b0b4d062615690c500220ab42c690a32ce643a41ea90db1faa204c2a781890af24ecc4da45a7ace61d3c86d458d855a640c77e82ad002216343a6967307aa436c7ea967b030e3dfc0dd8c228b1b16341568599a0ce0adc639458d855a004439a90e88b1320ec31085230f861ee4a2d83bb1c35114e42582d10c4909be39b84cd04dd10be39b858887ff3f9c2a88fe4875b5dc415b9766855b0ab486043a589be018c39a85d7099a212c4d0899b0e0227b44ca8633272611ec24783ac855b0ab41ff87350bae1334017886f0022114c25b842f10d6508c642899324de28e41a581fd0dba4b2c02a858d2a0e0e94847458db206379477245898d4e0b44a1d8dd488a70ab41ff84cd005e21bc008845310d628e40fe92cb00aa1a5485a44538b1a0ffa217c61b07fd0ab621783ff005e21bc00882ad1cba185c30d42ad8b1210bc0178011048618aca9d8e4100720ab4121997708a655ea2c4c42f07fe1cd42eb884b005e21bc00885990b1239722ccc735109621bc1218e730b32117c5f28e6d147255ea2ccc54b0d4e1cd42eb84cd1096184c2cc82c9137e27a4abd85a7242a5912217d063005e0ffc42584cd0bae1cd421785bb10de1a0ca9d8ee88d2f3c7c5f14683802233bc43594231326219451c81fd2ed61e443cb83272af6006c15c8ee5307e3b6c77583671d6510be1ff8735109621bc008842e8b13162430bc86b147207f405545bb806262e2217d5b7147233ba1ffc64707fe00bc00885d709821d342178de50b75099e43782668b774264779841d278a3f6c1c38cab246632f2217c3ff0022640c260874d0bae379478143ff8022445401780110bae0ffc2dd842e80db0cbc2a886ef070e0604999892100da24722ddc4c120da090ca9d8e7b1de64b6c4768055132a42f4cbb96c10aa23f6a217c01121c241b484c86171de64f14c8294711fb63e140ba8387275e248cc5043ff802221bc83682b7088656dc51c8c6718f22204639402f87fe43141ff802f085e212c26685bb0e6e1a0a348d561239e35da341c52d0c4b1a9c31291a28b7700bc1ff9060885f191c1ffc02f002210bc1ff85bb262a640c85190e90d063cc439a82d51aee50ec4a846839e4219a473145bb87fe004489486830d2216ec7a44695b2161d3a348c683002200bc1ff91290e6a0b54347c2f1190d1a0e017907b07ff0ffc33d802f1e360ffc39a84c10bae19ce275899d236245da1ffc42f005e00441ff80111e8d0ffe836874d0982640c85482cf07fd10be2178efd005e10bc008912920ce179ea189560885f00bc00885d7098210bc2f386728cfb389c4c98e0a8cf7175c26085e78e6a179a339c011005e10bc42584c11e361cd4314442f8982175c21785d721021d347818631807237c22ddd90b15d110be7918e9f0e9a3792017c0110c6254eca3895c1034e00bc21790c51e56432c73785bb1f9d00be31894d3005e12ec437801105722bb4a3881a723f257043e5953b0ce63cc487486691ce919ce30d8e7b1e6e438484c8f851fb6011c2a5848d0ddd18c63188ee88cd3011c179464780224452318d0c1002218c400885d72ce6435c39a8de48c633cc434d90e88c5721bc41d975b03860adc2219777190a51b470d46298d4e0b6c8bb8625ad4a1bfa30dc7352e31185e87090992ac2470435e46138b325c1a2f1c4d10d4e0b6c9ec45bbac5e45ecade458d8e6a21bc2eb858c8b53011c16d961a8b1b212c2c4c5ff1c4d03ce70880f30b1222544418e3c8b1303cc7088e1910f638522c2c0311cdd0bf6c8885851f5a0bf22c2ccbd05f6321a2bbc0150722021c24e43b7afd60eda29fc49f32c10fbe0be83ee842b153c10a444b834e112a134c4db04d10d0e35a83428a7312fc3fa44338f6610ca064c55f01910fa639683e88a4b188c6824439839210e2289c7331a5514461aa93968a13134462444fd89421c4a274d4fd33010bf617e8c7e8193032429c43a5883a0e921f9c3f309d222344498cf089d332fc4428cc088e34d4cc3a9927112a33ca217d0c30ba64312039c0730bb25f32208ccb719ae) (q (ReplayFast.packedGroup 6 0xb54353943b308223ec380435987c60d6484943e3833a34ea1ddc3bb212606147e943bb833a47ba1dbc055216e42e485a8f770e96353a1d2c533011d0c7648c919081d703ac8314051899e17542a5938300a226d4350997280a3078c2a59383032a26d44dd9181132a65cc49794832d5202942d586a3046a0144ac783fb083106e60dc813d1ae90b3629691ac853f19b436142538376096210cc493093e13ba10bd0091cc204ac7b441e780aa41c2091d4f311d90436145810c81d703ac86a410dab0e43b2075c69721a21c5c1dd80eb021a430409190d907361d14260856b03ce40942ec9675133a266c29389950d4a595c90987a91fa25f9cbac87e708c6118494f41f582563dea0f3c83300aa1d1426084b901061574cae98292c06173caf1899d236240940fa90b309be127434f87450982173caf189a1256a26748d8965505121d1402a90b309be0c1c4b582d12c3e079c86b41f59cda18848d184df2c3e39ec0f3d4af2fb1048e07587172182434434b83bb021a079c3a290250bb259d44d089a3256a24bc12980550e8a0afcaa18217024608640fa42539cca5f0472941e781d60eec38b869721a2079c0864219a6920b2496581d925de06347bd4217a11e3ddc0f5c41b0749079e0da855d097227ac15f8d170026211c0b8947b040a0b32091d65b212104364f5810d20461b747bc88fb042e246c206410d8e8a085c38540eb8d2e0eec38b90c10e8a03ac0868e7d0512015485f957b05923c52086c9eb0c264c02075d0c10e8a434426086970776079c09181eb0736070410d84b9011215ac2fd84ef2c3220cc22380eb0ab6156446587b90f3a086455d82f12aba508c6fe8d291bee35cc3f6810c843358643dc84b909de156c22388330bf6070442d839907c655ac1ba82530fc20864b078355251907ae7ee81eb1e71048e0f390c100aa1d1415f8123063a13741db874683cf43043a28697077612e438b855d03ce13bc73e8eb91e71079e86087170e8a4344260829f1cfa3ce4855804703cd0a7e34b829f07751d46319972e8e8f07ec6e147359f9a5edc85e43aba56a27b48c083aa8357325c79640ab835615740f9998b2ede02ac24994452de11bbe81295c91fa107ae0f586ee8e473874796431d95760c7238bc6972f920eea389d025211e05ec7e643bb87764302385c211150230fa384d3151dce17ec0e18447241e09547bc81d903e64e847e74197a62a3b9c01c909f032e16ec7e74197a62a3b9c0d589cb03e6065cc02440da4ba3f3a0cbc1971ef104d62ec813487771d14c794197a13e0b1c0cb926d1a35085e25c94e5036a004c04c9539108e36bc10b835505420afc1dd8adb05f9085e10b8d7b331e103417e429f838212e42fd855d1ee65bc4415947b018a62920f3d8e525360a7c47d83a103cd1a5e34b90d4826b04d4c984701800246ba34bc697219d1bfe64b8f288c430a940a786208d2f43442a590c10e8a130434b46fd8862561c79b46218c4239da379c21118591bbe9f382cf11f6029234bd6770d2e2672370c4cf01a91b767378f2b262e408a128c1a504a11b6eb8b8fce81ab00c406a425f89ba097a36cc28b0c3a099235ac0551ded1aaeb1e968125951aa6a5e85448d2f29f4a784695a3b2231a341d42307c503ae2fd883301d519f63ca99668c5729cc76846218c3a585230dc1e3136d185e0c68cf68c2717ec0e184471066611c12c88cf0702052a302d7f91d0116b624c878e8b4f325c7984589898a38722c2c2c905123c521f4c9a107d2266a23fc2d50aa910c601e8a3287d310c495a89ed07d1104647a89ed256a23b479883e921d10f5602a910087571cb435082d509a235447e391af21f6478406396dd0dfa09b4b36804f07fa506a18ec2f11b690ab620d8d1513ca255498840238046434205ec4d1298d008e011831d017a00bc008886f0c0e1042011c2ad096e0c742ed80bd0022432c42584cd00460ae4aa18f792eba555c7e7402390de00bc30380bd063a21bc01785db055a0044865884b0756427c25b8023010a479485884df01963372011cee703223cac23f80228757004486584cd056e10e47bc975d0b123f3a156c31d017a0eac84f841f005e21bc30285db0022432c208884b0cfa0f5425d82b905590eae017886f0c0a0c7405e8011075610462ed886f20c2432c39b8423109619f21d5c02f10de181418e85db017a004415b84110756212c86543ab90de19f4713841324de28e41d58ecb0645104615b802f10de181418e85db017a004486590c3109613341ea84bb11d22bb47bc818f2eba352c0d98fce87ab0044861886f0c0a3b9c0c9854b2196133442585db10de1a9c1ea82431cde1614a9f940d11da22344878bc513262dfa1eac4cd1e56078c16d8e68863b00bc05e9038855b2bb46f040cb990a21943ff849c817b00bc05e874d019502f601780bd019721bc30380ca817b0ab405e802f00221cd418e43a582565e6a18ec4b71de640bc83695c1057239ecaa18f85292e555c7ed42ad805e21bc30280cb005e21bc30280bd00221cd426085d710de3bcc870902f20da12ecae082b90a96534c73d809915da01040ba84111f0a29bc6b6841302564dda05ec0bd07aa0ab426085d700220c74836884b00aa13ac82f899b00c6137c309431d8982175c017886f0022090c18e884b23ca4094275899d1336) (ReplayFast.packedGroup 6 0x7a673d8f851e6e177c0958c9b08264efc477899d11e223ac4769181006e011c262990900e25b1c16493fa83ab015485e8fdb08da2f8a0cbc8ed2302507c7964185b2ee07cc98f90bc82ff201424e412d89ce0622079c05708a218ac03b40ab89c6015c04284bb29ae53b497e94770de20bbc998936104f2125203ec563328901d60e1882724c1013ea799428804b0094831402fa62a3ba2012c025262a00bc055805d00ea3b9c027957b03aa137c16480f31dde662cc8f8edb0516119c759830d21aa0044998404fa62a3b9c235872504363a6c26282cf00fa3bbcac38ef30d4e468ca1e862517760bcc6c28943239618cc13683fd009e0a141439171129e5a844b18349025a0c2426d898113b23a9c776966d0cf61bacab8407d9d360b3c773828b08ce63e486a80111de501d60558025262a01d4a32957b03aa137c5f182c901e6662c0ec8f1f057a01f463298e713e101f684f83471f9e1fc40c281bd19f501d6055802f00ea05fc03e85e71e6d01f601780ab004a01d40bf8abb0e4a131403e81970ed20f8c95090f709d61a442eb90992e4a43a20cbc3e331ce43ba03ec02f0156009498a807502fe1dfc86a82c10f02065c03e417f8e4a0044ac390d50d4a1624a908f3280eb02ac0178725043607a4795958705060b3c8658285050e1a9c8bb84d100ea18a45dd9433025a46c4166876907fa3de44f4804f146e43340bf939303dd065e2fd81c30432586422388332ba65a842808db907ce1a1431f87c7243a2322055c025262a0dac1db802f04425194055872521624314263819700221da486584532199065e01782212e863de4a3290c5032e1e04272847d0db64b92110c22100aa3ca42628e1d07c6435400890bc84433cac2de90b08287212c31240ab804a4c540178725015603cc110836a81e700bc0798833088e58640e185fb28ca09640a1969f2ad6518c34188c88157009498a836b004a00bc07985fb0e4a08841298055211e02ac01c85bb1f99094ea32802f01e642c48638197218a131c2898646844307a402a8f291a9242e20f4cf2b066a431a0cbc0250bf651948628709032d01f6437931500fa5a6c04688f513da07a426d96a10c6611fc86b41e991da460447a89ed0b96131486b8dd3308643ec06385a3082101f6096807d0d0e094a03ad0d500ea558203ec05d007e04f40de8a01025a5164343926d08f1009614981e9004a00f48608221002212eca3b826f07fd009614981e9278a519401e90c100fa004425d954d2ce651dc137802507f501f614981e9278a519401e90c1005e4354131877f08620a5c0df9477092601f214bd6732166117c012867484c700f495d41e9852600f4860802f0e4a0884008994b2a9a07a47978f371e223c9426183f683d30bc455d8a53098a42447e881e921ad088614987f7007a00bc110802f05261fdc3bf803d04c50a4e8608293052e3bac02a90b52af6075416498e721b90a5e14990c1052e55ec0ea82c91dd2639c869429785265194860802f0e4a5d0c7748055216e3ddc2608d4e85273ba4796840d1e5a0044860858921a903dea33850301ed09be296957a84430174b5b868708ee124ca3b8221012d094e26d96a0825b00fc09e8d4c81e71e14008878280eb23d41d588ec805f418c03a90c10e9a03cc017946500223cb417898f0811f4d8c047410d817212345cb40f3a0c601d486080f3052e4c5486f85dd0e9a21bc0868f35025a4f1402b94650a963f642ff82a3176e06fca3b8d450926060c137991f1f0643cc149843f04a5043698a90df0e9a027426280550e9e42ec4d08367256a0434b6542a390de3d2c2ff83ea81e7430403a829705461d3498a886f1e5a015ca328f4b0bfe0fac0df968728ee124cc8f80f31c4a106640790ce81e721bcc51966b2aca03ca1f5c86f1ae2210c71242a38e9a4c5404e82a306ce561c0a7896b19bd0d9e55d868e8547015404e90b50bba1bfa14bd063218201d43a698f280eb01d486c427780aa3cea03ac0750bea0d9c01e87f709b60a5c03a83670fee017426d803d2d42575c03d814304ee0a8a1b3d0631dd20d9c008807528ca10621b3d06321aa3ba486080750dea1314a32872285eb11d422d83ea852f5adc14b96a110ba10ec34488cc835306a412a4253827a094a03ac0eb002201d425d994b28ee00f498a81bf05ea0d9c29684ef20c6448439c97ce89df13bc831452d80ba0bc45f195d1047609cc03b44efa1ae130c7e883f721210d9e0758075097651dc0df8175262a646cca5801109de41741b3908521123dac7de855131c50d9e82e908120e20d9c7dd44ef81d600444c882f500ea12eca3b81bf262a652c1fd802507ff015487f4025804a428c84e854b08be603a012d0b308be0d9c0128fd485eb03ac03a84bb28ee06fc0ba93153236652c008909f09de41dc83a8fb91ece0bd41ff969289df03ac0088075097651dc0df909f262a646cca5911522223e2c7f180b92dcd0fee02a910680eb3ba486084ef00ea07541dbc0552165075602b980a80eb418c075807509de430400883fb21b2166402a84b72e8617ec41796f121663f44b9d8f7a80eb13bc86080eb20c6004429697430a4259cc1fd83b71992137ccc580390216308cb9c81d5106201d4676452d9e9617fc8298cd689df418c075801108333cb4206c3e321ad0fee39c866687c7))) (q (ReplayFast.packedGroup 6 0x3fa04ac72b0d42069c51f8c23043a03fc0fb8d652b26004c8f18093012a311418885f508ca305416d8f3883ab069ca38968f056a004c04c9569092e05c41c290d50e5603fcb3b899d23625c1207fc6691e61036e05d80a101b603fc81284e723ca130c2b581e9187207bc0f6854f03aa42ec8538be30d4e0e1c0ec8f1f14ba12449e041ed9f8207b47ec41ef857212eca698099008207420f6c4c30e560cb20f4c5df09ce479426182cb194a3f440ea81e929a6003c0f786a703d907be7bb9497090642dc85c84e329ee53e43b6991f2d6907b62ef84c317c607649d8892923223dea0f4d0bb1f062f8c353812b03b208cc9d8892883ab130c350872b1d0e07645f190b282c3153c26186a70b5223ec48d89670016058207fc0ff0175036e06d80ff09ce479481281d521aa0ae4a6980f1001e5d2c26186a703d2423c1ce8f7683d3177cabd8be3059207640f491911efe152c52693d883d355ec1648941125507560d9965d21a903fe3348f2c81b7139c39580ff23ca07540f4899d0986036a0f4c5272362600c307908e83ab1cac35084c3056a64f40d980990126124c00791db059207548148a4d0439075699f96c681ff075439584c301fe3c5c1968f2483ab0ad40d986690e56130c78b96c7133a119429391b11e72610cb828445313103fe02382db0e56130cb0d91811336036eb639024817702ec73840d38a9665ca05dd0d701aa028406d80bb1e5a5e8c07f80d3098a065e848812f86423f4207fc761008e110c15a832705923552069c05501fe069c3b08047098a1a94069908f102a04bc02091f9018a4e74249849709320764a55988327e104be847812f1eed034e07f81a70ec21374320819723f2125c0694197a12220547bd812f865e066c2d040ff834e1d8422182b501320cac21b84973089036e06d90d7204a028405d8f2d00aa630c85984c50d4a199409640dba1ae0356273819c81a752ac24c91e30e3103461908f248177139c05d8e7b00224c7c9d496ab1cf20114736845f097e034473a82071ca603fcbde8e4d05963992068c4e7002239e49d4800f2d5639b422f84bf01a2396c35297a7249239944ee82b5084e344c73b40d1a78a5a3c72997bd081502ee27380d1204a015405d80d3217a04bc98f82e7015e46140ec8207041a52c485c8fcd0ec20a540be83830652423c2098815268a0c82069d6ab21ad02ee812805509ce02ec85e90b7025e4c7c9d482e709824614352805f0cca42e485f87611a26552c15a832901aa08148a640bba04a177cb5590e901a643cc15c94d30976010404c8f85017604ac06d909881a743a42a5957b059259cc2b584e70d4a4f643008a6e81a34f14068951d29fa54d485e800f008a117c25f968f0cea065a068d3c509ce0344069812f08be01340cb819d802243520cbcfdb21e61f2cc82909900763e12097d0bd00225ab2069c0d1278a034c9d4800f2d1e035422f84bf289646147eb97bd212d035685b8fcd211e130419040d3a17a59cc7ed845f009a19d407f82cb1f0903469e2846b2d5655ec5f190e92ce63f6c16481d90ba20344b5694e70642251484c891f0596500c7c240d1a78a5aac7ed8be30f960ae4a38909916c659e46e040bb859606cc33c8f8481433ba405080d11cca067450e88f511b602ec73d80d322ee3912069c039017639ec10c8e79033a2874477899d11da265447a88db2936130c02a8ae91cda39f406a87711cb6177c3988e772e5e58f432286ab259639d410585c1296216dc9a340bb833a287447989b911ea236c2e5803909ce004473c8815071639d40698e450176015473e8e6d0d4a539c21382c91cee19042f240d181a204bc0cb9560825f034402a92db11ea236c859949b2af5034627381893186435c86a80552ac223bc4ce80d12165048e1c6932a8143028473840d5b2ee2f8c72981d9030e6464353984881a701540ea40a181aa0284059c7931e59028606a84e7014202cc00884e72c42630c86a953f11de2674068c319025902ce06981e88143015485980d509ce048c00882b71e6e40bc221848321de1db402384c50736034458b92db14360fb447688f105920b5c8c088eb0646028414284bd06ca02ca091c12321aa4b6c477899d0632435c096d83921b1048e091848321d9048e8c290d281ab139c06a81232c4200c42ef80d50326045ca9f88f3125a23d446d8937032600c435382af2e0a0b2496581d9046a4644119806f11ae0b74130412382460adc096902500aa1a9c96d8a4d11ea23b4a5c88db0d3242da096d8c30eda0eb4812412389ce588486a92db11de267457486a711ea236c4f685cb11da130c39586bf3086599cb3b87a9101a10a4b97846308c218cc159897f0df628ac55e40d5825a435c86a83b705ce0354a9f88f3125a064c2ef809d03de4b2c06781d9046a08cc09781292a7e23bc4ce88f511b624dc018839b0632539c1988ecf04d626140f688d681ab0154273812300220adc06a902f037606147ed81871825048e81280552d5a048cb55944b090642e2091c055030a035485e8fdb037653f4ab0854f030e28fcb39812284a7120c8154221a17a40bc84c806309be65dc8ed842d1fb50866395967083df177c96581d903ea08ca0ead6ab1cd9035602a8f85205e06140ea40d3aa7e23b48c081931e6e131406a8369298e43a40ec80d31fb5) (q (ReplayFast.packedGroup 6 0x130c26d80052d4218cca1e8ed28077001401d8ee9007a0d8a01dc0050076017426d8ee9010600f4b4689eb15b20bd201dc005048609a414e86b5007a5a344f5827700760fea13bc055211d00ee002807b008a0bcc01d4269800a090c13b83fb00aa09a485c403b9e523c2c01d8f10852300bc0024287877259d2141c24304ed09be02b967d09c608348ed933127a20bba136d07104c2440a134c2db08cd08c623283e8800b39c413683b7000a09a4118426d800a08c43a282891d6e3cb2135c06f17e909a6abd87450b09099e2b1849c84c71c4424e4261851663e2129c739098a50f41798633008a11da118c2311ce108e6168820f841e3e52118d0d5000a139c008863721ad088617c8289054a316206ac4e101a9087639c84c30b19025625b808309b6155c24e86af08ba07042f79461012a14aa107c12b208508069e1823083f71d849d3412382460a420c2c55d0362196a0c0c387023904b61c384c5023b076c34988fb2a56001cc6e82b281db17b41a989890eca216429e8537041e4cb4076407589b601d208bc4bb0106138c22e8207327a5d14a5b932881db100c46540e7a9c2043a049c041035a5b4c049849702a9035642c875d0e3102ee260906681670b8cac4409b870e5cfa04ac537048d001683180051ce101d6906847480db076c5dd4005876e01b400280d4801b55140064005b18601b4b558f2d09ce00140368095219e02cc03a81b527da3e8cc1c801b2b3a5f4c423407580ea026c1b140759fa2011c262902500ea4242059d2dd0137003c7d14075823a54aa036c005012a01d4036809b07fe56ec4f580b3204a01548478f77217604ac19782b92a0902ce4f5953b278a1e8485d90f31f063f6422f804d0ced026e05995bb13d6026c8128055217a423c7bb812b031a0cbc0118fcd036a52fa04dd5bb25be4f1496e800f2ed60e44b3981c113d600d4add80bb211e3dbc04d8fc081771a94b3980bb1fa20e1c07640bb9f0a3ddc7ab8f7f08be5fa42a893d48167614c85a409ba146117c0268d6280db001403a8095219e026cadd89eb09be3b0c25c8063323e07540368147212202cc0fa8bfb18020ae4b2140b3a05a1d4c15c8c6480db27ac01a953b25be07043d08fd91f06439c1c38181156e01b204dc00500ea025486780b313d655ec0a380bb0622026c60380d183ea409205dd02503ea2fea059d5bb09be3b0c4f584b92af6020c96f962b03820c44bb8844900c6137cc8f81d504d6098c06580b321323e147ed90f7030262c2059c72b03f632aa03acf2d008e187a011c1a12be22432002c05521660014b55805509ce001400890d52166008c04a80051dd2433cbd186411e5a00c426280470d4a0234c2088ed11de0b248c0899d26ae01d40ec8a8125d243448128ce11ef501d626285e5204a01963dd90d8804701548598f2d012a001477490cf09ce004486a98c3004600c486887210259008e100864104d245343b084c509ce004496d88ed230264249ab82c903b24b549d293890d6614dc03a988e800b02540598ee9219e00141db90d70176137cb97963d08b6008c25b80d1022e20ec81280e70aba06dc03298d4822f5c5426f84b704a6039c2a3804281cf00c486897551fa1034625b84df00c602142ab8537093a1abc38892cb0b6e098425380e70a3a010c256402389ce02ec0118dbb21a9008e011902c81770154018826704d500161db90d71dd2433c00280bb0eda03448128117056e5d8421c862300865aea08bc4b709be00c404290d12eaa3f442ae8547093a010c35796ba81a312dc26f8063006202142ab849d01a25d8481290910322045c86c882f0f16545c28e823881a3137c04285530a6e58f205dcee9219e001486a802389ce36ec812400580aa00c4273821b04ce59cc0118185044242f48748fdb01a2098c87990f7000a105c2eb969c80470154859803100aa099c27399772af60b24131821d0eda034401180bb2c663f7210ec21d21a9099e27194fd04ce5cdcba3908f059258cc7e6426baee25cbcb1e834f069a5142133c1c3088617bca9942638bf6113c3bb806329fa5dc4bb587d9284d02ce05990d684c3155c29b85b70a6a20d42c7421d806255ec164808d11ea27b43a885548433101c0ea4095812a418a105c4e70e4a1d0407540db84ce03aa028c19501b601420f6d18103d907de477891b2f9654f20f6c1e301a61bb4aff417f900605fa0f4c25d005907561c988030aed043690182f681ff2774c0140db901e1d043d740d18eda0eb201dc45f007502ee2738023215502862b1865c812b39c405d80a101b6025406884c30d4e03fc086909102c3153c35397e911b612344b2410da78a3f647e082b9320a51c4a6980351eae003c19795351faa17442a5810d13324f6410e893905921c94a7d8260821b117c59096791f9903fe04a80d1278a130c0cb40d1a78a1f2cb4782b5037e003c04c849321aa1a9c8ed82c90e560344a7388db239626844ee86c10ae6599a068c6a723b60b24a9a84c301fe153c06840ff9faa152c068caab27b1025607f80d1012a130c0b0990528e205d43348f111e4a3c2c2a7810c82c33cd47ec8161214d034607f8095098619a40688f1081ff025415a81bf0596304c3348f1103063c2a04ac1a728e2075404a86691e69025604a86690e563c94c01819b0b963c2c4d08fbf2cee) (ReplayFast.packedGroup 6 0x278a012c2b9004a5c3a02ac77901ca00f414e919d00fe016c02c83248013002477484b9262a070402a85f92d92661cae7962b2642381427b80132732617c3ba876b0f7e490cb58817107a605a202ac05501ae4c541da953b012a00a4076d3d301b750ec47d409589a20704a9d93150dd2036c6ec809505aa03b40a1810880ab062486a80d70356011c02a8d230051015625c92dd23f2112c00780f300aa04b428441aba62a03aa0c4d315076905a612a8259308e497c8fd41438e6e050a09ac1c31076617a000c0010c0904b600095fa823b000484f410d80021212084c0011d0503fe0008f8a81e700047e740ed80023a12075c0011d01036e0008e5e81af000479f402f80f2116c24a4009a19e409403284b10dd217e477496c9262a070400482a52642381427b84d32732165401790d31f421efc3be852311621e6c3258a2c80135b24a9d8008817f51c43b991bb0572092c195810d064d02de3bd930680eb12d401e96972dea0c6cb5b40658002430202ac1c10972561493087bf00e901463b99537144a0ae4b8487bd320660ec420403b80024442017c4b72c5607042fc84f71c0a536a014c00120e500963b995372b9613da004d321038217e4add983b2d610016017902480030194000800500aa08748594005a0c6001412180019e5a019400087390012418a000c4e700a2000406b80bf004a131401c803b016e4192000c0d7017e009410d84c50002001406d816909d626844cd92b5230203ac16a8135018e4d240ed90a31dfa00a47f540eb898a086c0b484eb133641e40f6907a81b7035c05f8025098a03ac06d990b2d8d036e02a80db21fd03ae26297ef0ce5036e26d8252807718c4ab088f511da4ad48c0803a81af1a6c05f8025043602742738001002200141db80d701b603ac01e994302120bc455d80ed08ae1a343038df881db139c00080110ed20d9a075ced3026a3bb206dc00500ba000405f84c5013a139c00884db157611dc31996b881af418c13090d2817f0194004c69b00120012012c4e7004a000400880738d36435a032c4e700a306240004025a04a139c002802500131824000d0d5000a0edc004958721ae0edc0008051043a3cb2028c001000a0f2c796403b85aa031c113830880030edc00280010012561c3454009800200e404688f50b961e8c8694001807600241058ee90002014405f84e7000a0094812805500ca59d44ce91b101ae01cc37e84931e52609497e40d780aa0194c859674817f01440048ee91e36079c002407380aa001437e8065217a3ca42ec828680cb00147988431216d0146028809d00760024105800100aa01942ec81e32cea266c8c095ff000a2aecac386ff20bd019600284e7001200948124051807600241058ee900020144262809d09ce001401290672052015485b958721d2348416a8277308618cc40496a10926127c03290db06760fa4b63406583965c0c2d340518076002485184e7000a00948338065205100260008ee90012001401e8ad905050026774800100760014121803d15b2002405f80730436078c02a86a501ae42d4028908f056a19bc37940d780aa086c0028243007a0d8cb468713025901ce8128005007a358486b4009800a090c01e8ad90a721ba439580bf01ae4094cbe85d90012014c275807313365a3439a40d7800a00f456c93152d1e42cc35090cf2122492407f40bf800a00f456c83d4817733948554073800a090c8128f29216a06e4028866f211d000601d80731dd2139c00282f9004a1d1400081690176036c1d7877e8177139c00282f9004a00040b481aa8003001401e84e705f200943a284b900025a34c6f9477017e072c079877f01d62abc65e4001a1a2139c00282f9004a1d1481290d31e5a59d4cbe899d000224cc36c4073807600142738ee901ae03b40128073041602ec275899d0a4e1e8c83440ed81ae03b4273860102d2053c4b58cd281db03b406bd063000a4c54121968d029e0844540896b187900ee08e803b045a139c0028025219e4b3406b84e304625e2c02a8745000a3b94ac38ef32e5e130cb3386332f7d08c686780d7000a3b4c0f3c43103cd035e2738005004a4b3406b8745046209a402e84db08ee18cc64b86fd09865efcb334231800a3a6c35a84c52b0e578c1188ef281af139c0028025259a015482f805d09b6561c23b906d0c66599c4d089ed01ad09a602a86fe845b047401d8ee909ce001401290cf259a00f486990632bd228cc0d541b9a22e01547e6411d9dd20474002803d15b20eda08ecee90076433c076811d21a6001439e90910cde0014035902505c208b208ed2cd21a60014035873d0372267408e84ea83731cf440a8527271d03b68678005007a5a3c0dc80ec823b131411640eda12225ac2a68f7a807700ec77484b9000a1e3425c852f000901963a28294807700ec1488ee9000a00f425c808309f21a7cb46836306c20e5ca3b81750486409409680ed2b0e0014b46803d06c6090c0a780651e4a3c44a898387194d0196002803d097251dc0ba968d06c64244262806513b604747eb4065898a1e944ce8064825b01548478f29025a3f3201dc29100760a4c1344295859e57349a44293a1ae00141db84db08625a843199063204a3cb413bc72b09860b5423f89ef13da255448189a10612031c11395e284d300ec1b686b51e06))))) (q (q (q (ReplayFast.packedGroup 6 0x5040ec98d31fa1055626b8767004a05547748ea11ef6433c4b5854d2121055668f8ee8804b5c4c012954921b242cc7bd90d100a605546708ee882ab434c39d8ea112d61b1484840b582aa02d4a1642118422086c25882910b9e2e4cb718322864b106c40a83b286471a3461a43199ce2019418c90d5064a561c01c90d31ef6433c4b593bf11ea24dc0cc8322864b561c01c84b12c9660bcb7990d320c6409486c828b0e5e0232191d5a727290c660328e711dd20c36124946e860b1efc2814249807a5924a0382492c990bdebf5839509390bd63ca986285e71a94407873b25890b963b3985084fb09f413b875f0bfa0cf424c96f485c312c427c40818ece020216ec763306509de3af9283093209da13ec76704125bd4c1d849906790996132939f27c909de26b864104fa3e8a0dcc4b504ee06e2033c75f09ae19047d196f500ce16b216bc8f511b64f9214fc815053e4b0a166c73b060908c62f580830ada155c27084b92c9251bc0e581d32a92129411885c320061404a5242cbac92071ca3742b3810e157424e40118022135c25986ad0106127406d894b0a16180ccc688a11b79002600884d70966036c35685b30b72127478780088557004426b953685471ef4306862c85330ae4b8742978d5a004425984d701061274b24857f01d50a5600884b314050a4e2ce849c85230be461d85f70c5e1f72143c7630be21e1a141ca0308ad09de25a80832c9a5a8ca4296f50b5e1c0c155426d8962125c3b188590be25014622923b023e4f32134c2f921f9099e16781e3099e02949f388fa84a7011c129421d896a64ea104c75f09ae08720e9c7633115049e1ad9485018a06bcad0812703a60d5c1048d648373135c27881b92311087632096f527da087427b41d3807e5a8ca4286490a7615041ab856529b1017601f96a300ba561c324919a8383074c0e042538512239c25e4139987e30ac1808c34824f00fc09c812728ce5db2118c5eb0aae4cdcb6a409f940612643b185f110b227fc04f8cfc845b08b469941c18962135c043855d0362031497494ad29b212ac1c796f90a36070407c979d0bee0f0a116c4d71a49074e2f584b109ae021c0e942278c3a2412110c76709ae5214b7a96b709ee14f42da84990532621c38f421d8932619a105c9e113724ed20f6c38707dd079ea4589468143138405041d386c20702012c4b1234e00920e0c55d010e146cca341b98ec6180a0dac76310b217c4465416d896206120aac16d02e610f4305402fac92010404194eb09a6017401740f7807a1be4b2440f1ae22420a00ac0f1035a27ac47484bb2c92005426a81b4802b03140d6804102aa03dcb1b96f9002906d647480a0835713541334015835a03140b680152f0d068e3ba988a83231dec97d402983222044960402580520092034c08700d21ec205fd96d21550146ae08773017e2894b988050834306fc15a970e831b428cc2a90ea8313187401a828d2f59025626a809482ef01ac11040abab8202aa0aac1ad02a905be03582168077074c01d4169895214fa004c0092a1504b60048e3082430d34288400d801a559a088c00d28e503fe006857081e700342b740ebb266004206fd18b0021036e3ac8010818f065417240bd8a4a36fa051c6d5252101d628a883c80d30444034405b834a095202cc56702dd01563b7983280531de4258803f233a0a74c42805b025a01fa012c29d09621de4c42807f09ee04b42fc98a8801b12cc008400989ae0042000c0091dd212e410d8055000200940da855d014600040b4821b0dd20bc400680ed1ce100360a381b509a2085c7b48e61008e0b6c006402580aa0004012802900b201d447480bd1a4601b47f740bd80da395203ac05905aa03940e384d1043602f4023828927a606e4b6789010e4a4ad4aa4830315020844114862f045e17dc67f405981ca01b47dd4029800200a40e595bb00b2393c0768f6880b301640798e5503b6036c06340599cc23eec05c817701be34e428783b120f500a601480591c9e3dc403a8f6880b3016407580f3825606e2075c059017b0b543748e670312395202cce611f7642440d08907017900a610d814700b21de48489549150208445fb8f7b0256063472a8e7f07123a22000c06d01e627ac0da80eb0436051c00080ff037200a409083630026068c4234121836a04740d5861680ab009410d86e900ca53acb24968d00aa594c0ba8a810422070416a8120838327ac7b4907b20e20e247dd41a383b22eea051d543034652aca6c85eb1d8a0f1c9ae400d9776028c54a81d9001a23ea0c4c41b05e206220dcc035008e0a2447c41ab89720cfc3e087c72f3d06261cd821b03b630bc53b8c7e82430bc46174025804a3cb2084c4c90a250096012810902423a2c076907c824309848314109804a020c374803d00ca048486984d120c60b54399828b093609b203ac2d505124f4c20d9518804b01d401295c11bb901d679680751bba0394add814f02d24244084821b01ca051c86a861d1ce206060fa8c0482d356ec07293f682133a2c7c880231fd901d601e836329ca42440b4807521a6435408490b282d3134407986a702d105ee3b7938482d305ec0c041439dfe120477b412189a65214b51845b2ca60482096d37907025372084c4d10e4e1022004d0cf0012409204ac5eb07621644762405989a6) (q (ReplayFast.packedGroup 6 0x409402e80111dd2019c7388047006201a47e8817903b6022c0ac88ed11e6121c8c089b90102433cc15809f21b10206032965300b901a686a805d00223ba40338e71204a01940018005013a024c86782090326434c04080872121019e0328003000a0294831806705ae1bba033c0050006019405290632b0e434c39f9025013a024c09390cf2122064cbca841b25864364047869f2bb9004686a806500060044738806700ca0014072906321a60a3c4b5803504c9019e032800501ca019c831405da04a43540328005013a434426781e300d23ba402e8e710dc20564867817901263f4202ed02521aa01a477490d100ca000c26e8005290a14a47af90cf09625bcc02e4069a1a2133c0328003000a039400890631ce2011c03490d30e7e0842034d02521a2078c267800300ca0044738800501ca418c9ab88ff138212d426e8641250608b403484730b9e07140e397db044903160819560817f12cc32080be818306740019485002203047808ec71dfe036c079829501d63ad478285af0b6e076c3a48ae3022103060ce80111e024a5c76a40bf826604b2052c03f0441009613e85f30049026e144828b1d15019e04e800305f2019a034c1ad096a4a0c11693ed0b6e5502008c2cb0371000e034809b0022019426b90b31fa2029486a81550966560c4ad90cf00064342052d0b300a6117c04d8fd100d2004403291bd0d4a418ca84876730a24342050c13d1ce1026e04d80df21a9026e8598011099601a40e9800508be3efc86890cf0a9653cc4d84069800a004403296c91dd10046034809b0022019485990252ca6433c0a08fd080d3026c07990d5204a01a48594087a9222a12034c011013a001403280930136158c86780a1212220548488011013a00140328093219e064c04d8563018a03cc04380692dbe076447a88f32e6a25ec4968385018e0ecc86c841304da0a1a050d88d03b201a204dd0250022026c85990d11fa205e43f4409b80220194002809d012642cc86880a5219d024e04384d7038212c42ae86ad093901a61d28193219d00eea7980c0802301a40508065000a3ba40728011208240cc8048fa711d20fc480a401180223ba400289eb00d2028401d800500ca08cc04990ff1fbe42740ed817d0135024e25a808309ae132c04986ad093a15240788fd103b605f41f780210f9a0e1c2cd80bf01d503c67f486e72141024e7f7911f03da429a01dc065000a039483f907100763eec47481db2122024c0784069814200440328005013a03cc0348f00814300140328ee901ca0284819814d201102860088ee90142001403289eb029a43fc65491090ec6665a050c065000a03948314069896a010404181ad018a158c0d580a12c922dcc0b886b3078203d4cbf825d00d1024e30a8946802301947748231000a02740cb8011208240f400a88e91f4e0ac480a401183ce001404e82330126004484e910121fe08547ef4011813a2a040028233128e23ec48d91b10022428c3688fea802300140328233046e347c0084237a23e429c3828fee80230044075423391d243520cbc19704623ba40f38065000a027483f900920e200ec00a88e91f7607b48484231832e4094868826720c508967f4861b1f85079e4f58004832f019400280e51dd100960128276810354fc47888eb11ea172c0c98031008e0a7c244848f02b24714112808082ab036c86a4003830e014c0f88003080102960c981e30749026e1678387221e1b4c052403781360c82002c0df000900ce06d9548800b43547bd8037000a055401980b520c64b6c47a92b5032e434c39f828f2d95065e83180650be602748de8277216502d61728064806700140aa8033006e011c032902503ea062c95288ed11e223ccb29918122fa23ac49689b9219e4a9c04f80711fa2436414285632f2a17849a79063193608cc243848b0ece107c0ec92ed21220b2405a4155806e055403299871dd105560aa902520c600140fa825282ab0194c9b8ee8806f3dec01b800502aa019486884cf03ce3ba40e990cf277e066447989b919ca4364c1d819683cf434c0328047096a283486c873b03ce418c108c28f2da1079e03284b5141a436409881a11ae206220aac005006600dc023902521a2434c0fa931711fa23ac040c28d00e100de7bd8005008e020486884cf006e3ba40e990cf277e066447989b919ca43640aa983500c9074e0328131032f38748314037899e01943af84d7008e12d4a7493072dea433c86c90b308be00dc0aacfc920c500de2a5806503424244a798036810300140238081204a33848684081800a0194774902521a207d40f1825b262e433c47f982f326e24b486c823720c500de4da839e804b1d9c27b40059ce24354012831901020c64012803700ca00148598ee9204a433c265803d096a412cc7e8196806f00dc040d0b3237a418a01bc06521663dec8318ee90996014cb248d1f21a61cfc01b90cf2fa23f440d982ad212100deb4b964904360274b4681cb04622a041084025a1aa0c640328025006e05547bd90cf204a0204c1d90d3053a43620aac025006e42cc7bd90cf1dd2409425a98fd04ea3f4201bc131204900963b384d7004a05540f390b321a63dec8678053006e338486881d3059b0bcc86c429d8d4a0b320f3c21b18de02243b3829d09ee38fc03f85cf30b2049485990cf03ce) (ReplayFast.packedGroup 6 0x36c3b590ab00e60a94316812d010e0a043ed8a2c825b10bc85741278c72017c10985e8823f029426c99032a9a003c0878355024e1dcc08f4127814a640c15d84bb00a21b8c4188602823f136406d863881bf12ec04180a509b212743b99858815712ec04180a509b21274055811f214102ae05284d92cca12ec04180a509b2127406f812700e7029426c92e32c92570402b92fd00e602ac0b380e6824f12ec04180a509b2127408f8123054a1aec09384f50ede42ac096845720221a342f08d92825b029425d93c509d215a2093c0a50976020c26c849d01be047c0918127278a17cc2b441278976020c05284d9093a61643b790ab0e1a1aec15286030b6602b49948cb1001e0bbcae7917306960f3c3f1835e82475c6c052411f814a136425d965d2a9a06cc00785690a1a02b2088c0db0d5a0aec63894571b7903d61c380f52fd1041e06d95508017002cbfd40d58c7a0352081c0850cfd03de2ea925d03ba0c7207ad31b275d03c635299831a2903b6005848b02b9035e42584cd0bb65d72000c00101ad031600d800f01e9029e05784e305ce1d942f296ab2a964ca49688611065252c414d864e814b0004796409d8ef61364031991f17c60484b1e811f0a825ca48a687950fb260da039d20900ae592401e823b09f601da036c4b33229014626c9354808f1dd43ec869c8007014424e400180da000c039809d0002011a036c003219d0146295808f0b85000e0018046805f180c27b4003800601b401780511f76019406284b52da6014401780030436029c73082170149029e0178051018a019418694cb20e1029600180510dd2086c04e806b028e0bc416d8bfc80a3014406295c11ce2019406280e5000607d40018065018a039415c821b2b82051c5fd409fad120cdc1b7832a80a300bc7e890d520c61a840018065018a25f48488051013e4342028c00300ca031407280510f123dec40a832f21b22c54beb402f81da1a9c0178e7105f2019406284b52d2e592415f993b03660c343388fde805f1a9c3748065018a12d4738802f2da60c3433890b2805f000c10d80c500ca15ac07b8671005e3f7a047c5610ffa1272034c79b0d6e1152029c0691d1901460ca818f1ee1000e8128051008e000c86a80c500ca5b243b596fb320665d40298fd105b6023c84e8f712146060c053408f89a20582029c0c500ca640c374809d034e0a6417880c500ca5b2416d86a72122014c7b486711f11014e0cd8c1480a301448694003808e03140329025014a023c0018053209602de01e8e7080a740940528053011e000c2688051018a01942b58e67214a0924cad909d001a0f32001c2d505f21a842688003013a4f4c47d896705e2294a047c0a5018a0194812854f0a96348c25a80b731fa023c74440b79d3a3faa052c0c500ca409402990910342418a029d025102a014c268812e80a70e6c06280652d9212d40d3808f21a23dec2a5819b065e02942f1405180a202dc81280530996031403280470902661c73890d12c9205d40df80f1212102de0289025216603140328249016e39c40238d2320c502de03280c50492134c35c856b0342424405b88431ce21ae432a814f12d620540238727051a38d46f3831b1b450146023810321aa1ba432a80c500ca15ac04e902500a2418c31a84d10e6650f2081d0d50caa040c39980c500ca4094859824901365b3473841038dd2195406280650ad602748318051204903c631a854b0d421c9c40a97f7033e26d44c689e90af23d6c23740d38ba6198a063c45f204102d64878967146227a405a40c580e63ba2060c5f1017f1dec27b40bb8b36212c2e987371bf5019e3508066816b1bec32c8898814b2b3c6388ab0813f4e0c06989b481273f5c2408fcc811f069cadc866a80e7000c0394087a99e11d2040c4b10b1d01a689684812209019e394939280bb02ec85140478006435a019caa92ff9009e65d811c804b07cc16f8d47034a110c091824e80430f14ba281ce802b138cc9c40118846106c40c400d8d7235c49979122800b308c1ee8cec80070014032800d2d923ba400186f71ce2004415580c520c5003600880db00ca000c0029025002a03cc7e881db004205e414a90d9004a433c2a781f70bc224ac3e6815720c6424405282b71ce200340188aa4804b00cc0324021800601940088015017e434c0798fd1204a12cc06d86ad0d72001477480c1010603944748e7106c2418c8488283051e097c20d82a5004d005681280650006137486880151dd2008486786e11ce26624a424021a04a005477490d103c6133c00880db00ca000c26e8005013a024c7e881790aa2008401290632f524e1486c40258022019494b8002802b4344812801100ca001404e80e5002a23a44f590631fa2424410a90ce802301940018005019e027486a801104361bdcb6480251ce23ba48698047006201747df8fd100ce433cc8c818711da23c48c0917d11d601a4831873f051e4d948e9807107da0b4c0838365122101a600880b500b9019e86a800500ca0044b648ee9013a000c01290d30dee39c40988dcd20c5017686a800500ca0044b648ee900061bdc7388031008e027401290d321a2133c02e90cf03e23f44033849700ca2834166406780ca5b2477486f71ce24f3c0ec84ff26ad0176267800500ca0044b648ee903a64352008d0d500ca))) (q (ReplayFast.packedGroup 6 0x4ec176820e8277302c6018423101e4102098c2ed226d04be0a38217210635ac83f412d9906029201ec0a5003a00f41374099814a12d404c409b814a12d427195cf2c92003c73891db323e18e4998834d00a202662f895be80a3007486c8459204a418c211987a8067021405284b509c60074a92801300a20e6c0e8809b08ae0bdcae7809903c2003c019411f814a12d4c9a411b890239c208bc0a5096a573c6b380988157029417380aa8223029417387670e3900ce0888033066d005606080490029014605284b3003a045c009839b03a2573c04c800f0d9e1b5cb3e817d0b660142079cc070163300c1808bf8814704b40524015802a0292024c0a500ca028c25a817f023e03cc060801d00924b8422b82c3027501260528065014612d405880f30182007402482c3004226a2024c0a5003a030407980652bc2047c058817f014612d402440a3814a019409881c102fe0bac05895e1023e03cc06084e30ac6081c00e817d0146046cad7817303aa62340d983c50093051c5fd8e71025605bc0248161025e0d420bfc01d20490506a7b85428263029410384e3265104bebca8f8c816302140528563040e138c25885eb2daa0b84a9189fb0a621accbbd812f0161030603280a5038e017c00d84e30ac6081c098812d01821de48a681d3317a599416240c1814a138c103932905ce158c0e3801b02e6017c03180c11002604c05281c700be018c271820726520b9c0ed85430f3654dc3ca8627003656bc2b1817302620e4c1de83c902fe607c0a088670fb613b43308e1b2261076e0528563040e138ca9185cd0be2021a0bfc0a5010a081c2b1801b02e6017c03184e302fa05fc034854309f9074e05284e3038e018402f813106ae018c689914d00ca1de4195837b26f1071eba580a483835d2405241bf886a4afa034c0850f3201a20c8c0a5096a0074b5593a901ca0644689800f056a0744ae74085810a02920dcc1ab1ce106b62fb877509ed06ae30e9527044d06a617d842111a6069e09496d6821b263c08641a58e860c3a0cfd91f095e45ba0cec1f3035102becb7958b015e05720cdc7913175065e3a192c4832b13643b3987e8323064426c81210ece0b9c27a9329242e16e4686419189aa06420c7c17f0731060e4ff8499140505f604284d9093904f6425813c82f707541028407265105c641d84d902f60214259801d2b0617e40e180cb0ed6244c927833882d312e404c858b1b6d037626c8ce2803b007405240b187621404123401d80ca53dc2f994fd003a02c40ff84e309d2125c62285c5279a021a00ec06503fe17d427194fd29ee5cdc00e8c0d081e4bca00ec5f503fe53dc7a084e32ca25cdca9a800f003602c404280dd26560e0400e816905dd0076a9a801d00360214007859703fe53dc7a08ff729fa150c3cd98330eea19f46af90d282d317d40ff84e30b8a125c2128064816301940588497140a13a2058c0650be607fc058985082c71ed441e4161a3924112051c4d9010a12a427e808f0b99020626c8085014602020aec43f03764cac0ac85fd04b1056621f84d903764cac199987304b203e406291e923b6589c48a41578d4a082c9f5414d86aa017c31c4141ae8a20047ac413d8c6a3882099d47129a608fc9ed40b590961c9435084cd0ad6152c2e9880f178a38b405a92391c3d04c61069772825f06dc0ea412d896a13641039745327a0864994411f89b2158c10385c8823b12d4c9d804101ca4d42043c867041a021a07dd5f901fd02f639686a1006202f2073c54b2fed02f623492da8003138c26a800081571d9c1944083870e03c2039c06b028d00ce1a68638805b5384054810f0c72058c13c802c804f103c07d4013814a12ec35c808300261e443cb86b10156039c05e811d2146136428a849d0ffe047c3728dbd0572009c06d876b20ba42ac03982a50d7604b484c884b1b4a04bc0198aa9199a55ec3298db10cb236aa097cd971b661f6c6d8411f8026029405e811d09b25994b9840bd8d621e6425d82bb104a1b9403280bd2e61039e271845c8157004c3cb87910f320294041853509b22b0408e401380ca029426c9537014a004c560928113d602ac01e8057052e4c5413780de8157004c05284d92642029426c96650026029426c817b1582115cb29905d215612ec04182a50d7602ac35680db01fe03ac0b499110afa1c546508e1a815702940098ac109b205ecb2980aa81bf1364073916e8157428c82e90ab025a098484c409b814a045cb7b81ee8027004c8484087881e4ca2009c0a500ca021c35684a132065974aa681b3001e45bc009810f2a6e5382009c08709420294032954d001e02b4b2e81b322de1f4cc8f98d911d2640c35786ad0976166c00996fb2b2e148423d85b70b82327c27a95d1266202ac3b7834d24ea1f8c04d84712105026e04d8c4d18be09ec6288c5b14c2314a009c065014a5534007916f010e1284b2e81b30fa654dc052954d001e45bc35786ad22aa1284c8f88e932060aec31c9331069a02ac009876f0ed61b2413883e1165a28b48694013814a553400780ad002623a415d84bb00a21b7c2db88371912556a055c0a50d5a1284aa6800f0c720d3405688e932060aec36386cd244a665c93a83e0810f019405284bb0106136424e80ab08aa159408f80df09e6417485185070f361e5405284d90ede) (q (ReplayFast.packedGroup 6 0x117c049932905ce013c8174093814a022c017802501da40bc04980a7016903b6052808b048639c486a8025004600bcc908ab51f4e153c072845f0062013e264804e81cb029481080e52af61a84060c2c90181022e0528025004600bcc908ab521aa022c859809bad5655ec16490d70d420302045c0a5048639c4011953f11da00bc26c90d5004a3f442a797f721ae0b9c0498183023500be01190d5004a00bc55a90cf21b2029401182431ce200c4048802511e626e481293b51fa100be0128fd1014a008c1218e710062409486c8179011623b44ca965321a2026c01790d681cb029481096ab205d000e052808509b217ac2ab80028127029426c812105ce04443b393292962024c24c84f281bb17e40de95ac81af45f40769756818302941218e71004600c4a0c8090813f029405c80230aa2090c738804d08be00c446e409b899a212c2ed97e680a3307c0288bf48127029426c82e7027a051a021d0e521da43c467290dc8047024c0329937014a0194b8d802300863c02011c0a50136010c032802501ca048c011801d01ba06847cd8ffd228644ec07a90a68047019409180e50136010c01280232b7600cc893402380ca048c072809b0086009485380230066021405280650246039425a809b008613640129713013e045c06b85eb0d02155ca52819b241a000a011c0a5004a090c7388f9b1ffa450c0119050813f0304893409b810a029403284d9004a166c04984b501ca026c3b98c9f00260a64a6982b902660e6c00781d105ee027c05697132c7e05a204dc04321a9024e0218f01014a017eb8d806480870294032809309b2055c02184b5022e026c11f84f0808701940ab877b1dea024c021805f101e204476d81c31dd5017e0b9809300be019408886a50592055c3928142808705cc049805f00ca044435282c902ae1c9402181438d823bcc4ee899700cd010e052809300ca055c0a18be303f25dc4031805f06220c5c26c81211012204476d80a5004a090cbbb83e506661f4c021815a82e7024c00e8eec80bf0294032916f00be136499480930166055c0128173096a03940d08117068213c20b9c0a52af6050e05282431ce201940ab8779028502ce05284d90165055e052806509b2055c279416f82ba0b120adc0850f321e5c06681e882af019425a8ee8822302943b3958b28965aac00e84d9024246ac24c8111028e193c3cb983310d1051e05282e70e3d04f605284d9004a10ac8b7413bac7a0292049c0931dd1046e05a932881af021405284d90a2a160c41f819b02f90306aa48032812702940328c8300ca02943bc82431ce2009435280c101ae089c49891cb055e0b24abd809281af009406087791fad030605280c12b76026c0ec84d9022e05d43b387790ef61c941218e7101ca00940d5811b12423e0405c80d702b60e1c6a9411b91b653241c3909681af02e4a4e892111b653241c383f9215e035c80d40c1814a026c0ec84d9022e05d43bc877b01ca00941218e710066074415a9173001e45bc16494e7128625148b8891f1372089c7eb80c11f32412492e913881834394a018ce51f3902d61a794a08157021443687fd06b900960128064813b02941218e71090242d204dc0a509b202b4994800f062245ca04cc26b1821014e0528243027a39c2028c22f1835009609190d5014a090c738805309020294029845f013264840608123048639c40128051224a4474263854b0d4a243cbd388ed212254fc08d4051814a026426c809b00a2048404e82e723e607ea04ec0a500a6117c04c877b324203041218e711906435c86790d11dd213242a580310326013a029c0a501321dec06084d90136048c028812100a602d404e91f306ae45343ec80ab26f1027605280631f46027205ac0a522065aac04e4053814a048c26c809b0182026402980b50275014e0528053013264841218e712d5643fc1138189126e205447a90912a7e25f477b413b813a441a05ac727014a090c0dc4053814a0264c908052813b029426c81212c7a5cbc2a0809d318d026605280c101321364173932903e600be0528767032a00ba04cc1230276026410d80248133029404c87790182136404d8121016a051cc7a40b5814a02643bc82431ce202d4898813d8902442205ac0a501321de426c81210ca2030409d8603016a40f48949125220218ec66a40b5818204ec30180990ef2014443580b5207e44bc31d971c823725f477f40b5814a02643bc84d902421944060813b0c0601444358123016a410489991050c7604f205ac0c101321de409d860300a221ac08d9107016a43fa08dc0a50486046a0a3c0a50f361934b97413b814a02643bc84d9024212c415998c521a602941218e7109020294b9790b2825f46ac052409b814a017c10180ac8133029426c987f018213dc301821b00a7048c0124051814a13641718205265100f6018940c804b435405290cf204a07cc012931f21ad009605293c50d423ba40529977018243448599249004a23b49df8f7a8067007481284b5007a280c01990cf21aa3f4486c81570322418a01ec0a509c600f44f1801d204a029400e803d0066090c0a384b5326a053c738805312d6060201ec0a50066433c271801d0136074401e8e71013204bc8b9800f23b6647c31c9331069a0142097c01d007a051c73883dd07a204b4392812f0262) (ReplayFast.packedGroup 6 0x4082029c4b5012e01a4ae7400d806a0034812404f806a02e410c80c702664354029804f0992409ccac9810801b12d404b95cf025a05bc1e780b90eea017c0308121081e07ec0548221013201740b98219006a43540518603006607140f9800d1981028e09984b502de173c0968775013215ac4f596530396161c100806b040607cc6598c031982330c65a87ab025604a4b204069839603b202fc2212b9e12d404c805d006a02b401680a300d2017c08e80cc82e712d404c8057043a02dc0de91a700f707bc03d40b9817208fc05b95cf039605ca11fc0b913d600d411f40b9806a04740b98033017208fe0998289007a03440398bf884671204859417381da45cc05b8233026502e604c8057016e02b40de95cf02325e2201ad0d5040a08fc25a91f902e6007401a80b7012e412c0764035806a433c8688fd11ef642cc2a580b908be131c02693e2847f12d410c8024846f07bc11d807684670a2401e8c46846303b404b422d8702077a0fcc371018104661a78119022607e403b42278132015c056809d044b62a403f40a786f2077a03ec0a700f908861a6834b0241087604c80570281076e258816e828b015c01f80ad028201ec6fa807880d701ac0a2414b80d6052a06ec06b01b9030603580c0807b01ac01e407980f239c203dc07b1ce101de03b8e7080ff01fc738403f807e39c202bc0571ce102160428064826304c40ed420184360a42057c0af00c902ee37480ba8003000432b40218042075a04ac4b1012905de0bb813280fb007403e40cba3a604ca043c0870195060e0008182800712c4001417b82f6080208ec11d00c905b60b6806482032274080401f8742007a10cc15d0321002600e8008842f1604182409f813e27ea03cc05700f101ee02b807a80ef015c03b4215843a019202cc09d00b1084eb648064842300740538fa6841f019404c801d04050836202808f86ee0442043c08f010d060e2d885b9030602fa105c09d04a10826b118a39017d00ce0518032833b026407f820681ab1acc06a419b984a2ca460b41598336171a093c5570a3102960ce80a4810b056405240238046049c052402d80460294042802c81bf008c06f80a4831f02140c7417b82f60292043c087014905c60b880a4840f008c31c80a4815f02bc05242059ba20292081c103014903ee07d80a481030204052408f810a023a036c06d0149080e35480a480eb021403a402180420292004c0230011080604282f683ff02141494095810a02520fec201014907ee01197fc83f3021401185748197021406541f7b2de0292087c10f014907ce011868c81fb021407e41f1804609320f7c023266107b60118aa8802f021400b41e980463a920f3cf530149078e15380a483c30efc05240ff81fe02920eec5450149076e011908283ab657c05241d3804641ba0e8d9150149045608a80a483835cbc05241bdb23e02920dcc0232f7106aea7b80a483434b84052419fb0e602920cdd4b101490656a5a80a48323008cb7580a4831b4b2c0524189aede02920c1c0850a610606b8f80a482fb4a040524179971e02920b9d3c5014905beadf80a482d355ec052415dad0602920adc0232dc5055e0428514829b562c052414797c602920a1c9a9014905068ed80a4827b008c3be406180c20292099c02320c5048e042849c8243008c177411b85d20292054c0a90149045e01184568223008c22c40f580460af2076c023057d039601182c681bb008c15440c180460a8202bc057014902fe99480a4815b02b405240b3a2de0292053c2070149027e10680a4813b07cc052409b83fa029204cc4d90149018e03180a48127008c84182ed1f3d022e601806f189d020e05281410d51019e1c08cae80bf029404284d9033d017605280230299014e80f904d01064162027d037206a020c8094043814a0184139916e804f02140528345004e4ca201ec023054900be1608023814a017c0114025814a021426f963d2e5e55ec5f183a304c5008e0328023004a3f42011c0a5005e00f426c81210166505c09f8f7b014a435401180251b96026c05290d5005e04440118043004a372c1218e710062024402988ed009e42f2029d0d5005e010c02984cd0d42027c8594053814a1a8401180251b960304abd403d805e007401e90d080870074868403d814a010c01784d9024202cc86a8023282e090c7388031004a00f43bc829b2b06371404888ed009e42cc05282431ce2024c04c404f804a117c26397c71fa100f6052802f1ba2010c02780bf21aa008c0128dc5219e4364052854b0046090c73885d3101e00f2027c0a521aa008c0178043004a371408884d9048639c401885fd009e59e411f93290592024402e805321e1017647a89ed00ce435a027d0d50046010c0128dc5029e25ac6104043814a00bc26c81210166435400e81110046505c1218e710062009404580dd02ba029c1dd8091307623cc02789b90086017404e86bd00a5029e052802f09b21de4ac180b30242008c044816f2ecd022e052802f2ee20374052802f01665dc4abd82c90046136409082431ce200c4012815d0776024404588ec80bb01748494093814a59e477c408b804a3f44c139090809f02941218e71004600c4874818d21b500be052802f3242433c0528025004600bcc908ab509b243541218e710062022c7d3854f01ca)))) (q (q (ReplayFast.packedGroup 6 0xc437860301de18ec812406b800621bc03280230106026403c837b022e0f4c0ad81431a3201ac019891680d721bc0118065013201ac08b83d300f20dec1bc808300ee028c09940838106005c25a8087805600ba041c003013201e41bc811707a6079c0f4815b0c0647f401391e9096a03e4774844d1f1a40ec0c596308103000c0a289168047021c63c802318ce220443b888310fa31cc63b8c6d18ea3d84b8580808047008c032809910de01e40358082810f019404c886f010e005c01340878046019404c886f012a021c63340958006019404a8c7309da31b42598895111e029a04ac00300ca12cc04a8c6711262234053cc75020231da04ac02300ca02644378087841a01e4041c37901032fec623806f00fd005e04c80870306218c0e880170e1e16fc05f402b813212cc043818301d5008e0018065013221bc00e802318f2464c1048027029a07dc259956518ee35c421f83e118ce0dd44448c748047000c032801d10920204636802310fe00ac63990db0ebe212c870408180ca007404c808118ea21f4633824503ba30b463585a521a102060408c7310de51b45518eb1314d02064398879110231dc63a8a8918cd00ae00e85d321a100a604e816b0312027424f80ac8043000c00e8020800b32f4002888f19ad008e6368c7910f6220c43a8c7518ce0e9c63b4003800602ac7744003800643540408031012a04cc011806509624b6c47688f122fa242401481c9036e3f447bd925d24b243442878103294a1a7c4048833032e4362014c0810266025403290910836038c011802b03623f448698029035a4362014c13301024b6c479892d0062025403284b12f521d0c86880290d3e040a015cf7b00ca026425880230112020c0e682b30d3e04cc04080a72122069486c90b3090200aa053c083010203448488065096204cc04092db11e624b447a92b5012a008c0ba841b03d607f42e7872503a10256041902480e718fc0e0402b835a434a011c065096202640418081000604cc0158073022a27ac05381df069a0d2c1be8095016e594c13481851826311c1808023051a31cc3af8e36816f025401580810106019404c811503be0df41b9834b069a029c1ef8133096202640c78c67188e0acc18082fb18e6318438381b8812b00ac040808300e627ac05b402b81722fec0158083012a318c60980c7019a045c63383a92029033603284b10199025603284b1012a03362fb816e812b020c03284b10006304c0638099022e0254a368c67004e31d463c887d208900ae015808100ca04cc1448c47008607e2015c08100ca2fec0998c130736318c1448c470086030401e837f0caa00ac63a40c7810204cc0328099010608a41158c6718da17dc03598be817302ac05bc003005d02ae001800c812f0764049cee91fa20bfc86840818102020e1028064810301940408057013206f410e84b1234e081c0f7807f028a62a2040c1db010217dc001800d005e000c0e98c72810317dc2f58057013206f4056821d0962000c041813d0e0e0aca034cc6d17f608bc63340618226077a001c09700ca1dac05b809701b612dc001801d00ca1dac040813300c242dc872810921d10186001805700ca02640de821d012e036c0f78069096e02043b5981f0ede007405580ad03aa0184049810501724242049c00300ae019404c81bd043a025c06d81ef00d21dbc04984b701021dacc0f85f903aa018477481350386244c2ac8f7b0a46372c3e181711a0243c203bc03f00ed02e609990d921a642cc86b884b083a18d4709823d1ab1000e25b809700060194040c76b0049000e02b809701b612dc040883b00ca02643b7821d037a081c00181ef0566580c28e822481030204032855d00ae02640ce816d0086089a040c057012e01943b78003812e036c04c800280c3025c06d84b700ca02643b7876b158205f405c805700c20094001c0ad01be020400140b980ca025c3b580b78162025c06d81908107632405a831500fd020604c8097129a049c04185010101024e0c08093043902c611990d281470a241af409780ca12dc097409384421f8a047c18100c900b604c80b3015a02dcae7802d023203fc0b3810e80f3079c088406b83ce023a034c03f014201da02ec05d06fa4daa030c09900ae02b40de821d016e08dcae7405f807e028403c405d80860372029c0b30132081c13f81c0809f003477440419fa24b3c848400d80ca12d405c91a7001900d6144808b18be21dc43e8c5d18b6055c0b1400d801a00d4812400d817200343ba812c801b02e40b98133006a0034020809900ba003c059822100d606f40f78111009e108c0b080b10261013ec3d8132801b02e40b98133009e026400680bf0282018425a80972b9e00d486a8053219e017c10a81b307a20f7401980b526ea030417e87250eea44ac04980f71fb9017e25a823080a704cc4f581ad039601cc08b81f3180608e463f404fab9e02e40998219006a031c029805f009e08540d980331f4e409c2a79029205e131cc07404fa1aa00d405c81332b9e05d404c800d017e076410c80c700a6017c03480a3096a05ec1c380a9209a1cb4168804f0eea37da054c387102a03c44bb83208147405c80f854f0b2501a602f8053006a02e410c80c70132003405f813321aa084480a9027205240bc263854b2fe1017e01a80b90432) (q (ReplayFast.packedGroup 6 0x1484004821b082600bc6318c690266106c5fd8069045203644598c132e4e3dc2015d8a900cd0066001809900ae002c004821b082600cc2f881ab038e073c48b8051315205241be81330a2e1d8c10340098012002e00290d8801300ac044902500ca002400c800b0006026402b80ad03b207840dd90cf1fa2153c020400b80ae0784005401980ca4094004805703c200ac04485fd08260964050800b813202b40ec803e8013000c81280650bfa00ac0448133082600d402c800b005a00641468301001201543ba802f18e500662fe8259027e049404c805b013600c4cad92db11e223ac038804501620064029402da04a01942fe800b005a3044cad805c80174094032805521aa000c812801d00ca015420985fd006a016404c802b00b607640ba81bb02664eac47a85cb11da45f402f800b1fa6424c2a8815f0742577c03590e08017409403284130bfa00d402c8fd1204a00740328055082617f401a8059013200ac02d81d902ea06ec9d588ed00be2e8c00590d700d7019416e902480bf000c09990db21ce3f5405490a280b700740a3825704aa02fc09f813701c2083c07480fd0b3e434202cc09d00b500d6001902500ca17f4015841300b20274052825706b200d202cc003204a01940158089082617f4085803504ae0764044803f803a024a01ac00300ca40940158055275623c447588ed0062026400e8125006a08ec0a380ad008a01c4146995b306643b487290dd21721d8c2a597f721dd00d60328099022a00b4608837d029500b6001802b204a01940998a3f0062015400e8413050a0a3428b80910ec61dd486a88ed21de4394bfd90dc805740940328ee9000a00ac2fe90d88057019425a816e80531dd42f8853d3121009e00290448047060401640138026003200bccf900de3652007c0030c05002618f8fd6800b000c011806510de002400e8005002e0f44125800f21a2433c0699090802f0014004801700ca12d40bc824502dd005e7748003219e002400e8017000a04cc8688f7b0a96174c0cc91c31026424421f81f72866435a00bc0050046002400b86b9042600ba00bc86f00ca02640f381e9002e00a41e8823d03da02fc164802702aa07ea014c86f00ca02640f381e9002e00a41208379022a078c1ab40298006019400e809901f2031410591e926fe02cc164802721aa12cc3658122804f000c10980650266007443781d10966439c86f80bb21e602bc072401783ce092c12281f1018a02b2002c00300ca009c00284ed002e12cc09990d50e8610646764005804e019425990d500060024032886f003a0264099801700f2082401384b5004612cc0a6886901ca0164057802902161d0c00240298132082425a870f012e02fa013c01700120074032809910de009c0a9800900ca005c014812f000621bc00e806501322a8c01581f70fc63b7c3b581c121aa080c20c81c1144e42ca015c3810fae01fc012c025016100a6001886f0fbe0dfc1c087db001200740328099004e04cc00d876b006a01fa00dc12f00c9005e0328009004621bc00b87b52592468452b837f003600a40c0800306960d340998843010a0f740cf810b0a2d00a60018099012a12d40ab88408037000c3da809903ca1b5cc5184ed00e9005e001886f00ca0264004801d0046005c0f29257012a0f1c014801b00ae02b40ec805f0125006e001800910de008c00b81e524ae0f1c0148065012a1b5c86a82f50e4a026400e80a31012006c0ff869f0d82279447b92db1dd1006e03284ed08e1005e43780650132007405183128013000c0118065013221bc0358009012a12d400d80170056495c0ab88410f6a0c4a015c00300ca006c019886f096a005c0d5802102a608b40968153026621bc55190250846022a010c08300c9006e0018065096a025404c886f0c06009c00780788013008c00480f4801f000c92b806d10850026001806b0046008403b81a1001200fc015800f204a3ba455a81330846254a007c1330e86003c211902c801f1c941f981ab00ca026466088731116330c65b85b9015a02fc00d800f01fa0e041bf808a8057008c035803f00ca008403b8009026606ac04c886f096600ac03c81530b9e51b403d81df32261f7c3f180f9010e1edc3b58175015a041c0ec8ee9275623cc49683f50e6e4be4817407b81320d341c0807b010e02b42d9819c810f006c0078da880f712cc927876b025d00fe001802100ca21bc1ee83d9007e4b248d080f9018a0d348f48217033a058a01fc86f00ca01dc04383130dae00ba004c0650132015c056803f005e0024075403f80ca00fc03d40838132051203dc09900ae06f403d821c80ef008403b800310de180c032809908e201e43da92c928da46841ee83c7069e03e4062810f0a0a147a03bc065013221bc053402180ca01dc437809901060084053408380ee019404c886f0106029e01384b3005d020e0018143122e020a051cbdb05b202fa041cc1b0266108c812407780061484437807707ba0f64041860302863dec48b9631183630a4b85887d1849020e4378133204a108c2388c1b196e4b241158c0280ef000c43780770c0601e603c8cc3198221d465b407980f233d44478cdc80f321dc4418cda80ef000c0108143122e30a460d8877184d01ae0118065013221bc08b807907a60dec041806b00ed025615d800c80ef) (ReplayFast.packedGroup 5 0x9200bc1b500c9001e0038016802300440404071800e038a001c00300f901b610e806480d7047c0324069b2b60192002c0052255019e0968064808f011c032405f8346019202ec0032ed9016e0018c6e80b307840324055b32e0192029c0071935014600881bc809b5bd4032404b82de0192022c00725e1010e3b78064808312cc032403f800e08d201ec4b500c900d60029136806700147ee4031800e0c22017c007060500b6003830a80531dd40324023802202b200fc0051e0900662f880648027019429e81bf0031004604c8064800f001c03240098e7e434a003c007001204cc20d9090800f000c0058007001208540168133002600f414480110e4a1dbc0a78c551c1238bca9f88f5256a0c1c1648169016100460168013007a04cc00380090436104c0188011006a00a2008c005005a004c01e841302660bf40bb82890736002c00380cf0022008c594865f2bce315c1518694802300b4009803d0266001c10a802f005a04cc0098289007a0024210839b0016001c06786b91062007c62e88a70f5a2b5462f88e30fce288c008401380260604019403586660f5c28b821f045204e403080f2805300a40994013800a1954004802d0736002c00380cf0436010c06087d906660df401f8b2917fe08bc11482230026066c01a8c30807f00b402180c106fa001c19980090736002c067821b181208bc11482230026309462080358be206bc05a403380161dd40998007042a00ba018cfe1026500be0178fe0805b020c003402998960c0464c40238266316c1808cea80330704322813b00e614dc41080288027336464980051652195401e4007803204cc00980090062023447888eb005a108420a80070caa008c14481328047069c0118070805b00640fa80088047013402589630219004e0098ee8800f004c774801921a608cc01580190062434c00481330836002ca9e88f511b6001c86a90911062468c86b80230185001e09990d300321cfc06582c9031a07641468031001254f447888eb000e07d4038400780620024a9e88f111d623d446d85cb082a106c003804b174606a44b79213147a5322011c61901f5007e259876f03a1004e00481330836004a00cc0090436015c00c801f0046003200fc00b003e12cc3b7812e8057000c867401f8132015c056821d0016002410d801f315237d40178207188e1d8c099830118e5007e00180090436007c0e78917005e304a00fc005000600ac290809900ae02b4004821b02a200bc6348bfb18ea04cc1148b1f0836304c5038a0903ae05944b6922b18ca007c2198c7707b6318a015c09900ae02b410e800b0012086c0158003165a))) (q (ReplayFast.packedGroup 4 0x46c38d40018032216400980d5005200ac40488210af6157c287809f019200040ca9856802700a43ec981a801f216400c80d50052005c4628343086a11043ea815906ae0174064879c8013000c859845f004a1ae40068ee90056131c2a5803a800f000c01286b9001a3ba496d88ed005605fc85997ed21a100160028065000600940158ee925b623b486b90b301ce4342002c02900aa000c099802b004a05fc77492db21ae42cc47a872d017a4ad4029806f0059000e09980250d72000c004815d001a00147749043000e009a002c0250d720024006801d00d205740018063004a00ac002802700b2051c01a801f25b600cc0ec86a1099a23b40c380d680070094001892b11de4b6c35c804e80070024001800f25b623d495a8044801f086c774803d00d60134007804a8013009435c8031009d000e01580250e7e1cb4001819321a61c940ae80671e05000e39280671dd200240ae802b004a1cb400191290baa00fc0ec814680070094396815d006a4b6c47a897b11b60704322813b0e4a019c015801321520c941c28003006e3fc2004c009004900c6012807121a5001e012872d0382191409d802925b6128c47a8619256a00b401882850592011c0c680612e52100c003404d80520132032c0250d720032017d1cf005d009686a8041011e) (q (ReplayFast.packedGroup 3 0xc00c80010042016a002c00f0032000c002802b21a240942ea80171439001600a8004800700140018058800b0024003800b000200140068019002601a402f98c900fe0a1401c8011026600bc0484013800a00648698013026600ac7e8873f00720a2c0c391d08027004c86a40199dd20036009800c802f48f401f401380160104021801a801f0764003400585920012004c00300a1001e0018022800b0004036400380ae00060058001004a1ae402780310265000601286b9000a0034774802b000e064c00192db11e626e447a88db005242cc22f800921a2012442c8fd10a9e00ec01b973f21220e14000800f0c86) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39033 : (runProg 6 (evenMask 217) (s39033,get4 s39033 0) p39033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h34 h36 h38 h44 h72 h82 h85 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6541 u34 34) u44 44) u98 98) u108 108)
  have u89 := (R (R (R (R Z6542 u34 34) u44 44) u98 98) u108 108)
  have u59 := (R (R (R (R Z6543 u34 34) u44 44) u98 98) u108 108)
  have u123 := (R (R (R (R Z6544 u34 34) u44 44) u98 98) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s39033 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z3144 121),Z7394,(R u1 Z3 1)⟩,⟨Z760,Z3840,Z760,Z760⟩,⟨(R u91 Z1584 91),(R (R Z4739 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2483 u108 108),Z5604,(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3273,(R (R Z7671 u44 44) u108 108),(R (R Z193 u72 72) u100 100)⟩,⟨(R u91 Z982 91),(R (R Z4038 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 Z1828 36),(R (R Z4819 u8 8) u72 72),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2675,(R (R Z6856 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨Z512,Z3388,(R (R Z7777 u44 44) u108 108),Z512⟩,⟨Z1219,Z4296,Z1219,Z1219⟩,⟨(R u121 Z2093 121),Z5067,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2831,(R (R Z7019 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z677,Z3614,Z677,Z677⟩,⟨(R u91 Z1430 91),Z4528,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2361,(R Z5318 u22 22),Z2361,Z2361⟩,⟨Z2909,(R (R Z7253 u34 34) u98 98),Z2909,Z2909⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3188,(R (R Z7444 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z781,Z3877,Z781,Z781⟩,⟨Z1623,(R (R Z4762 u8 8) u72 72),Z1623,Z1623⟩,⟨(R Z2562 u34 34),Z5846,(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3293,(R (R Z7712 u44 44) u108 108),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1036 u82 82),Z4120,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1896 101),(R (R Z4838 u8 8) u72 72),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2703 37),Z6901,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z558 91),Z3447,(R (R Z7821 u44 44) u108 108),(R u91 Z558 91)⟩,⟨(R Z1248 u72 72),(R Z4343 u22 22),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z5098 u22 22),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2857,Z7113,Z2857,Z2857⟩⟩,⟨⟨Z694,Z3694,Z694,Z694⟩,⟨Z1504,Z4612,Z1504,Z1504⟩,⟨Z2392,Z5405,Z2392,Z2392⟩,⟨(R u57 Z2947 57),Z7295,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3207,(R (R Z7471 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z809,(R (R Z3980 u8 8) u72 72),Z809,Z809⟩,⟨Z1645,(R (R Z4781 u8 8) u72 72),Z1645,Z1645⟩,⟨Z2626,(R (R Z6721 u34 34) u98 98),Z2626,Z2626⟩⟩,⟨⟨(R Z429 u25 25),Z3309,(R (R (R (R Z7741 u34 34) u44 44) u98 98) u108 108),(R Z429 u25 25)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4160,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1960 37),(R (R Z4857 u8 8) u72 72),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6934,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z605,Z3519,Z7842,Z605⟩,⟨(R u27 Z1363 27),Z4400,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2219 u108 108) u123 123),Z5171,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2873,(R (R Z7153 u44 44) u108 108),Z2873,Z2873⟩⟩,⟨⟨Z712,Z3754,Z712,Z712⟩,⟨Z1531,Z4668,Z1531,Z1531⟩,⟨Z2427,(R Z5447 u22 22),Z2427,Z2427⟩,⟨(R u121 Z2979 121),(R (R Z7343 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3253,(R (R Z7644 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R Z4006 u8 8) u72 72),(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u36 Z2653 36),(R (R Z6822 u44 44) u108 108),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨Z486,Z3337,(R (R Z7757 u34 34) u98 98),Z486⟩,⟨Z1181,Z4228,Z1181,Z1181⟩,⟨(R u101 Z1998 101),(R (R Z4891 u8 8) u72 72),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2802,Z6988,Z2802,Z2802⟩⟩,⟨⟨(R Z643 u5 5),Z3570,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1398 27),Z4472,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),Z5190,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2892,Z7196,Z2892,Z2892⟩⟩,⟨⟨Z731,Z3814,Z731,Z731⟩,⟨Z1548,Z4716,Z1548,Z1548⟩,⟨Z2451,(R Z5493 u22 22),Z2451,Z2451⟩,⟨(R (R Z3102 u108 108) u123 123),Z7367,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3158,(R (R Z7427 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z766,Z3859,Z766,Z766⟩,⟨(R u91 Z1591 91),(R (R Z4748 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2487 u108 108),Z5677,(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨Z247,Z3277,Z7676,Z247⟩,⟨(R u18 Z1001 18),(R (R Z4046 u8 8) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 Z1880 37),(R (R Z4823 u8 8) u72 72),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2682,(R (R Z6864 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u27 Z522 27),Z3415,(R (R Z7781 u44 44) u108 108),(R u27 Z522 27)⟩,⟨(R (R Z1225 u8 8) u22 22),Z4312,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u121 Z2106 121),Z5075,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2837,Z7023,Z2837,Z2837⟩⟩,⟨⟨Z681,Z3620,Z681,Z681⟩,⟨(R u21 Z1461 21),Z4540,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2369,Z5338,Z2369,Z2369⟩,⟨(R u57 Z2916 57),(R (R Z7258 u44 44) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3195,(R (R Z7448 u34 34) u98 98),(R u65 Z32 65)⟩,⟨Z789,Z3882,Z789,Z789⟩,⟨Z1629,(R (R Z4767 u8 8) u72 72),Z1629,Z1629⟩,⟨(R Z2589 u82 82),Z5850,(R Z2589 u82 82),(R Z2589 u82 82)⟩⟩,⟨⟨Z343,Z3297,(R (R Z7716 u44 44) u108 108),Z343⟩,⟨Z1040,Z4128,Z1040,Z1040⟩,⟨(R u101 Z1901 101),(R (R Z4844 u8 8) u72 72),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6910 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z570,Z3469,(R (R Z7825 u44 44) u108 108),Z570⟩,⟨(R Z1252 u72 72),(R Z4354 u22 22),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2170,Z5111,Z2170,Z2170⟩,⟨Z2861,(R (R Z7128 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨Z700,Z3708,Z700,Z700⟩,⟨Z1512,Z4624,Z1512,Z1512⟩,⟨Z2404,Z5409,Z2404,Z2404⟩,⟨(R u57 Z2951 57),Z7301,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3211,Z7475,(R u1 Z90 1)⟩,⟨Z816,(R (R Z3988 u8 8) u72 72),Z816,Z816⟩,⟨Z1649,(R (R Z4785 u8 8) u72 72),Z1649,Z1649⟩,⟨Z2639,Z6744,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z447 65),Z3313,(R (R Z7745 u34 34) u98 98),(R u65 Z447 65)⟩,⟨Z1148,Z4176,Z1148,Z1148⟩,⟨(R u37 Z1970 37),(R (R Z4872 u8 8) u72 72),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2781,Z6940,Z2781,Z2781⟩⟩,⟨⟨(R Z614 u108 108),Z3525,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4416,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2276,Z5176,Z2276,Z2276⟩,⟨Z2877,Z7158,Z2877,Z2877⟩⟩,⟨⟨Z716,Z3762,Z716,Z716⟩,⟨Z1536,Z4676,Z1536,Z1536⟩,⟨Z2432,(R Z5462 u22 22),Z2432,Z2432⟩,⟨Z3052,Z7350,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z139,(R Z3260 u123 123),(R (R Z7648 u34 34) u98 98),Z139⟩,⟨Z936,(R (R Z4018 u8 8) u72 72),Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u36 Z2657 36),Z6833,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z496,Z3352,(R (R Z7761 u34 34) u98 98),Z496⟩,⟨Z1193,Z4246,Z1193,Z1193⟩,⟨(R u36 Z2028 36),(R (R Z4897 u8 8) u72 72),(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2806,(R (R (R (R Z6994 u34 34) u44 44) u98 98) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z654,Z3577,Z654,Z654⟩,⟨(R u27 Z1402 27),Z4496,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,(R Z5209 u22 22),Z2325,Z2325⟩,⟨Z2896,(R (R Z7231 u44 44) u108 108),Z2896,Z2896⟩⟩,⟨⟨Z738,Z3820,Z738,Z738⟩,⟨Z1553,Z4722,Z1553,Z1553⟩,⟨(R Z2461 u44 44),(R Z5500 u22 22),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R u57 Z3110 57),(R (R Z7377 u44 44) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3173,(R (R Z7434 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z772,Z3863,Z772,Z772⟩,⟨(R u91 Z1598 91),(R (R Z4752 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),Z5737,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3281,(R (R (R (R Z7690 u34 34) u44 44) u98 98) u108 108),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1014,Z4060,Z1014,Z1014⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z4827 u8 8) u72 72),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2691,Z6869,Z2691,Z2691⟩⟩,⟨⟨(R u91 Z541 91),Z3432,(R (R Z7797 u44 44) u108 108),(R u91 Z541 91)⟩,⟨Z1231,(R Z4322 u22 22),Z1231,Z1231⟩,⟨Z2124,Z5084,Z2124,Z2124⟩,⟨Z2845,(R (R Z7058 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z685,Z3661,Z685,Z685⟩,⟨(R (R Z1494 u85 85) u89 89),Z4548,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2377,Z5354,Z2377,Z2377⟩,⟨(R u121 Z2931 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3199,(R (R Z7452 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R Z798 u8 8),Z3887,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1634,(R (R Z4771 u8 8) u72 72),Z1634,Z1634⟩,⟨(R (R Z2593 u82 82) u98 98),Z5854,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩⟩,⟨⟨(R Z350 u72 72),Z3301,(R (R Z7733 u34 34) u98 98),(R Z350 u72 72)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4139,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1933 101),(R (R Z4848 u8 8) u72 72),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u101 Z2734 101),Z6921,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z587 u44 44),Z3488,(R (R Z7829 u44 44) u108 108),(R Z587 u44 44)⟩,⟨(R Z1330 u25 25),(R Z4362 u22 22),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5132,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨Z2865,(R (R Z7132 u34 34) u98 98),Z2865,Z2865⟩⟩,⟨⟨Z704,Z3719,Z704,Z704⟩,⟨(R Z1521 u22 22),Z4652,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2411,Z5416,Z2411,Z2411⟩,⟨(R u57 Z2955 57),Z7305,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3236 u59 59),Z7480,(R u1 Z100 1)⟩,⟨(R Z825 u72 72),(R (R Z3994 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1653,(R (R Z4790 u8 8) u72 72),Z1653,Z1653⟩,⟨(R Z2645 u123 123),Z6768,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨Z462,Z3317,(R (R (R (R Z7749 u34 34) u44 44) u98 98) u108 108),Z462⟩,⟨(R u21 Z1152 21),Z4184,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1974 37),(R (R Z4882 u8 8) u72 72),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2790,Z6945,Z2790,Z2790⟩⟩,⟨⟨Z618,Z3546,Z618,Z618⟩,⟨(R u91 Z1387 91),Z4440,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),Z5180,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2881,Z7171,Z2881,Z2881⟩⟩,⟨⟨Z720,Z3780,Z720,Z720⟩,⟨Z1540,Z4692,Z1540,Z1540⟩,⟨Z2437,(R Z5478 u22 22),Z2437,Z2437⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R (R (R Z7355 u34 34) u44 44) u98 98) u108 108),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3265,(R (R Z7653 u44 44) u108 108),(R Z162 u8 8)⟩,⟨(R u91 Z964 91),(R (R Z4024 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1811,(R (R (R Z4808 u8 8) u22 22) u72 72),Z1811,Z1811⟩,⟨(R u36 Z2661 36),(R (R (R (R Z6841 u34 34) u44 44) u98 98) u108 108),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨Z501,Z3375,(R (R Z7765 u34 34) u98 98),Z501⟩,⟨(R Z1197 u85 85),Z4260,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2059 u72 72) u100 100),(R (R Z4901 u8 8) u72 72),(R (R Z2059 u72 72) u100 100),(R (R Z2059 u72 72) u100 100)⟩,⟨Z2813,(R (R Z6998 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z669,Z3593,Z669,Z669⟩,⟨(R u91 Z1422 91),Z4504,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2342,(R Z5221 u22 22),Z2342,Z2342⟩,⟨Z2900,(R (R Z7241 u44 44) u108 108),Z2900,Z2900⟩⟩,⟨⟨Z751,Z3826,Z751,Z751⟩,⟨(R u27 Z1560 27),Z4730,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2469,(R Z5506 u22 22),Z2469,Z2469⟩,⟨(R u57 Z3118 57),(R (R Z7381 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3180,Z7439,(R u65 Z24 65)⟩,⟨Z776,Z3873,Z776,Z776⟩,⟨Z1618,(R (R Z4756 u8 8) u72 72),Z1618,Z1618⟩,⟨Z2541,Z5749,Z2541,Z2541⟩⟩,⟨⟨(R Z297 u72 72),Z3285,(R (R Z7695 u34 34) u98 98),(R Z297 u72 72)⟩,⟨Z1032,Z4096,Z1032,Z1032⟩,⟨(R u101 Z1892 101),(R (R Z4834 u8 8) u72 72),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2697 u100 100),Z6877,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u91 Z550 91),Z3441,Z7810,(R u91 Z550 91)⟩,⟨Z1238,(R Z4328 u22 22),Z1238,Z1238⟩,⟨(R (R Z2143 u34 34) u44 44),(R Z5093 u22 22),(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,⟨Z2853,(R (R Z7075 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z689,Z3670,Z689,Z689⟩,⟨(R (R Z1499 u85 85) u89 89),Z4596,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2381,Z5386,Z2381,Z2381⟩,⟨(R u121 Z2940 121),Z7279,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3203,(R (R Z7461 u44 44) u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z803 u8 8),(R (R Z3974 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1641,(R (R Z4776 u8 8) u72 72),Z1641,Z1641⟩,⟨(R Z2618 u59 59),Z5866,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R u1 Z411 1),Z3305,(R (R Z7737 u34 34) u98 98),(R u1 Z411 1)⟩,⟨Z1137,Z4144,Z1137,Z1137⟩,⟨(R u101 Z1940 101),(R (R Z4853 u8 8) u72 72),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2753,Z6927,Z2753,Z2753⟩⟩,⟨⟨Z593,Z3496,Z7833,Z593⟩,⟨(R (R Z1355 u82 82) u89 89),Z4372,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2209,Z5159,Z2209,Z2209⟩,⟨Z2869,(R (R Z7136 u34 34) u98 98),Z2869,Z2869⟩⟩,⟨⟨Z708,Z3746,Z708,Z708⟩,⟨Z1527,Z4660,Z1527,Z1527⟩,⟨Z2418,(R Z5432 u22 22),Z2418,Z2418⟩,⟨(R u121 Z2975 121),Z7335,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3245,Z7486,(R u65 Z116 65)⟩,⟨(R Z829 u72 72),(R (R Z4000 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1657,(R (R Z4795 u8 8) u72 72),Z1657,Z1657⟩,⟨Z2649,Z6776,Z2649,Z2649⟩⟩,⟨⟨Z475,Z3325,(R (R (R (R Z7753 u34 34) u44 44) u98 98) u108 108),Z475⟩,⟨(R u21 Z1162 21),Z4206,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1988 101),(R (R Z4886 u8 8) u72 72),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2797,Z6980,Z2797,Z2797⟩⟩,⟨⟨Z630,Z3564,Z630,Z630⟩,⟨Z1394,Z4456,Z1394,Z1394⟩,⟨(R u101 Z2307 101),Z5186,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2888,(R (R Z7181 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z724,Z3789,Z724,Z724⟩,⟨Z1544,Z4708,Z1544,Z1544⟩,⟨Z2444,(R Z5487 u22 22),Z2444,Z2444⟩,⟨Z3096,(R (R Z7359 u34 34) u98 98),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3269,(R (R Z7667 u44 44) u108 108),(R (R Z189 u72 72) u100 100)⟩,⟨(R u91 Z973 91),(R (R Z4032 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1815 u100 100),(R (R (R Z4812 u8 8) u22 22) u72 72),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,(R (R Z6845 u34 34) u98 98),Z2665,Z2665⟩⟩,⟨⟨Z508,Z3382,(R (R Z7769 u44 44) u108 108),Z508⟩,⟨Z1201,Z4280,Z1201,Z1201⟩,⟨(R (R Z2063 u72 72) u100 100),Z5008,(R (R Z2063 u72 72) u100 100),(R (R Z2063 u72 72) u100 100)⟩,⟨Z2824,(R (R Z7009 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z673,Z3599,Z673,Z673⟩,⟨(R u91 Z1426 91),Z4520,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),Z5305,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z2904,(R (R Z7249 u34 34) u98 98),Z2904,Z2904⟩⟩,⟨⟨Z755,Z3833,Z755,Z755⟩,⟨(R u27 Z1570 27),(R (R Z4735 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2476,Z5535,Z2476,Z2476⟩,⟨(R u121 Z3137 121),Z7385,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3149 121),Z7395,(R u1 Z5 1)⟩,⟨Z761,Z3841,Z761,Z761⟩,⟨(R u91 Z1585 91),(R (R Z4740 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2484 u108 108),Z5659,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3274,(R (R Z7672 u44 44) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨Z985,(R (R Z4040 u8 8) u72 72),Z985,Z985⟩,⟨(R u36 Z1837 36),(R (R Z4820 u8 8) u72 72),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2677,Z6858,Z2677,Z2677⟩⟩,⟨⟨(R u27 Z515 27),Z3390,(R (R Z7778 u44 44) u108 108),(R u27 Z515 27)⟩,⟨(R (R Z1222 u8 8) u22 22),Z4300,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u121 Z2096 121),Z5071,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2833,(R (R Z7020 u44 44) u108 108),Z2833,Z2833⟩⟩,⟨⟨Z678,Z3615,Z678,Z678⟩,⟨Z1446,Z4532,Z1446,Z1446⟩,⟨Z2365,(R Z5320 u22 22),Z2365,Z2365⟩,⟨Z2910,(R (R Z7254 u34 34) u98 98),Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3192,(R (R Z7445 u34 34) u98 98),(R u65 Z29 65)⟩,⟨Z783,Z3879,Z783,Z783⟩,⟨Z1626,(R (R Z4764 u8 8) u72 72),Z1626,Z1626⟩,⟨Z2568,Z5847,Z2568,Z2568⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3294,(R (R Z7713 u44 44) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1037 u82 82),Z4122,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1897 101),(R (R Z4840 u8 8) u72 72),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2708 37),Z6902,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z560,Z3449,(R (R Z7822 u44 44) u108 108),Z560⟩,⟨Z1249,(R Z4344 u22 22),Z1249,Z1249⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5099 u22 22),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2858,Z7116,Z2858,Z2858⟩⟩,⟨⟨Z695,Z3696,Z695,Z695⟩,⟨Z1506,Z4614,Z1506,Z1506⟩,⟨Z2398,Z5406,Z2398,Z2398⟩,⟨(R u57 Z2948 57),Z7296,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3208,(R (R Z7472 u44 44) u108 108),(R (R Z87 u82 82) u98 98)⟩,⟨Z810,(R (R Z3982 u8 8) u72 72),Z810,Z810⟩,⟨Z1646,(R (R Z4782 u8 8) u72 72),Z1646,Z1646⟩,⟨Z2627,Z6737,Z2627,Z2627⟩⟩,⟨⟨(R u65 Z434 65),Z3310,(R (R Z7742 u34 34) u98 98),(R u65 Z434 65)⟩,⟨(R Z1145 u85 85),Z4164,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1961 37),(R (R Z4858 u8 8) u72 72),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6935,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z608,Z3521,Z7846,Z608⟩,⟨(R u27 Z1364 27),Z4404,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R Z2220 u108 108) u123 123),Z5172,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2874,(R (R Z7154 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨Z713,Z3755,Z713,Z713⟩,⟨Z1533,Z4670,Z1533,Z1533⟩,⟨Z2429,(R Z5450 u22 22),Z2429,Z2429⟩,⟨(R u121 Z2980 121),(R (R Z7346 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3257,(R (R (R (R Z7645 u34 34) u44 44) u98 98) u108 108),(R u65 Z127 65)⟩,⟨(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R Z4008 u8 8) u72 72),(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2654,Z6824,Z2654,Z2654⟩⟩,⟨⟨Z488,Z3339,(R (R Z7758 u34 34) u98 98),Z488⟩,⟨Z1182,Z4238,Z1182,Z1182⟩,⟨(R u101 Z1999 101),(R (R Z4892 u8 8) u72 72),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2803,Z6990,Z2803,Z2803⟩⟩,⟨⟨Z645,Z3572,Z645,Z645⟩,⟨(R u27 Z1399 27),Z4478,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),Z5191,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2893,Z7201,Z2893,Z2893⟩⟩,⟨⟨Z733,Z3816,Z733,Z733⟩,⟨Z1549,Z4718,Z1549,Z1549⟩,⟨Z2455,(R Z5494 u22 22),Z2455,Z2455⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7370 u44 44) u108 108),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3160,Z7428,(R u1 Z16 1)⟩,⟨Z768,Z3860,Z768,Z768⟩,⟨(R u91 Z1592 91),(R (R Z4749 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2490 57),Z5734,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3278,Z7678,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u18 Z1002 18),(R (R Z4048 u8 8) u72 72),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u37 Z1882 37),(R (R Z4824 u8 8) u72 72),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2684,(R (R Z6865 u44 44) u108 108),Z2684,Z2684⟩⟩,⟨⟨(R u27 Z524 27),Z3417,Z7782,(R u27 Z524 27)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z4314 u22 22),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u121 Z2109 121),Z5081,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2839,(R (R Z7043 u34 34) u98 98),Z2839,Z2839⟩⟩,⟨⟨Z682,Z3642,Z682,Z682⟩,⟨(R Z1470 u25 25),Z4542,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2371,Z5345,Z2371,Z2371⟩,⟨(R u57 Z2917 57),(R (R Z7265 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3196,(R (R Z7449 u34 34) u98 98),(R u65 Z33 65)⟩,⟨Z790,Z3883,Z790,Z790⟩,⟨Z1630,(R (R Z4768 u8 8) u72 72),Z1630,Z1630⟩,⟨(R (R Z2590 u82 82) u98 98),Z5851,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩⟩,⟨⟨(R Z347 u72 72),Z3298,(R (R Z7717 u44 44) u108 108),(R Z347 u72 72)⟩,⟨(R Z1041 u82 82),(R Z4131 u22 22),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1902 101),(R (R Z4845 u8 8) u72 72),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6911,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z576,Z3470,(R (R Z7826 u44 44) u108 108),Z576⟩,⟨(R Z1253 u72 72),(R Z4356 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2181,Z5113,Z2181,Z2181⟩,⟨Z2862,(R (R Z7129 u34 34) u98 98),Z2862,Z2862⟩⟩,⟨⟨Z701,Z3715,Z701,Z701⟩,⟨Z1513,Z4628,Z1513,Z1513⟩,⟨Z2406,Z5411,Z2406,Z2406⟩,⟨(R u57 Z2952 57),Z7302,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3219,Z7476,(R u1 Z91 1)⟩,⟨Z819,(R (R (R Z3990 u8 8) u22 22) u72 72),Z819,Z819⟩,⟨Z1650,(R (R Z4786 u8 8) u72 72),Z1650,Z1650⟩,⟨(R Z2641 u123 123),Z6745,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u65 Z450 65),Z3314,(R (R Z7746 u34 34) u98 98),(R u65 Z450 65)⟩,⟨(R u21 Z1149 21),Z4180,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1971 37),(R (R Z4874 u8 8) u72 72),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2783,Z6942,Z2783,Z2783⟩⟩,⟨⟨(R Z615 u108 108),Z3539,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1379 91),Z4420,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),Z5177,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2878,Z7162,Z2878,Z2878⟩⟩,⟨⟨Z717,Z3763,Z717,Z717⟩,⟨Z1537,Z4680,Z1537,Z1537⟩,⟨Z2433,(R Z5473 u22 22),Z2433,Z2433⟩,⟨(R (R Z3073 u44 44) u59 59),Z7351,(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨Z141,(R Z3262 u123 123),(R (R Z7649 u34 34) u98 98),Z141⟩,⟨(R u27 Z941 27),(R (R Z4020 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1765,Z1765⟩,⟨Z2658,Z6835,Z2658,Z2658⟩⟩,⟨⟨Z497,Z3353,(R (R Z7762 u34 34) u98 98),Z497⟩,⟨Z1194,Z4248,Z1194,Z1194⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z4898 u8 8) u72 72),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2808,(R (R Z6995 u34 34) u98 98),Z2808,Z2808⟩⟩,⟨⟨Z665,Z3579,Z665,Z665⟩,⟨(R u27 Z1403 27),Z4498,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,(R Z5213 u22 22),Z2329,Z2329⟩,⟨Z2897,Z7232,Z2897,Z2897⟩⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,⟨(R u27 Z1554 27),Z4724,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2463,(R Z5503 u22 22),Z2463,Z2463⟩,⟨(R u57 Z3111 57),(R (R Z7378 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3174,Z7435,(R u65 Z21 65)⟩,⟨Z773,Z3864,Z773,Z773⟩,⟨Z1606,(R (R (R Z4753 u8 8) u22 22) u72 72),Z1606,Z1606⟩,⟨(R u121 Z2529 121),Z5746,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z294 u72 72),Z3282,(R (R Z7691 u34 34) u98 98),(R Z294 u72 72)⟩,⟨Z1021,(R Z4062 u22 22),Z1021,Z1021⟩,⟨(R u101 Z1889 101),(R (R Z4831 u8 8) u72 72),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2694 u100 100),Z6871,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u91 Z544 91),Z3433,(R (R Z7798 u44 44) u108 108),(R u91 Z544 91)⟩,⟨Z1232,(R Z4324 u22 22),Z1232,Z1232⟩,⟨(R (R Z2138 u34 34) u44 44),Z5085,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨Z2847,(R (R Z7061 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z686,Z3663,Z686,Z686⟩,⟨(R (R Z1495 u85 85) u89 89),Z4550,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2378,Z5366,Z2378,Z2378⟩,⟨(R u121 Z2932 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3200,(R (R Z7454 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z799 u8 8),Z3891,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1635,(R (R Z4772 u8 8) u72 72),Z1635,Z1635⟩,⟨Z2594,Z5857,Z2594,Z2594⟩⟩,⟨⟨Z352,Z3302,(R (R (R (R Z7734 u34 34) u44 44) u98 98) u108 108),Z352⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z4140,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1934 101),(R (R Z4850 u8 8) u72 72),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u101 Z2738 101),(R (R Z6922 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z588 u44 44),Z3489,(R (R Z7830 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1345,(R Z4364 u22 22),Z1345,Z1345⟩,⟨(R (R Z2194 u44 44) u59 59),Z5135,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨Z2866,(R (R Z7133 u34 34) u98 98),Z2866,Z2866⟩⟩,⟨⟨Z705,Z3739,Z705,Z705⟩,⟨(R Z1524 u22 22),Z4656,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2412,Z5417,Z2412,Z2412⟩,⟨(R u57 Z2956 57),Z7306,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3239,Z7481,(R u1 Z101 1)⟩,⟨Z826,(R (R Z3995 u8 8) u72 72),Z826,Z826⟩,⟨Z1654,(R (R Z4792 u8 8) u72 72),Z1654,Z1654⟩,⟨(R Z2646 u123 123),(R (R Z6769 u34 34) u98 98),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z469,Z3319,(R (R (R (R Z7750 u34 34) u44 44) u98 98) u108 108),Z469⟩,⟨Z1154,Z4192,Z1154,Z1154⟩,⟨(R u101 Z1985 101),(R (R Z4883 u8 8) u72 72),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2792,(R (R Z6972 u34 34) u98 98),Z2792,Z2792⟩⟩,⟨⟨Z621,Z3550,Z621,Z621⟩,⟨(R u91 Z1388 91),Z4444,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2296 37),Z5181,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2884,Z7173,Z2884,Z2884⟩⟩,⟨⟨Z721,Z3784,Z721,Z721⟩,⟨Z1541,Z4696,Z1541,Z1541⟩,⟨Z2438,(R Z5479 u22 22),Z2438,Z2438⟩,⟨(R (R Z3077 u44 44) u59 59),(R (R Z7356 u34 34) u98 98),(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨Z175,Z3266,(R (R Z7660 u44 44) u108 108),Z175⟩,⟨(R u91 Z967 91),(R (R Z4026 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1812 u100 100),(R (R (R Z4809 u8 8) u22 22) u72 72),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2662,(R (R Z6842 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨Z504,Z3376,(R (R Z7766 u34 34) u98 98),Z504⟩,⟨(R Z1198 u85 85),Z4264,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2060 u72 72) u100 100),(R (R Z4902 u8 8) u72 72),(R (R Z2060 u72 72) u100 100),(R (R Z2060 u72 72) u100 100)⟩,⟨Z2815,(R (R Z6999 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z670,Z3595,Z670,Z670⟩,⟨(R u91 Z1423 91),Z4506,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2345,Z5231,Z2345,Z2345⟩,⟨Z2901,Z7242,Z2901,Z2901⟩⟩,⟨⟨Z752,Z3828,Z752,Z752⟩,⟨(R u27 Z1564 27),Z4732,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2470,(R Z5507 u22 22),Z2470,Z2470⟩,⟨(R u57 Z3123 57),(R (R Z7382 u44 44) u108 108),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3181,Z7440,(R u65 Z25 65)⟩,⟨Z777,Z3874,Z777,Z777⟩,⟨Z1620,(R (R Z4757 u8 8) u72 72),Z1620,Z1620⟩,⟨(R u18 Z2548 18),Z5750,(R u18 Z2548 18),(R u18 Z2548 18)⟩⟩,⟨⟨Z298,Z3290,(R (R Z7696 u34 34) u98 98),Z298⟩,⟨Z1033,Z4108,Z1033,Z1033⟩,⟨(R u101 Z1893 101),(R (R Z4835 u8 8) u72 72),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2698 u100 100),(R (R Z6891 u34 34) u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u91 Z554 91),Z3443,(R (R Z7818 u44 44) u108 108),(R u91 Z554 91)⟩,⟨Z1240,(R Z4334 u22 22),Z1240,Z1240⟩,⟨Z2150,(R Z5094 u22 22),Z2150,Z2150⟩,⟨Z2854,(R (R Z7108 u34 34) u98 98),Z2854,Z2854⟩⟩,⟨⟨Z690,Z3689,Z690,Z690⟩,⟨Z1500,Z4600,Z1500,Z1500⟩,⟨Z2382,Z5399,Z2382,Z2382⟩,⟨(R u121 Z2942 121),Z7284,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3204,(R (R Z7468 u44 44) u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨Z804,(R (R Z3976 u8 8) u72 72),Z804,Z804⟩,⟨Z1642,(R (R Z4777 u8 8) u72 72),Z1642,Z1642⟩,⟨(R Z2619 u59 59),Z5869,(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩,⟨⟨(R u1 Z415 1),Z3306,(R (R Z7738 u34 34) u98 98),(R u1 Z415 1)⟩,⟨Z1141,Z4148,Z1141,Z1141⟩,⟨(R u101 Z1941 101),(R (R Z4854 u8 8) u72 72),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2755,Z6928,Z2755,Z2755⟩⟩,⟨⟨Z596,Z3508,Z7834,Z596⟩,⟨(R Z1356 u89 89),Z4376,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2211,Z5161,Z2211,Z2211⟩,⟨Z2870,(R (R Z7138 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨Z709,Z3749,Z709,Z709⟩,⟨Z1528,Z4662,Z1528,Z1528⟩,⟨Z2420,(R Z5441 u22 22),Z2420,Z2420⟩,⟨(R u121 Z2976 121),(R (R Z7336 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3246,(R (R Z7633 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R u65 Z872 65),(R (R Z4002 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1658,(R (R Z4796 u8 8) u72 72),Z1658,Z1658⟩,⟨(R u36 Z2650 36),(R (R Z6783 u34 34) u98 98),(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨Z478,Z3326,(R (R Z7754 u34 34) u98 98),Z478⟩,⟨(R u21 Z1164 21),Z4210,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1995 101),(R (R Z4887 u8 8) u72 72),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2798,(R (R Z6982 u34 34) u98 98),Z2798,Z2798⟩⟩,⟨⟨(R Z639 u5 5),Z3566,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1395 27),Z4460,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),Z5187,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2889,Z7182,Z2889,Z2889⟩⟩,⟨⟨Z726,Z3792,Z726,Z726⟩,⟨Z1545,Z4710,Z1545,Z1545⟩,⟨Z2445,(R Z5490 u22 22),Z2445,Z2445⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7360 u34 34) u98 98),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3270,(R (R Z7668 u44 44) u108 108),(R (R Z190 u72 72) u100 100)⟩,⟨(R u91 Z977 91),(R (R Z4034 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1817,(R (R Z4813 u8 8) u72 72),Z1817,Z1817⟩,⟨(R u36 Z2666 36),(R (R Z6846 u34 34) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z509,Z3384,Z7771,Z509⟩,⟨Z1206,Z4284,Z1206,Z1206⟩,⟨(R u57 Z2067 57),(R Z5058 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2827,(R (R Z7016 u44 44) u108 108),Z2827,Z2827⟩⟩,⟨⟨Z674,Z3603,Z674,Z674⟩,⟨(R u91 Z1427 91),Z4524,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),Z5308,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z2905,(R (R (R (R Z7250 u34 34) u44 44) u98 98) u108 108),Z2905,Z2905⟩⟩,⟨⟨Z757,Z3835,Z757,Z757⟩,⟨(R u27 Z1571 27),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2477,Z5568,Z2477,Z2477⟩,⟨(R u121 Z3138 121),Z7388,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3150 121),(R (R Z7424 u34 34) u98 98),(R u1 Z7 1)⟩,⟨Z764,Z3854,Z764,Z764⟩,⟨(R u91 Z1586 91),(R (R Z4745 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2485,Z5674,Z2485,Z2485⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3275,Z7673,(R u101 (R u65 Z233 65) 101)⟩,⟨Z989,(R (R Z4042 u8 8) u72 72),Z989,Z989⟩,⟨(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R Z4821 u8 8) u72 72),(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R u36 (R Z1839 u34 34) 36) u44 44)⟩,⟨Z2678,Z6862,Z2678,Z2678⟩⟩,⟨⟨(R u27 Z518 27),Z3410,(R (R Z7779 u44 44) u108 108),(R u27 Z518 27)⟩,⟨(R Z1223 u22 22),Z4304,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u121 Z2100 121),Z5072,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2834,(R (R Z7021 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨Z679,Z3616,Z679,Z679⟩,⟨Z1447,Z4536,Z1447,Z1447⟩,⟨Z2367,(R Z5321 u22 22),Z2367,Z2367⟩,⟨Z2911,(R (R Z7255 u34 34) u98 98),Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3193,(R (R (R (R Z7446 u34 34) u44 44) u98 98) u108 108),(R u65 Z30 65)⟩,⟨Z784,Z3880,Z784,Z784⟩,⟨Z1627,(R (R Z4765 u8 8) u72 72),Z1627,Z1627⟩,⟨Z2578,Z5848,Z2578,Z2578⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3295,(R (R Z7714 u44 44) u108 108),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1038 u82 82),Z4124,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1898 101),(R (R Z4842 u8 8) u72 72),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6906,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z565,Z3456,(R (R Z7823 u44 44) u108 108),Z565⟩,⟨(R Z1250 u72 72),(R Z4348 u22 22),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2168 u98 98),(R Z5100 u22 22),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2859,(R (R Z7118 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z698,Z3706,Z698,Z698⟩,⟨Z1507,Z4616,Z1507,Z1507⟩,⟨Z2401,Z5407,Z2401,Z2401⟩,⟨(R u57 Z2949 57),(R (R Z7297 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨Z88,Z3209,(R (R Z7473 u44 44) u108 108),Z88⟩,⟨Z813,(R (R Z3984 u8 8) u72 72),Z813,Z813⟩,⟨Z1647,(R (R Z4783 u8 8) u72 72),Z1647,Z1647⟩,⟨Z2630,(R (R Z6738 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨(R u65 Z437 65),Z3311,(R (R Z7743 u34 34) u98 98),(R u65 Z437 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4168,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1962 37),(R (R Z4869 u8 8) u72 72),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6936 u34 34) u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z612,Z3522,Z7851,Z612⟩,⟨(R u27 Z1365 27),Z4408,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2221 u108 108) u123 123),Z5174,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2875,(R (R Z7155 u44 44) u108 108),Z2875,Z2875⟩⟩,⟨⟨Z714,Z3756,Z714,Z714⟩,⟨Z1534,Z4671,Z1534,Z1534⟩,⟨Z2430,(R Z5451 u22 22),Z2430,Z2430⟩,⟨(R u121 Z2981 121),Z7347,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3258 u123 123),(R (R Z7646 u34 34) u98 98),(R u65 Z129 65)⟩,⟨(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R Z4014 u8 8) u72 72),(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u36 Z2655 36),(R (R Z6829 u34 34) u98 98),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z491,Z3341,(R (R Z7759 u34 34) u98 98),Z491⟩,⟨Z1183,Z4240,Z1183,Z1183⟩,⟨(R u101 Z2000 101),(R (R Z4893 u8 8) u72 72),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2804,(R (R Z6992 u34 34) u98 98),Z2804,Z2804⟩⟩,⟨⟨Z647,Z3574,Z647,Z647⟩,⟨(R u27 Z1400 27),Z4480,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),Z5192,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2894,(R (R Z7228 u34 34) u98 98),Z2894,Z2894⟩⟩,⟨⟨Z735,Z3817,Z735,Z735⟩,⟨Z1550,Z4719,Z1550,Z1550⟩,⟨(R Z2456 u44 44),(R Z5496 u22 22),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3105,Z7371,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3166,Z7429,(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z770,Z3861,Z770,Z770⟩,⟨(R u91 Z1596 91),(R (R Z4750 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),Z5735,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3279,Z7680,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u18 Z1005 18),Z4052,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u37 Z1883 37),(R (R Z4825 u8 8) u72 72),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2686,(R (R Z6866 u44 44) u108 108),Z2686,Z2686⟩⟩,⟨⟨(R u27 Z531 27),Z3418,Z7786,(R u27 Z531 27)⟩,⟨Z1228,(R Z4316 u22 22),Z1228,Z1228⟩,⟨Z2112,Z5082,Z2112,Z2112⟩,⟨Z2840,(R (R Z7046 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z683,Z3644,Z683,Z683⟩,⟨Z1476,Z4544,Z1476,Z1476⟩,⟨Z2374,Z5348,Z2374,Z2374⟩,⟨(R u57 Z2923 57),(R (R Z7272 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3197,(R (R Z7450 u34 34) u98 98),(R u65 Z34 65)⟩,⟨Z793,Z3884,Z793,Z793⟩,⟨Z1631,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1631,Z1631⟩,⟨(R (R Z2591 u82 82) u98 98),Z5852,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩⟩,⟨⟨(R Z348 u72 72),Z3299,Z7719,(R Z348 u72 72)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R Z4132 u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1903 101),(R (R Z4846 u8 8) u72 72),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2729 101),Z6917,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z577,Z3472,(R (R Z7827 u44 44) u108 108),Z577⟩,⟨Z1307,(R Z4358 u22 22),Z1307,Z1307⟩,⟨Z2185,Z5123,Z2185,Z2185⟩,⟨Z2863,(R (R (R (R Z7130 u34 34) u44 44) u98 98) u108 108),Z2863,Z2863⟩⟩,⟨⟨Z702,Z3716,Z702,Z702⟩,⟨Z1516,Z4636,Z1516,Z1516⟩,⟨Z2407,Z5412,Z2407,Z2407⟩,⟨(R u57 Z2953 57),Z7303,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3233 u59 59),Z7477,(R u1 Z92 1)⟩,⟨Z822,(R (R (R Z3991 u8 8) u22 22) u72 72),Z822,Z822⟩,⟨Z1651,(R (R Z4787 u8 8) u72 72),Z1651,Z1651⟩,⟨(R Z2642 u123 123),(R (R Z6754 u34 34) u98 98),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R Z455 u89 89),Z3315,(R (R Z7747 u34 34) u98 98),(R Z455 u89 89)⟩,⟨(R u21 Z1150 21),Z4182,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1972 37),(R (R Z4876 u8 8) u72 72),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2784,Z6943,Z2784,Z2784⟩⟩,⟨⟨(R Z616 u108 108),Z3543,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1380 91),Z4424,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2281 37),Z5178,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2879,Z7164,Z2879,Z2879⟩⟩,⟨⟨Z718,Z3775,Z718,Z718⟩,⟨Z1538,Z4684,Z1538,Z1538⟩,⟨Z2434,(R Z5474 u22 22),Z2434,Z2434⟩,⟨(R Z3074 u59 59),(R (R Z7353 u34 34) u98 98),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩⟩,⟨⟨⟨Z149,(R Z3263 u123 123),(R (R Z7650 u34 34) u98 98),Z149⟩,⟨(R u27 Z945 27),(R (R Z4022 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u36 Z1773 36),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2659 36),(R (R Z6839 u34 34) u98 98),(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨Z498,Z3372,(R (R Z7763 u34 34) u98 98),Z498⟩,⟨(R Z1195 u85 85),(R Z4254 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2051,(R (R Z4899 u8 8) u72 72),Z2051,Z2051⟩,⟨Z2810,(R (R Z6996 u34 34) u98 98),Z2810,Z2810⟩⟩,⟨⟨Z666,Z3589,Z666,Z666⟩,⟨(R u27 Z1404 27),Z4500,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2332,(R Z5214 u22 22),Z2332,Z2332⟩,⟨Z2898,Z7234,Z2898,Z2898⟩⟩,⟨⟨Z742,Z3824,Z742,Z742⟩,⟨(R u27 Z1558 27),Z4726,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2464,(R Z5504 u22 22),Z2464,Z2464⟩,⟨(R u57 Z3112 57),(R (R Z7379 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3178,(R (R Z7437 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z774,Z3866,Z774,Z774⟩,⟨Z1614,(R (R Z4754 u8 8) u72 72),Z1614,Z1614⟩,⟨(R u121 Z2532 121),Z5747,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z295 u72 72),Z3283,(R (R Z7692 u34 34) u98 98),(R Z295 u72 72)⟩,⟨Z1022,Z4067,Z1022,Z1022⟩,⟨(R u101 Z1890 101),(R (R Z4832 u8 8) u72 72),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2695,Z6873,Z2695,Z2695⟩⟩,⟨⟨(R u91 Z546 91),Z3434,(R (R Z7801 u44 44) u108 108),(R u91 Z546 91)⟩,⟨Z1234,(R Z4326 u22 22),Z1234,Z1234⟩,⟨(R (R Z2139 u34 34) u44 44),(R Z5088 u22 22),(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,⟨Z2850,Z7065,Z2850,Z2850⟩⟩,⟨⟨Z687,Z3666,Z687,Z687⟩,⟨(R Z1496 u89 89),Z4552,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2379,Z5369,Z2379,Z2379⟩,⟨(R u121 Z2933 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3201,Z7455,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z801 u8 8),(R (R Z3895 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1636,(R (R Z4773 u8 8) u72 72),Z1636,Z1636⟩,⟨Z2600,Z5858,Z2600,Z2600⟩⟩,⟨⟨Z406,Z3303,(R (R Z7735 u34 34) u98 98),Z406⟩,⟨Z1135,Z4142,Z1135,Z1135⟩,⟨(R u101 Z1935 101),(R (R Z4851 u8 8) u72 72),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u101 Z2740 101),(R (R Z6925 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z591 u44 44),Z3491,(R (R Z7831 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1352,(R Z4366 u22 22),Z1352,Z1352⟩,⟨(R (R Z2195 u44 44) u59 59),Z5136,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨Z2867,(R (R Z7134 u34 34) u98 98),Z2867,Z2867⟩⟩,⟨⟨Z706,Z3742,Z706,Z706⟩,⟨(R Z1525 u22 22),Z4658,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2414,(R Z5427 u22 22),Z2414,Z2414⟩,⟨(R u121 Z2973 121),Z7332,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3240,Z7482,(R u1 Z103 1)⟩,⟨(R Z827 u72 72),(R (R Z3996 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1655,(R (R Z4793 u8 8) u72 72),Z1655,Z1655⟩,⟨Z2647,(R (R Z6772 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z471,Z3321,(R (R (R (R Z7751 u34 34) u44 44) u98 98) u108 108),Z471⟩,⟨Z1158,(R Z4194 u22 22),Z1158,Z1158⟩,⟨(R u101 Z1986 101),(R (R Z4884 u8 8) u72 72),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2793,(R (R Z6975 u44 44) u108 108),Z2793,Z2793⟩⟩,⟨⟨Z624,Z3551,Z624,Z624⟩,⟨(R u91 Z1390 91),Z4448,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2299,Z5182,Z2299,Z2299⟩,⟨Z2886,Z7177,Z2886,Z2886⟩⟩,⟨⟨Z722,Z3786,Z722,Z722⟩,⟨Z1542,Z4700,Z1542,Z1542⟩,⟨Z2439,(R Z5480 u22 22),Z2439,Z2439⟩,⟨Z3089,(R (R Z7357 u34 34) u98 98),Z3089,Z3089⟩⟩⟩,⟨⟨⟨Z181,Z3267,Z7662,Z181⟩,⟨(R u91 Z970 91),(R (R Z4028 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1813 u100 100),(R (R (R Z4810 u8 8) u22 22) u72 72),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2663 36),(R (R Z6843 u34 34) u98 98),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨Z506,Z3378,(R (R Z7767 u34 34) u98 98),Z506⟩,⟨Z1199,Z4268,Z1199,Z1199⟩,⟨(R Z2061 u72 72),(R (R Z4903 u8 8) u72 72),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2817,(R (R Z7000 u34 34) u98 98),Z2817,Z2817⟩⟩,⟨⟨Z671,Z3596,Z671,Z671⟩,⟨(R u91 Z1424 91),Z4508,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,Z5233,Z2348,Z2348⟩,⟨Z2902,Z7244,Z2902,Z2902⟩⟩,⟨⟨Z753,Z3829,Z753,Z753⟩,⟨(R u27 Z1565 27),(R (R Z4733 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2471,(R Z5508 u22 22),Z2471,Z2471⟩,⟨(R u121 Z3132 121),Z7383,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3186,Z7441,(R u65 Z26 65)⟩,⟨Z778,Z3875,Z778,Z778⟩,⟨Z1621,(R (R Z4759 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u18 Z2554 18),Z5751,(R u18 Z2554 18),(R u18 Z2554 18)⟩⟩,⟨⟨Z300,Z3291,(R (R Z7698 u44 44) u108 108),Z300⟩,⟨Z1034,Z4112,Z1034,Z1034⟩,⟨(R u101 Z1894 101),(R (R Z4836 u8 8) u72 72),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2699 u100 100),(R (R Z6894 u44 44) u108 108),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u91 Z555 91),Z3445,(R (R Z7819 u44 44) u108 108),(R u91 Z555 91)⟩,⟨Z1242,(R Z4338 u22 22),Z1242,Z1242⟩,⟨Z2162,(R Z5095 u22 22),Z2162,Z2162⟩,⟨Z2855,Z7110,Z2855,Z2855⟩⟩,⟨⟨Z691,Z3690,Z691,Z691⟩,⟨Z1501,Z4608,Z1501,Z1501⟩,⟨Z2388,Z5403,Z2388,Z2388⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7289,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3205,(R (R Z7469 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z806,(R (R Z3978 u8 8) u72 72),Z806,Z806⟩,⟨Z1643,(R (R Z4778 u8 8) u72 72),Z1643,Z1643⟩,⟨Z2621,Z5870,Z2621,Z2621⟩⟩,⟨⟨(R u1 Z417 1),Z3307,(R (R Z7739 u34 34) u98 98),(R u1 Z417 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4154,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1958,(R (R Z4855 u8 8) u72 72),Z1958,Z1958⟩,⟨Z2764,Z6929,Z2764,Z2764⟩⟩,⟨⟨Z602,Z3512,Z7836,Z602⟩,⟨(R (R Z1357 u82 82) u89 89),Z4380,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2214,Z5162,Z2214,Z2214⟩,⟨Z2871,Z7140,Z2871,Z2871⟩⟩,⟨⟨Z710,Z3750,Z710,Z710⟩,⟨Z1529,Z4664,Z1529,Z1529⟩,⟨Z2421,(R Z5443 u22 22),Z2421,Z2421⟩,⟨(R u121 Z2977 121),Z7337,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3247,(R (R Z7636 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z4003 u8 8) u72 72),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1659,(R (R Z4797 u8 8) u72 72),Z1659,Z1659⟩,⟨Z2651,(R (R Z6819 u34 34) u98 98),Z2651,Z2651⟩⟩,⟨⟨Z480,Z3327,(R (R Z7755 u34 34) u98 98),Z480⟩,⟨Z1173,Z4212,Z1173,Z1173⟩,⟨(R u101 Z1996 101),(R (R Z4888 u8 8) u72 72),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2800,(R (R Z6985 u44 44) u108 108),Z2800,Z2800⟩⟩,⟨⟨(R Z640 u5 5),Z3568,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1396 27),Z4464,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),Z5188,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2890,(R (R Z7192 u34 34) u98 98),Z2890,Z2890⟩⟩,⟨⟨Z728,Z3810,Z728,Z728⟩,⟨Z1546,Z4712,Z1546,Z1546⟩,⟨Z2449,(R Z5491 u22 22),Z2449,Z2449⟩,⟨(R Z3100 u123 123),(R (R Z7361 u34 34) u98 98),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3271,(R (R Z7669 u44 44) u108 108),(R Z191 u100 100)⟩,⟨(R u91 Z979 91),(R (R Z4035 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 Z1824 36),(R (R Z4814 u8 8) u72 72),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2667 36),(R (R Z6847 u34 34) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z510,Z3385,Z7774,Z510⟩,⟨Z1208,Z4288,Z1208,Z1208⟩,⟨(R u57 Z2074 57),Z5065,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2829,(R (R Z7017 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨Z675,Z3604,Z675,Z675⟩,⟨(R u91 Z1428 91),Z4526,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2358,Z5312,Z2358,Z2358⟩,⟨Z2907,(R (R Z7251 u34 34) u98 98),Z2907,Z2907⟩⟩,⟨⟨Z758,Z3837,Z758,Z758⟩,⟨(R u27 Z1572 27),(R (R Z4737 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2481,Z5582,Z2481,Z2481⟩,⟨(R u121 Z3142 121),Z7389,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3155,Z7426,(R u1 Z9 1)⟩,⟨Z765,Z3858,Z765,Z765⟩,⟨(R u91 Z1590 91),(R (R Z4747 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2486 u108 108),Z5675,(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3276,Z7674,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u18 Z1000 18),(R (R Z4044 u8 8) u72 72),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u37 Z1879 37),(R (R Z4822 u8 8) u72 72),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2680,(R (R Z6863 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u27 Z520 27),Z3412,(R (R Z7780 u44 44) u108 108),(R u27 Z520 27)⟩,⟨(R (R Z1224 u8 8) u22 22),Z4308,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u121 Z2102 121),(R Z5073 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2836,Z7022,Z2836,Z2836⟩⟩,⟨⟨Z680,Z3619,Z680,Z680⟩,⟨(R u21 Z1455 21),Z4538,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2368,(R Z5322 u22 22),Z2368,Z2368⟩,⟨(R u57 Z2915 57),(R (R Z7256 u34 34) u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3194,(R (R Z7447 u34 34) u98 98),(R u65 Z31 65)⟩,⟨Z787,Z3881,Z787,Z787⟩,⟨Z1628,(R (R Z4766 u8 8) u72 72),Z1628,Z1628⟩,⟨(R Z2588 u98 98),Z5849,(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R Z326 u5 5),Z3296,(R (R Z7715 u44 44) u108 108),(R Z326 u5 5)⟩,⟨(R Z1039 u82 82),Z4127,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z1899 101),(R (R Z4843 u8 8) u72 72),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6907 u34 34) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z566,Z3463,(R (R Z7824 u44 44) u108 108),Z566⟩,⟨(R Z1251 u72 72),(R Z4352 u22 22),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5101 u22 22),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2860,(R (R Z7121 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z699,Z3707,Z699,Z699⟩,⟨Z1510,Z4620,Z1510,Z1510⟩,⟨Z2403,Z5408,Z2403,Z2403⟩,⟨(R u57 Z2950 57),(R (R Z7300 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3210,Z7474,(R u1 Z89 1)⟩,⟨Z815,(R (R Z3986 u8 8) u72 72),Z815,Z815⟩,⟨Z1648,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1648,Z1648⟩,⟨Z2632,(R (R Z6741 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z443 65),Z3312,(R (R Z7744 u34 34) u98 98),(R u65 Z443 65)⟩,⟨(R Z1147 u82 82),Z4172,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1969 37),(R (R Z4871 u8 8) u72 72),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2780,(R (R Z6939 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R Z613 u108 108),Z3524,Z7852,(R Z613 u108 108)⟩,⟨(R u27 Z1374 27),Z4412,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2222 u123 123),Z5175,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2876,(R (R Z7156 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨Z715,Z3757,Z715,Z715⟩,⟨Z1535,Z4672,Z1535,Z1535⟩,⟨Z2431,(R Z5452 u22 22),Z2431,Z2431⟩,⟨(R u121 Z2982 121),Z7349,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3259 u123 123),(R (R Z7647 u34 34) u98 98),(R u65 Z130 65)⟩,⟨(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R Z4016 u8 8) u72 72),(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2656,(R (R Z6832 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z492,Z3351,(R (R Z7760 u34 34) u98 98),Z492⟩,⟨Z1184,Z4242,Z1184,Z1184⟩,⟨Z2011,(R (R Z4896 u8 8) u72 72),Z2011,Z2011⟩,⟨Z2805,(R (R Z6993 u34 34) u98 98),Z2805,Z2805⟩⟩,⟨⟨Z648,Z3575,Z648,Z648⟩,⟨(R u27 Z1401 27),Z4488,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),Z5199,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2895,Z7230,Z2895,Z2895⟩⟩,⟨⟨Z737,Z3818,Z737,Z737⟩,⟨Z1552,Z4720,Z1552,Z1552⟩,⟨(R Z2458 u44 44),(R Z5497 u22 22),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R u57 Z3106 57),Z7372,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3172,Z7430,(R u65 Z19 65)⟩,⟨Z771,Z3862,Z771,Z771⟩,⟨(R u91 Z1597 91),(R (R Z4751 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2523 121),Z5736,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3280,(R (R Z7688 u34 34) u98 98),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1008,Z4054,Z1008,Z1008⟩,⟨(R u37 Z1885 37),(R (R Z4826 u8 8) u72 72),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2688,(R (R Z6868 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨Z534,Z3425,Z7789,Z534⟩,⟨Z1229,(R Z4320 u22 22),Z1229,Z1229⟩,⟨Z2117,Z5083,Z2117,Z2117⟩,⟨Z2841,Z7056,Z2841,Z2841⟩⟩,⟨⟨Z684,Z3652,Z684,Z684⟩,⟨Z1483,Z4546,Z1483,Z1483⟩,⟨Z2376,Z5352,Z2376,Z2376⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7273 u44 44) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩⟩,⟨⟨⟨Z35,Z3198,(R (R Z7451 u34 34) u98 98),Z35⟩,⟨Z796,Z3886,Z796,Z796⟩,⟨Z1632,(R (R Z4770 u8 8) u72 72),Z1632,Z1632⟩,⟨(R (R Z2592 u82 82) u98 98),Z5853,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩⟩,⟨⟨(R Z349 u72 72),Z3300,Z7728,(R Z349 u72 72)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),Z4136,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1904 101),(R (R Z4847 u8 8) u72 72),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2732 101),Z6920,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z582,Z3475,(R (R Z7828 u44 44) u108 108),Z582⟩,⟨(R u18 Z1324 18),(R Z4360 u22 22),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2188,Z5131,Z2188,Z2188⟩,⟨Z2864,(R (R Z7131 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨Z703,Z3718,Z703,Z703⟩,⟨Z1519,Z4644,Z1519,Z1519⟩,⟨Z2409,Z5413,Z2409,Z2409⟩,⟨(R u57 Z2954 57),Z7304,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3234 u59 59),Z7479,(R u1 Z99 1)⟩,⟨(R Z824 u72 72),(R (R (R Z3992 u8 8) u22 22) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1652,(R (R Z4788 u8 8) u72 72),Z1652,Z1652⟩,⟨(R Z2644 u123 123),(R (R Z6757 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z459,Z3316,(R (R (R (R Z7748 u34 34) u44 44) u98 98) u108 108),Z459⟩,⟨(R u21 Z1151 21),Z4183,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1973 37),(R (R Z4881 u8 8) u72 72),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2788,Z6944,Z2788,Z2788⟩⟩,⟨⟨(R Z617 u108 108),Z3545,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1381 91),Z4428,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),Z5179,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2880,Z7165,Z2880,Z2880⟩⟩,⟨⟨Z719,Z3776,Z719,Z719⟩,⟨Z1539,Z4688,Z1539,Z1539⟩,⟨Z2435,(R Z5477 u22 22),Z2435,Z2435⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7354 u34 34) u98 98),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3264,(R (R Z7651 u34 34) u98 98),(R u36 Z161 36)⟩,⟨(R u27 Z954 27),(R (R Z4023 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1791,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1791,Z1791⟩,⟨Z2660,(R (R Z6840 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨Z499,Z3373,(R (R Z7764 u34 34) u98 98),Z499⟩,⟨(R Z1196 u85 85),(R Z4256 u22 22),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2058 u100 100),(R (R Z4900 u8 8) u72 72),(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨Z2811,(R (R Z6997 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨Z668,Z3591,Z668,Z668⟩,⟨(R u91 Z1421 91),Z4502,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,(R Z5215 u22 22),Z2341,Z2341⟩,⟨Z2899,(R (R Z7238 u34 34) u98 98),Z2899,Z2899⟩⟩,⟨⟨Z747,Z3825,Z747,Z747⟩,⟨(R u27 Z1559 27),Z4728,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2465,(R Z5505 u22 22),Z2465,Z2465⟩,⟨(R u57 Z3117 57),(R (R Z7380 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3179,Z7438,(R u65 Z23 65)⟩,⟨Z775,Z3868,Z775,Z775⟩,⟨Z1615,(R (R Z4755 u8 8) u72 72),Z1615,Z1615⟩,⟨Z2537,Z5748,Z2537,Z2537⟩⟩,⟨⟨(R Z296 u72 72),Z3284,(R (R Z7693 u34 34) u98 98),(R Z296 u72 72)⟩,⟨Z1025,Z4080,Z1025,Z1025⟩,⟨(R u101 Z1891 101),(R (R Z4833 u8 8) u72 72),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2696 u100 100),Z6874,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u91 Z548 91),Z3437,(R (R Z7802 u44 44) u108 108),(R u91 Z548 91)⟩,⟨Z1236,(R Z4327 u22 22),Z1236,Z1236⟩,⟨(R Z2140 u44 44),(R Z5090 u22 22),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2852,(R (R Z7072 u34 34) u98 98),Z2852,Z2852⟩⟩,⟨⟨Z688,Z3668,Z688,Z688⟩,⟨(R (R Z1498 u85 85) u89 89),Z4594,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2380,Z5372,Z2380,Z2380⟩,⟨(R u121 Z2939 121),(R (R Z7277 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3202,Z7458,(R u1 Z40 1)⟩,⟨(R Z802 u8 8),Z3903,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1640,(R (R Z4775 u8 8) u72 72),Z1640,Z1640⟩,⟨(R Z2616 u59 59),Z5863,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R u1 Z408 1),Z3304,(R (R Z7736 u34 34) u98 98),(R u1 Z408 1)⟩,⟨Z1136,Z4143,Z1136,Z1136⟩,⟨(R u101 Z1939 101),(R (R Z4852 u8 8) u72 72),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2748 u85 85),Z6926,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z592,Z3495,(R (R Z7832 u44 44) u108 108),Z592⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z4368 u22 22),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2207,Z5137,Z2207,Z2207⟩,⟨Z2868,(R (R Z7135 u34 34) u98 98),Z2868,Z2868⟩⟩,⟨⟨Z707,Z3743,Z707,Z707⟩,⟨(R Z1526 u22 22),Z4659,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2415,(R Z5431 u22 22),Z2415,Z2415⟩,⟨(R u121 Z2974 121),(R (R Z7333 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3241,Z7485,(R u65 Z115 65)⟩,⟨(R Z828 u72 72),(R (R Z3998 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1656,(R (R Z4794 u8 8) u72 72),Z1656,Z1656⟩,⟨Z2648,Z6775,Z2648,Z2648⟩⟩,⟨⟨Z472,Z3322,(R (R (R (R Z7752 u34 34) u44 44) u98 98) u108 108),Z472⟩,⟨(R u21 Z1160 21),Z4204,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1987 101),(R (R Z4885 u8 8) u72 72),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2794,Z6976,Z2794,Z2794⟩⟩,⟨⟨Z628,Z3563,Z628,Z628⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4452,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2304 101),Z5184,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2887,(R (R Z7178 u34 34) u98 98),Z2887,Z2887⟩⟩,⟨⟨Z723,Z3787,Z723,Z723⟩,⟨Z1543,Z4704,Z1543,Z1543⟩,⟨Z2443,(R Z5481 u22 22),Z2443,Z2443⟩,⟨Z3093,(R (R Z7358 u34 34) u98 98),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3268,Z7665,(R Z188 u72 72)⟩,⟨(R u91 Z971 91),(R (R Z4030 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1814 u100 100),(R (R (R Z4811 u8 8) u22 22) u72 72),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2664 36),(R (R Z6844 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z507,Z3380,(R (R Z7768 u34 34) u98 98),Z507⟩,⟨(R Z1200 u85 85),Z4272,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2062 u72 72) u100 100),Z4908,(R (R Z2062 u72 72) u100 100),(R (R Z2062 u72 72) u100 100)⟩,⟨Z2821,(R (R Z7002 u44 44) u108 108),Z2821,Z2821⟩⟩,⟨⟨Z672,Z3598,Z672,Z672⟩,⟨(R u91 Z1425 91),Z4512,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),Z5282,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z2903,(R (R Z7248 u34 34) u98 98),Z2903,Z2903⟩⟩,⟨⟨Z754,Z3830,Z754,Z754⟩,⟨(R u27 Z1566 27),(R (R Z4734 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2475,Z5528,Z2475,Z2475⟩,⟨(R u121 Z3136 121),Z7384,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3187,Z7442,(R u65 Z27 65)⟩,⟨Z780,Z3876,Z780,Z780⟩,⟨Z1622,(R (R Z4761 u8 8) u72 72),Z1622,Z1622⟩,⟨(R u18 Z2559 18),Z5842,(R u18 Z2559 18),(R u18 Z2559 18)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3292,(R (R Z7705 u44 44) u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨Z1035,Z4116,Z1035,Z1035⟩,⟨(R u101 Z1895 101),(R (R Z4837 u8 8) u72 72),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2700,Z6899,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z557 91),Z3446,(R (R Z7820 u44 44) u108 108),(R u91 Z557 91)⟩,⟨Z1245,(R Z4342 u22 22),Z1245,Z1245⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5097 u22 22),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2856,(R (R Z7111 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨Z692,Z3692,Z692,Z692⟩,⟨Z1503,Z4610,Z1503,Z1503⟩,⟨Z2389,Z5404,Z2389,Z2389⟩,⟨Z2946,Z7292,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3206,(R (R Z7470 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z807,(R (R Z3979 u8 8) u72 72),Z807,Z807⟩,⟨Z1644,(R (R Z4780 u8 8) u72 72),Z1644,Z1644⟩,⟨Z2623,Z5871,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z424 1),Z3308,(R (R Z7740 u34 34) u98 98),(R u1 Z424 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4156,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1959 37),(R (R Z4856 u8 8) u72 72),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6930,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z603,Z3517,Z7839,Z603⟩,⟨(R (R Z1358 u82 82) u89 89),Z4396,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R (R Z2217 u108 108) u123 123),Z5165,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2872,(R (R Z7145 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨Z711,Z3752,Z711,Z711⟩,⟨Z1530,Z4666,Z1530,Z1530⟩,⟨Z2424,(R Z5445 u22 22),Z2424,Z2424⟩,⟨(R u121 Z2978 121),Z7338,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3251,(R (R Z7643 u34 34) u98 98),(R u65 Z125 65)⟩,⟨(R u18 Z898 18),(R (R Z4004 u8 8) u72 72),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4798 u8 8) u72 72),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2652,Z6821,Z2652,Z2652⟩⟩,⟨⟨Z481,Z3331,(R (R Z7756 u34 34) u98 98),Z481⟩,⟨Z1180,Z4220,Z1180,Z1180⟩,⟨(R u101 Z1997 101),(R (R Z4890 u8 8) u72 72),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2801,Z6986,Z2801,Z2801⟩⟩,⟨⟨(R Z642 u5 5),Z3569,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1397 27),Z4468,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),Z5189,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2891,(R (R Z7195 u44 44) u108 108),Z2891,Z2891⟩⟩,⟨⟨Z729,Z3811,Z729,Z729⟩,⟨Z1547,Z4714,Z1547,Z1547⟩,⟨Z2450,(R Z5492 u22 22),Z2450,Z2450⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7363 u44 44) u108 108),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3272,(R (R Z7670 u44 44) u108 108),(R (R Z192 u72 72) u100 100)⟩,⟨(R u91 Z980 91),(R (R Z4036 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u36 Z1825 36),(R (R Z4815 u8 8) u72 72),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2674,(R (R Z6849 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨Z511,Z3386,(R (R Z7776 u44 44) u108 108),Z511⟩,⟨Z1210,Z4292,Z1210,Z1210⟩,⟨Z2086,Z5066,Z2086,Z2086⟩,⟨Z2830,(R (R Z7018 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨Z676,Z3613,Z676,Z676⟩,⟨(R u91 Z1429 91),Z4527,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2359,(R Z5315 u22 22),Z2359,Z2359⟩,⟨Z2908,(R (R Z7252 u34 34) u98 98),Z2908,Z2908⟩⟩,⟨⟨Z759,Z3839,Z759,Z759⟩,⟨(R u91 Z1580 91),(R (R Z4738 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2482 u108 108),Z5584,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u121 Z3143 121),Z7390,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39033 ok39033)
