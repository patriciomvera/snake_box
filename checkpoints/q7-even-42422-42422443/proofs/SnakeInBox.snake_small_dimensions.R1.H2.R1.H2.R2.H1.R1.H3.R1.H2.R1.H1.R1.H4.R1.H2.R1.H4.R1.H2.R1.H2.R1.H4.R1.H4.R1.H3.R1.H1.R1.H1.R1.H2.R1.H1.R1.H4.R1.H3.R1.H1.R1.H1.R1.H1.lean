import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s23597 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116979578335592478) (lf 57349) (lf 57349)) (node (lf 103365704188044) (lf 7896107267041817853976) (lf 103365704188044) (lf 103365704188044)) (node (lf 14295802005) (lf 108860778528776) (lf 14295802005) (lf 14295802005)) (lf 2105473)) (node (node (lf 9740205143286557491204) (lf 1026927929101942830) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8120639513) (lf 1116994970222805020) (lf 8120639513) (lf 8120639513)) (node (lf 15504023779) (lf 103363622961166) (lf 15504023779) (lf 15504023779)) (lf 3408159)) (node (node (lf 5838725143) (lf 1135014321366990912) (lf 5838725143) (lf 5838725143)) (node (lf 12819325087) (lf 131952939434024) (lf 12819325087) (lf 12819325087)) (node (lf 9298226494919463764140) (lf 103365099356196) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408225)) (node (node (lf 1581209) (lf 1135032459752079460) (lf 1581209) (lf 1581209)) (node (lf 1679555) (lf 9298122882434240004148) (lf 1679555) (lf 1679555)) (node (lf 1693423836756607032) (lf 9445804931310846591046) (lf 1693423836756607032) (lf 1693423836756607032)) (lf 83572212629528))) (node (node (node (lf 1597575) (lf 954855489308098600) (lf 1597575) (lf 1597575)) (node (lf 130853629116558) (lf 963857187447488540) (lf 130853629116558) (lf 130853629116558)) (node (lf 16711868629) (lf 78074720927756) (lf 16711868629) (lf 16711868629)) (lf 141304358969537)) (node (node (lf 17985404941) (lf 98965375418420) (lf 17985404941) (lf 17985404941)) (node (lf 138001528627387) (lf 138546787385372) (lf 138001528627387) (lf 138001528627387)) (node (lf 134705543946405) (lf 130851414065166) (lf 134705543946405) (lf 134705543946405)) (lf 3375413)) (node (node (lf 10268893333) (lf 1135017070347386952) (lf 10268893333) (lf 10268893333)) (node (lf 565315) (lf 9298185926231953539112) (lf 565315) (lf 565315)) (node (lf 9372026984762365821102) (lf 130852890460196) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3309935)) (node (node (lf 125905692565667) (lf 139654084452478) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906480325) (lf 9298276008120105762874) (lf 15906480325) (lf 15906480325)) (node (lf 16980599003) (lf 1933420) (lf 16980599003) (lf 16980599003)) (lf 92368305192988))) (node (node (node (lf 4630683653) (lf 1144021519011135528) (lf 4630683653) (lf 4630683653)) (node (lf 103916265447573) (lf 1134999473395925020) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087579) (lf 107761535320076) (lf 6376087579) (lf 6376087579)) (lf 3318163)) (node (node (lf 1712269) (lf 900827140340645946) (lf 1712269) (lf 1712269)) (node (lf 68723839311925) (lf 9150341752166807830558) (lf 68723839311925) (lf 68723839311925)) (node (lf 130857387475110) (lf 107762072190996) (lf 130857387475110) (lf 130857387475110)) (lf 3375425)) (node (node (lf 10404368998033204142098) (lf 1144030866671910996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8412670170696942895236) (lf 16107536480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1666398940121808978) (lf 8781541999571487998020) (lf 1666398940121808978) (lf 1666398940121808978)) (lf 3391869)) (node (node (lf 8412526040113757855876) (lf 1116976278524887064) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16040730831) (lf 1144050653250650208) (lf 16040730831) (lf 16040730831)) (lf 139105067180221) (lf 9328918556))) (node (node (node (lf 1543626759) (lf 136350985707640) (lf 1543626759) (lf 1543626759)) (node (lf 1515687) (lf 864790088797028380) (lf 1515687) (lf 1515687)) (node (lf 140202699612375) (lf 130851279847436) (lf 140202699612375) (lf 140202699612375)) (lf 3211535)) (node (node (lf 46732801155093) (lf 900825487919087680) (lf 46732801155093) (lf 46732801155093)) (node (lf 1135012671898681516) (lf 9150422816960100646942) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 200119438647396) (lf 7674728324857902694426) (lf 200119438647396) (lf 200119438647396)) (lf 3178833)) (node (node (lf 52231030431759) (lf 126453166162016) (lf 52231030431759) (lf 52231030431759)) (node (lf 40136939708425) (lf 1116988373153349678) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564565) (lf 130855037943876) (lf 7852564565) (lf 7852564565)) (lf 756688309610414104)) (node (node (lf 10920724715757726105608) (lf 756688306724732952) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16174948553) (lf 81372987424776) (lf 16174948553) (lf 16174948553)) (lf 14093889002893577404478) (lf 783713205909569566)))) (node (node (node (node (lf 286727) (lf 1144001176099864606) (lf 286727) (lf 286727)) (node (lf 1433647) (lf 1035911484024815640) (lf 1433647) (lf 1433647)) (node (lf 1540282755446358038) (lf 114358336749576) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 70927023808609)) (node (node (lf 11342520455) (lf 1116999921649516590) (lf 11342520455) (lf 11342520455)) (node (lf 16711622837) (lf 1135012667535654940) (lf 16711622837) (lf 16711622837)) (node (lf 8634112179769926238370) (lf 8707745986390446866446) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227941)) (node (node (lf 14429642899) (lf 954873085252239432) (lf 14429642899) (lf 14429642899)) (node (lf 17114325151) (lf 6862972514117985091624) (lf 17114325151) (lf 17114325151)) (node (lf 13503584176538450182222) (lf 8191237164420267802660) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3539297)) (node (node (lf 15235063971) (lf 131956831510630) (lf 15235063971) (lf 15235063971)) (node (lf 1695939) (lf 1135039059573309492) (lf 1695939) (lf 1695939)) (node (lf 17249018101) (lf 130855843250256) (lf 17249018101) (lf 17249018101)) (lf 1035911486507892760))) (node (node (node (lf 1335443) (lf 107213658783784) (lf 1335443) (lf 1335443)) (node (lf 4362461225) (lf 1116979577059786780) (lf 4362461225) (lf 4362461225)) (node (lf 16711868569) (lf 81373255860236) (lf 16711868569) (lf 16711868569)) (lf 141304224686273)) (node (node (lf 918828891447050372) (lf 1035935128759353396) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 137451705696443) (lf 1135032458745249820) (lf 137451705696443) (lf 137451705696443)) (node (lf 1099004218327990436) (lf 129751902421006) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3506485)) (node (node (lf 10268876937) (lf 116557561462868) (lf 10268876937) (lf 10268876937)) (node (lf 1728707) (lf 131953073684526) (lf 1728707) (lf 1728707)) (node (lf 141303419363537) (lf 108864268189756) (lf 141303419363537) (lf 141303419363537)) (lf 3391859)) (node (node (lf 125905692598437) (lf 1144050657881211000) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436465223) (lf 1144019866924875840) (lf 5436465223) (lf 5436465223)) (node (lf 17114816699) (lf 130856782774366) (lf 17114816699) (lf 17114816699)) (lf 95666840125468))) (node (node (node (lf 13221568645) (lf 107214867365946) (lf 13221568645) (lf 13221568645)) (node (lf 134702322458773) (lf 109962706092060) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569883) (lf 108861046964236) (lf 14698569883) (lf 14698569883)) (lf 3383707)) (node (node (lf 10134659219) (lf 107214866743354) (lf 10134659219) (lf 10134659219)) (node (lf 106115557187757) (lf 6862999530218191224862) (lf 106115557187757) (lf 106115557187757)) (node (lf 8255283307) (lf 114359142055956) (lf 8255283307) (lf 8255283307)) (lf 3522881)) (node (node (lf 981871590588432522) (lf 1026938375871692886) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98530627489893313900199942) (lf 139654084264062) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056419) (lf 114362363281476) (lf 2056419) (lf 2056419)) (lf 3359103)) (node (node (lf 6912532515) (lf 6641539518842936737816) (lf 6912532515) (lf 6912532515)) (node (lf 16040845519) (lf 9298276032309361573990) (lf 16040845519) (lf 16040845519)) (lf 139104664527037) (lf 126453166161948))) (node (node (node (lf 10134560903) (lf 139649520590974) (lf 10134560903) (lf 10134560903)) (node (lf 1368215) (lf 1026919677798285340) (lf 1368215) (lf 1368215)) (node (lf 1004422578034032798) (lf 129751768203276) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375385)) (node (node (lf 117110136283283) (lf 963875882702389312) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523358271) (lf 9298122870339612098590) (lf 8523358271) (lf 8523358271)) (node (lf 132507057823917) (lf 108861986488346) (lf 132507057823917) (lf 132507057823917)) (lf 3342673)) (node (node (lf 10671579279) (lf 136348770959456) (lf 10671579279) (lf 10671579279)) (node (lf 13490512069) (lf 9150620984139798331438) (lf 13490512069) (lf 13490512069)) (node (lf 16712114405) (lf 114362497499206) (lf 16712114405) (lf 16712114405)) (lf 810731505138958360)) (node (node (lf 92919873962120) (lf 6862999526919656341528) (lf 92919873962120) (lf 92919873962120)) (node (lf 14698586323) (lf 84671522357256) (lf 14698586323) (lf 14698586323)) (lf 141304358985951) (lf 837756401438113822)))) (node (node (node (node (lf 1106053) (lf 107213927809064) (lf 1106053) (lf 1106053)) (node (lf 7449468967) (lf 9298185917435860516888) (lf 7449468967) (lf 7449468967)) (node (lf 14430134471) (lf 129751499767816) (lf 14430134471) (lf 14430134471)) (lf 70926889590849)) (node (node (lf 13490266249) (lf 878304193998700596) (lf 13490266249) (lf 13490266249)) (node (lf 16711622825) (lf 117654187327516) (lf 16711622825) (lf 16711622825)) (node (lf 59930162274341) (lf 114358739402766) (lf 59930162274341) (lf 59930162274341)) (lf 3195179)) (node (node (lf 7895918115861830975622) (lf 1026930675532202056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11806492703664705601592) (lf 6862999535715749363752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140203907735787) (lf 8781541981979301953572) (lf 140203907735787) (lf 140203907735787)) (lf 3457383)) (node (node (lf 10773132748219717271556) (lf 1135033559263707238) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1794243) (lf 8412670162993851039802) (lf 1794243) (lf 1794243)) (node (lf 2056315) (lf 9445732879214366670928) (lf 2056315) (lf 2056315)) (lf 1116976279800709144))) (node (node (node (lf 1089541) (lf 131952670761000) (lf 1089541) (lf 1089541)) (node (lf 20401618984) (lf 783718697226534940) (lf 20401618984) (lf 20401618984)) (node (lf 16711753881) (lf 7674584201973245181964) (lf 16711753881) (lf 16711753881)) (lf 1157564759124410560)) (node (node (lf 1216014783430647814) (lf 1116999922052169780) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1548349) (lf 138554572242972) (lf 1548349) (lf 1548349)) (node (lf 1612349146651181094) (lf 84672327663636) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3424567)) (node (node (lf 10268876937) (lf 1035944475614822484) (lf 10268876937) (lf 10268876937)) (node (lf 11953940565910847266882) (lf 1135006073687605300) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1153054011731837136) (lf 140750105870396) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3424633)) (node (node (lf 125906229502117) (lf 756688302966538264) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989319) (lf 1135039060915486792) (lf 6375989319) (lf 6375989319)) (lf 70926889492541) (lf 107214463729692))) (node (node (node (lf 11074183301) (lf 116559776407636) (lf 11074183301) (lf 11074183301)) (node (lf 1098979476296204436) (lf 138550008840220) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825498701915) (lf 8191291194421656813580) (lf 69825498701915) (lf 69825498701915)) (lf 3326217)) (node (node (lf 14161207443) (lf 131953878720570) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472885) (lf 810734800788160542) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906726115) (lf 122055723565076) (lf 15906726115) (lf 15906726115)) (lf 3227973)) (node (node (lf 33537051025429) (lf 1117010364661170262) (lf 33537051025429) (lf 33537051025429)) (node (lf 127007083520135) (lf 8486313017503677579310) (lf 127007083520135) (lf 127007083520135)) (node (lf 2007157) (lf 1605700) (lf 2007157) (lf 2007157)) (lf 3539327)) (node (node (lf 11745435815) (lf 7895918115857467949080) (lf 11745435815) (lf 11745435815)) (node (lf 1712209) (lf 76974940848136) (lf 1712209) (lf 1712209)) (lf 1153060609606910140) (lf 136348770959388))) (node (node (node (lf 11208351879) (lf 837765197531136046) (lf 11208351879) (lf 11208351879)) (node (lf 3825639465) (lf 1135006070465789980) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329681) (lf 81373390077966) (lf 70925010329681) (lf 70925010329681)) (lf 3522841)) (node (node (lf 954846693886673028) (lf 1026926277485690944) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228243487) (lf 8486529181489698734110) (lf 4228243487) (lf 4228243487)) (node (lf 139104127590605) (lf 8781587012478017601562) (lf 139104127590605) (lf 139104127590605)) (lf 3408215)) (node (node (lf 14966579351) (lf 139647305891936) (lf 14966579351) (lf 14966579351)) (node (lf 14027399365) (lf 7379535397975390371892) (lf 14027399365) (lf 14027399365)) (node (lf 16980549845) (lf 129755660517446) (lf 16980549845) (lf 16980549845)) (lf 864774700667502616)) (node (node (lf 163831125229602) (lf 9297969744653746339864) (lf 163831125229602) (lf 163831125229602)) (node (lf 14698569875) (lf 8191093033839028895752) (lf 14698569875) (lf 14698569875)) (lf 140204578824415) (lf 954870333990141982)))) (node (node (node (node (lf 1597573) (lf 837761898996252712) (lf 1597573) (lf 1597573)) (node (lf 131403384938639) (lf 756691601501437980) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976631495) (lf 9445732839631948070920) (lf 122609976631495) (lf 122609976631495)) (lf 141304359002361)) (node (node (lf 1269899) (lf 900827139937992756) (lf 1269899) (lf 1269899)) (node (lf 4094124059) (lf 125351037239324) (lf 4094124059) (lf 4094124059)) (node (lf 125909316706469) (lf 9445669792535699652622) (lf 125909316706469) (lf 125909316706469)) (lf 3211569)) (node (node (lf 1261038683667218452) (lf 131954818703432) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 17248559293) (lf 9150422822457658785832) (lf 17248559293) (lf 17248559293)) (node (lf 140203907735727) (lf 8781587017975575740452) (lf 140203907735727) (lf 140203907735727)) (lf 3244397)) (node (node (lf 95119098552483) (lf 136355549569144) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925259) (lf 8486529196882861523002) (lf 1925259) (lf 1925259)) (node (lf 8389615675) (lf 9445804936808404729936) (lf 8389615675) (lf 8389615675)) (lf 1143997877564981272))) (node (node (node (lf 1409392645) (lf 1116999921246863400) (lf 1409392645) (lf 1409392645)) (node (lf 11363716799950966136868) (lf 1026913080728420380) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1117010369560772760) (lf 7305793435686459179020) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3227907)) (node (node (lf 1171597) (lf 1144021519816441908) (lf 1171597) (lf 1171597)) (node (lf 33539064504349) (lf 1144052852273938460) (lf 33539064504349) (lf 33539064504349)) (node (lf 131407143297191) (lf 90169885884436) (lf 131407143297191) (lf 131407143297191)) (lf 3359035)) (node (node (lf 32437673631771) (lf 1117009268907638868) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377247941) (lf 131954281644096) (lf 125908377247941) (lf 125908377247941)) (node (lf 958547) (lf 7674737355146901635140) (lf 958547) (lf 958547)) (lf 3539321)) (node (node (lf 8412526040113757855906) (lf 963853888912588824) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6375989263) (lf 136355548954720) (lf 6375989263) (lf 6375989263)) (lf 14020088513050675347516) (lf 109960491499548))) (node (node (node (lf 1006706695) (lf 125355869429860) (lf 1006706695) (lf 1006706695)) (node (lf 516119) (lf 1035923578652311580) (lf 516119) (lf 516119)) (node (lf 69825498701855) (lf 9445669791436188024844) (lf 69825498701855) (lf 69825498701855)) (lf 3260685)) (node (node (lf 29138736029715) (lf 1135009370007896122) (lf 29138736029715) (lf 29138736029715)) (node (lf 9298023808194401697964) (lf 9297969747952281223198) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1941613) (lf 9445471640749164757018) (lf 1941613) (lf 1941613)) (lf 3490121)) (node (node (lf 1279055281468424212) (lf 1144031962425442390) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8486466154191170060422) (lf 9150422825756193669166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121131061) (lf 8707863109667572662340) (lf 8121131061) (lf 8121131061)) (lf 107212584484888)) (node (node (lf 15503515783) (lf 9150296712871999160344) (lf 15503515783) (lf 15503515783)) (node (lf 184724396580942) (lf 78074452492296) (lf 184724396580942) (lf 184724396580942)) (lf 70927023824991) (lf 139647305891868))) (node (node (node (lf 1122313) (lf 963865987097739310) (lf 1122313) (lf 1122313)) (node (lf 4362543129) (lf 102261024309276) (lf 4362543129) (lf 4362543129)) (node (lf 193522637217872) (lf 6936714440123032567822) (lf 193522637217872) (lf 193522637217872)) (lf 3277083)) (node (node (lf 954862087250813060) (lf 131954483134528) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953575599) (lf 9298275992726942973982) (lf 12953575599) (lf 12953575599)) (node (lf 9298240007368016167116) (lf 130852219371546) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539287)) (node (node (lf 8191210140077751713934) (lf 131956697292900) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 876623) (lf 8486340042399976734772) (lf 876623) (lf 876623)) (node (lf 16443416757) (lf 8781650087062056714310) (lf 16443416757) (lf 16443416757)) (lf 954846693215076376)) (node (node (lf 103915460010125) (lf 8412553050711841521688) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531287650685304852) (lf 8191237149027105013768) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1153061709118554302) (lf 1026907585788018718))))) (node (node (node (node (node (lf 155653) (lf 1116999920575774750) (lf 155653) (lf 155653)) (node (lf 129753983254668) (lf 900803494800850968) (lf 129753983254668) (lf 129753983254668)) (node (lf 16443416725) (lf 108860778528776) (lf 16443416725) (lf 16443416725)) (lf 70927023841401)) (node (node (lf 9740205152082650513412) (lf 1035923581135798318) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953526453) (lf 1135009369000722460) (lf 12953526453) (lf 12953526453)) (node (lf 15772475619) (lf 7674728318260832927758) (lf 15772475619) (lf 15772475619)) (lf 3440927)) (node (node (lf 10671562903) (lf 1144019867797536832) (lf 10671562903) (lf 10671562903)) (node (lf 17114325179) (lf 1135001675372658728) (lf 17114325179) (lf 17114325179)) (node (lf 9298240007367613317292) (lf 7305793448880598712356) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3440993)) (node (node (lf 12886196376) (lf 1135032463510175844) (lf 12886196376) (lf 12886196376)) (node (lf 1794253) (lf 131953475715124) (lf 1794253) (lf 1794253)) (node (lf 1693423836756607032) (lf 122059750096976) (lf 1693423836756607032) (lf 1693423836756607032)) (lf 107212585041944))) (node (node (node (lf 1204363) (lf 954870334661230632) (lf 1204363) (lf 1204363)) (node (lf 130854635823246) (lf 86867861291036) (lf 130854635823246) (lf 130854635823246)) (node (lf 14430150809) (lf 78074720927756) (lf 14430150809) (lf 14430150809)) (lf 141304358904001)) (node (node (lf 147336437276676) (lf 107214464090164) (lf 147336437276676) (lf 147336437276676)) (node (lf 138001394393243) (lf 139646433230876) (lf 138001394393243) (lf 138001394393243)) (node (lf 1099008066820260036) (lf 140747018862606) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391797)) (node (node (lf 84122774184073) (lf 1144024265844047944) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 9150620980841263448104) (lf 581699) (lf 581699)) (node (lf 9372022478413690945710) (lf 140748495257636) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3342703)) (node (node (lf 125906229436579) (lf 1135043454868357240) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758931085) (lf 131954281021504) (lf 13758931085) (lf 13758931085)) (node (lf 16980598971) (lf 1949806) (lf 16980598971) (lf 16980598971)) (lf 107213658325020))) (node (node (node (lf 4630814725) (lf 98967590363188) (lf 4630814725) (lf 4630814725)) (node (lf 101716973625493) (lf 98967589650460) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070931) (lf 8707745985290935238668) (lf 14967070931) (lf 14967070931)) (lf 3416479)) (node (node (lf 1712265) (lf 954865384912748602) (lf 1712265) (lf 1712265)) (node (lf 68723839311901) (lf 131952939352094) (lf 68723839311901) (lf 68723839311901)) (node (lf 1071983720075411622) (lf 107762072190996) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408193)) (node (node (lf 10404369013426366930962) (lf 117657073090646) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8412670172895966150788) (lf 138550008840288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056437) (lf 9445624786226239815748) (lf 2056437) (lf 2056437)) (lf 3416479)) (node (node (lf 1368103) (lf 1134990677302804504) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 1144052852273938528) (lf 14966972615) (lf 14966972615)) (lf 141304224719085) (lf 13087014940))) (node (node (node (lf 2617368583) (lf 136352529481848) (lf 2617368583) (lf 2617368583)) (node (lf 1515671) (lf 900818886352863260) (lf 1515671) (lf 1515671)) (node (lf 140202699579599) (lf 140746884644876) (lf 140202699579599) (lf 140202699579599)) (lf 3244303)) (node (node (lf 46732801187861) (lf 900827140743299136) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592315) (lf 9297996769550045495326) (lf 4362592315) (lf 4362592315)) (node (lf 139104127639781) (lf 107762474844186) (lf 139104127639781) (lf 139104127639781)) (lf 3211601)) (node (node (lf 10551960982613777399830) (lf 126456924258400) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120453641) (lf 1135002771931267118) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564533) (lf 140750642741316) (lf 7852564533) (lf 7852564533)) (lf 94568201674776)) (node (node (lf 92919941079177) (lf 8486258962213521129496) (lf 92919941079177) (lf 92919941079177)) (node (lf 1080978823360118984) (lf 6051225685288554807304) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 14093889002893577273406) (lf 878297595452440606)))) (node (node (node (node (lf 548871) (lf 1144021518340046878) (lf 548871) (lf 548871)) (node (lf 385039) (lf 131951596666904) (lf 385039) (lf 385039)) (node (lf 1540278906820018198) (lf 8781587002582412951560) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 70927023808577)) (node (node (lf 13490004101) (lf 1135002772938129454) (lf 13490004101) (lf 13490004101)) (node (lf 12953526441) (lf 131954817695772) (lf 12953526441) (lf 12953526441)) (node (lf 1876069) (lf 108861181181966) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 10671546503) (lf 963880284506996808) (lf 10671546503) (lf 10671546503)) (node (lf 9371810785588751483038) (lf 783718700582027304) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13503516619794991923246) (lf 107763145932836) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539301)) (node (node (lf 124255955353763) (lf 131956831969382) (lf 124255955353763) (lf 124255955353763)) (node (lf 1794255) (lf 9298276004821570879540) (lf 1794255) (lf 1794255)) (node (lf 16712114361) (lf 140751448047696) (lf 16712114361) (lf 16712114361)) (lf 1035935126880305176))) (node (node (node (lf 1597587) (lf 1026913083346157608) (lf 1597587) (lf 1597587)) (node (lf 167130062766120) (lf 1134993975837704220) (lf 167130062766120) (lf 167130062766120)) (node (lf 16711852233) (lf 81373255860236) (lf 16711852233) (lf 16711852233)) (lf 141303956250817)) (node (node (lf 1171471) (lf 131953476067380) (lf 1171471) (lf 1171471)) (node (lf 1126004373065261210) (lf 1117019159478976540) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9003074083391570215076) (lf 130851414065166) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522869)) (node (node (lf 12416393365) (lf 116561319559252) (lf 12416393365) (lf 12416393365)) (node (lf 1859779) (lf 837768498280611892) (lf 1859779) (lf 1859779)) (node (lf 141303419347153) (lf 114361826410556) (lf 141303419347153) (lf 141303419347153)) (lf 3252619)) (node (node (lf 99517145063557) (lf 1144052853146370172) (lf 99517145063557) (lf 99517145063557)) (node (lf 6376005711) (lf 1117024661869101120) (lf 6376005711) (lf 6376005711)) (node (lf 16846119099) (lf 140753461313646) (lf 16846119099) (lf 16846119099)) (lf 95662008287260))) (node (node (node (lf 10000375941) (lf 105564660129856) (lf 10000375941) (lf 10000375941)) (node (lf 846777897163456660) (lf 11543511068) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16846119067) (lf 108861046964236) (lf 16846119067) (lf 16846119067)) (lf 3178761)) (node (node (lf 10403094675) (lf 1026922978950807610) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472891) (lf 7379508364282998194206) (lf 139101174472891) (lf 139101174472891)) (node (lf 893035) (lf 114359142055956) (lf 893035) (lf 893035)) (lf 3547567)) (node (node (lf 981886983952621706) (lf 1035945571368353878) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 98531217785703672605851654) (lf 1135043457082949752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056403) (lf 8781587035567761784900) (lf 2056403) (lf 2056403)) (lf 3383707)) (node (node (lf 6912598055) (lf 6862900447727854010392) (lf 6912598055) (lf 6912598055)) (node (lf 14966972559) (lf 1135043461646352504) (lf 14966972559) (lf 14966972559)) (lf 1153060609606975724) (lf 126456924258332))) (node (node (node (lf 11208302727) (lf 139651064365182) (lf 11208302727) (lf 11208302727)) (node (lf 104465954029718) (lf 1035926877187244060) (lf 104465954029718) (lf 104465954029718)) (node (lf 1144036915530088606) (lf 130851279847436) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3408153)) (node (node (lf 99516071190661) (lf 963877535526600768) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228341807) (lf 1026907583170740254) (lf 4228341807) (lf 4228341807)) (node (lf 139104396091597) (lf 108861986488346) (lf 139104396091597) (lf 139104396091597)) (lf 3391829)) (node (node (lf 12819095707) (lf 136352529055840) (lf 12819095707) (lf 12819095707)) (node (lf 110514274869385) (lf 9298194936729743179822) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712114389) (lf 8781587036667273412678) (lf 16712114389) (lf 16712114389)) (lf 878300893584719896)) (node (node (lf 101166412513416) (lf 7896017195049270280216) (lf 101166412513416) (lf 101166412513416)) (node (lf 14295916691) (lf 8707556831907562078216) (lf 14295916691) (lf 14295916691)) (lf 141304358887647) (lf 900806796221415454)))) (node (node (node (node (lf 1138821) (lf 783718703467708456) (lf 1138821) (lf 1138821)) (node (lf 7449468943) (lf 9150620972045170425880) (lf 7449468943) (lf 7449468943)) (node (lf 14967038151) (lf 130851011411976) (lf 14967038151) (lf 14967038151)) (lf 70926889394241)) (node (node (lf 7379454317793297612932) (lf 864790093830291508) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16711622809) (lf 1026938369496236060) (lf 16711622809) (lf 16711622809)) (node (lf 13134604257418382426148) (lf 8191291195521168441358) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3309867)) (node (node (lf 1253401) (lf 1026930679290298440) (lf 1253401) (lf 1253401)) (node (lf 12953575613) (lf 8486313014205142695976) (lf 12953575613) (lf 12953575613)) (node (lf 140203907735783) (lf 9445624768634053771300) (lf 140203907735783) (lf 140203907735783)) (lf 3539303)) (node (node (lf 10773348921001831055364) (lf 1135033563021803622) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1925315) (lf 8486457139288823463994) (lf 1925315) (lf 1925315)) (node (lf 8523849851) (lf 129756331606096) (lf 8523849851) (lf 8523849851)) (lf 1116999920173121560))) (node (node (node (lf 872488965) (lf 131952670171176) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 810740295393411100) (lf 1482805) (lf 1482805)) (node (lf 136353804878024) (lf 90169349013516) (lf 136353804878024) (lf 136353804878024)) (lf 1157564759124345024)) (node (node (lf 1216014783430770703) (lf 1135006071473012788) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 35738222026805) (lf 139654083887132) (lf 35738222026805) (lf 35738222026805)) (node (lf 1612345298024710182) (lf 9445426601454356086804) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3473719)) (node (node (lf 12416393353) (lf 131955623551060) (lf 12416393353) (lf 12416393353)) (node (lf 11953868501719538221060) (lf 864793394579767354) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140753663541456) (lf 122058407919676) (lf 140753663541456) (lf 140753663541456)) (lf 3449251)) (node (node (lf 125905692565637) (lf 783709901133414424) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 131955757416534) (lf 7449731143) (lf 7449731143)) (lf 114852675792889672658419772) (lf 107214866432028))) (node (node (node (lf 13221666949) (lf 116561320181844) (lf 13221666949) (lf 13221666949)) (node (lf 1098981675319459988) (lf 810743593928343580) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332690034719) (lf 114358605185036) (lf 53332690034719) (lf 53332690034719)) (lf 3178765)) (node (node (lf 14161240211) (lf 131954483085370) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472877) (lf 8412526032412612132894) (lf 139101174472877) (lf 139101174472877)) (node (lf 16846266603) (lf 1212436) (lf 16846266603) (lf 16846266603)) (lf 3293509)) (node (node (lf 33537051025421) (lf 1117010368419266646) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486466157489772093634) (lf 7822257252446690033710) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8389599349) (lf 130855037943876) (lf 8389599349) (lf 8389599349)) (lf 3277185)) (node (node (lf 15503532199) (lf 711652310450946072) (lf 15503532199) (lf 15503532199)) (node (lf 53331750412361) (lf 76974940848136) (lf 53331750412361) (lf 53331750412361)) (lf 1139548161054703804) (lf 136352529055772))) (node (node (node (lf 13355835527) (lf 900815592314437678) (lf 13355835527) (lf 13355835527)) (node (lf 3825639449) (lf 864793387331960860) (lf 3825639449) (lf 3825639449)) (node (lf 193520556818512) (lf 9445399576558056931342) (lf 193520556818512) (lf 193520556818512)) (lf 3162395)) (node (node (lf 954862087250813074) (lf 1026927930309902400) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8523341871) (lf 9150611968144450551838) (lf 8523341871) (lf 8523341871)) (node (lf 139104127590573) (lf 9445669799132769419290) (lf 139104127590573) (lf 139104127590573)) (lf 3424599)) (node (node (lf 12819095695) (lf 139651063988320) (lf 12819095695) (lf 12819095695)) (node (lf 13490495625) (lf 7822257255745224917044) (lf 13490495625) (lf 13490495625)) (node (lf 16980549813) (lf 130855172161606) (lf 16980549813) (lf 16980549813)) (lf 878307490654584856)) (node (node (lf 163834346455074) (lf 7822257240352062128152) (lf 163834346455074) (lf 163834346455074)) (node (lf 8043744303020015894674) (lf 90169080578056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204578824383) (lf 963877533244899358)))) (node (node (node (node (lf 1138823) (lf 864783496760524840) (lf 1138823) (lf 1138823)) (node (lf 131404458745999) (lf 783713199668314140) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211661586583) (lf 130851011411976) (lf 118211661586583) (lf 118211661586583)) (lf 141304359002353)) (node (node (lf 1155085) (lf 954862086377865268) (lf 1155085) (lf 1155085)) (node (lf 8254873627) (lf 126450683084828) (lf 8254873627) (lf 8254873627)) (node (lf 134706081079493) (lf 122055320911886) (lf 134706081079493) (lf 134706081079493)) (lf 3244337)) (node (node (lf 10330428896601853558792) (lf 1117002668079775816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17248559289) (lf 1035920280117837864) (lf 17248559289) (lf 17248559289)) (node (lf 140203773452463) (lf 122056797306916) (lf 140203773452463) (lf 140203773452463)) (lf 3309933)) (node (node (lf 99517145063587) (lf 138554572365948) (lf 99517145063587) (lf 99517145063587)) (node (lf 8634058124478226382986) (lf 9150611983537613340730) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8523833403) (lf 1818718) (lf 8523833403) (lf 8523833403)) (lf 1144021517937393688))) (node (node (node (lf 2483134469) (lf 1134999474403246120) (lf 2483134469) (lf 2483134469)) (node (lf 11363716799950966136852) (lf 1035920280117379100) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 136353804779672) (lf 7674728317161321299980) (lf 136353804779672) (lf 136353804779672)) (lf 3252619)) (node (node (lf 1171593) (lf 864793392365174842) (lf 1171593) (lf 1171593)) (node (lf 68723570860085) (lf 6641584558137745408030) (lf 68723570860085) (lf 68723570860085)) (node (lf 130857387704518) (lf 8781388850795878055956) (lf 130857387704518) (lf 130857387704518)) (lf 3391803)) (node (node (lf 32437539397651) (lf 1135023663659057236) (lf 32437539397651) (lf 32437539397651)) (node (lf 8412670172896167502018) (lf 1116998272247857216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1007715) (lf 108864805060676) (lf 1007715) (lf 1007715)) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 83569326391320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449731087) (lf 138554572243040) (lf 7449731087) (lf 7449731087)) (lf 14020102025498824900668) (lf 109964249595932))) (node (node (node (lf 1543577607) (lf 125357413204068) (lf 1543577607) (lf 1543577607)) (node (lf 319511) (lf 131953072652316) (lf 319511) (lf 319511)) (node (lf 52232909938719) (lf 122055186694156) (lf 52232909938719) (lf 52232909938719)) (lf 3293453)) (node (node (lf 29139004497941) (lf 1135014320964337722) (lf 29139004497941) (lf 29139004497941)) (node (lf 1135012671898730676) (lf 837756398552432670) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 68726792478821) (lf 103364428267546) (lf 68726792478821) (lf 68726792478821)) (lf 3162443)) (node (node (lf 1279055281468375052) (lf 1144031966183538774) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8486466157489704943750) (lf 1080969475362652206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389566565) (lf 8781650085962545086532) (lf 8389566565) (lf 8389566565)) (lf 711652313336627224)) (node (node (lf 8486285992611741450374) (lf 9297870665461944008728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184724396580936) (lf 78074452492296) (lf 184724396580936) (lf 184724396580936)) (lf 70927023726687) (lf 139651063988252))) (node (node (node (lf 22541666164741) (lf 95666840535086) (lf 22541666164741) (lf 22541666164741)) (node (lf 8120705081) (lf 1026922976333217820) (lf 8120705081) (lf 8120705081)) (node (lf 1859683) (lf 7674584203072756809742) (lf 1859683) (lf 1859683)) (lf 3375389)) (node (node (lf 1237015) (lf 1116998270033264704) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 783720904437121064) (lf 12953575583) (lf 12953575583)) (node (lf 9298240007368016167084) (lf 140747824168986) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162463)) (node (node (lf 1302681) (lf 131956697751652) (lf 1302681) (lf 1302681)) (node (lf 876635) (lf 9150422829054728552500) (lf 876635) (lf 876635)) (node (lf 9298276040562678857908) (lf 129755660517446) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 954870333587488792)) (node (node (lf 130304812884133) (lf 8486340027006813945880) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916741) (lf 107761266884616) (lf 14295916741) (lf 14295916741)) (lf 1153061709118423230) (lf 1026927928028200990))))) (node (node (node (node (node (lf 286725) (lf 1134993976845107230) (lf 286725) (lf 286725)) (node (lf 129754989961356) (lf 9298122867041077215256) (lf 129754989961356) (lf 129754989961356)) (node (lf 1098995421161226388) (lf 114358336749576) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70927023841377)) (node (node (lf 9740205152083657170950) (lf 131953073414190) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12416622761) (lf 105559559241756) (lf 12416622761) (lf 12416622761)) (node (lf 15504007331) (lf 107761669537806) (lf 15504007331) (lf 15504007331)) (lf 3490079)) (node (node (lf 14429659287) (lf 1144021520621748288) (lf 14429659287) (lf 14429659287)) (node (lf 12819226783) (lf 1144008874627416104) (lf 12819226783) (lf 12819226783)) (node (lf 1957999) (lf 7674728330355460833316) (lf 1957999) (lf 1957999)) (lf 3490145)) (node (node (lf 303139) (lf 1144039659006836836) (lf 303139) (lf 303139)) (node (lf 1925325) (lf 1135006070466150452) (lf 1925325) (lf 1925325)) (node (lf 206716307144760) (lf 1704016) (lf 206716307144760) (lf 206716307144760)) (lf 1026904287253135384))) (node (node (node (lf 1335435) (lf 963862688562855976) (lf 1335435) (lf 1335435)) (node (lf 1071961176664227982) (lf 1026907583170199580) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711868617) (lf 8781289767206029213708) (lf 16711868617) (lf 16711868617)) (lf 141304224751857)) (node (node (lf 11610988677) (lf 1026919680415924276) (lf 11610988677) (lf 11610988677)) (node (lf 138001528610971) (lf 1035953265466703900) (lf 138001528610971) (lf 138001528610971)) (node (lf 1099008066820260004) (lf 122055320911886) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424565)) (node (node (lf 10268893321) (lf 1144024269602144328) (lf 10268893321) (lf 10268893321)) (node (lf 1614019) (lf 1135039058768003112) (lf 1614019) (lf 1614019)) (node (lf 141303419363565) (lf 107764756545596) (lf 141303419363565) (lf 141303419363565)) (lf 3482023)) (node (node (lf 99517413531813) (lf 1135043458626453624) (lf 99517413531813) (lf 99517413531813)) (node (lf 15906480269) (lf 1116998268757999680) (lf 15906480269) (lf 15906480269)) (node (lf 17114816747) (lf 2097280) (lf 17114816747) (lf 17114816747)) (lf 11543863324))) (node (node (node (lf 10000343173) (lf 107214464712756) (lf 10000343173) (lf 10000343173)) (node (lf 103915996881045) (lf 102266124582940) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846151899) (lf 8781532961585907662860) (lf 16846151899) (lf 16846151899)) (lf 3514795)) (node (node (lf 114358739894408) (lf 963872584167505978) (lf 114358739894408) (lf 114358739894408)) (node (lf 68723570810909) (lf 6641611579735509680158) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925227) (lf 108861583835156) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 120409073868947) (lf 117660831187030) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630279) (lf 136355549380728) (lf 1630279) (lf 1630279)) (node (lf 2007267) (lf 114362363281476) (lf 2007267) (lf 2007267)) (lf 3441021)) (node (node (lf 3154452519) (lf 6198817661073102192664) (lf 3154452519) (lf 3154452519)) (node (lf 16040714439) (lf 9150621013826612281444) (lf 16040714439) (lf 16040714439)) (lf 141304224719037) (lf 125353654517788))) (node (node (node (lf 4764852231) (lf 138550008963196) (lf 4764852231) (lf 4764852231)) (node (lf 1564839) (lf 963869282075574300) (lf 1564839) (lf 1564839)) (node (lf 140202699579551) (lf 122055186694156) (lf 140202699579551) (lf 140202699579551)) (lf 3293455)) (node (node (lf 83418980732527781374738436) (lf 954868683447631936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362592303) (lf 963857188119035934) (lf 4362592303) (lf 4362592303)) (node (lf 139104396091621) (lf 107762474844186) (lf 139104396091621) (lf 139104396091621)) (lf 3244369)) (node (node (lf 10551960982613777367054) (lf 16107266144) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120437257) (lf 1144009971320225838) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852433461) (lf 114362497499206) (lf 7852433461) (lf 7852433461)) (lf 783709907374686232)) (node (node (lf 101716168319113) (lf 9150341748868272947224) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839167571) (lf 7305604282303086018568) (lf 5839167571) (lf 5839167571)) (lf 14093889002892771967038) (lf 810734803673841694)))) (node (node (node (node (lf 286739) (lf 94569275416616) (lf 286739) (lf 286739)) (node (lf 909359) (lf 8486529178191163850776) (lf 909359) (lf 909359)) (node (lf 1540282755446259734) (lf 122054918258696) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 70927023611969)) (node (node (lf 11342651529) (lf 1135014320159031342) (lf 11342651529) (lf 11342651529)) (node (lf 16711688377) (lf 1135017065582231580) (lf 16711688377) (lf 16711688377)) (node (lf 59930162520133) (lf 108861181181966) (lf 59930162520133) (lf 59930162520133)) (lf 3457321)) (node (node (lf 14429708439) (lf 109960491696200) (lf 14429708439) (lf 14429708439)) (node (lf 1581121) (lf 1080959579355201576) (lf 1581121) (lf 1581121)) (node (lf 13503584176538449985582) (lf 8707745998485074772004) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3359079)) (node (node (lf 1351717) (lf 1117019160754192486) (lf 1351717) (lf 1351717)) (node (lf 1925327) (lf 9150485882748046737466) (lf 1925327) (lf 1925327)) (node (lf 17249018041) (lf 122059750096976) (lf 17249018041) (lf 17249018041)) (lf 131951597019160))) (node (node (node (lf 1597603) (lf 1026927928699289640) (lf 1597603) (lf 1597603)) (node (lf 20401471528) (lf 1144001175226662940) (lf 20401471528) (lf 20401471528)) (node (lf 14295834777) (lf 84671790792716) (lf 14295834777) (lf 14295834777)) (lf 1157564759124410608)) (node (node (lf 25840603750407) (lf 131954483036212) (lf 25840603750407) (lf 25840603750407)) (node (lf 137451571470490) (lf 1135033558256893980) (lf 137451571470490) (lf 137451571470490)) (node (lf 1099008066820014244) (lf 140747018862606) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359031)) (node (node (lf 1253525) (lf 1026937272601968724) (lf 1253525) (lf 1253525)) (node (lf 1613893) (lf 864790096044884020) (lf 1613893) (lf 1613893)) (node (lf 140753663541484) (lf 1540156) (lf 140753663541484) (lf 140753663541484)) (lf 3375481)) (node (node (lf 125906229469349) (lf 1144052856904466556) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449747535) (lf 1135039060378615872) (lf 7449747535) (lf 7449747535)) (lf 9372081034554964132026) (lf 107214061027356))) (node (node (node (lf 11074117765) (lf 107215270019136) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675520925860) (lf 16107536412) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1126021967331868826) (lf 9445624755439914237964) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211529)) (node (node (lf 14161191059) (lf 1026927929907249210) (lf 14161191059) (lf 14161191059)) (node (lf 139100906021037) (lf 7822230222052832739358) (lf 139100906021037) (lf 139100906021037)) (node (lf 909419) (lf 8781587009179482718228) (lf 909419) (lf 909419)) (lf 3178821)) (node (node (lf 981886983751221386) (lf 131955757768790) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821735768159698950) (lf 1144050656337707128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 9445669822222513602628) (lf 1859795) (lf 1859795)) (lf 3408255)) (node (node (lf 6912532487) (lf 7379409281792660979736) (lf 6912532487) (lf 6912532487)) (node (lf 16040714383) (lf 1144050660901109880) (lf 16040714383) (lf 16040714383)) (lf 9445872513900345131196) (lf 16107266076))) (node (node (node (lf 13355786375) (lf 810743599766863918) (lf 13355786375) (lf 13355786375)) (node (lf 1515577) (lf 131953475354652) (lf 1515577) (lf 1515577)) (node (lf 1144036915530023070) (lf 140746884644876) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3424537)) (node (node (lf 117110136316053) (lf 105562445185088) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341791) (lf 1035914782559698974) (lf 4228341791) (lf 4228341791)) (node (lf 139104396091565) (lf 114359544709146) (lf 139104396091565) (lf 139104396091565)) (lf 3490133)) (node (node (lf 14966579355) (lf 138547794247776) (lf 14966579355) (lf 14966579355)) (node (lf 14027399367) (lf 1135039059170656302) (lf 14027399367) (lf 14027399367)) (node (lf 16712114357) (lf 122059079008326) (lf 16712114357) (lf 16712114357)) (lf 837753102903230488)) (node (node (lf 101166412497032) (lf 8412526029114077249560) (lf 101166412497032) (lf 101166412497032)) (node (lf 14698602707) (lf 9445426594857286320136) (lf 14698602707) (lf 14698602707)) (lf 141304358887615) (lf 900827138461597726)))) (node (node (node (node (lf 1204357) (lf 810740301231980584) (lf 1204357) (lf 1204357)) (node (lf 3154436111) (lf 9298194924635115274264) (lf 3154436111) (lf 3154436111)) (node (lf 14967038103) (lf 140746616209416) (lf 14967038103) (lf 14967038103)) (lf 70926620958785)) (node (node (lf 1155211) (lf 878307492533633076) (lf 1155211) (lf 1155211)) (node (lf 9150449853405299277976) (lf 1135024762163740700) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307497681093) (lf 114358739402766) (lf 130307497681093) (lf 130307497681093)) (lf 3326251)) (node (node (lf 10330428896601853558792) (lf 1035937874786959432) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17248559295) (lf 9150395800859894513704) (lf 17248559295) (lf 17248559295)) (node (lf 132507192058031) (lf 114360215797796) (lf 132507192058031) (lf 132507192058031)) (lf 3178861)) (node (node (lf 10773348927598900822020) (lf 1144040758518464614) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1925339) (lf 1035930175722487866) (lf 1925339) (lf 1925339)) (node (lf 8389615723) (lf 130855843250256) (lf 8389615723) (lf 8389615723)) (lf 1134990678310223896))) (node (node (node (lf 2483101701) (lf 131954482937896) (lf 2483101701) (lf 2483101701)) (node (lf 33538661720085) (lf 837761893560287260) (lf 33538661720085) (lf 33538661720085)) (node (lf 117661972889752) (lf 103363488743436) (lf 117661972889752) (lf 117661972889752)) (lf 1157564758855909568)) (node (node (lf 11745353871) (lf 1135014320561684532) (lf 11745353871) (lf 11745353871)) (node (lf 35738222026781) (lf 1135043453861691420) (lf 35738222026781) (lf 35738222026781)) (node (lf 1612349146650951718) (lf 6936714443421567451156) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3506487)) (node (node (lf 1253513) (lf 131955624009812) (lf 1253513) (lf 1253513)) (node (lf 11953940559313576148996) (lf 102266124894266) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140753663525072) (lf 129754989428796) (lf 140753663525072) (lf 140753663525072)) (lf 3473785)) (node (node (lf 125906229436549) (lf 810731499300290584) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302181903) (lf 9150621006130030886998) (lf 5302181903) (lf 5302181903)) (lf 14020102025499227619388) (lf 105562444922908))) (node (node (node (lf 13221798021) (lf 11543863392) (lf 13221798021) (lf 13221798021)) (node (lf 466967) (lf 837765192095219740) (lf 466967) (lf 466967)) (node (lf 69825498701911) (lf 8707800028486463782924) (lf 69825498701911) (lf 69825498701911)) (lf 3195149)) (node (node (lf 945840594210685075) (lf 1116994971498381370) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 139100905971885) (lf 8486313008707584557086) (lf 139100905971885) (lf 139100905971885)) (node (lf 16040943843) (lf 130851816718356) (lf 16040943843) (lf 16040943843)) (lf 3342661)) (node (node (lf 33537050976269) (lf 1135024763170685014) (lf 33537050976269) (lf 33537050976269)) (node (lf 7896134315035445444742) (lf 8412553062806469427246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121131109) (lf 140750642741316) (lf 8121131109) (lf 8121131109)) (lf 83572212072472)) (node (node (lf 15503515811) (lf 8412426949922274918424) (lf 15503515811) (lf 15503515811)) (node (lf 1513262256791076936) (lf 5460875831733246869512) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1153060609204256956) (lf 138547794247708))) (node (node (node (lf 13355901063) (lf 900827139535339566) (lf 13355901063) (lf 13355901063)) (node (lf 8120639541) (lf 900822184887795740) (lf 8120639541) (lf 8120639541)) (node (lf 193522637217886) (lf 84671925010446) (lf 193522637217886) (lf 193522637217886)) (lf 3195163)) (node (node (lf 7822230218758660702340) (lf 1035933476740448320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523341855) (lf 9150620975343705309214) (lf 8523341855) (lf 8523341855)) (node (lf 130307497500845) (lf 122056126218266) (lf 130307497500845) (lf 130307497500845)) (lf 3473751)) (node (node (lf 14966579343) (lf 1035953267949748324) (lf 14966579343) (lf 14966579343)) (node (lf 14027399305) (lf 837768493180338228) (lf 14027399305) (lf 14027399305)) (node (lf 16443547861) (lf 140750776959046) (lf 16443547861) (lf 16443547861)) (lf 900803497686532120)) (node (node (lf 163834346553390) (lf 7896044216647034552344) (lf 163834346553390) (lf 163834346553390)) (node (lf 1744981) (lf 103363220307976) (lf 1744981) (lf 1744981)) (lf 140203773386943) (lf 86870747512862)))) (node (node (node (node (lf 1204359) (lf 878307491728326696) (lf 1204359) (lf 1204359)) (node (lf 104465350049934) (lf 810734797835190300) (lf 104465350049934) (lf 104465350049934)) (node (lf 999917328870719638) (lf 140746616209416) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304359002305)) (node (node (lf 147336437276676) (lf 954870335466537012) (lf 147336437276676) (lf 147336437276676)) (node (lf 11585104751533025091610) (lf 16106913820) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 134706081079461) (lf 1163278) (lf 134706081079461) (lf 134706081079461)) (lf 3260721)) (node (node (lf 1261038683667218440) (lf 1117002671837872200) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1153027620231151800) (lf 131952670408744) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9372026984762366017742) (lf 1343524) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3211631)) (node (node (lf 125905424130211) (lf 138554572824700) (lf 125905424130211) (lf 125905424130211)) (node (lf 14027432133) (lf 9150620990736868098106) (lf 14027432133) (lf 14027432133)) (node (lf 17114833147) (lf 130856782774366) (lf 17114833147) (lf 17114833147)) (lf 86870746972188))) (node (node (node (lf 4630618117) (lf 1135014319756378152) (lf 4630618117) (lf 4630618117)) (node (lf 11363716797751741415444) (lf 131952669949980) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 136353670561944) (lf 107761535320076) (lf 136353670561944) (lf 136353670561944)) (lf 3260675)) (node (node (lf 1712271) (lf 878307492936286266) (lf 1712271) (lf 1712271)) (node (lf 68723570860061) (lf 6862945487022662680606) (lf 68723570860061) (lf 68723570860061)) (node (lf 130857387704486) (lf 103364025614356) (lf 130857387704486) (lf 130857387704486)) (lf 3506491)) (node (node (lf 50031738724379) (lf 1135023667417153620) (lf 50031738724379) (lf 50031738724379)) (node (lf 7822338331541218279556) (lf 1135012670757371968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1007699) (lf 108864805060676) (lf 1007699) (lf 1007699)) (lf 3219847)) (node (node (lf 8412526037914533249156) (lf 1026904284635299864) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027448519) (lf 139654083887200) (lf 14027448519) (lf 14027448519)) (lf 141304224768237) (lf 116561319460892))) (node (node (node (lf 2617319431) (lf 16107536523) (lf 2617319431) (lf 2617319431)) (node (lf 1396149973103722518) (lf 1135002771930857500) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 69825364418591) (lf 1146892) (lf 69825364418591) (lf 69825364418591)) (lf 3326221)) (node (node (lf 46731190542357) (lf 1144016569262653498) (lf 46731190542357) (lf 46731190542357)) (node (lf 1135012671898730668) (lf 8412553054010376405022) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 200118431989860) (lf 8191201130125690634266) (lf 200118431989860) (lf 200118431989860)) (lf 3195211)) (node (node (lf 1302559) (lf 125353654517856) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 1035923578652721198) (lf 1646665) (lf 1646665)) (node (lf 8389566549) (lf 9445732872617296904260) (lf 8389566549) (lf 8389566549)) (lf 711652308504789016)) (node (node (lf 1384489) (lf 6641584554839210524696) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 5682263782215928414216) (lf 16174948559) (lf 16174948559)) (lf 70927023595583) (lf 756691608145297438))) (node (node (node (lf 40134926082057) (lf 107214061436974) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825541145) (lf 1035930175722176540) (lf 3825541145) (lf 3825541145)) (node (lf 6913040483) (lf 90169483231246) (lf 6913040483) (lf 6913040483)) (lf 3490077)) (node (node (lf 2080579607) (lf 1116999922857476160) (lf 2080579607) (lf 2080579607)) (node (lf 17114341567) (lf 837764099965665320) (lf 17114341567) (lf 17114341567)) (node (lf 8855504637150434525356) (lf 130852219371546) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3318163)) (node (node (lf 12953313433) (lf 1117018061242564708) (lf 12953313433) (lf 12953313433)) (node (lf 1486246157188972610) (lf 9297996781644673400884) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2039929) (lf 130855172161606) (lf 2039929) (lf 2039929)) (lf 963853892469833752)) (node (node (lf 130303739076749) (lf 9150422813661565763608) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916693) (lf 8707745983091911983112) (lf 14295916693) (lf 14295916693)) (lf 1153061708313116862) (lf 1035914785042776094))))) (node (node (node (node (node (lf 155655) (lf 1135014319085289502) (lf 155655) (lf 155655)) (node (lf 1062952877763625100) (lf 1026904284635856920) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 8191291192222633558024) (lf 1761367) (lf 1761367)) (lf 70927023841345)) (node (node (lf 9740205152083657170948) (lf 1116988374428614702) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416622745) (lf 131954280759324) (lf 12416622745) (lf 12416622745)) (node (lf 15772442787) (lf 107761669537806) (lf 15772442787) (lf 15772442787)) (lf 3195173)) (node (node (lf 10671546515) (lf 954873081494143048) (lf 10671546515) (lf 10671546515)) (node (lf 17114325167) (lf 6641611585233067819048) (lf 17114325167) (lf 17114325167)) (node (lf 69826438291503) (lf 107763145932836) (lf 69826438291503) (lf 69826438291503)) (lf 3514795)) (node (node (lf 11208532131) (lf 1144039662764933220) (lf 11208532131) (lf 11208532131)) (node (lf 1679499) (lf 9150620987438333214772) (lf 1679499) (lf 1679499)) (node (lf 206716776947768) (lf 129756331606096) (lf 206716776947768) (lf 206716776947768)) (lf 1026927927625547800))) (node (node (node (lf 1597579) (lf 92368305651752) (lf 1597579) (lf 1597579)) (node (lf 1071961176664227982) (lf 1035914782559158300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430052505) (lf 6936642381429482881036) (lf 14430052505) (lf 14430052505)) (lf 141304224751809)) (node (node (lf 13758734477) (lf 1035926879670681652) (lf 13758734477) (lf 13758734477)) (node (lf 104466222637210) (lf 1117018059967332380) (lf 104466222637210) (lf 104466222637210)) (node (lf 1062975421309026468) (lf 9445732842930482954254) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473717)) (node (node (lf 1253527) (lf 963886881576763476) (lf 1253527) (lf 1253527)) (node (lf 1630403) (lf 1144046258022760488) (lf 1630403) (lf 1630403)) (node (lf 132507192107217) (lf 108864268189756) (lf 132507192107217) (lf 132507192107217)) (lf 3359091)) (node (node (lf 95119098552453) (lf 1144050654123114616) (lf 95119098552453) (lf 95119098552453)) (node (lf 1695823) (lf 1135012667535917120) (lf 1695823) (lf 1695823)) (node (lf 17114816731) (lf 129757271130206) (lf 17114816731) (lf 17114816731)) (lf 13087637532))) (node (node (node (lf 11074084997) (lf 102266125246522) (lf 11074084997) (lf 11074084997)) (node (lf 134702859460773) (lf 105564659515420) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070875) (lf 9445615748240659480588) (lf 14967070875) (lf 14967070875)) (lf 3547567)) (node (node (lf 1812111379) (lf 102263910301754) (lf 1812111379) (lf 1812111379)) (node (lf 106115557187765) (lf 7895990176750040891422) (lf 106115557187765) (lf 106115557187765)) (node (lf 7449976939) (lf 108861583835156) (lf 7449976939) (lf 7449976939)) (lf 3506497)) (node (node (lf 837756402512576650) (lf 1026938372113596502) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 56630687899719) (lf 138554572636284) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007251) (lf 8191291225207982391364) (lf 2007251) (lf 2007251)) (lf 3539325)) (node (node (lf 6912548903) (lf 6420178589958019465240) (lf 6912548903) (lf 6912548903)) (node (lf 13893165199) (lf 1135039062794535012) (lf 13893165199) (lf 13893165199)) (lf 141304224653501) (lf 125357412614172))) (node (node (node (lf 9597689991) (lf 138551552737404) (lf 9597689991) (lf 9597689991)) (node (lf 1564823) (lf 98962489376796) (lf 1564823) (lf 1564823)) (node (lf 1144036915530088654) (lf 9445732841830971326476) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3277077)) (node (node (lf 99516071190675) (lf 954870336271843392) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362592287) (lf 9150548917749667250206) (lf 4362592287) (lf 4362592287)) (node (lf 132507057823949) (lf 7674737332057157451802) (lf 132507057823949) (lf 132507057823949)) (lf 3293521)) (node (node (lf 10671579287) (lf 16107724896) (lf 10671579287) (lf 10671579287)) (node (lf 1477220814650114056) (lf 8486529190285791756334) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16980582645) (lf 8191291226307494019142) (lf 16980582645) (lf 16980582645)) (lf 878297595049787416)) (node (node (lf 101166412513444) (lf 6862972505321892069400) (lf 101166412513444) (lf 101166412513444)) (node (lf 14430150867) (lf 7674539163777948139528) (lf 14430150867) (lf 14430150867)) (lf 141304358985967) (lf 878300893987373086)))) (node (node (node (node (lf 9518817198302440767492) (lf 94569274826792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3154436111) (lf 9150611964845915668504) (lf 3154436111) (lf 3154436111)) (node (lf 14967038163) (lf 1114120) (lf 14967038163) (lf 14967038163)) (lf 70926889590881)) (node (node (lf 13490135177) (lf 837768496066019380) (lf 13490135177) (lf 13490135177)) (node (lf 12416524441) (lf 1135023662652096540) (lf 12416524441) (lf 12416524441)) (node (lf 64328745918533) (lf 9445624756539425865742) (lf 64328745918533) (lf 64328745918533)) (lf 3162411)) (node (node (lf 14429642887) (lf 109964249792584) (lf 14429642887) (lf 14429642887)) (node (lf 8657575997) (lf 9150368779262130241576) (lf 8657575997) (lf 8657575997)) (node (lf 13503584176538181550126) (lf 108862657576996) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3408231)) (node (node (lf 55528894308389) (lf 1117019164512288870) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695883) (lf 9298059835337991585850) (lf 1695883) (lf 1695883)) (node (lf 140754200461496) (lf 8781650092559614853200) (lf 140754200461496) (lf 140754200461496)) (lf 131954482806808))) (node (node (node (lf 7158066364012550996100) (lf 1035920282600914984) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 20401618990) (lf 94569274605596) (lf 20401618990) (lf 20401618990)) (node (lf 16711852185) (lf 6936714439023520940044) (lf 16711852185) (lf 16711852185)) (lf 9482770506747171700928)) (node (node (lf 1216014782356905990) (lf 1116991672963498036) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 137451705688218) (lf 136355548954652) (lf 137451705688218) (lf 137451705688218)) (node (lf 1892455) (lf 84672327663636) (lf 1892455) (lf 1892455)) (lf 3408183)) (node (node (lf 101715094446217) (lf 1026937276360065108) (lf 101715094446217) (lf 101715094446217)) (node (lf 55531042054213) (lf 98967590010932) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507124990160) (lf 130854501072956) (lf 132507124990160) (lf 132507124990160)) (lf 3408249)) (node (node (lf 99517413499013) (lf 711652306021744664) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465167) (lf 1144046259633373248) (lf 5436465167) (lf 5436465167)) (lf 2072701) (lf 98965375057948))) (node (node (node (lf 13221601413) (lf 109964250415176) (lf 13221601413) (lf 13221601413)) (node (lf 1098981675520925844) (lf 136350985551900) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1826911) (lf 114358605185036) (lf 1826911) (lf 1826911)) (lf 3227913)) (node (node (lf 10403111059) (lf 1035930178205564986) (lf 10403111059) (lf 10403111059)) (node (lf 106115557138605) (lf 7896017198347805163550) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040960235) (lf 9445669795834234535956) (lf 16040960235) (lf 16040960235)) (lf 3195205)) (node (node (lf 15944730714125) (lf 131955758227542) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023060679) (lf 1144052855360962684) (lf 127008023060679) (lf 127008023060679)) (node (lf 137455329886418) (lf 122058944790596) (lf 137455329886418) (lf 137455329886418)) (lf 3441023)) (node (node (lf 11342766243) (lf 7822131139562495524888) (lf 11342766243) (lf 11342766243)) (node (lf 8781650092566125265038) (lf 1144052859924365436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1153060609606975676) (lf 16107724828))) (node (node (node (lf 10134610055) (lf 878300895061114926) (lf 10134610055) (lf 10134610055)) (node (lf 4362543157) (lf 1116991671687872540) (lf 4362543157) (lf 4362543157)) (node (lf 1144036915261587614) (lf 81373390077966) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3490073)) (node (node (lf 810731505810817156) (lf 107215269396544) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341883) (lf 131951999320094) (lf 8523341883) (lf 8523341883)) (node (lf 132507057627309) (lf 114359544709146) (lf 132507057627309) (lf 132507057627309)) (lf 3359063)) (node (node (lf 10671546511) (lf 138551552344160) (lf 10671546511) (lf 10671546511)) (node (lf 13490512009) (lf 1144046258425413678) (lf 13490512009) (lf 13490512009)) (node (lf 16980549861) (lf 1622086) (lf 16980549861) (lf 16980549861)) (lf 878304192119652376)) (node (node (lf 3959808035) (lf 8486313005409049673752) (lf 3959808035) (lf 3959808035)) (node (lf 14430134419) (lf 90169080578056) (lf 14430134419) (lf 14430134419)) (lf 141304358756543) (lf 954849991749959710)))) (node (node (node (node (lf 1335429) (lf 878300894658461736) (lf 1335429) (lf 1335429)) (node (lf 7449468943) (lf 1135039057694261272) (lf 7449468943) (lf 7449468943)) (node (lf 14430036119) (lf 122054918258696) (lf 14430036119) (lf 14430036119)) (lf 14167680482238421467200)) (node (node (lf 1171595) (lf 900818890849321012) (lf 1171595) (lf 1171595)) (node (lf 1531963) (lf 1144031961552699420) (lf 1531963) (lf 1531963)) (node (lf 130307497681061) (lf 8781587005880947834894) (lf 130307497681061) (lf 130307497681061)) (lf 3178801)) (node (node (lf 1261021641035644936) (lf 131954818244680) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953559225) (lf 8486340035802906968104) (lf 12953559225) (lf 12953559225)) (node (lf 140203907735759) (lf 8191291207615796346916) (lf 140203907735759) (lf 140203907735759)) (lf 3195245)) (node (node (lf 10773348927599102173188) (lf 136355549110392) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1794187) (lf 131953878368314) (lf 1794187) (lf 1794187)) (node (lf 8389615707) (lf 140751448047696) (lf 8389615707) (lf 8389615707)) (lf 1135014318682636312))) (node (node (node (lf 4630585349) (lf 1116985075893731368) (lf 4630585349) (lf 4630585349)) (node (lf 11363464596172608667668) (lf 92365419511836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 136353804877976) (lf 8781496932788888633356) (lf 136353804877976) (lf 136353804877976)) (lf 1157563659344281792)) (node (node (lf 7600842271574514024582) (lf 1144013270727770164) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 68723839311931) (lf 1144050653250650140) (lf 68723839311931) (lf 68723839311931)) (node (lf 131407143526599) (lf 90169885884436) (lf 131407143526599) (lf 131407143526599)) (lf 3522871)) (node (node (lf 1515673) (lf 1117009265149542484) (lf 1515673) (lf 1515673)) (node (lf 11953940565910645915652) (lf 1135009372222488634) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1007733) (lf 140750105870396) (lf 1007733) (lf 1007733)) (lf 3506553)) (node (node (lf 6641602578041397330052) (lf 837753097467166744) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449862223) (lf 131956831207520) (lf 7449862223) (lf 7449862223)) (lf 14020102025499227553852) (lf 107215269134364))) (node (node (node (lf 1105927) (lf 13087637600) (lf 1105927) (lf 1105927)) (node (lf 516135) (lf 963865983540641820) (lf 516135) (lf 516135)) (node (lf 53332690001951) (lf 8781587004781436207116) (lf 53332690001951) (lf 53332690001951)) (lf 3244301)) (node (node (lf 1220629) (lf 1116999922454822970) (lf 1220629) (lf 1220629)) (node (lf 864795044787683500) (lf 9150395795362336374814) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 16846282987) (lf 140747421515796) (lf 16846282987) (lf 16846282987)) (lf 3162439)) (node (node (lf 10478020865789331144716) (lf 1135024766928781398) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486430125394151096454) (lf 1080966176827719726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121131093) (lf 122058944790596) (lf 8121131093) (lf 8121131093)) (lf 83567380234264)) (node (node (lf 15503581351) (lf 8486213926217247342616) (lf 15503581351) (lf 15503581351)) (node (lf 184723389923400) (lf 5682236760618164142088) (lf 184723389923400) (lf 184723389923400)) (lf 2089087) (lf 138551552344092))) (node (node (node (lf 13356032135) (lf 954858787842981934) (lf 13356032135) (lf 13356032135)) (node (lf 4362543145) (lf 954865381221548060) (lf 4362543145) (lf 4362543145)) (node (lf 1585337444088922192) (lf 9445426598155821203470) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3244315)) (node (node (lf 954862087049461892) (lf 131954281373760) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575611) (lf 9298194927933650157598) (lf 12953575611) (lf 12953575611)) (node (lf 139104127393965) (lf 1261594) (lf 139104127393965) (lf 139104127393965)) (lf 3490135)) (node (node (lf 14966841503) (lf 1035953271707844708) (lf 14966841503) (lf 14966841503)) (node (lf 936859236700815496) (lf 8412553066105004310580) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443547829) (lf 122059079008326) (lf 16443547829) (lf 16443547829)) (lf 900827138058944536)) (node (node (lf 163834346553378) (lf 837753100017549336) (lf 163834346553378) (lf 163834346553378)) (node (lf 46734814781461) (lf 107761266884616) (lf 46734814781461) (lf 46734814781461)) (lf 1153061709118554334) (lf 107212987695134)))) (node (node (node (node (lf 1335431) (lf 900812293779554344) (lf 1335431) (lf 1335431)) (node (lf 130854635823270) (lf 837756396002066460) (lf 130854635823270) (lf 130854635823270)) (node (lf 14430150857) (lf 7305550241306580729868) (lf 14430150857) (lf 14430150857)) (lf 141304358969585)) (node (node (lf 17985282052) (lf 963869285632622644) (lf 17985282052) (lf 17985282052)) (node (lf 105016045559963) (lf 136347495694364) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307497435301) (lf 129751902421006) (lf 130307497435301) (lf 130307497435301)) (lf 3309873)) (node (node (lf 1261038683667202056) (lf 1135017066589290568) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1597507) (lf 8486529186987256873000) (lf 1597507) (lf 1597507)) (node (lf 8855513644349823500462) (lf 129753378816036) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3285391)) (node (node (lf 99517413499043) (lf 139654083993726) (lf 99517413499043) (lf 99517413499043)) (node (lf 15906513101) (lf 9298194943326812946490) (lf 15906513101) (lf 15906513101)) (node (lf 16980599019) (lf 140752387571806) (lf 16980599019) (lf 16980599019)) (lf 107212987154460))) (node (node (node (lf 2483200005) (lf 1144006673658003496) (lf 2483200005) (lf 2483200005)) (node (lf 103916265447589) (lf 1116985074618007580) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 8191237151226128269324) (lf 1794139) (lf 1794139)) (lf 3293443)) (node (node (lf 1155209) (lf 900822189384204346) (lf 1155209) (lf 1155209)) (node (lf 35738221977629) (lf 8486258965512056012830) (lf 35738221977629) (lf 35738221977629)) (node (lf 127008761233574) (lf 103364025614356) (lf 127008761233574) (lf 127008761233574)) (lf 3350935)) (node (node (lf 32437673615379) (lf 1144030862913814612) (lf 32437673615379) (lf 32437673615379)) (node (lf 8412634141899923931268) (lf 1144019870012129344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811091) (lf 8707755023276515573828) (lf 811091) (lf 811091)) (lf 3375485)) (node (node (lf 8412526040113556504708) (lf 1035911484024258584) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966989007) (lf 1135043453861691488) (lf 14966989007) (lf 14966989007)) (lf 141304224768189) (lf 117660831105052))) (node (node (node (lf 4764803079) (lf 16107724972) (lf 4764803079) (lf 4764803079)) (node (lf 1564857) (lf 837768490630152220) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424395685918) (lf 129751768203276) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162383)) (node (node (lf 29138736029701) (lf 1144021520219095098) (lf 29138736029701) (lf 29138736029701)) (node (lf 1135011022429913260) (lf 8486340030305348829214) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 200119438647402) (lf 103364428267546) (lf 200119438647402) (lf 200119438647402)) (lf 3293515)) (node (node (lf 52228882915343) (lf 125357412614240) (lf 52228882915343) (lf 52228882915343)) (node (lf 44535120453701) (lf 131953073061934) (lf 44535120453701) (lf 44535120453701)) (node (lf 8389566517) (lf 129755526299716) (lf 8389566517) (lf 8389566517)) (lf 878288798956634136)) (node (node (lf 2751766537) (lf 6862945483724127797272) (lf 2751766537) (lf 2751766537)) (node (lf 16174948557) (lf 8191020976244990836744) (lf 16174948557) (lf 16174948557)) (lf 14093889002893577404510) (lf 94568604327966))) (node (node (node (lf 9740061028098481635332) (lf 1026916381881040942) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8120639529) (lf 131953878056988) (lf 8120639529) (lf 8120639529)) (node (lf 7181492323) (lf 103363622961166) (lf 7181492323) (lf 7181492323)) (lf 3359007)) (node (node (lf 5838675991) (lf 1135012668542779456) (lf 5838675991) (lf 5838675991)) (node (lf 12819325103) (lf 864785697729937448) (lf 12819325103) (lf 12819325103)) (node (lf 9298240007368015970476) (lf 140747824168986) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3375457)) (node (node (lf 1581215) (lf 1117018065000661092) (lf 1581215) (lf 1581215)) (node (lf 1695949) (lf 9298059832039456702516) (lf 1695949) (lf 1695949)) (node (lf 206716776947828) (lf 140750776959046) (lf 206716776947828) (lf 206716776947828)) (lf 963877532842246168)) (node (node (lf 130304812884109) (lf 9297996766251510611992) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443416773) (lf 8781532959386884407304) (lf 16443416773) (lf 16443416773)) (lf 1148555359906676926) (lf 131954482855966))))))
set_option maxRecDepth 524288 in
private def p23597 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20844b08613023a2644334859d0c920abc2fc86ad119e146417187891105208628984c0902b0d1c60147fd91c22434309860d123e245c491859d0bf2146411488728fd71dc470587810c1a1faa3f7c7430d451f762d485fa8efb1924356825c895b20842c7828d04be1d8425684250ff912b6410858f095a0a4c146825f0ec2006c0098093102a163c14482930046004c07a877d114224a43c0883f12191df62c78293086a0a24146826304be026404b87dd0efa224c3b4860d01fa22dc70a87e48efb004c011858f05120a4c07a828d0efa23943b8883f11c11df600980230b1e0a2414980f504c6097c04c80970c1a227c07e877d0fde385449f489f8c1a0a4c12f87eb8f1a1e642ce85f90a3208a43b2470d8e961c323bec0fd01c21fac3be89228fd716742fd84650efa1faa3eec023002603d404c80971c1603f4436888501c21f7447f88050c1a05e423289aa8fbb184c3ee48859276184c472486d9166184c44948218ec2006c009856d1042227c21284290126225c3b4807d181d2086012856d002615a40de856b0ec2008c00d8821084a10a404980f510da1de44968907031e01f45f9486d9a3a063c3c28911107f03843be483781c232da412c025003617e42fd85190a26105470d4821804a15b40098569037a1d844a3881f831e3472256c76104be0a34256881588421ff647489430c2618344a6895512b216742fc8519045221e2256c7610ffa0a3412f84ad11ca24a4309860d126624ec49f859d0bf2146411488768ffb0a24149828d04da097c04c87691126227c2128897114201f4309860d115622cc45b811d0b3a19a415785f90c92223c28c86ad05c621b43c4c1c504b912b6146826104be1d8404b87fd0f1223a441084ad038a21e4113851512991e263b088150f120384011801305120a4c07a828d0036109404987dd0026006c149842501261d843fe88150f1203842b28023051203d4136826304c2097c1c78099012e009c4128549097e12f46f78179103e184c40d859d0a26266a40fc90d103e1fd240dc6130c1a20bc2d189aa8ffb2054011801305120a4c07a826304be026404b881b02f21ff2412c25f01320abc3b088150f1203842b2826d04c2025c412882f118e12b44b281c510f61454113482f8c1a237408c82b30cde08ec32286a8904b097c04c82af0ec217e4289851b11a222140e284ac8f130a4c146825f0ee21e2440cc7811c1618343c687990b3a144c2fc48158046004c144829301ea0a3412f8099038e205425688191043097c04c88c5055e16a42d189590c0e25523fec01b00261e244a587fd01c210940498915103f01f45ea481b8046004c144829301ea006c40d87891296038421280930efa245240dc02300260a2414980f5051a097c04c81c7102a12b440d881990321db470585a3055d206607088189037097c1cb838f0132231415785a908cd2066149825f0132006c009842501261df448688bf0c1a0abc2d48922902b0a4c146801b002623a43b8842501c2024c3eec8e10efb01f45f044ad8aca0a4c2c5828d04da0e1c013801305c60acc12e86ad0c921a8411d823901c206340c7877d0ec61e14212833d1c1613cc2564761813220dc41888271c4e206c706860d0ace20fc2c7859d04be09b414982890bf617e41578761102a113c28c85131032204c41782e30396207c412842108ca20843ee80e101fa04646e4c25d1b9219a240fc0ff04ba1ad432286f71b76103441083470856207a713c82710620264012801b051a163c2a185510ad2159c2b5882b10762084302883f05fa17ec2fc82af089e14642898819105e076c2cc847d04d603ec20a88250de30f943788dba9c4b19b439986c49c47159c2c74e218046006c20a817102212f7e2ce854e97bb0e5c1c7817d08d12f5604c809717aa2f7c0af8bdc9c3f04d40494e1d872e0e3c0bd842908d1386e0ed826a9c3319143374e17934637ec46a4e1588ca05e2709c969072e0e3c47d8de70c26268c2ce85f70bf20c242344e118b52153a707c859031e210a706c83b1036184c4134e0b8f021e5430987709c1304c40494e078c26268a702c097012a04d40624e038996137a700c74b0ddd088e2ce85f88443088413282229bff061c0ed46678e3e199a6fec16b02ce09aa2eac5d50a8617426fdc5a3055937e60ea84850979129e2538545095937de5d58bcb0c0e2f326fac0cb029137ce2ba84a29be30a3c0f54def88260d5238cc7190da31cac3684ded851607ac6f5c265063936d60278db49bd31ccc3584357864e0d5a6f3c9a712d2183447d41e983d209840f64de583ae378e24084bc9bc300ec04f8ddf845a377632a873d0d31376e39d868e8c77027c32b863b0da20cd2320c6410d253766267839a9baf04a4077468b8dfa1a2a6eac4430a9d1a4639e86909ba7084c0584dc39b861a426e8c4470735373e266820d03e51bc62a086f10e861ca236bc73b0dad373626584dc9b9709743508dc98e961ab26e3c06501613716058837903e5197e39d865e824b049413546738e7619ca33ac6751b871cf43304dc18e361bf432d46898e561a226dfc25504b20c426dec55d0b691c1638387049b770f942044db983a609aa155c3030b520aaa6dbc3cd016d36d61d1833e9b67075c2614db183a612f26d7c41d020a10f26d6c47d096106660cc81a7005d) (q (ReplayFast.packedGroup 6 0x13b42e885cb0ec215bc45087c101de06f44ae80db031e32da3cac91512e223943ca89648ec708dc307860910961e643b1891110d20b4c462479990762034418879585a613b42ea476390960bf411b860f013209fc3b1886511fe1e54483888b038a1e643ef811d0cd21924356825d05d6236416482a68fbf025c04a807900fa247c1f080c48f3303fc07e89550fd620123b1c84b004a004c2ce876310ba0b4c46785d50b9e234427985730f9a06f44bc88ab0572063c68047639096167411b857d004a008c00987df086e15c43cc85cf0b960b4c27280ef0f4a1d8c0db88431c1e036c65c47df90960bf42ce85f9012e025400d80130fd620943ef8571083e172c04985270189209617e828310491f7e0128023002603d43ef85d509da139442887a5036e210c70780e319711f7e04c82cb05a621443d288470fbe210c499c0e3120704e4657484b846e1854304857d0526212c47b890309da16742e58571086e1fac0c14923920618544b8491b8d8a245e39987308feb03fc07e89430fd61fd248ac91112e2180c4b649118c1e18244d54907812e237247fc9650c1e266a47ac11d11d3386439b48e58c12182c47648e187c214d246ec5190441233e04c84c0918b02544cf88a710d122de141824e914f13b4102481b89ca17323b0c2d105aa212c30a88548d47228430788b28c87161411c84ad8fde1cba149c29312da184447642938c1e185447f4237852608dc096881a846f0a4c3b084ad0fa21e44457827101b6229c11b86a30c8619ac08c80ff01fa2544400817f1bce1fae18487ea846f0ac41388095046e08ec0c6818f0abe21844be89a309e6080a453c7d1115e026445382c50572385a453c7d1115e008c009879101de036c65e44ad852612b43e848838c2625a241fc5730b9d20de32386c8895b12b40118013103220be09680f09043053c62d481b8fa2206604c809519a633dc0a78c5c8deb389408e458b8e6619b2260c2f7054d12b6149876112d2265c2c588fb1bce184c4d1859d09820c1c25644c1898217e22c5c7610526162c4a884230f2209f420f891b00fa265c4b4857905061e644d18605134e0bf441285a911aa1fac40080fd023a19a432486ad103217f428c86f5110d20662d488d50fd62004176841504d6070c12e47eb8132025c0868e148f330a0c2bc802500261faa2c5c293132e0a4c4b485790ec20094009858b05061e644d3860513461fae168824d0baa139427681ba8deb09f414181c505d6097435686490cd21bd412780d702311e6617e86f50f1b0a0c18e46f5859e21822c5c40711f6379c70984c18a3212b6114888685271d841c780270036004c256840705260a6c2c5842b085e15ac1aa88970ed2024c2c788a100fa098414688151126229c30684c11156144c45b458b85360a4c25687611142162c2b4858f051a224c436860d115622dc272859d0b95162e14d88a11136101c0138023072e0fcc1cc8025114a162c218876901fe1bd42c7825f051a224c436860d115622dc2ce854f0bf2144c24446f58a86159c43688b30c0a22ac45b82fd0bf217ec2828513089e229c6dd81c71b5a1bd4388c7250e21162e14d88a5004e0e1c00983431136225c1978d50853715b4144858e85271d8425682930b1e15442b485670ad600941198013037a162c14d8543080e006c40f89810c0a25e44c282fd0bf217ec289851917ba076c710826a8b170e1c0138013068608cc011892912ba063c3cc890d086203d441b87808537009c1c38013068608cc011858b125225740c78799053624322c5c58b004e0e1c009834304e2184c4428981031e1e347058431123e1e661978d0a8f1b03fc070823d0f131ff408c458b870e009c00983430466008c47288f1031e341c19788e1053710c407a88371c150a4e3b08233095a008c009828d0b160a4c3c4842b01ea0a6c47287710ddf0384669447b9b761bbc324840b8cd2046214dc407004e008c1cb83f3002608cc07a826304be1e3407f840b12520f942b280e10536152423d88c70b4638444b6860712e111ee2b282710132025c159823b18e232c435086490dde36ec227815f02f21fd214dc27101320abc2a788c708f60acc11d8cb10d420a6c393c6490e4e1502205c0ff04c2097c1388407013218343cc840b055e2064499893f0a261faa40cc0ff0aca038408c882f0cd217ec324844f0dde36ea205c0ff0a92208425f83e501c20d1408c840b1c0219a23ccc60d004e008c1cb83f304e21e642a488210aca038440c8e1110352086442859d127d206630982710aca038408c882f0cd21674324899111b21ab40e388208f33009c011839707e60e6404c8025055e153c244861304661e6446c88850566038416d8cbe8f33173c2e584f305ad1e360138023072e0fcc1cc80251c161e0440c860d0f1a1e642ce854f091213942e5482185c609723fec7ef0cd51fae130825f0bf2152425e478985260a34130825f046612b42038761071e009c012801b0026024c1aa87eb01fe1ff403e88150f1223d444f81bd104223c23c4c07d071e006c013835504c6098412f83970132025c41f878908ce05e4441889f12c218344ca489f890212fa441c233004a004c0de8099012e2f6c5f48c1717e6057c0c787f8907f08cc0128013131212fc24081bd12f220860c78bf28f13098412f82710132) (ReplayFast.packedGroup 6 0x10d430f87eb8ad623123f4c13905391de617182e90fd21aac40447758d821d963a587488df70a4c47d41418882057c0a046cf8d5a027a364c73d0d9d1ae60a086730ca5027604e83330d5b197435f86d48cdb1bec39d86e08b07160c11b89070d5a1aac44f80950d9221c440982b70b3209dc18886c50d821ccc3a5866d0d720a743d481390fc21fac43c817b0eca03fc631814f02311db61e880c48d93025c38046ad907608a4445466f8d921b2c3a345838b06025404b83e1012203122c1c66f004e160c148858f0ad60e1c009856906860a6c04b885500461ab470280f50ef21db44398775112e03841058c728edb358c197876c8ef3025c43b8701841632b2356c5830522163c2b585690cde009c1c380130686150c2a8829b012a009401183d1018607a40f5818d037e09942fd85f9089e387429380f5040a0ac435689290ef2226c23b82790e011a9639986a48d5b1db43fa87750d5a225a3fac32f1ac51db63c288a50d5b038466b466f8b0619bc1f080270522163c2b58387002615a41a1854305360c3401180c303d609942fd8e1d01ea382c436890d12522284356895c8cdf160c148858f0ad215ac2a8829b0d56025c04a80130046381406280f500f2024433788470fea1db2423c2b7108d19be011801301ea0c34705866f10db009c1c3801306860c34309886d110a247c35689808feb009c1c38013068622fc44788c30d5a232a337c2790fea047433787070d5224a4450886181c208ea2c1c5831346220c43048658e961ae2430c097195a025c42a820b110d160e13d86ab012e215444f88610b062364423873186221b1439987310b0d211e04a82b1056622cc45388648b0709ec04a85530b061cc439986c506220ac415b82c1111e211c453c1a50401227e17182e510e12186186829290970c1410e482f83a612fa413c023002620ba3b4c2f911ed1ab619780e119851926256823a8ba3036c111c789047507b611b81ed04462394453422383da08dc14585d10ade163c4cb88ab05160e641c78097004e006c2ce82fd0bf6088c47b851f03a6227c6f7836f03d517462e881ed046e0b4c00982d1004a06fc14581e707320e3c13281d103a6147c11188ab1c46265a0f6c5d1046e009400986ad05160b4c16886490a5a14cc27281bf018607b2324c5d10d5a0b44169823705160e641cb838f004e009400986490b82172427281bf03ce09940e881d30a4612242fd854f081e05fc23446498ba21ab416882cb046e0a2c32482b107320e3c29a8313018607a40f5818d038607440e985230b3a17ec22787688e0308e43f787008ed306040bf88270ed2190c3d748278c86223a3b4c7690f22190c3f2479185da04e43c847698ed2190e2ac86428f230a0407e884a8d5b08dc47288430d5a099418487909003104c2344791830637c43c0c13503051ab611b88e51086167432485d107320e5c1c78097012a009c01280230bf217ec289878108d205c43c882850ae61ab413583f30b960ff429387b503c603123c8c8e510861aac158809505ae13b4101818d0352209c2aa855911491e0611b88e5108616742fc85130bf61aac32485d105620e6404a8027004a103c35682d709da080c2e5818d0aa2209a356c59d0ae61ab42a784e509111ab62ce85730b95192611b88e50ba2192416a88608c9308dc47288ff11f6025c4218855110e0b942ce85d105620254457826f10021fac1848e1312a21e0428982d7131a13b410181cb031a06a44be856304721a8432486ad04ba03fc0bd8790900320044578843046e0e5c1c780990fa223b40c1828f026a07ac13282af0bf622ec2348423126624da47fc23711ca1744169886091ef074410e4827904e190e13a864291db008c009887a918f10ec2198131080921561838519044f074411345d18ba20a6c2e8857310aa16742e748bb91aa22ec30a88c690ab174411b82850ae609340d2885490d3152c2e7485590d2218430488548ba308dc2e888e58522388a468c3070a3d174611b85d1114e0a2c4cb88311155229e4b289970c2a23da40dc56f1035224e132825f03d5217604a88a68ba308dc2e8859d10ba009400985cf0baa15bc27681bf03d204d4048843c8ba308dc42180991bf6224c2e885d49087210c6f348ab92ca18244cf485d8ae202646fd823710ba22ac2ce85cd118a265c2768860915708dc4558de7118b0a442c748ab846e0a2c2c7889385160e5c1c7809912d2235445787d1134e0ae418e82fb100211b422c813919b921ee09680ee90bb15c42e785d50b3a17462e8860911892146145883185fa0c72413c8a10c2a224a2e8c96509da215211bc2371062210c2e8882711da2594114890710f51ed62b982508ba308dc30a88310ba204b440c87b49097058c12e8de90d05210e4728922906306042e848258f82183c3ea46ab86061e02323c6470d5520162ce85f68dd71d0c37546458c8a19bc08e47df91d2046a3ccc2d105061e562b9824e8e4b1d2c396468d8e4a1a323c0c0990ec716a415747618e5a1612351c095040a0254012801309d206f410045d1846e025401280130ec6209c3c0885504fe1e543fa85d1052623fc17e890710f60714351820504020c74274828303791a8e4b6855305260ac416782c90d461f0446380db05d6372c11d45d190aa1e543c08827004a008c009859d12ca))) (q (ReplayFast.packedGroup 6 0x3ca494c1df0d2626444944e2782d202da712c4490a9d38860b489229c3b01440dd802901e1386e4c886929c2f198432a86929167014c4594e1582be02ba709c5c30a9d1c7e32d86530c82197c38f4e0f87420dac24f8a8a9c1b194c0514e0b80aa127c1a14e079a760cea6fac6370c6a37be2ce85fe9bd30c0c2d485fe9bcf082c5ea4dd18c32173a6e3c7110d6136de200834298e70eec6394db5879611b26bcc4d309a234ee1fd83ff0a9d049609981249a4f105c0884cb1809210046584d0b8ae2173a683c369134533d62f584668217041c085802e99bb038403f4cc38aea101265cc18503e532d61e48dd099630dcc19e435388260d4a650c287049931ce02c8dd298e315043874bf3842e07ca1a6c40706992f860c3802e89331264250854e97bb15a424084a4933f01444cf4bdb8dfa142a4b0c0c70285248e065814891ff00cc051489f88821ae2095c059015d0486090812b04d51d4e1e283548e9719bc2da4743878e01cc05b4741819603c239ec09f000202c239dc5a906060aa2399c21317a9001e0af8141000e02ba395c02901dd1c7e058800903e51c1e04b889e8c7700f431d46b980721ae21d9c3a907651bde1e689608d970f3447f46bf878637ba199c32106650cde190833686630c84198433586420cd21a6c32306990d2e191834a86930c8c1a443b187620ea449146718d9619c2357c7330d5d1a5635f869486fb1cf41be46878e7a1a1a376c7070ded1b7e38386ec8db31c1c36c467d8e0e19f22a0c7430a811b763a187408d771d0c35d467f8e9619fa36dc71f0ea518e639586388d671cec359437d8dba0df235ac6df06f91ace36d837c84bb1ad412e46b18d660972357c6b104b918f6357825c801f18f4007463f8c7e003a31cc639001d2f561da8dc69517012419f4871864a21c243bc09510ed11be192846e90a3188c428414b8132052a0a3c099028d053604c814c86b70c9c1ad4353864e0d4a4d5c0971b6d02de04b80b6829302640a443f386520fca054c09501510cf6192833c86b30c9c1ac4355864e0d52244c32b09110cee192833a86870c941a14341864a0d0219fc325067d269e31288e48ef30b9c3bc42378c0208da4d1c3251b691ae60a780c70d72028a4cfc26b0256090c0774801878a0e6a390c3c310011bf637e87209107132c441499b8bb61432035c06900d609aa328c6bf0ca124de01c803b19690ece1b183d6838334cc2388d2a8373017c49440178382005c0dc43b1926e0ec41d98d8e8d6f097436586b691b318cc46c86348e9f1d3c4cbc9170afd2656192839d0679264632686558e7a19524c6c1a903d126261928055067d25c647789050c1223f24b6cc5b02a633d24b4c5a70bf525962ea8205168d25862f6821b0a4125666b783a91b091ca61f3854e8a831ca42a04955853233ca4a8c01f0375253600f81b68d0b1c1c342408780420e6a042c08700020212381c9170e051bce39986f292970e6c26ac4d709aa153a4a1c4210c6124fe10281ba92770c940248373067d24de4918d6b076e359a491c3ad075635e248fc02b073524562f5852092231e7c0bf87b6921b081452648d98ace174a45dc5a30551222e195854e8e370a2c18e468f8d1e1cec34b469f830210f2349c033013d137e44786e680cf22ec34983a300ce0f4c1d683af07060e041bf869f19423084209836909be11a4233835300ee01d40bb890d0a2609ac09b8435151610040a78c6e8d3f22ec349806700e6137e1c0837f09bd1a4e03383ab075e355c1c1837f082611a40ba8c8689bf0da46f74067875234ec48888d911160ea41d583d3075a0de41e8838306fe0e8c6b68d711ae631246ba817508da11a42fa8415122a349c34980a10cb6195437e873d0e361a7c32684df09ba184c245891f0022007c02b806700e230041358923125300cc041492383ba077c687823f0379247e1c3837f016e082411746939ae20e8c6248d75122a349c1c18381070e0dfc48f809f0cb61bf438d869309be1374307848b124633140a78ce90292052c00e8297016e08240fa4923825a1004029818301f20d0416784250a6a2d1248fc031007600cc01c8d0f180233141228135080203e248ac383070e16c426f871b0dfa196c050815302aa33a46fa8cc492230ea41d78c8a91b30ea41d788bb11b2322c1d483ad07060dfc47f8d728cf31c7c33c490d82ea05b463a48ff82ea17ac23648d991760eb41d788d88b7f16fc2e2854e91f701b41b5835691ef063410148d987060e041bf841308ce17ac65080731bde0da46b048c38b1a10ea45fc8a1013d22ee1d58d9a916704b4457c40101e122ae18a831b04d522866e084de913f221c6db489b83ba08c244bc6370a3218c2445c3a107520eac1d7838306fe353c642888b1a75223e37e869e9117104c0ba8468813b00f404e488782de05cc1354885838e36b2441c0390146370426e48798dfa1c6a43bc3a3015111be02a834088d711bc1c5846a90e7145c288839a8fbb0c0c3ee487180920dcc1a0486d852207aa37dc09910750a4e37d82931c0e25a242ac26304be05e2423c26904ca05e2364c6c90dc5197632e86bf0dd120ee18082a6904b0a6c0774813812e1da2327c72b0c9d202641287d08e9308740eb851c8e4b1c943a447d98cc21c5e39e871683db18040f647c18f8218143ec47f58876) (q (ReplayFast.packedGroup 6 0x9a40e881791056113c282817f02f623c43b889790a32261417483110eea1792467c2c9119d3d6e21780ee9eb303fc08c4f5790ca1a82337c55f047516ce13d8553056e1664188866f0b653d562ac82389ea70a0c7a8c57304993d3e676814f19913ce604c8f38859b04e40af88cb0d560b344c28f4913013d362cc829c9e970c1c2fe4f498c0e3d1e2c985e28ce70bfc15741f585fe14820f8c099059a37ea0a1c1790ff100366ed867303ea07c41bd800d02853d162c08f438b6a1b74397491b8aa6246a7a0c59b0bc51dc613e82770ee13cfe6e4811c9e7b0a241274f3b851215b41264c71876a31c2453c095114d3ce617f82a690630a3431088309bbb08c46ee80a09e6f17bc0bb846c9e6b08b413b822e80bb06146e7405b80b60172799c417097209aa778cf170cbe3bc2095c3b902553cc673e822c9e4301347904f2f841608b2796c3930a453c860fc80a880bf017c1b18f2107650d4e1e183529e570bf41e585fc92a300444a84f29803e37e41ab47238c1a143234ac6950e453c9e03683569e4b120425d4f23875e01641eb8f218ca2020a6efc2131bbe02820fbc64103ed3c7e06781670291092e142824a9e3b09140db4f1b86320b8278cc1e3030e06da78bc20b01613c5624e84970a9d019e1eb806707b53c4e18c85329ab70eb41d58d5a9d0b0e0c7424f1180920d02787c27504793c3617686b69e17061c4cf4ecb85a61752715c3cd00e612dc1ab491f875a0f62151c09908960a8c48f4349876a0d224c4c39d131131c6032865f0dae38ac0584333807a0cca264c47d099231c46d643498dae197c0328349015e101c7654f099b963a6a35fc32706d21afa783c3270d7d3a462e384fa9b7709cc748411f820236ea08bc11f04aa045a721c0751c850e8e1d1833c9e0b09a40f54f03877a0efc20e4f018e72161277fcd9306be35ea77ec131087936be6d784328103017c1b0808080bb01743be4efb8d1a08f2400c32710013be603983c706a9247e48f814c9def00447234ef5875a0f5a59bc02903790d0e024834296670ed41a4412b82be04aa596c5570b012cae5958b2d14860acc5234b2d96560ad415c8b2c8cb3031c01c865902852cae5228b2b057e2cca598cef5167a2cc41598b369deb3bd459982bb16593bd615b82c116553bce15c86429dd303b47744ef18dc20f5a777c6e107b1001e339865f0772001a776c6550dc60f5a775c5251d15390601e8e408cf3042401746598cf219640514ee98af20942773cccb06be331a772c4551b753b8e3b286fe971f011402580c495530b1415c8b8e94f72aa453482bb14f53b861d783d69dbf299c53c82bb15413b762ac8e649db7191c3a34ed9807a1b3c1994ed787520f5a76ac05101dd18ee190863a8ceb28ac50e82bb143d050633a81408dab014436a80f09da701ac0494ed1883a0d3c21e4ecf878214a41f14ecd898e0eb43594ecb82ba11a2764c31903053b1e329809e9d8b00f404f4ec3882e36e2760c4711d7f3a041ec4ebd88420d521a5c0650695228645080a2869301941a44ebb888e05b4234465d8cba0f6275cc24101dd3ade01e8e809d6b00f40514eb386de024c21483549d6308f43fe811a9d5f0a6c0db45038aaa15fa27dc4fb070a140a756c1d103cd3aae33887089d5303fc13981190cd219ac70087ef081214e411d4ea7888e052a752c0fd02393a8e2cf85a10735392602983691c913a8617985e09d3f004400f81be9d3b15642c24e9b8aba09e416088609d33181c17483109d2f144c2fe42e785ce0c4274ac8730bf13a4e07e8e9181c20462747c67f0cd13a36173891b8c2209ec2c0891b06213a2e26784fe9d1316742fd4e87873e0f8a353c03b013d17fe18485fe8d1b1a343534e85872a13f2741c04b0151049e09b812704d533d61e48cf49c5b111c71646e98c72195a328c6510dd1064e0c281929b8300cc26e8dc1013d3a0632e809e9b6b05d46da4e7f8072027a059c22d016639f632f86969cd30024734494b864e252a73dc01d012539be267852097b715dc73746d5819209aa35acbdb0d691b4e19a86d30daa1a2c32881930012020a73cc4450886397a73bc4cb09ba21e435a4e758086124419b4e7380ca0ed40574e71882e0d52737c1b1049939b6265837c9cbb100472e494b878a252a735c213016539a626581f29ccf01b4193836f0d7d374e1dd8dd29ccb09d42c04e638dba16ca730c44b0892397e24a849b0a9d39761b4833c9cab0754242818a9af3012419283a115160cf424a8d791caa34ea72dc287049d396619788f29caf086410d826a9cab112c1cd4e5387960e6a728c1a3005d393e35082389c9b061c1354071882e09aa037c06f00e209aa725c0531c930e84200833c9c8f007c0de4cb589aa32d271ec3271c7938260228e089c8b048c1354e4380ee09aa207c40f07e532d604c8cb49c831ab40514dc5841606146e240d9830a064406c86389c7f0e940fe804d015138f626788009c77084c71d4e359c6a2f5271dc3b902be02ca71cc099019603bc0cd802e9c6f03bc2bc80f08d5b1ab419a4e358cc238ce32a809e9c63134c268854e9c5f15e41264e2d82da0522715c34b041212bc28f4bf3899a06145f94e29864a0e841cd48af80a622ba0dcc3a1037138561dc8e149c3700a40dd41b9893e262207cc1df1c3606e2079c0f9002a) (ReplayFast.packedGroup 6 0xb2c45d4441888219621d3c3a71b09332e6658d8d113e33ba285c65b0dfa142a76bc32b031200ba228c4c7013e196c32986550dfa3b343718450874f0e9c1b280bb181d178e2f18ee308e91146228891e8a130d7c1b28c0288a311442844e819d023b5a7b1c8870e850e9e7b1803d013e195437183d71dae3bd46d183ab074e35bc7b08d9a9ecf0f2c0ba80b69ecb090c0794f63817231727b0c0731ec11c1e10d87069ec3104c0ba846b06b6146c05b4f5f85f20c727aec2f9043d3d560148ed49ea70bf42fe440f87fa103a7a4c4b906b5103e066840e9e8306242444f3980e6104c1ad4be181fa2f8278ec20d045d3c6601481be8e6b1c4439a4ee98e1a1d82097c12f1dd1199e067802e81cb199c0724f0f83ca078c1354ee984863b5275cc1230192044265cc4cb1971142e266850a9d6711943184e65808e07947324eb1805206da74ec24501e53a4e10d87429d1b0d7c6254e65848606da72ec49109b9142e106850a981335a41b08c089ca306d47284e1b802a386a71cc383072a13fa712c169029533e6697815319f1382e1d683ab1b39381674083d69b8b119421b48d186fe2342081c10702063b52367c44b1c490cde36783369b6f0e0c698c3950a01337632e80a299b308fc00b4cb386fe0e342804ca78aee093263bc5430a9212a260cc10d04d5266e1db899a97db091400b4be184e63ac2166c80505991cf61d7873c8b6718442d9499780da3aca32cc14f0cb126461398e92930b154c74644ad84ea12b24c0c5550b0925f613a8f5492f3011c78c497585d23d221a5c3b5069525761778f40928f1564787492d84ea3a72207c443081d245e0298e5c91e30b447a943a3809e0e8a143c2871dd123b62b488c491a30e3427f46c987ae1b2419a48cf85f20892465c06d06de382419380450132032c01781cf10fd229e31c8662914b05ac23b82f70305222e2bb84a290ff01140658129012603bc1428e3903cd1d0602281290e8121de468851c90bb12046d8485982423ae2415c36f1c11204e0288f1c8ff3048476a409d864202723e2c04f10ed1e361b58a8a869b12bc1a684688f0b084c6f047798dc2197c371869104161dc67348f16810b2644042473f81ce00ba393c7270e7e16d234dc3291115017e01a81df00bd064e1068193045a1a2434d476980e61afa3a4c0531b6d1bee1d08e0a8d5701241b5833c8c9b104c21a40af877202ba2f2c64b0cbe19343488dc4832f33740cb44ad9eaa12b476e4583874a02a223bc0cb028d0e3e193807717c10ce619c8404859b17f43ee82fd05b909562cc85b48423158c11d411f88ae047a0f8c57901da396a0a1c859028626040f882b10bc907c6166847704aa23c4300809703e2232c17182110d821d941c789850b3617842828221041a21fa1c7c47704aa23c40f888cb04221b1448b838e88ef25e40a1898110ba21621c7c14313020b34300861912fa09ec2c34255859a050c4c0862912f10846171814313020b34300831104de229416a885883e3050c4c081f110b1050e166860102860844478862112fa154c1c78255132e1d121c7c3990b5e0e1c0a182cd042223c431184f9012a0ac4102885884ab050c166821111e218844be85530d56232c2cc86010b6908460a186ab11960b8c15b8211123625f2108c143059a187c4bc4143828623c4108887f04aa0ac415b84768423050c478821104aa160c42c4255859a050c2d7863112ba23c44c285930c020e3c12a82790f0a10bc214892d128e36f47728e010e7d0e3e1c7814311e23a644c2438f859a050c2d7863112ba261447882e90d820e3c3b2892d1e92108422a89468b070ac416088a711490e3e4c2814311e20ba42c982cd0c021b0436187650dba3d246de845905620adc3fc86fb119508460a188f1045220aa0a1c2cd028621fc18d8210828726142c982cd0c02026404b881305f220ac1c7862b12fa088410e855304fe141413485810e5a1d942f085df05ea113c0a1438f85f20e641c780970e920882108c98512f20bcc2c982cd0c02026404b862b12ba25f42a98211105609fc2c0872d0eca178c227845908aa1fe44a382fb021a05e2108c2cd0c5625f44ae8601042222942c1874f1d41160e283897503a6079c0d2885884230bcc16686010132025c13a8e650e5a1d942f085e30422113c22c877d0ff203ec17d8178859b0b340f689810b062614302895c8b070b3411b80970d56232c2c187690ee221fa3bac20b18dd1dc604c809702fe1f143fc81390deb082c63a4583859a07b4478858312f10b361cb8099071e025c16682b10dea21fc1058c770532232c35586fb130a1fe44ae846d08b2329a37ac09510b20b341588201004a004c04b8f3911961bd4478876905f21e340de46f585620adc4c085e590ba25e223bcf3911950b36166809719450b366988859012a025c105887f0bca1fe437a8079018a0f444ae877111e21de43ba815f08ee1bfc3b282cd0f891dd604c8cfa8ee3216404c80250026025c3b488cf059e20ac46587c5037a077c09c8cd88deb082c43f85e50ff234c442c80990ee20f4470287850dea23c446782cf11961f1445288ed0272036c65946f581fa09e437a82e68ee31fe4105887f01321dd40af87708eeb2fb40618cf28ee31dc460c80c31b211dc61cb838f08da241c4bc45e5812e088404c884b060a)))) (q (q (ReplayFast.packedGroup 6 0x180c59d4b4b8c16181c5a54b3f969e2cfc3088b4c9cf339e47e7502788923c52812c1fb1f49408e2de85c30d3540862e085c90d353bae1d78eea8da70d9401b86d2a03f0714213c6b70e7224b2082c105084d4076176829d02c61a1435e501b91761cec318501985ca246a55bc39d067503e61b180f8954716643f443bf877e0f7c1cd48dd816a237254fcaa3156e183454f4aa38c1618545514ec7807a3b1a80bc07709720d5a285c50b013d3b1e6388ec68d1f1a3c02e4dcf9b9e027a80ac5c10a9d24561e4852512290bd630282f4a027036c08c88e91db91b7e16280e30dbd404614085531e89403e4c887fd10c14036146858ea0170bf44b4474b8e963a62804c55f058208e2803c44508cd401607f811c9e7b01f408a4dbf84f219ac3618dbf02293bee2b68f3c8cf315b41448250821f043c33c41e18ac6063c77d81e08dbf157411d86a90c8e1b7c3a383f90a7a16d27ebcfd7100a13fa801cc710ca502c610983bb01612d86301860516c140067a18edc8fb337343ec8f169fff0ebc3204ffd8066381265cc20b1972379a7fdc465061204342fd854b08393fe617880fd0ef935767d3873f1ab93fde23089689feb180c5de4ff38c1e161a19bc03d066d3fc6194832508092ac654e8ab1155d2a3e2d6869a92bb25742a98a8e9fdf0bf42fd46818202115c0b186830d021bcc35d84090a7a1fa27f0c0471fc10e5e1cb8391005d3f860f18fe09a63318c0a78cd687330e1c1cc8500996732cc7f38d3108d93fb60a581088bc711644b642f58b26116417a85e28fd30bb43f447bb88b20bd47a347258afe1c0e38184748aaf1ecc3de87db0f861f4c2ab872482871f1c0a1802e8f731ee43dd802e9e5b0e2479647258c121c924aec5570aba2ad236cc60f0c0a2ada1b3c6d906cd1c962bf872512b93fae1d284f89fd30af47f14fe786fe0e0c236496d92da34ca0e0c1c11a6d2ae63048ab895432a7c550860315453d2603b83c51e912ac63078ab09fcb0c9c19283769fc7183c69b4fe1830e06ea54bc15319ed2a4654b8d2c913f1424548889f1a793f7e1c784bc997b0c945fdc4e509452a5e54b8c2902a230b254bc15519792a462848bfa945b13fc251473f8e7e28b4548845d154528b622c8457152d1cfe5118a2108aa28b2213c42706ae1072075c0eb0e7d3f760e880b51f753f6e2cd8765041a3a8210fc519043d3f6626b839a8d5b00dc35686928ef30ebc3bc83d88b7706942dd42118572036c1084fd78b4a17da77ec4011df937662938e86879b025c1e68dd89cc7156476e8e630e5d3f5668e8fd383be303a7bec54d0a921132243c02d031615342a484871ef93f4669b829919fd3f3e26783c91c513f361d086aa9ea30efc1f1421b843626aa741c3a503fe3a0a798c575080a15346f945bb850a3d422dbc1d11e6114de2db85370b753e6e142826a9bdf0c1c6f74df78c3e3ef25e7cf9b1bee2f3c5d74fcb80920dac03680929f73077c68e4fab892234727cdc5d71f712e9e3058ba69ec30aec7cd4c0987863d82284c509181116ce17185b28313125c0c44eb9851a3eaa264c0691d71123e24784c89f9316941cd4fc788ae34ca7c4c35f1f113a0601e835f1d01020e01a81df010506260c484b709113f161b481b8894b1534252487790ee08727e1c38d09f13f062958e869f7f0d846384e1780a6385a735c3bb1cd53ef628c83070bf13ee66fb8bcf1f713eee1828224979f182c5e74fb98c062eb25e7c611179d3cc61828c18974f180c3048ba68db31b6439b47b584be0c4c17f87b481633cc4058422b841608ac78b4e1786e210044ca412b9c2e04aa7dbc1ff0f893ed61e485230a3e17ac29a4641841619027d9c3a7018935e604c8d789f63223c1174faf825a1932775c77907ad12162e38eea83ab075424284be9f5b08ec0ac867d0d513eae315858e928f036c4a3468d84721a340f04fa9873e0f8427f4fa795662abc3048a9c9f4b014412281be891313442444ebd88563af2723c0471c8e024a084c3ef02120352057c059015d3dbe01d8f6e9f470e141c182fd05ee16b27d0c073078e0d5a043c097079a021c4d54f9f9dea1b8c70286911b9f00146e74f9d82ea1d0a778c0591de139f61398f3e8d1f1a3c116422b9cfa08aa65ccdc3197106560c2803f032929ce54482bb14e53e6e2af82548b0707fc2c14483890612f27ccc5770a9d3e5e18487428e93127c1d087488e571cac409489f86c63522336c15d113d117e422818f10b508d6336845e832b08d40ca4f9586be35f2746ce8d18a521a62a38868997b32f40a98cae9f272a14550860715453e461608a509f1f399c6bd4f8d805205227c5c06d06de024c462843c9eff0ef47bf4ca181ee32840784c15981a11c460a4dfd9bfa05227c4c03d1edd1dc626687709f0f032c0774f85848a204c0148dd6905701b44154f8385fa14823b8c03d0ee13e0615782d881a70534069854e9eff0db41f14ced82a633b27bec44d07353dee1b683568f6b0b743da82d69ef30ee43594e5b8aee396a7bbc06d06b13dd60aa8d2c9ee7055466b4f718196267a7b7c3af1c093db61e286370c6616342f68f339c860d5479983569ed7390c7834f69885618da3b8c3bb042e1c7e38f809e8c83027c32d86530c82197c3b84ee3825a1caa006c29902a60034706408583be0214353465985ee) (q (ReplayFast.packedGroup 6 0x36c0e380fd058a19bc35086a91ff2386433e822f022a056c34c807b1c65022e11280870b4a169c2a1854b05fa188c16788510d4606040bf873b063a09b41318831011608447a985170d3a0bc2108c5a7029616742d285910be2084406083bf005600643e980ef152108460a5853109b213a41088a3f14522a9c53789c1038e063c23e856309c21c2c249421185720842231c0fd20390ae615e82b91715084666d813915e62b5c4ec8af90ac6084476d85b88117089417e862310a20b3c351831d010e169c2d2859d0a8606040bf826d04c620c418684631ea6130c1ef808a8987130c1ee853289c303f478644c3889e0e6c015801901de3fc421e83e10a6213a427087170db6071c41e87a30986205a38bc7870f2e155430787248db71b6c403891109861f9a36dc0fd0f223c344ae8f0089c31fdc41487c30f06071c3c844638b4a169c2a1854b0a2e1a742f882f1873620040158019083a03bc7f88436844b0bf43118851059e1a8c18e8261010e15242d385a5084e16740c0817f0e7609b44188b17044a145c34e84e10735089617e8623059e20c4428818102fe0c7413686a30e76098404385490b4e16942138b170b3a3d4c227852d09de13841cd84630796089438b82f10db62aac5098bb501b63aa238bcad513de2c4a36dc2f11a6e1b6c504860f14291b6e17886db0c1e192455646db95da2c6c5ae8b95153513863e5898f13261e2c45484c3857a1922213c5131d2e130c19383c307360efc045c4ef0a61021e17e8623059e21440c0817f0e760c741368831061a17ec7de85f9089e3a9c2898087162e1e24245881b0116109c5c38aab14262bd45e482f10abe04e406d8fac884f109c27082bd057629aa270cd370c1e336c57681391535109e5568af716d62e5450a42f185720aec556408b96362c4c591871709c1021e17e8623059e2144351818102fe1cec7de85f90d3a17ec18e826d1062021c21384e910362384178808a8d0b072c34242f1838e14fc36d8b8d13fa2d6403e80fd05e23cfa36dc1c70db62dc44f48b7d00fa03f42a986f991ea161236dc68513ee26dc346c9d513fd1a1607e892d0c2e1cb406d8ff914a919d606d8617925a23a408c453f95922b8450f89cb15c60b1432444278a0a022c2138ac915c22b7450f89cb110a063c38787ef128d109e0e38505084e2e6c4fe8b59110a03f430b44278a0a109c5bb88850aaa3ba2213c505084e14fa30bc2f11b8d14fe0e3850513f2279c3b7888505e221cc38984610d6e04044fa4427838e24b4396870d1ff222145aa408b957a277c58c8b11161215640e58ff90ec1021e17e8623059e2144351818102fe1cec7de85f90d3a14142fd8ea7089e0c74136826104c620c42eb830d0cea109c4f084ed09d2021c34d887308c2022a043c5fb0e763ef42fc869d09da13a429385050cea14441e4844f0af6021c29f80bf040114fe29385110a0a022c7fb88731c7a38a420f889f1132207c489408b838e185c17686db137a03f435b825d0e261be434284b102c614fc09c84091525021e2bd8551038e1414753818d1c7e021c230861708763bdc4d580c500f2022c0de8029133e2a445348a7b0d19021e1e48469010e107c72380c493c3188c10289dd818214d24deca11137a281c50789d58c1e0b1469b46db93da0bb407e86b704ba1c4c37c86850962058c29f81390812299230bc1c7110a1c4c78680fd0202185c4f5469d814e13bc1024617910a1c34396870f0fde063c2b18239057224b44e0442785da1a7430b8427147e2c3c4f281cb173d109e17686db136228c407e81cb084d1b6e15c813919bd1a7651989dd162a275458346178e2e34dc118869d13c21b6c51f89e50c2e04e481549e189c228dc4f08b0b13ab072c3c8471785720aec520881b1471138669b860f04621a6438b84e11a6a13b42748b208ceb19d450c8ac11576271415c86488ceb278c506867513b22bcc51480db09d2206c15c8af913aa19ba33ac5590cea288c57589d3057213a406d823b13ab1aa433e815b0136081233ac9d5144a206c51586751fc5275615c8d370c1e19244ea881b13b519262ac80db0c9224b2506cad715a22b4c50e881b1fd22b624f1c8850e1e1c343f7872d13c6260456b49e38ac6063c11c82b9125a28a23c4c5f90a2617ec2278fbd162e1e2457a8abf15aa289c578818f1de51e265068a3b1626278c58f80db042203f43c44a0d93de2d445e28a0d16ce2e545524b5185da2d445b48aab142607145cfc211173303f46e54b51831e2d4477989be96a30bb407e8ef3203e29624f7cb51170e29ac4f78b95838a1e4258bd02d16f227ec5ce8a7d162e2e5407e855901b6404c08c860f0cd62e7c3f7859d103608f40c78b98a05b1cec56f42cf85060b3c18e502b81b6157c1628fac9b87075c13546418a3a075c29044bf8742127c27e41f387420cf20eac1d5097e0cac0174005841619042658005000207cc6e18f16967f0aec5214b3b96762cfa781c41d1e0611b2814c4350fd610ea78dc5c7048a07ec78d4ebf875e3afa7e7c4cb117d3d865dc8bbb0c222e8a760c36f096e3c9a32ec65d0d4d2f0e289863097830eac760471d8e3a266a5d4c0c317d12d3e1058de0829f053c67b4b4d97822f0c3088ba89697038c11d4b3d8c1e3d82147c28f052210ea271c4e309e20e6a59dcb4b167a) (ReplayFast.packedGroup 6 0x118c18b81810c8a01bc06283df07ba145c01186470fca1f843ad853181b61dd228bcfc91d29008e011801301dd01be31182fd00de145c79540a783fe030405385308c8f118c0bf807b0592052c2e880868c8b118c17e8623059e01ec15882c905a6021c0bf82b90302030c789853509de21cc011801301de20622e8c1390aa332bc0a78c2c8a7f27240458ad88a230a0437c4489939212244f844938b324072244c59908e704e480e446385fa188c167807b05620b24169808702fe0ae418b818108e6144c28c85110912150c2fd853f08c61d5424944638a32145c0378551014e144428982730ba2031429383bf0f521e7423187c88ba3144428c851300f2030c7da84ef10e61ea43ce87c9096303f408ec4b10cd20472037c06f016d14fe28885190a261ebc249c3bf10e613bc7da448985fa188c167807b05620b24169808702fe0ae423980a70a32144c2448fef0b22124c29f887307be188c29a453f82fe0bf4311818100f60b4c15882cf0eaa1ebc3d4879d0f92080c13985d1031a12c472744938c4613642778873201a1ebc3ea87d11012398a244c2fd0c460b3c03d82b105920b4c043817f057211cc05385170a22146428981810be211a424983e70a9e14fc27484ef09120094439453f8a7e080a053c095014e21ca29fcf411f6a12640d983bf1e62008c077449382fe11cc17e8623059e01ec15882c905a6021c15c818109264034470843c8927188c2778873201a20246d2447385fa188c167807b05620b24169808702fe0ae40c08f530bf21694249875508e5124e17e86230bf216947a982cf00f60ac416482d3010e05fc15c84930f5e11ca249c62305fa0b3c03d82b105920b4c043817f05723d4c2fc85430b4a124c32285d10a7d19163d4847289270bf431182cf00f60ac416482d3010e05fc15c8907092517462af85591d722ad229fc27305fa188c2fc85a51ea6113c167807b05620b24169808702fe0ae4239879d01fa174433486a10a7e08e403c81df031a07a43d045d185d619fc10581648a7f03f4139811c88e70efc299421581fa0bac33f8165042a3fe2231c4b10d4223dc11c41598d7a19f40ac442784e619ba178c2fd0c460b3c03d82b105920b4c043817f05723ef42d284928573052c17e862303020c34015801901de0ae47a985f90a8616447f882f10f061fdc3e1892b01ba240a178c44f003200ac077831f029614fc1788209084e118c403875f0fce157c06e82730cde335465786a90c8e04f411787050e8e1a5c2398ecd0b71118e49981390ed6037465744278fe21dec09c846285e3006401580ef0042052c7b3842705e21fc229fc75912221ec43eb87bd04e6264407087fd0cdd0ae600c802b01de00840a585050a2614644d582b9084e1f2c3ac89110f621eb40e582ed01fa09cc6e48990884f109c270c0e301ba1daa213ccaf18de04e410587e285730ae400c802b01de109c403875f0fe216647f8808b0ad6200a213c019005603bc17887cb0eb21ec43d687bd039609cc7f884e10aea1c4c6d687c685e3006401580ef027232bc17886f50ecd0bc606d88b5113a16647f8808b0ad622c215cc78312c61fdc45187c312de21f407e81cb05da09cc06d82259b9619ba0ecc7a30f62063c3e3408782fe01ec16982c905620bf431182cf010e089415c8b7b11ae2b845408ba111aa09cc07e80db0cde1a843548e19022a01e417885490b4e16942498b5909622e742898e97084e0efc0ec85311ece07fc06244938c4614647a983bf0a6213bc729822085e33ef42fc8b590a2612c45ce42b9844a0bf4311818100f60b2415882cf0572124c2a885430ad615a47de85f901e6141429f82f114be2dcc2c2c0dd19a50bc603d82c905620bc42c286a10d521c3470c8dad039626445a9458584e608ec43080db14ed0bc61398b9116aa21840e582f08a7f2b2450f80db19a5124e311900c8573188c17e900d0aa2150c2b585f90a262de456f8b9304e6403a112c07b05920bf43118181059e021c4fe8211136e27a407989f301c6334a108c56b1d71021e17e8623030201ec16982c905620b3c04385fb1f7a17e422785050a2608444f489b713fe279c4fd89f704ea183c0e584930571084615882810422297c53e8a1f0d0a2952108c281042203f41124211850208445be8b750aa6183c38185808963072c7fc44938a763b7439a84b0810f01ec16482fd0c460b3c0438275050227a2112c6491591021e03d82b105920b4c17e8623059e021c2498b7514f22b6c11289f6898702440f481fb11c1124e158849314be2a0c4db8a1f0c1e3b7439787370fde38644be8ea5031a01e40f444938b220ae615c89e913fe1564307900085e33fe435042b981162b8c5be822581fa08462ac85d0810f16442be807b05a60b2415882fd0c460b3c29f80870422297c54189b7146a156430780fd0b0212b439b81df0c89084610889e913fe15643078f44842303f433a8b7d0117183c808408780f60b2417e8623059e0ae203dc2fd0c460b3c186831d106221440c0817f04c209b439d80870b4e16740a58225011601ec29f821105732dd453c89f701b603f430b42118422297c54189b7146a156430781c70b021cb47fc821f14a90846108868d13d1084607e867516fa154c30785851a6e1cdc70c811902a233ea03dcb7b13fa2c645708a811742))) (q (ReplayFast.packedGroup 6 0x23b41ea4517934a18544b744c98c22184c4b540b782fe02da261c0bb190d12c648289010c0a23ba249c3251aa1122628984ba88c709846f5446186560c9c4bb882f1059111e2ce869a881b09bc804440b91fa21444d443fd85be21421efc325064e02441bb43d586560c9401680191d5e0f2e2b484a88767358410b8c868717259c4ce860f13310cd6451860d11710bc601e82ed841638d2175c3b5000907e61c881f885ab15cc0de427d912a0aec45e42719cb2239a12ec84d056e219a12dc901116a0acc46d42598ade128a11ec7b7117a0af448041af8796025c2228fd8833f067c0d7802e847303fc14087df0b01089653982b305822a0a111ca431f22291a10ac4751d56045a0fcc02b029107be09a837683c3014412281fb0e5507364768eae839303341fe80f082c717a42228f37200e10542128f0f1da501360268c5d02c60d740288031002a127c24581e1039a35446698335029e1b340e4814902da197c0ae81691b3602bc64e41cd82c60d7424f848b039907860238c0e839b39046a841c98b42409a0b2ccd708e233420b1c047009a127c27884e50916058c6078c5d1b0a0f8c1de8d511ade0d84356416380a2011c0268031002a127c2458163181e354462e8cd306ca3904716814e82c7303c6a88c5d19a6366c1b283ab066a390436881550dca34b41ea85c708e236920adc4431e2905665a28b490c122d020abc3c11bb104fe73c83a1067d04ee6fc8de3037904e62ce85670c32173208fc4550eca38047a382591dc9047607084268233168c2e941159cca00a40974069813201a4333410184e6158c0c7823d03c21aa412d8e191e79039613e898081bf09cc06d855f058a088a056c6272019029e2bc843c81170b542dd4087834a092a03dc5691d7101be77680a080b705fc39f400f85fa188c167807b056206040bf80a720161184227800f01ae016c0378a21135e3aa450e406f80f6188c053900b08c20bf42d385f90a26016c0c082cf001e03cc06b8fbd089e021c16982b105da01bc4e189b5136626fc4dc84b103960404112406f80de022c52980ad050209f45378a3308561fd2056c0fd042a102a045c273084e1a8410a8ea914ad01be5388ea91529016e17e862303020b3c03d800f01e6035c053900b089e0b4c230817f010e0ac402d806f05da04e407e847302c614f42cc86830b161bcc204811904e62e02037c6232016113c23082fd059e01bc56c8ea915d101be17e86232016169c2fc85131f7a113c167859900de039429f82b915ad01be2cc900b089e118413980df084e0bac350806f15da2b940e580ff0ef901be805844f08c23aa404582b915cd016e17e862303020b3c03d800f01e6035c05385a71f7a402c227846102fe021c16982b1022a01bc056875d138e276c175811d0276047c33786a10d52016c33e815b03de00cc3748692823f09d413889d90fd6271208ec1591e9902b600780d70c46029c805844f08c2021c0c0807b05a60ac41768139015a026c0ab867b10ca19fc551816302022812056c087027201bc17e862303020b3c03d800f01e60c5c053838b201611842d385f90a260f7422382b1015a0f8408f811d19d5047e09c82ed14021a04501411d86c21004672406f85fa01ec18b80a70716188c80584610b4e17e428983dd02fe3ef40378447087e021c08e8139023e2ea4056411f83fe07e405f80c117d62f945f183b317cd047617e807b062e029c1c58623201611842d385f90a260f740bf8fbd00de06044eb89d1023a02b40ff81f9017e2fbc6008bd91972304208ec3e1018620544e640ad85fa188c0c0817f014e402c23085a70bf2144c007807b062e3ef403782cf171e0314077806b099200a413581db09861fd2007c2fd00f60c5c053838b0c46402c23085a70bf2144c1ee817f1f7a01bc22782d3088e021c0c082b1059e0bc41ef8079017e003c05681150ba2274c4ed89d713a21544698860f13b204746648cc518520d1c74089cd06e6330208ec14f01c631244e783470856273208ac9eb1392040424440ad815a039408a814f01ba174456a8acf15b22b342cc808b18922b5c1a3842b159504562a881390eea2b12072cad1170a04e407e8492815b036c056853101bf3aa456340ad84e6036c176813901fa058c7478114801f0bf431180a70b4e17e42898fbd2016113c230817f010e060403d82d305620b3c0078a531366286c52e87ab14b2295c13980fd05da166480e8ea91d4a04fc06f86690cfe38043be8165081a07240e688a717a9003e17e8623014e169c2fc85132016113c0bf808703020b3c0078a2714d626fc13982150a2d003e04382eb00f6188c053900b08c20bf4227817f03020b4c15882cf0396118c08e89bb138626d43ab89b90abe0404258877d0c7a1abc12e86a10d761a0c376866f0472059408f8185007e02b47a6813f01ca003a258c2fd0c46060403d82cf136a029c805846104e219144d8411d823a12c413e8a330c8b130c81445178cd23a9208ec0fd04e60472231ca21135e287407f8e7c87bf0bc417e807b062e029c311900b0b4e17e4289817f1f7a01bc1ca80c503fe3ed21eece4306b50ece1d483231cda32e437183b317ad0bc631180a7201611840c083e1087610d415cc56b2019029e053890705e1029e311807b05fa0b3c15882c905a6021c0bf82b9014e) (q (ReplayFast.packedGroup 6 0x113c22a87ed0d1a242a296c52d0d12060422385710ace10f2344c52d121e249448c86291b4a1824056891c8a5b248422f87030c4224742a986010e1606043bb86890e5a21941c8802d00320084015817f0fda1ee40a4852d05562302385c9210632117a381c92108be1c0c31589188e072484492845f0c02243c48e85530afe1cb43b285b902fe1fb213ec4e904f91bfe49c86f5923a0cbc4bf46f38eee0cbc3c346ef865632f2376c5730a9d1b6e2ce85671ba119d633a88f88d7b23ac22a89048d770c9400c8329005621ec202463d8c7a259a351c571088d009e1958327004e12ea338c56f17f512ae227845908aa201c346895684fb06c4255425b87260e0427c8bdb09fd075613e825a804f0e4c00c802700420e2401583270c82075428e44ab86560c94255453986560ca47cc43cb909a0b04422427d879609f2204c0ff0cd219c47008739081214e434446a184c63c12346c329064e043420e416d87220e240b6846c8b6f1e2c3cd87830b6e1e4a344c2810b0119fe140827911f9157e2af85531161177e22f860111de239c08f86ff08e916de2a9845f0c021d3c2c9845f0c0216e43af86810ece19fc2db85050efe11542ef46818a0e3a8233fc1d11f7519ee0e58329064e0434759841c8397072c22f890088f7117c23d89ac8c330e4c1c0832b064a0c1c2b481a91459181622b895a87970b0415b8890860f0cac19283ca843f0c1c10f44b185fa12c2040c0370101047e302811e8acb15945a5461386e63bf22e6c2811eb116e630287ba8ad70f1476043bd877a3dea296c2bd154502b62b380ac891f0f1480b445f8b5e037a06cc68901b10ce6263848e859f0dcc6bc42c99f2a36520bec5750671050e1958327105d047622f881081c71a8c49540df8396037c07188f902860a6c08e414387aa23cc249842f11ce0cbc21888e2823b225447c801900561dcc08e861311cd04761ea88f3064a0ca42b5842b080a231447180d7103a040603e810081c7037c23d839106520e2419380e304ce0bf417d82f709620c4c4b988df101611b42b6841d1172256c15d8fc681c7037c146831d003200ac071817d059e1a3400c811d0b06277208ec0df0c4e00ac16483d5056211ec249802d0032008429684d90b9a1ec40a187b30f7a157c2cc832f0b721ee43a284310d4a04743ac45cd8b9a003c37445cd886216ea296c3d5051a0cac0168019064e080c0de882f0a6a14b406181eb03a2003c79645bb89c2334a0bec47b01be05f414d82de82fb00ac435867f02f9038e42f80df059e186431387cf01c6334a213c7a7057a212206fcda501be183c0e588ef1b4a037c30785bb0716003c42b42c585ee0a0c163831c81bf11ec0e588fd13520bf406f82cf10c5037e45880df058a1f4a06fc8b101be17343c9842701b61f4a2e6c1cb030223f20bec2fd0ec5037e0e588fd08f626a417e839100561a8443280df0f2605f440181490fa62a8c3b188d681bf11ec4d4832701be03f407f88031ff6254a06fc8b101be1f4a23dcda50bae11ec2dd44b187260e4417b8a8e88f7369423d899d0c0a259a23dc4b10b9a10c42158797084a25bc14d893d12ae22d422a80ff01c209cc23d45cd87aa12c42e6892089630f546d2860512be36943028019005612c4218842b0f060a6c49588a30c2703d437744b19b4a18142588613057224aa309cda50c0a124c197890e8963175c2588da48397369418681cb0bae12c228bc93d065e260a0e5c6810a2e072c1ea899c8397369433d8517135a12244c9829b116a09bc2e68921085624f430988c5084a10c42a189570f2e37dc07f888d1b760b940e58dc88c2722d44c1802d003220f40de881e8b9b0a6c4c18493005a0064197893d0ad623140de85cc8a2f369430986810d76145c33d8fbd0a86231435e46bb8d021b6c35d46e9924a261c19789408db73694309849306560c9c28b887d1ff60b944a286db11da0a6c462882f12be228c2b5896304de24ac0e5832f121e10c43c180ff1e111b6e6d286bd0cf51aee3408da50c2619ec43e87f70d761af635e895f07ab191c1ea46bd891620a40168019053606f440f88a28d770b946d2861309260cac19388ed05362314417895f114615ac4b1826f1256072c197890f08621e0c5cc8e9a8c8f13a432346af864a0c9c44f46ad90b60cbc42946a98ff60cbc3f846a3865e257a34ec97b065e24d234bc325065215e420244e189c2227406d877a81c724d407188ac8963145c25846678cce23e2346cf5b01ed1a162b384468cf719ec4ce46838cf23c8477d468189923692337c66f12e119fe71687dc8cfb0cac192888a8c8f0cac19286468cf7184c4b3467592ce18544cc466f8cde25cc305896a8cdf185430689a88ccf268430689668c93257c30a897e895715dc25546478ad2128a322c32b064a128a30bc7ff0f1e266449a88ad01fa09d407086168c7b18244cc46278ad63fc230ccda5003200ac07780f7085e0e2a16ac02d003215bc16a461185f23e0a2e9c0190042060404945d18fae1f4c30787c289130cac19384888b9b20f44c1881f116916ee2dd85cd12e6180c4b745cd8c12183c4d645bb934a26a4302896a8b1715c4202453d86560c9c28a8db28a2f14f44d6860d12dd132626485168a7f0e4c1c0832b064a13fc27c81fb079514f6309860712e514c6140898087ab) (ReplayFast.packedGroup 6 0x141444080fd1fba1fea137c63d1341045e19381f103f203b408b829d0ae20cac194854f0b4614241c88381064a0064010802b080a382409880ef029a022c0548e8d031f2a5c3d34117864e14242b88325065200ac81084051dfe04c47d580fb848a3b52076c0fb001e11ec30081f903e20e4c1c0832704f60a740768233022e3b9c137827d095a12440c78eff09f214940ff82c91d1a08346f0427d864e14243e980db0f26023413e881f107109be1c98381005a00641938501037e3eac77f411784660c9c28480190056375a076c32703e203ec00781f904f6142403c847b0c0209bc4d488b90aaa15fc39b869701da386406b81170f3509be19381f101f60a7400781f904f6142423d839307020cac010826f11621a5c7048245048220bc7d5898f1dfe13e42928ead0592141c444426f864e07c407d800f03f209ec284807908f618042aa857f0e6e386413788b50d2e03b406b81170f2d0a76695835f1a5109be007847b0c0203ec13d855504dd09f60168019011a03b40de427b88f618044c3897f1306154c137c57f0b263d0a12dc25b12e61814405425b84b61fdc22a87f284b7116422e894481f7003c23d81f107220ca41c483270c5a18c40bf818108da10ec20e80fb04b625bc3cb89a5130626b425582810aaa1be41b283611acd096e1c88389001e05fc236802b02920c3415882550ba602fc12d840b12d6200c2f187d284b70c6c195832700f202ec2e9882f0aa60c9c19483910712003c0bf846d030210ec20e80fb0a2216da12bc69f0c6107e60078329064e36bc1c8838908da05ec21e40a78de61dea007c0a7001e07e41c9838109f20e241f181f1064e217c284838b1b4a18dc12b8181072200ac0bf8319017e052410387cf034a3b545484257801e0e040fc838907c60e2c6d2863703e20c9c2e9850884ab1abc0f8423d86560ca437641f9814e003c0f886a30d39029e2dc80a7001e0e2c6d2863704660064015813d830203bc082c2570879029e00788ad001e041422f813d06320a0c2bb832b064a029a09ec00f020a18dc22f4105801e22d42bb832b064a04140d884a8820b15dc1c9838106560c9451640a784b6128a007c0a7020a16e4007862308be219a082c0a70c46117c0078867014e003c0f886a30d59029e0f881f9047a029c16082b705860cac19487b10f6616a470885390af209d2053c1f903e208f426480a70abe095408287c3027a228a12bc5751fe104f613d8edd0dbe1cbc3f786dd0279041611e81f103f2029c12a827b0992369430d855f063e0c9c2c3872d0e5e1cdc38686dd0e0a041448d901908f216d412b886f06be0f4c29d85950b2e225c25986b51ae504160f8823d099207e4053825504f6161c39787ef081a06342c3872f0dba157c6d2861b06560c9419485b50a6e16442ca84d90a9e04141fa84a70af50956264855f0fa622c4137825505ce0c4440182e511ba222212ac26f0d8a1b0c35286dd0aca04f620685b50a6e1654082ce750e323972053c10503f207c411e84c9014e14b446b86f512fe0b8c49c855b04aa03b43a38793106e19fc18840a783e208f42648da50c3604140fc827b0aa6160439c883704fa029c19583290a9e164409e427d84f607c407682e7086509d63de832f0f8d04160fc81f1047a13246d284890a7216442f485a9027a0412076c0ed0d2d04f62a9827b1e8904162c8848b063e25ac3e988d705c604143c9867f06221b0436186c710ca1b74382829d0a6e11e409e83d31ced04164c7832900420e24193810512a60d1c6b6817b08ae200a0fcc1f1047a13246d2861b134a09ec2c3872f0e721fbc41b81f904fa0c0c13a88da860709ec6d2861b06560ca42d48e110a7215d445a893d0aca1f5a13ec61b056209f446d8303203509f6159825d04fa22d20fcc1f10992369430d89a504f6161c39c883706560ca44c1832f127a07e445a85791c22236c13a82b50fad09d6171831083f309ec6d2861b04ea0c4417282e3111a07e446d4275857e1f5a11ec1f1047a240435185b904e108f647781f111fa16bc2a9860f04ea23cc281872f0fde1b7432488bd047a0952324c8f3065e239c307832b065216a470883030af22254339897d092214da13ac8ef0c1e154c2d7832b065215fc39786dd0c9216a470885390aea225447382750dbe1eda339c2b10551192648085530396180445e864904aa09f412e4649912a2cf445e41f98b5219cc46e81f8886710cc35444c98992111c351856f0c920cbc4958615127116e62b784468a5b0cac19485a91c2214e42bc86fe83e3246429685b903e211d630f8685039507c629689190b72238c487891d0c2a09ec6d2861b12421a2423a8ff30e7220dc33d87ed05ce0ac416081f1113119ee29689190b7205ec3444475923a238c13d890f0c2a242459687370e0a11d2219c67b086511d64878329064e11d42278dae8d1310f4471890f123a18546d2861b12420cac194868905820adc44c88c10af23842344c90f123a238c30a8da50c3624844c290190fda237443a45b991c6243c492860d05d236942dc891d0c6209ec39882b1005a0064010802b0f720afc15a8899109e23042b984ed023116e63068da5005a0064010802b0c4a24842dc82c30f7116e63068da50c4a24842dc8751106e1d3436e85931b7a242474c8279085e1dda2dcc9750b72))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5a013c391005605fc0a48019030203c4007802700fa03b40808a910ba2369431187ce80fb0e44015817f02920aac00c818101e2188477d80df00f9040619283270182076203ec3910056052449e87d711b6201c49988b4804f003c23d83810712009c07681630c560f8a013c325064e01f40f7807d001e0c9400c802b064e03c41bb847b061a0e4401580bf063205fc0a48a910f86009c488407d801e11ec1c88019005603040c0831902fe03c40a48a910f3e1f0c013c7db05ea1f5a007c0190056050c01380ed07c2003c2b98447022e1e6403e818101e101f60a1802701da0f840078573088e045c1ae83f5083e3b641c8838908ce03040bf825b18c9003e00785710d75003e013814301da0404007807d06ea00b400c8105023606f468e811d05a60304102411b8c3a0e4419483270d42060421b817f1e0504160a1802701da0f8408b800f0202111c2e283e106ea045c060807d0c0200b400c811b037e0414086411b83d2063a082c391003200ac0bd8207029203dc0c682ab15221f4c3db87b1042a12b2080c143004e03b41f08da50cea003c765885e80fb0cac1928258804f02b434280271b4a199c0138da50472050c00c802107c2269c1ea81f1020a10bc21086270126035c03e8905130e1e6c420810105360cd203ec3910712119c09c88c911de25143c1882905de01f413c80ff023619a43be81c5038e21f429e89628273183440e87730d7a01f460b4105820a07c2013c2e50472159c007814307020e2409c816d0c4a0f8c322842b084a10c44d0802712ce234c4bd89350f1e253c4c5859b0ac211f407f84550de108f67e78d3482db1754007c16d0d0a408c6d2816d0b3a08f40a1800f07c219d4351818102fe185a0b6d02302d907e604881ea82db050c6d2816d04f60f84137416d9b4a050c0168019071205b474384ed09ca269c14d8eaf03f105b61f0816c8473168c126416d815a199a0a1c325064e050c0b681d9817e0dda0c7c20503f105b60c7814302da36940ec8181086219ba0ecc143064a0c9c1bb8143031e05b411c8255030636940168019012202b413786ef03b206ec47881f884ab36941c88325071200ac193817f0cde163c126842506ee098c12f85a308ce02ec0a681788473063c0b68da507220e242b3866f02fe11b40c78da50ace09bc337857106520c9c21b841d04c6099c18e85c90a6905b60c78143003200ac11c86290c4a408c7f2808f030609542b885c51c6e081421b868d02da2a443d3425582863f94047832b065216fc1c8802b028608e48118119029a1894314818f0032060c12a868d083e113c0788a910aad095611c8625086e0e440c7838908ce08e431481830286408c08c86ef0d760e44015814d07be00b400c83a710aa24fc7174239831e0954811823884ab0e44015814d0292168c0bf824d022d08e63e781431f66023c03c860106560c9419482550ae210ac202841f1be6266406b894f12f6155411c878e84ab0cac00c8329005603c42df8a90847708ec7ab87e8849b159c34d4215842a1ec415a8890842b0afc15987b2821b0ca41938437030604346e2841c83b313b429a418f82860c941938377011e0f7c2dc859d047a1a6c16a8d1d0056006435180f50b7607620a1c0ed0ace111c0f883270a1203b41c9801900420e2405f81350126269c0a182910a3a03b42b381f10b5e0c9c2c78e8d0592408c01e8eff098e22fa082c0e3020a09c20b1c24d04aa03b41c9839106560064194802102c615b42a78781026a024c12b85ad0602063c33c86971e1e043421a418f849a072c12a81f1064e03b40b187810ada0cac194854f07260e4412b85ad060200640108135012602fc74680bb005603c4210821504ea091478781a51e3e063c14e42758ada0cac194854f05120e4c1c083891e76079c151826902f1095e12681cb04aa00640108135012603b40b180bf07260e0430f861909f2217c0d28202842b0e441c485e908cd058e12a8135049a072c12a80790c0203b40f8832b00320ca40108389005603bc31380930522162421a854f03061a342278163060e09d405380e309c20852126c0ed03e20c9400c802b064e060412b862b06320934077889f01da189c1c8802b02fe05240f885d3017e18645488274849b0c5418c817f030203b414681f10032008401583270ada093412780f1084204442848f0f0ba5095e1c8802b02fe05240c080ed08be11ec403829b0fae03b41958019065200ac07788b50c4e095c49e8e111266236a12bc0ed03e2159c2b48516827b0f2c43341058c1a1ba2076c32b064a03b4173867104f603b40078389020a3f0433e8019005604f43184105820a07c400c8021064e387c284410581da0c940828539035a31da082c1f105ce03b4193827b04ae14ac284808d020a0c9c284808d003200ac07a85750d75095e19280ed065609ec0078df304ad0b9e13d800f0c5a09ec076832b064a15bc81184a285cb0cac19485be84f7003c6d2826f01da003c23d856f0ddd03b607680c304f50b0601e8e3484f707c413d827d86c2303a13dc3271add07e608e8d1c822f19d431a8da481db07e4076857103e2003c195832506520084193850900f2153c2c885a3022e23344c3897f05de101406b8e09026207743c3846104f618244af427b8502161c39687370eca38642f086810236) (q (ReplayFast.packedGroup 6 0x61414c86390cee258208dc065023508be05c8c9c842b3bac64e42119eca1b520fec83f01e507be1e481ee83e307ec5f641ef888a135c0a041db874e32a20eac1d50105076600a8e7a83970f240b181ca83ab19441ed41cb879237540a0419f8e4608ba007c00f033d01a60078068835f003c0d741c5801e138a0e1c00f077d042e007810a821f003c08740eb801e03aa0ccc00f0799063e0078e5082db003c43f4163801e3a8a0a1c00f19690506007839a827b003c0cc402f801e00ba09cc3730371047e0228f84823b034478a411b8282385208bc4df07b104362d582ac820b151c22641018b7a384a07fc43d014e10ea07ac20d03be1a3a076c51b1bdd03962bc828504a1038e2bc88b681bf0264225894a81530fb41f78e3d1fbd029e2ba8728811f0a140d68ca68083118c467402d801e25a47e485fa805715a41ff8f10804f0e741b88ece80432f0c31b401981ee10b4077400f8926023c00c800f01220392007c08f01ca0064047800f004e072c31b8fe5084a00b42c483d1086218043c7802b04f221b423c81c3129e008438480ff0d6d00b604789668057023c01388f880430cac19482e905c6268470888d28033003c01381cb011e18dc2c48633004200642f3869a8043023c41a401986560c9c25d808f1316006405381f1011e003c01381cb0c6e10c41c08f69038e0084669802b0d061382015c08f0f9d008600c832b004e003c04781cb0c660ca431b85891c22029c0f884310d3616442f4802d056200ac6698c5d00820e041c98021001e023c27c802703961804720809d0ac211f41fb8da106721c9c450402b804e0e44015814d0306334c62e8d9b0cda1542016c027001e023c0e586330c6e162400c832b0652384477d802d1a590066013800f011e072c31b80a703e210c47b48019005603c2053c08f06ba0392047c08f014e003c193842b01c5029e0548027011e11d4010800f039618042c4869b0b22029c4a0892f104624f447387bd0ab609dc08240a7804e029c076802b02260064078800f0396023c06f81630b121a6c2c8839108ea0e2421284670c0204042ae80f511d6256c3df8279020b0b0c3a54101935a1f5c25580dd19a103d6076808f001e009c0e580df02c60c9419385890d3616441bb8079084a029c23a860101ea241435e85de81eb09e480286690cd6047c36e87db058636f2076c00f004e072c0478325064e037c0b1837700f21094053860111de24ac4b789450f8615741f282c301ba0fe43758dbe81bf0c9c1f080df03e102a600783270152038e0f8816301bf35bc061827c81530f841ef40a7801e009c0e5808f08ea0e441958389064e02a41f0852903e212ec053842f0f061e6c3c5842108ce037c3bf40a786560c9c0078027039602a429484bb07c207c4047847500420e441c486e9014e038c214846701da0cbc49380df126103b6193894912ee037e1a384551aed02a60078027011e11d41c8838902c610c421287830f36119c3bf84551b35023e07683e101da0c9c6b78d851d02040462e402d804e003c0ea4021801e009c0e580a9060e18dc054830701da0d741958325095215dc2ba84a70916003c01381cb003200ac19383e10a4a13a41bb813d011e03d401083b1005a0b646f48630805b34ac08e8cbe804300b401080a9060e03b41f083df064e003c01381cb064a129c2928f25065612a42ba8377011e10dc20a8577052a18c42f7826b03b602ec11040a98152041400780270c6e072a054c0df064a0c9c1f08377011e0414054800f004e072c0868630820b037c1ae800f004e072c05483910702122c1c9802d00320e2401583270b1219142188425022e0f7c08284750c8e149434d8467036e0ec40788e3f1df60a8c08d8c4f1852047602086c8823700f472086c91e9d041606f8431001e009c0e5858d0b121914054838107260cac19486330a7e13fc7088bdb03fa041208bc0df0862003c01381cb0b121914054839306560ca41f08fa90c6614fc0fe81b11c220416015801901ea0e440a68a910f9d037e007802703960cac192838901da058c2c48fc1094502a6192832b1be6003c01381cb071202a47e0852b1ed102a6192832b1be615d41fa848b001e009c0e58329064e058c21586310c6e384429284e90d3617a41d8800f02c60d7401382dd06621b4437283d71a56109c12e88da804f02a422f80df0c56188c01380ed07c210b4192832706ee107c1c8838908ce01e4300802b02fe0c6405f825b029225b43df87d30eb20a04204900481bf009c072842d083e003c054845f01be18b41c8802b0f1e1f3c0bf831902920aac4b3894f11a61ffc07f8599057a115c23940df8856009a054c027001e02a44d280df08560396007838107120f8c0b140df8422009a054c00f004e15f407680df07c20f7c216883d0f2e09fc054898301ca1cdc70c842d0f2e0c941938377083e01e4802895681530f841ef839107020cac192802d00320ca41c483271be613a42ba84a906ee12c4202841f1cca204c18e87d70152188c0bf892308ce096c4b640df8afa03b4013800f071610b43cb82810b0e003c013857d01da10b43cb841f12ae1cdc70c80df116a1a5c06b85cc81bf003c2be80ed004e107c4ab842d0f2e03fc1c587d70502404a03ec1d10a3d009e00780190056060407880270632117c49e87970b0a) (ReplayFast.packedGroup 6 0x90c721805103363c3c0d2812309fa0e1c064810b1a4d0d7e004810104860314132c3c5099e002411980c904d6395c25c851e8467025c028838f110e08ca03ec6a100fa07aa080c00900a206240808009078a133c097835f0d4209946958051031213640968f8700463b5407982a9003a00a40668ebd054e06fc19782e309ee15c40b1854e86bf0024028837a825f04bc0f181e504d60aae03682aa825f01440de8029030e03bc0978e4484cb0024028818906be040613281291daa00a406681bd012204021c5c3151ebe0bf47374101825204040794389979e0e0669b815305c5040626783c5060a097c13381010806153c3c085f31ebe1482132c25f04ca01440f5837b9dc606f2182c309060a14821bbc029030e1fe21afc009078a133c028812d1f0e3b5407982a7003a00a406480cd037a3c3c19782f585ea060a1a8c1531a6d0bd61e28ebd05e90cbe38d831b115601f66dc807c85eb13641e28009031203140bf80b502ea39bc177863705ce25b419782f502a7318c0a98cfa865f18dc69b82f588e23d82177c57117bd0b9e31b8ab11a6e0b8e1128a6f14c229c42d98a5e8557032420b8123020604420aacc4f02aa3322154cced189d01c6721835d091e01c43a9429994a22cfc5224095812a2fd212ccbbd1772182c5d1424d9a6634dc23882aa83df014478c81ee846701441c7826b1c86105c090811083df014476a8e9f01ee108c00c8354827f3dcc63140c798c639046aa40a59832390c3a9409586ca3492004c0091b09020e20f835a80eb172428040358b560aa2004cd1d065e303c00480351f6e0dda01ac299065e00d4607404b8e7607d41544035809604fc1198035099e00241d280951c7a08cc02581ef01060f1422184131f723d2403a82e7091612dc7f5854f1a16159c21b8127010b05dc2fa846a806b14947dc8035049a0d941af4083878a133c04a83a51c7a110c0f782590bd6147432084b7043a153c17c85c30c5e15a47f540758da60932025c00900960e2400483a5010a08cc025804f1c92133c04a8e3d1efa0f14683849b010601d403b82e706a20e8c1f4844d0b4e148410e825f05f2058c080858f179e3692041c3c505ea169c1b4851d0c821d4c72a810f05c5012e119832f009614941bd404b80960f142678233010a002404a83a51c7a0bbc7f58e8502c6029417a80571aa20c841b280830bca031a025c085001202541d28e3d078a133c025838105de3faa1c0c163020a113417485c307d2328217ac3c505e90216042800907020e263e284e91a0d0e060428525065e08cc1bdc24d06ca00d41bd424d990e358c69283af00b20c3c126437b9fa60d7a042c08506ef08cc6a8803506ca077c1afcf23193908ce05c800883231b3c71e40e180e6389a042c36907420f14267809905ca38a427c833f067600442b88357096e1b3a004cd851a3a0cbc607832f04aa0dec62e8299078a0cbc2678009193a025c042835d1c5635447248e2919a610fc1af8cf70d7205741bb8742810b0eac01d8e0480133174197836500763f4c35380851252196c76c811300121a2c1fa8191046603840798cd286f7317414c837b1b360e241b28380871301644944381827e35421bdc32f0532317464e8d9b1f3a0dde1048fd31bc10dd6232835a86c7104420b810086bf0e84172844b1c0d04fe35f83690022006c09f432f81760cba1a6c36f0ea50d1e1b78f268687108c3a9432f817e0cba17ac2f5089a0fb47a4432f865e361219acc951b1a33bc0af8cca86673d24135432f98ba0a641978c9d007a01b4733836f0ad61d4c20b84110202369412d8d9a865f0cbc6a84101891e149445581011ed9062e0c58387005d0cc61d78471000e3bba197c29906d601b4783829907421aac1b5806d0ea61e341e2848f099e108c7e581e704c6097c14582e5065705e40c14299860e35ba129c307189507de024837307f607ca0c2c3a104a615e424d834282a307ec66c40c798ea31fc0638c6e82370f9c20240c7807e061414c8151018e07da001c11b000e000c70641fd9a1607f2194c09501890c9e05f8c52864b07ec07d80291f4903660ef8f170bca198c06c807e81bb0374199431f8e7639ba183c22f1b0909361268f16860702ec64a42ef98ee0bba17ac44d090e0fc401742ef9efa11342a384a8846f07b411b898d1d150ba606680cb08990b9e43b851e820b058c08285ce85cb0264730814085c7121c137c02f035f0fc406a415b833206bc0ad425798aa09bc62c422f84ae08bc1518c0e84f704b413d42c386e6100445782c310e206b40ec42d5854216b2151c25700be0ea4002825c80bf0a8c02f8da085a704c413d42c3880204c4079405f8272017a15fcf7519a50ad6812824502523d52155ca9f15090a8e6a882a31f12095a151c4c31d02095a14ec1fb04dd09fe69d85f1200d09ee2008e9c84f317041704277802a2cda13ac4d11e8109c61d0893a84df14947484239869a147a07cc6550d22373a02fc05f047203e412ec0bb193903e668e80f9181d08be1d483631ff9017e11c822f1846347405d805f17a508e612b8d1d0d4e08e4329425b88e23afa12cc4cf1229095e1178c5c84030c64100425581560312126c66504163ec2117c22f017e0d8c607422f845e0ea41eb86e10473197c6f340818c9602020fbc63f06f607da0a8c151018e))) (q (ReplayFast.packedGroup 6 0x13dc0d7813c801f00341e28009001e149427684eb002e20fc0b18013004a06ea007c009056e003a052c4cf0b8616f4367804b01a5003e1e284cf001a01bc0048189018a01cc14688bb001e2a4405283a109ee005c77d85730f3208c441f859d022d08c600481890b7a153c118835d0736092620883f5086d08c6004814583120d8c3a940a5818a00341e284cf014a1b6c05681178a42038e05a8182814b025c1e28163099e20040048189051a22ec007808718120412043c5c30a9e020e1f683e9086d003e0b48e25028e11242d086ed04ed0036006800900de0294041800f00da011c043819b01220e643a980df821200ba041c06f014a3bec0418525078a133c06f817f01c60a0c45b82c5063a3d7c2a38ea704ce0bf4080c1010a45037e052800d00120aec142809103c6033e0a28182814b020c292800d00da002403780bb019e2a44052830d02fe0aec048885109821d4c08480df022e04f465982990661045e3e087d481bf077412440a580de033c548800d0012020c29283c5001e079404881e31e4e144c0c1883b014a037c0bb8d3703823e4a067c00d017600240418525078a01bc00781dd03ca02440f18f270a2a144c0a280cf061a1c6c17b8ea70492045c0e0837b189e05546ee41c983922aa45b882bd16fd045e08b8edf02aa08c444786e707b20eac1d78ca4822f34ac69982310756045a124cd37046204fc1c0414582d60292067c047019e36dc7c681be819f026403684ef027a38f40a280cf06163c3a007c06d0012011c0074083801213ec006806d008e020c00680bb001213ec03684cf09f20e0c1c3806f0552092415dc009001a0ade023806d001d0aa61e28047099e3c7c15482771e1e0c141c8814a85530f140a4814d071e212c18f428d878a0c147494249827a02440848752843f2a1c51e822914b507d639d81f5054d020e0d2800f86de024a006c0c5001a1494041800f02df0a0c0bf8f5f0e85003e0378efb018a0034004807309b2060c0b4816f152220ec10f809709de003c0d7c1af0331087e5288a45149e16cc5234083818a0034292800900de06241e2802d02fe37b42318743002e087c28a8f5f09de3ce4041828d033215ec3678a911b4a0e8c550402d812e060c0ba817302d22a4441d80df1a6e07047c9802d09de292a006c009018a01cc04b806f099e13e427d8383001a003c1248efb1b4a2ac454881691c4a0b140c142499df618dc31680e302fe1cec7f68436844b07045dd41879b0a03c66b183651839003607884cf09f20e841c18009018a01bc0c3817f1bda1d0c13b82091ebe05241468a91156200320c3c0c5030605d40b48a911076061c0d3c1c11539061e1128a6c81e3133c06286f709f600241e280f10d42069c0c3832f10da18da078c009018a01cc078817f06361d0c13b82f883932a3453a82bb14c503c626780c5078a18dc0c180b50a3e12e4073c58d110d037e1128a5f14e20adc530406f825a01ba06bc0c502f63a4a037c0e701ae01bc27583c50a4a20fc0b180090492152c06f84ed03da34dc0a987a480df039c06b806f01e200241218fe11b6e133c28082490a4a01440c482a903060c747d181c885f72d8c5b08b64855300241218235049201440c484cf046620ec2d681c98392153a11ac0cb1bf908ce1e28513068d03c6037800901e2035a097c393066103c60d2882a80df031403980970012035c121805100de03a41c78707046501be07380d7025e36dc71084cf0012149414d8243049201440c480f1086e387406480cd080e224c6f68f9b1cae153c1538183091e3e742d6815d06ba175c11a81c100de0aa452782fb0c2a183c54442fb92aa2912037c06f12da11c41a8406f949e01bc3078a5080df367c1d5806f18c508d6525812312da0f6c1d58234825f01cc04b852505360024121824903120f1426784ef001e066406480cd01d2395c2a784371f3a169c768852282072d0c59782bb1669035e0048051020604a47c384cf0046039c76a8029037e13bc400810d09da03cc1df81dd025e01b429280d7078a063426c80911e4e1d4c28a85130842093418682fb07a50f361e68aa087a701e41c983cb079a288c53389bb1532158c5f043cd8db22ae455a43cb84620e0634c86550142318a126c381061605dc12643bf9056040a097c009025e040a1d1cd8506f711c46cd4375878a144c7fb835a837b0f14289837482070024028810311260dea081c10300120144073852506ee06f46f680c502431d0c10c81210305040e08181730189040e004810300a2039c29283a9054e0ec40df81bd09de13b46f682e3118a04b420180f285c7002408183a90a4a0f1426c8381018a025c0ba802d049b0e8c126812308e225b2126c2e304990ec60148f0a8753014404c80cb071e3dc21d1cb4d174e2efc3038ba4849b093469543319a5634cc69b8c810662337a1c8c2a50095061e130818700fa06f217ccd271cad00360068d36810701cc0418fa0801b33fc60e8d6318da00dc006410b8c82087429041019da210da073c3c5099e00240c481010492042c1828391019a039c2a785f30a420be40c1439398ba2a5c696439180120404267839100da01441c9882a8737317404e8d508727066c0d2802f070e13f21c8c10b099e0d7e1e283051d260312085c0090202133c1af810b1055048e1548d2a8217) (q (ReplayFast.packedGroup 6 0xb7414b80c5018e01c4069809500f6292a069c1690291031e1808e9280fb016c2738525001200340fd83c5099e005c03e828b016a1f741fe40b591261a840f58db903a2148a03dc07b04ae33cc66784411b2101ee60a80b50dc6195403d88ff006e311a05ac3d70756367a03dc6550146318a02dc02d07060e1c004800d03f60f1426784fb093a016c11f81a3036a01ec16386110302390c01780b5018e3fbc806854b02fa10dc068c10902fe052a05ac4cf0c8216b408e826a80f7002400681fb09f6016c0da81a3047e122c267802d07420e941c1838700f602d4063c5e70bda3c54721802f01a20fbc19940b5899e003400481fb07060e941d0802d09f6122c02d823f00f602963ee82dc80f70f1432085210c660a6c5e7807b1a620b7417f826b1e3e154204ec0c7012b34c42a8405b801200340fd83c5099e016c02582e080f718bc03d405b801200340fd805b099e01f41898317063202543ee82de812b0f14320851d04d6390c04a834f024e05fc0884095878a014203ec00d001207ec170407b979e01f2037cbbd1776181c5d140519c8639c4135402d8012003412281fb00a20b7c17082f7005a139c0f88fa50d420a2c726402d805a01460068009048a07ec1e284f103dd00b61e284cf001a002412281fb05c2012c028401f8a323e5c4b4400d801a38fc004400f80da0dbc21e875307ce330a006c00f026a007c007806d0012011c006849d093e06241b787530822330c1b18f8a80470494036804701261d4c0ce810f1e1d007e0078009001a008c00f800f0012003424e8189005a149427484e709ca034c05d84c11cce04bc14c810302460dec0a9402d803e0f140078009099e18441558f0f1055007e00f800f00120034011c1ad1055007e0078009001a127400f852509d2139c27281150b1e002415583c5022a25e4135818901a6149426c8129004608cc71e836f021a3c9c28a824c803f00340078009003e25e408a800905560f14267826b060a04a40c1401f801206a4415400f8012003424e8189001e139c00f80d3152200b445b852500f600240c4849d09ce034c27284e9018a05fc039819902b6086c1ba82a7053234dc0e08aa0805b007c006800f09ce002424e802d049e068c0da8263018a025c039826f033100b600f800d001e139429283c5018a01bc016401f801e149404a800d09d200246f6801e80a3016c00c401f818a06040b7805b1da9006602880f700323b542478df1036e007c1a14095801a003c273852500120f1426780c5012e01cc0cc815b012a00a406680c905d2169c04e8243053603ac0748e5702010276004800d001e139c0628199012a062424e80d3021a1394274852500b6224c47682e3024102560628073012e01440c783971daa035c1bb40878836044203ecd8b01e2031a02dc0151d61012e449828b00f9003e04e8009001a1274062809700e602d4025800f1df6093c72d818f04c6042406a83eb086d003e05a8009001a0274062804b1522133c1e281f5012e12740c4800f0302016c27881c5039602b40b180870209016e004849d1c720a6402d8d37201a2ac202dc17f0e86086403983c50d9622ac699841706b6146c02d400f816a0024006809d018a012c54884cf078a07d41468097093e062426c8b2b012a2924604800f09e207140b181051e2a10447a48127010e039c0c1400f818a30240d380c5001e0b9c0c1858d084a3d24443404b812e0f14267849d03121b3c0b48e25038a3c7c0a4873b0096005401480ef1df622dc5e7862f014a2932077c1b705220a2c5e7862f014a088c69b40b5899e0314146800900e602741e2805104ca04b413182431f0e03bc07983b103ea03340db828b16560bd4695409d899e0f140048189001a127427a84d901a607d427981b303620684062809700e60a340cc815b005e0fc422685a7013a042406a8263016a163c18e8388816b2a44319805b1b35027606284cf078a003427a81990012068404b81b300e600bc1f88189093a127c069815b089a169c29080b50a3a190414681f509e606c40d48265025a08441fa8ebd052a0c6c09f815503920d3c0a2835100b6357404e8c6682ab061c0a2c393156104fe69b81c1044a3fd45dc40d381320642067c1551a55029609f8d368097012c2d482a50c8209aa006c00d026a0034037c0c501ae05ec3a18219024d003e1e280c502f601cc3a186330c6e146c214835a801b003403783c50012003c052852509da13ac4d380cf008e07940488795037e00940d740cf89d614941e280c51bda025c0cc818302ea05a408240a5801e00341e28009014a034c0f28091028a033c1c5831c819f002403781e503c608c40678a9084930afc62e4231801201bc0f2879500da133c11884fd1d0a0e1c1548dfb1656399c198423180121d4c037823102121f3409e423191ca13dc1e28099035f058c685843c828b01b40488753078a3c9c00481e5099e0a3476140d3801a003c05288e500de0f1400484cf018a224c3508ded00e622ec0a28a9101a601f41428b2b1a6e2a1c557860b18123a2455941459bda05a40c14117950e29fc1598a6c812b025469540a5801e0294048800900da0512052c00d0b7a170c1e284cf001e01bc0048189018a224c35080731176029454880d3097e153c03e828505162cac695809507360a4412440d3812e) (ReplayFast.packedGroup 6 0x366464c8c590ee23532016ce3f009a01a4062808d0192118c0048e0f00da016c7a9830d030204fc01681dd05161c6c06382671e4e0d546d884830a9a151427c8ed10706101411a809502a60f2a046c0d7018a0024026806911a213ec2318de3068d016e14d900d0a8a127427d80c901c6118c6f684bd1dee016a034c04d001201a411080c501ce00b40f181e5034a032400480e3008e383c26c8091011a3c9c6d8854d0a8a15242fb804b1f16101446582ad0499039e03480d781ae0312071c0d7019200b4462836f0a8a36c479340d7808e06a401240d38bfa17dc12f85430b1d004e00981b881930dfc7e140698012234427d8497018a00b46d8834680b70d6c2128356809b013471f80c501a60c4c0c080d71e1e01a402d8d7f0546362a034c0c901f5016e069831303f638fc02680c501ae3c3c0048221008e13ec0ce8069093a40340048f5300b5035e069831703f638fc02680c5062601ac0048f5309f612748068f251c72136408f82211bfe09ac78f80d700b7002426c8ab100e2016c02f82fb1922084c6c440d383f638fc02680c5001213ec24e84d901a6097c2c780d7059a2f3a069ce3f009a031400484d90bfa034c5e780d79aea017c6c540d383f613ec24e858f05120b82026ce3f01a60c4c18b8e4303f62344062836f00960d5c0e9804c81a707ec27d80d3035a0b82069c02d018900567dc8c1a801b005400640d182620b0a063c28b03f100ae1b9802a816b125c13a40a987561142052cd6d19d2001c645404d8302013204ec5450a92173a04ac3930799021e18a831b026a3b4a03ec135087501c6624814f198901360238ed301260a0c4a6401b8b4e153c1f683e9087100361f7800c802710ac37d400f86ba06e444f4009860e00246b7400d821e1072004c009001a004c00781fb1fc20f1402681e500360c4c025401b801206240068013078a01b40078071056a07ec14e8e0f06de04d421e8f270ea60f9c00d84050a26172459d8da480eb0a7c0b5814a80e3004c004804d03ca00340fd800f053a0a6c71182e0809b0024009802d808e0096036836f1c3d003e004800d078a004c012800f00120f14189802d03c6012e1b78050805b0c4c004804706de007e036848f024a024a007c009001a07ec00f8485002612741e280250b1e01b40238e0f03f606241b781351f16003c3a9824504f2029a012c04703ca265c011c1e5047e0c5c0998294803f0024009800d003e01b42788383078a133c1b7848f00a21d4c2088f150be60b5200fc0130012097c130838706de008a00dc4fb0b924052009c013001200340fd8189099e007c01284fd0a0217242e0854f078a106422184691002119c00d81bc804b002471f801f002600240ad80c4803f0e940098383003e03146da85191f39007e004800d003e0e94009838303f606241e284fb0b9217042a7841908d205d4062401f801200340098383078a007c2fa85f11e2a10647a4846902e209ac18b800d0012004c00f85f50be23c5420c8f49078a0e0c234817104d608fc75d84f103f63e0200fc4e707060f1426786411fce14846da884a80330f147994013801238fc0098009001a07ec0168485078a133c00f85010b820b447f78019002d007e004800d002607ec016848503120f14267849d201a007c2e0804d09ca0b447f78611009606dc320851d0a9e042c01280a903320fa40938436803f0024006802d002607ec74580c5078a0c4c18b817f0e86145472b841707b9006614580b4802700b400f8009001a07ec24283c5099e004c27e85010b92170403d8075089a0fb47a480831be205444a8835b1c7e14547b180c48027002400681fb005a121400f80130916127c03e80870b82013422683f10b0601c41228018810f002471f8009001a07ec016801f002601f4242849f09160314038824505b216ac06382ae80fb00b403ac4cf10020664194401f801200340fd8189099e026471e844908961b3c78a80748027002400681fb005a12141e284cf003e13f428085c90b8201ec0098e3d089a0fb47a480831be225441ad8e3f0a2a03140bd87428027004c01288430376224c744401f801200340fd802d099e007c2e084e5046e3c5471e83f100fa01cc146818f055e0b5a03ec009009a160c062401f805a002400681fb090a3a2c03e8e3d093a021c00f8b3b0536163c16c825f0b560aba043c0091c7e031203ec013004a07341494071830e0272016c009001a07ec1e284cf005a170427884eb0b8e01c41688fef002e190414581ea80e3003401685c709d60e94267807106be3a2203dc29b118a005a038c00d005a17241e284cf09d617040048189074a153c29084f1070607ec03d80b51c362544208835507e610b4038407b805a13c4004800d078a133c275864102a237c41d2852100e3038c062405b80b63d3c627405b812a11c42a8882102c900b60168383070e002400681fb03120f1402d84e700fa091c11f8071058e021c28c851305fa01ec1ee8e43033606ac068802e810f133c02d8009001a01f403882c7047e091c27383a5070607ec0c483c5016a16b470d89510a9e0604062817f0e86021c72b407180b61494006800903f60294038407b878a25446ff835b082e104413585f30a9d01c6004800d03f6016c292807d0536133c1e2823f016a2cec2738e1b005a0e841d2838309b2)))) (q (q (ReplayFast.packedGroup 6 0x5e6d28d8500a2366c6c28017010502363538e7f196d020e1b48c5d03d23f545808207063207a47ea8833018a3e84257808d181e00cc0548da2802f005c028c22f1add005e062805506d20f1c0398fa1002e0e0c0538051025a1004237885d1bca02dc07981b10105029e7d08ef9014e02b200bc09706d2015419f833d0942005a056c417078e02b407081d7115602d42c6886d1df6395c09d40b58c6e03b431a40ad95222432053cef9082e10447d083c70632029c06a816901c23b2403a81371b85029e77c84111f4201cc04b838f1dae027425e4051878a0da448b8401025a123c1c2843d0dee1634028409d8b7e3db204ac3b900f502367b68ef91c5610442df408b80de3252044c5470949020e5808b2904522ce202ec37300ba184a03dc07b189d005e1e380731df23e8475e84230902005c07f407b800a3242037c3b90009017602486ab06820dfc5ee88fa80530a1c0728092801b00a4006404d994a006e1d78004802f058c31685a50036050200ac013002a176c1db8601001201041d0805d0c02002400b8d2b061e01ea00bc1fb0099005603e801380121804238808b0bb6004c00480b9017e005c0f4801480270024020847100de1804402822f011617642ed80830bba027400980bb002e0eac0448c60802718040098bb900b605fc0c084631bda2bbc50584bd163a03f41408bb7038e371c25a40838c021704041801303ee397c138408385622ee402d82d1059605fc0c08a9d17062e5c5778a0b01b609cc2ac823a8027004c4728015802a2c72037c471008200241d086011776022c03786030bae05fc5dc808305724034212849b0675022e300808a80df18040374089845e0f643718655013e39fc01d8cbb1c923442037c08900dd022e5de8f53100a02260698f60808732ac0038cfc8083010c6c680410086022405c8c64811300240218d4f007a027c32d8655111e1bf43718da9075a1334106819f123d01ee106808b1e960222026c04d1a29010e021807b008202e46274089975e118c1068f5d16dd010e044804280f7010c300800908e201ec7a5820d16bd0226266820d01f21c7203dc04308e2176c5de405d9fae2d22021c07d008200241d58471008611c41d5805d017231aa02eceb707b1010e05c8c4507b21b8c32a869301762ffa020c0890082180400b8d170012363c0218c51017e03d46034043811201040048d8f19261dc46a340418112017402185db041a1804004807b1a560c3c0458f4b00822eba045cb6f1ea62d6a03dc601001238fc0ff8e83017e0b345b78c051a2a1ed40ef8227164d010e02e80890c0200246a580171a32002464b83b9008634ac18780bf181601640ef822a8087010c0048c9707720c8474180bf199a302c02c80d880bb022404585db076e01ec046804d841a1334026805c811b1804046801718f5023600b8771186101ee04583b70bb602243008c83002e01ec682408b80fa02260448c9b0012180400b808b011236746a780bf011a3bd41b28c0c811b1b8c37086910cbe31cc02e8bf0811302342ed84710116180400b8009011202541d5847107b21b8c3738691111e029c1878f1c814f017463c4095874a07fc7eb8bbc811b022c3008017001232ac6908d53017e023460940918dc2197c371865504261cf2045c009011602446ce8c9b0ee2316a048c47107560254048865d18410256300801718fa0246300801701160244044c3ab08e2084c1ec86e70dfa0222048c3ab08e2002469080910cba3092048c00918d6010c12d408d88e20d9402c81d48117180400b8009012a356c1ec86e30caa022c61f86a71a11022e04a80091aa6356c1ec86e70dfa00241d98089899a266a03ec0091b2901ee266821717e6013634a850c805b00ac80640179c7e005c062802d011201ec03e800904421d2402688cb1bf61c047e88b5680fb04a403e407b805a031400b807b10d2022409c8135009a162c1b7843c80f700b406280170112172409c8135011a0dbc03d4089808e239400980250099020e5de8aef08ba2eca02dc25900b618543068bcc80b709645d786091755005e062802d0012016c32c817f0302005c23b80ad010607f432c88050b4203241bd83931539020e0c0807d8b921704122832503c203ec079849f092e024406680a7118d005e02d8181005a031400b8869015a038c04881b901cd005e02d802d030203142e483171c46005c04881b900f710f408d807c802f07ec02d802d0f32005c18b8e230105016e0168009100a031405a8129018e01ec02d81e3012202240b68dfb04b205640e0837b0116048c08b405b89b220ac02d407b8ace173c0f685a10ace0024472882b079e01ea063c5c1018e0c9205ac0c5005a02d409c813501ae21a4071809101cf162c21e40e3808e1364012805a81af00240168805016a07ec0ac4083818a011c0048025079e00b42e0813503da07140418f14816b00b42b380c5008e0024472802503da0f3c05a85cf0b4201ee0b181c509ee01ea05ac29b00120314023802d11ca388c130813b016a159c01283cf03da097c13181350b8205442a781c508920caa064c17f0296048c7d340c7848a3b5407983eb1e2902562388d4e80d335ac0348d4a811b35fc1178c5919320bc46a6406998ae0bc464b402d9c7e031401684d900b735bc02f8d84809b002426c8d7f00be) (q (ReplayFast.packedGroup 6 0xb6c0d282dc800f01b41b78753082e123c4558411078a0d5c2b585bf004216242c6854f0096079c150882b0cf20b6a001c015005a001c00b80090006383c05d80bf0092399c01280131b3a0774632803b0426326a01dcde11a35005600b80070006399c00a402d802e001c0018e670081005e0288303000e005c09c8007017e314c03e8d690e66198432a86a71a29005600a8d8c802f02fc00b822f0176322c00b822f000e0024624822f000235ca015c22f1ae6343c011cf6f06ba015a00bc0bb192a02fc6278007017e02ec0008016800f000c6c2804d0046001c05d8c9f009200940ee8e6700d20ebc04840239b0a029c003c0bf009a02ec003803b0092000c300822f005a011416980230056016c4628024804708bc05d805b00462d143078b408047012401281e300da008c1b9813503522a2c1bf8387070610ec025813d00ea042202dc061010501162d880bb00b6006c61a402d800e08bc0268373017604d401d80030c0201ec169805f008a00ac2e585a10b4623947e5802d0b1e2394130825f03b208740a68071043d01161b981350089017e05d860100d60dcc5d88135142e0ac4117832d00f22f2c02f8bc7168e06340d88643171101ee001860112c9017e1b38530808b180421e83ff0b9616740228158800f02ec64880071cce017a035c02d175a00ac462858f164a098412f8229043a2db201dc0bf18ba01346c28003007601ac733805d1a3632dc01c8bc080d708bc687403b817604d401d8bc100d63f2c73381dd169e326a035c22f01760182026c0bf0099016e2d88c7e809b013402d800300d6011c03d822f1a7e399c0128d59017607741d58471191202461ec86e7111e3cba035c04d00b6000c03d8c431a1a08bc69f8e6700d6356203dc04d18d2016c026800303b6029c733803d1d7e01a62388da6809b01a40268c4080d301a412e406b80762f02034c01b00b5013602683a700b6000c0348e6718ca11c40564069809a0e9c02d8e8d045e3bac60f404d80b60e9c001803d1782018c733804c80c708bc030405b817e0c0c6c9805b189e399c0378d8c80bf02546c1405b8156001a022cecb00b5000e05f8d8500060114004805f00c6012411780bb026a399c09c8373189a323c6c080571a25018e05d8e67045e00246c08c4d1a861dc4647405f8006011402f83730742012419f849503e634ec2f485bd0c5a18cc210817f08d5017e0018e671b0a017c041405784261a9c6f0865303ba197c04980571ba5017e6c28045001202ec02f8063045e322a031cee1012208bc6b9405f9b0a08bc02280090176017c0008c8c808b361400180450006399c6c2822f1896361411780031cce02ec4ac80a880c3006c645405f85923502022c22f1f1d010e1aa8f2901bd005e0048068800f361c6b28c91076a01ea001c0bf0005000610983bb099a03e438f86610001000e0058135000602ec09c801718da00246cb822f1afe3f2c0ee8dab000e348a00bc0bb0012010c1298009079e0e846588017045e0b3c03880a1014a194a021c373026a01240f98271093612540fb813907423f2c036885d06b23c9c210838d0a9e16f427f82010c6d005e00483cf074232c41678334800f1e146514003800631b400580bb0012358c6d587711959000e62e800b000600240038d850176000c0058d510012005c6d18d9b007a0d141d682490146337432d8653111e1bf432f8c9d1ba639ac109806300c2058422c8f350a1e1434358847f0e2212ca00bc82b1196077400b804312da377c6524043807a0e4c05186530cbe33dc71d8c9c802f00f467c80a30ca6010c6d440078632171c31b86330b1216346f48045063204d44158f1b0176232c0f388470305000e005800309b2017c6b740038016365c00181350012001c18c85c7002e18cc2c4858d1bd2011616d82dd03f60942003c0031a8a002406780bb18a635a475a86530cbe32443998d888007363404c81350176011400480030632171c78d81830c6621542ff830900d615242698c7702f213e413481070315000e0918007187634e467080031905001e0918c9118a63ad4329865f000e339c3998cf0813304d44528741019601147c38099001202c40bf81671bea0a24215806b04d6024c0e7802e81632294065814712463b2401a409d80da0d32029c369122e014c096827b080222cc1bf8341087a00745ee8356801b04a41b98401115e209c0068434803f3c3c00f408b86ca3bc2005c00b1b4100060008dd28017002c6a883a71b0a022c05f8c0f193a0d94775408b98ba02c40458d9b07560e9c04e40b1801630f4058808b1b360eac00580bb000a3212058cfb300163542045c00b1b3635241d3808b18a5029e1178d7a802f18d46fa83090305002e6d08d8500a2002c00b8d851b360da44d1848b0756373438a8ddb193a1f641058e68802f02e4005cd9b1b0a005c00580a7010708bc624400b8106002c1018b4080170124012813506d6029c1d58c630016097c18d828f0b1a104421e86370c6a37d42b582ee8107029c04180bb015b1de46104083809200940f283ab18c6002e05d8c21009200940ee808318c2131c0588213001608b4059869908a60df2054c00519150176200805c814f02ec1d5809d800a3272041c37300da0f142b587530032104418a85ed013a3db446c82050b3e2d2418284591585) (ReplayFast.packedGroup 6 0x35bc011804b00360d7400483c1099e3b1a01ac02301860022011c0231a7a012c011802d807600b45fe803305d900b6175804a8047012c006803b006e008c1788d7a804735bc1e0809b1d8a194c32f86d7006a39cc01f802d1666116c011403f82ba0d741b083e3182e0e0c0af892317d100de025809b04a900c68018692803b0db47838011003a04b4209843b19ea2092006cd51006e00c40068009073e005c00d8f7f06ba00241e08017099e3b1c6634037806200340228008806300c401f800d00120e7c00b801b1efe0d746b780090782005c2678c71006e194c36680dd1d6900fe0068049001100de00483c1002e133c0264031801a00c400b8009073e030c7bf8042806300340188008801b00346a840358792010401a8395007d00366d08cd300960014009800d006e0164027836d08263c1c24780851c86049c04f828f0c9a10ec32d86571e620a24345864f1dee011a027c2eb1add00160028d9a809b3efc040400587720014025c0130093030462e4047806e3eac7dc8d1d032e0cda022c0c11855010e1788c0280830f041a4835d006900fe1ae8c708077030c001403587823d441c1838500ca0ed432f86d71ce62f540ae82090471003660780c3001900c606180c117a50036001800c805f004400e88591c8500b61da83230d661314638402b80de2fe2014c06f182d00965e882eb1801008e6bb82eb18c900860658149006a11da00fc1b91b41006e0ab8008802f149c004401582c6172a005c00b1b25004e0058d84801f002c6a4400d980a002e00583d10005002e60780171aa2014400783d1018a002c00b800d003600cc3498e050cb619541bc88790dc61374033848b002a01540094015806638141d58fb91a3a37841048f9d1b35002e006801b0d26196c43c8033002a0d747d08ef9078e01cc005848f0ed2105c6cd8e031b9a2f042d7848b1b4a11bc4558ebd0041002e006801b006613641e8852f0ed2002c5e08d9a8037003c62e401586ba003c00684d907a23ee40f48fa1078e01cc00f82030a5e005428a8513160a141424786010e86038457d80b705e605cc4438a2f15fe09b41c982b106221b043b28fdb1d422bf42c882ae801f005c6a880b9001e0854006400f8172003c02c8c9c801f02e41ae89a30916327400683af0fb10036117800d180608bc0068d7b045e00341e880091afa003c71f801a801f0f44004822f001a35f4007802303720d74117800d18960eb47cf402387a20024117800d1afa006e07a8d1c801f003400b822f07a230e400d8d03001235041d6800f1ff9006e1e88009045e03d46a0400d981e368400d8fc5001a0f4400d8025001208847dc81e906d2268c0118b0d09d22bea012c00d0ed9008e105802c801b00346d0401f84063ee40f48b00801b006c1e88009003e013c006401f80360f44004801f00aa003200fc01f07a2002400d8369001a3e8401884af1c16368c07a8022801b0da477c84111c920e8403983c7012e003419f40238a1630ca00fc7690037005c00d801f1c7e357a00fc3d1018a005c6af801707a200246b0801700460eb41ae8fa1003e3102011c017075a3e7c620401f895e00cc285401b802e357c00b83d10012347407a8d60802f303c00b83af0115005e1e883a719390036006804280270da419f4007800e004a006c3a109360032009c36907861afc2098353002201dc6f184bd067e15241c1872108ce05dc2fc8f6b024e230a006ce3105c9001e1b4848f078a104c1a98085096e049c13f864c8007004c003802b06d601b4006801b0006005418c8049004a005c00485c71c1e3f34138802909d2217400f82d8802f000c00a801b005e14ba006c00d0027399c003cd85045e001c05f8c48801b006c0158373001a392c02940078006005400d80070a5e171c01583a106320124009806d06d6383c01140139b0a000c003852f005604e405d8049026a005a003c0070006005400d801301763614004822f017e011a003c01b0006005400380bb1b0a0024020402f8026001a011cfcd1c9200a43c684e9092a399c01282d91b62007e6f489431eed006e05d802b06e601240018015007602fc0128e6703ba361400d8009027209c472481f3030a122c27484e510ba3ddc210801f004630dc6178c27007e064a011c3730092011402586990d0e30cc0ca8c28803f04d400f8d011a5e008c63f401f808a012c34c86550119006e6c2802b0076000c00a852f003602fc62e401b86e6123c04e84171156013400f8d35003631fa00fc049004a079404e841706e6007c1e288fb026a123c4558411017e01b4068820500ae21c4355843d011e067424c83870c4a00bc59882a50211015e1ff8421049e008408c8b2a809b0f1447d8373091e02fc0248025026a0174103824b03ce163421e802107fe16bc08c8b2b126e08f2022c6311bd22cc201dc04d008a00ea026c327008b00ac09a80491b0a01140048139002f08bc00b404b861a226c043404780b635c2022cd850083018c053403b817e020a016c20d1955007e023801e805702fc05d802b187a321401680011aa500b66c2802b190a0ebc61e8009000a357a015cc5d005632743b88da2805736140048c9d007a3ffc6d0401386320f14023836f0ad602740128f270822105c0098f0e802f00ac64540158a6a002429940138b7e00842c4854f0542))) (q (ReplayFast.packedGroup 4 0x240e18b031ade136c21f83b50d6500361ce83710036385c55b843d091602242b481430011002e001801306e20e744c4848b000a128402a899507f6050c0258e170013334c0a78882800b004c00183c101820dc4002801b0406030c0f4804b073a009c004805900661a4c32986570c9e3f5403f880f101a044c00583fb07fe13540a0843f09963de46cd400b86e2265455b843d086a004404485690b1e2f7413183bd083900260618028800b000c00983711312122c02580c30052132c6e04003801a0024001840f002e0012001c0031aae002c025800f000604ac671400b801e003400280090096000c096800b114a1a4c329865f1aae02bc0ae8020801f0014004836d0036012c061800300562ff2002c00f000700340048005081e000c00bc36d003a3ebc1a98445080612dc2a740058012000c002836d00363682005c12d114a0f141b6801904c60ea424780c3005e0c5c12080f303d23af414a40038096026c0018fb28013002c69e804b0016002400b802c801735bc004800b002e030c6d0804b0a0a09f4011400b8012005c02585050006227c0058023876a00f4190809f1db218ec16086530ac2123410786d716660d2c1f28dad06721c3c45f86b30b2e1502004c0371a7a008c00483c1099e012c01a803700360d740188bf6806f) (q (ReplayFast.packedGroup 2 0x46d18009000e0014009800306e2006c0618d1f1faa2d3a004c01300060dc400280c10036317a003c0050026000c1b8801e800b012c0098003078203041b8800b0036080c00280c303d20e741f18007004e385c7ea8cd3101a203c01c8e7f0ca6195c327802500b201fc089800d07f60ffc0a184d5002a) (ReplayFast.packedGroup 0 0x4c05e8c9d00020304009400198ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23597 : (runProg 6 (evenMask 217) (s23597,get4 s23597 0) p23597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h24 h38 h46 h52 h56 h72 h78 h80 h85 h108 h110 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6657 u46 46) u52 52) u110 110) u116 116)
  have u89 := (R (R (R (R Z6658 u46 46) u52 52) u110 110) u116 116)
  have u59 := (R (R (R (R Z6659 u46 46) u52 52) u110 110) u116 116)
  have u123 := (R (R (R (R Z6660 u46 46) u52 52) u110 110) u116 116)
  have u21 := (R (R (R (R (R Z7619 u46 46) u52 52) u85 85) u110 110) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23597 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4242,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5013,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u108 Z2158 108),(R (R Z6850 u46 46) u110 110),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3264⟩,⟨⟨(R Z163 u8 8),Z4400,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z1404 27),(R Z5135 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2516 121),(R (R Z7124 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3462⟩,⟨⟨(R u27 Z531 27),Z4548,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1591 91),(R (R Z5323 u22 22) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2804,(R (R Z7516 u46 46) u110 110),Z2804,Z2804⟩,Z3759⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4686,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1890 101),Z5630,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z3074 u52 52) u59 59),Z7796,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4278,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5065 u78 78),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2252 108),(R (R Z6895 u46 46) u110 110),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3297⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4442 u112 112),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1477,(R (R Z5176 u78 78) u112 112),Z1477,Z1477⟩,⟨Z2587,(R (R Z7161 u46 46) u110 110),Z2587,Z2587⟩,Z3563⟩,⟨⟨(R u80 Z592 80),Z4584,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5406,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2856,(R (R Z7555 u46 46) u110 110),Z2856,Z2856⟩,Z3824⟩,⟨⟨Z916,(R Z4720 u56 56),Z916,Z916⟩,⟨(R u101 Z1937 101),Z5705,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z3137 121),(R (R (R (R Z7837 u46 46) u52 52) u110 110) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4312,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1345,(R Z5086 u78 78),Z1345,Z1345⟩,⟨(R u37 Z2291 37),(R (R Z6997 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3326⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4476,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1513,Z5205,Z1513,Z1513⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7251 u46 46) u110 110),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3614⟩,⟨⟨(R Z640 u5 5),Z4620,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1762,(R (R (R Z5490 u22 22) u56 56) u112 112),Z1762,Z1762⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7739,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,Z3874⟩,⟨⟨Z935,(R Z4918 u78 78),Z935,Z935⟩,⟨(R u101 Z1987 101),(R Z5851 u112 112),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z3193,(R (R Z4162 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4358 u22 22),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1380 91),(R Z5116 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2420,(R (R Z7025 u46 46) u110 110),Z2420,Z2420⟩,Z3384⟩,⟨⟨Z475,Z4514,Z475,Z475⟩,⟨(R Z1552 u78 78),Z5255,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7354,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3689⟩,⟨⟨Z744,(R Z4654 u112 112),Z744,Z744⟩,⟨Z1822,(R Z5569 u112 112),Z1822,Z1822⟩,⟨(R u57 Z2954 57),(R (R Z7764 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4058⟩,⟨⟨(R Z1013 u52 52),(R Z4945 u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u72 Z2056 72),(R (R Z6760 u52 52) u116 116),(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R Z3233 u59 59),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4250,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1148,(R Z5037 u112 112),Z1148,Z1148⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6859 u52 52) u116 116),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3270⟩,⟨⟨(R u72 Z173 72),Z4412,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z1424 91),(R Z5146 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2537,Z7134,Z2537,Z2537⟩,Z3491⟩,⟨⟨(R u91 Z554 91),Z4556,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1598 91),Z5328,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2827 u56 56),Z7526,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3764⟩,⟨⟨(R u65 Z866 65),(R Z4694 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1894 101),(R Z5648 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u108 Z3090 108),(R (R Z7806 u46 46) u110 110),(R u108 Z3090 108),(R u108 Z3090 108)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4288 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1206 24),(R Z5070 u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2259 108),(R (R Z6911 u46 46) u110 110),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3305⟩,⟨⟨(R Z298 u78 78),Z4452,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5181 u78 78),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R Z2591 u116 116),(R (R Z7167 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3569⟩,⟨⟨(R u80 Z602 80),(R Z4594 u112 112),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5427 u22 22) u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2893,(R (R Z7701 u52 52) u116 116),Z2893,Z2893⟩,Z3835⟩,⟨⟨Z922,Z4728,Z922,Z922⟩,⟨(R u37 Z1959 37),(R Z5737 u112 112),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z3144 121),(R (R Z7844 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩,(R Z4134 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4324 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1353,(R (R Z5092 u22 22) u78 78),Z1353,Z1353⟩,⟨(R u101 Z2320 101),(R (R Z7003 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3341⟩,⟨⟨(R u65 Z434 65),(R Z4488 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1528,Z5235,Z1528,Z1528⟩,⟨(R u37 Z2708 37),(R (R Z7266 u46 46) u110 110),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3619⟩,⟨⟨(R Z666 u78 78),Z4628,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1787,(R (R Z5505 u22 22) u56 56),Z1787,Z1787⟩,⟨(R u121 Z2939 121),(R (R Z7744 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3880⟩,⟨⟨(R u27 Z951 27),Z4924,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1998 101),Z5866,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z3202,(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4366 u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1390 91),(R Z5121 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2430 u112 112),(R (R Z7031 u52 52) u116 116),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3432⟩,⟨⟨Z495,Z4522,Z495,Z495⟩,⟨(R u27 Z1560 27),Z5290,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2792,(R (R Z7364 u46 46) u110 110),Z2792,Z2792⟩,Z3696⟩,⟨⟨(R u80 Z752 80),(R Z4662 u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u108 Z1846 108),Z5578,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2974 121),(R (R Z7772 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4070⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z4979,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u121 Z2096 121),(R (R Z6775 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3240,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4256 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1155 24),Z5045,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u108 Z2198 108),(R (R Z6871 u46 46) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3277⟩,⟨⟨(R u72 Z186 72),Z4424,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1429 91),(R (R Z5165 u78 78) u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2560,(R (R Z7146 u46 46) u110 110),Z2560,Z2560⟩,Z3519⟩,⟨⟨Z560,Z4566,Z560,Z560⟩,⟨(R Z1629 u16 16),Z5340,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2834,Z7537,Z2834,Z2834⟩,Z3789⟩,⟨⟨(R Z904 u22 22),Z4702,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1898 101),Z5674,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z3105,Z7811,Z3105,Z3105⟩,Z4110⟩⟩,⟨⟨⟨Z35,(R Z4298 u56 56),Z35,Z35⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z5074 u78 78),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2269 108),Z6951,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3313 u112 112)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4460,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1500,(R (R Z5188 u56 56) u78 78),Z1500,Z1500⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7184 u52 52) u116 116),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3575⟩,⟨⟨(R u108 Z606 108),Z4604,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1733 u38 38),(R Z5441 u22 22),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2909 u88 88),(R (R Z7722 u46 46) u110 110),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3860⟩,⟨⟨Z927,(R Z4905 u78 78),Z927,Z927⟩,⟨(R u37 Z1969 37),(R Z5784 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3173,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4334 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1357 u89 89),(R (R Z5100 u22 22) u78 78),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2385,Z7011,Z2385,Z2385⟩,Z3359⟩,⟨⟨(R u65 Z447 65),(R Z4498 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1539,(R Z5240 u112 112),Z1539,Z1539⟩,⟨(R u101 Z2732 101),(R (R Z7278 u46 46) u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3635⟩,⟨⟨Z677,Z4638,Z677,Z677⟩,⟨Z1801,Z5516,Z1801,Z1801⟩,⟨Z2946,(R (R (R (R Z7755 u46 46) u52 52) u110 110) u116 116),Z2946,Z2946⟩,Z3886⟩,⟨⟨(R u91 Z967 91),Z4929,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2011,(R (R Z6725 u46 46) u110 110),Z2011,Z2011⟩,(R Z3208 u110 110),(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4374,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1396 27),(R Z5125 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2443,(R (R Z7049 u52 52) u116 116),Z2443,Z2443⟩,Z3439⟩,⟨⟨(R Z507 u78 78),Z4530,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1570 27),Z5298,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2796,Z7375,Z2796,Z2796⟩,Z3718⟩,⟨⟨(R u80 Z757 80),(R Z4670 u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u108 Z1855 108),Z5588,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2978 121),(R (R Z7784 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4078⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4989,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u121 Z2109 121),Z6801,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3251,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4266,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1193,(R Z5057 u78 78),Z1193,Z1193⟩,⟨Z2207,Z6877,Z2207,Z2207⟩,Z3291⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4432,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1455 21),(R (R Z5172 u78 78) u112 112),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2577,Z7151,Z2577,Z2577⟩,Z3546⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4576 u56 56),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u80 Z1648 80),Z5360,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2841,Z7544,Z2841,Z2841⟩,Z3813⟩,⟨⟨Z910,(R Z4712 u56 56),Z910,Z910⟩,⟨(R u101 Z1903 101),Z5693,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z3112 57),Z7817,(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4304,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1329 u25 25),(R Z5082 u78 78),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u108 Z2273 108),Z6992,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3321⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4468,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1506,(R Z5192 u78 78),Z1506,Z1506⟩,⟨Z2639,(R (R Z7211 u52 52) u116 116),Z2639,Z2639⟩,Z3589⟩,⟨⟨Z621,Z4612,Z621,Z621⟩,⟨Z1755,(R (R Z5460 u22 22) u56 56),Z1755,Z1755⟩,⟨(R u57 Z2917 57),Z7733,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3864⟩,⟨⟨Z931,(R Z4913 u78 78),Z931,Z931⟩,⟨(R u37 Z1973 37),(R (R Z5847 u56 56) u112 112),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z3183 u46 46),(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4346 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1372 27),(R Z5110 u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2392,Z7015,Z2392,Z2392⟩,Z3376⟩,⟨⟨Z462,Z4506,Z462,Z462⟩,⟨Z1548,Z5245,Z1548,Z1548⟩,⟨Z2753,Z7319,Z2753,Z2753⟩,Z3658⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4646,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1815,Z5529,Z1815,Z1815⟩,⟨(R u57 Z2950 57),Z7760,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4052 u78 78)⟩,⟨⟨(R u91 Z982 91),Z4934,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6742 u46 46) u110 110),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z3214,(R Z4186 u78 78)⟩⟩,⟨⟨⟨Z141,Z4390,Z141,Z141⟩,⟨(R u27 Z1400 27),(R (R Z5131 u78 78) u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),Z7084,(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩,Z3446⟩,⟨⟨(R Z511 u78 78),(R Z4540 u56 56),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1584 91),Z5310,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2800,(R (R Z7386 u46 46) u110 110),Z2800,Z2800⟩,Z3724⟩,⟨⟨Z776,(R Z4678 u56 56),Z776,Z776⟩,⟨(R u37 Z1880 37),Z5593,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2982 121),Z7789,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4086⟩,⟨⟨Z1138,Z4996,Z1138,Z1138⟩,⟨(R (R Z2140 u44 44) u46 46),Z6843,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R Z3259 u123 123),Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4244,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5014 u112 112),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u108 Z2159 108),(R (R Z6852 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3265⟩,⟨⟨(R Z164 u8 8),Z4402,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1421 91),(R Z5136 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2525 121),Z7129,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3463⟩,⟨⟨(R u91 Z544 91),Z4550,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1592 91),(R Z5325 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2805,Z7522,Z2805,Z2805⟩,Z3760⟩,⟨⟨(R (R u80 (R Z826 u78 78) 80) u112 112),Z4688,(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112)⟩,⟨(R u101 Z1891 101),(R (R Z5634 u56 56) u112 112),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7803 u46 46) u110 110),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4280,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z5066 u78 78) u112 112),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2253 108),(R (R Z6897 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3299⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z4444 u112 112),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1483,(R (R Z5177 u78 78) u112 112),Z1483,Z1483⟩,⟨(R Z2588 u116 116),(R (R Z7162 u46 46) u110 110),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3564⟩,⟨⟨Z593,Z4586,Z593,Z593⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5409,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2858,(R (R Z7556 u46 46) u110 110),Z2858,Z2858⟩,Z3825⟩,⟨⟨Z918,Z4722,Z918,Z918⟩,⟨(R u101 Z1938 101),(R (R Z5734 u56 56) u112 112),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z3138 121),(R (R (R (R Z7838 u46 46) u52 52) u110 110) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩,(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4318 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1347,(R (R Z5089 u22 22) u78 78),Z1347,Z1347⟩,⟨(R u101 Z2313 101),Z6998,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3331⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4478,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1516,(R (R Z5218 u22 22) u56 56),Z1516,Z1516⟩,⟨(R Z2646 u123 123),(R (R Z7253 u52 52) u116 116),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3615⟩,⟨⟨(R Z643 u5 5),(R Z4622 u112 112),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1763,(R (R Z5492 u22 22) u112 112),Z1763,Z1763⟩,⟨(R u121 Z2931 121),Z7740,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3875⟩,⟨⟨Z936,(R Z4919 u78 78),Z936,Z936⟩,⟨(R u101 Z1995 101),(R Z5852 u112 112),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3195,(R (R Z4164 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4360 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1381 91),(R Z5117 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2425,(R (R Z7026 u46 46) u110 110),Z2425,Z2425⟩,Z3385⟩,⟨⟨Z478,Z4516,Z478,Z478⟩,⟨(R u27 Z1554 27),Z5256,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2784,(R (R Z7356 u46 46) u110 110),Z2784,Z2784⟩,Z3690⟩,⟨⟨(R Z747 u16 16),(R Z4656 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1825,(R Z5570 u112 112),Z1825,Z1825⟩,⟨(R u57 Z2955 57),(R (R Z7765 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4062 u22 22)⟩,⟨⟨Z1018,Z4947,Z1018,Z1018⟩,⟨(R Z2058 u112 112),Z6765,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R Z3234 u59 59),Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4252,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R Z5038 u56 56) u112 112),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6861,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3271⟩,⟨⟨(R u72 Z180 72),Z4414,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u91 Z1425 91),(R (R Z5153 u56 56) u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2541,(R (R Z7139 u46 46) u110 110),Z2541,Z2541⟩,Z3495⟩,⟨⟨(R u91 Z555 91),Z4560,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1603,(R Z5333 u112 112),Z1603,Z1603⟩,⟨(R Z2829 u56 56),(R (R Z7527 u52 52) u116 116),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3783⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R Z4696 u56 56),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u101 Z1895 101),Z5650,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u108 Z3094 108),(R (R Z7807 u46 46) u110 110),(R u108 Z3094 108),(R u108 Z3094 108)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4290,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z5071 u78 78),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u108 Z2263 108),(R (R Z6913 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3308⟩,⟨⟨Z300,(R Z4454 u56 56),Z300,Z300⟩,⟨(R Z1496 u89 89),(R Z5184 u78 78),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2592,(R (R Z7168 u52 52) u116 116),Z2592,Z2592⟩,Z3570⟩,⟨⟨(R u80 Z603 80),(R Z4596 u112 112),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5431 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2899,(R (R Z7708 u52 52) u116 116),Z2899,Z2899⟩,Z3854⟩,⟨⟨Z923,Z4730,Z923,Z923⟩,⟨(R u37 Z1960 37),(R Z5747 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z3150 121),(R (R Z7851 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩,(R Z4135 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4326 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1354 u89 89),(R (R (R Z5095 u22 22) u78 78) u112 112),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u101 Z2322 101),(R (R Z7005 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3351⟩,⟨⟨(R u65 Z437 65),Z4490,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1530,Z5237,Z1530,Z1530⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7268 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3620⟩,⟨⟨(R Z668 u78 78),Z4630,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1788,(R Z5506 u22 22),Z1788,Z1788⟩,⟨(R u121 Z2940 121),Z7746,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3881⟩,⟨⟨(R u27 Z954 27),Z4925,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1999 101),(R Z5869 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R Z3205 u110 110),(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4368 u22 22),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5122 u78 78),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2431 u112 112),(R (R Z7032 u52 52) u116 116),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3433⟩,⟨⟨Z499,Z4524,Z499,Z499⟩,⟨(R u27 Z1564 27),(R Z5292 u112 112),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2793,(R (R Z7366 u52 52) u116 116),Z2793,Z2793⟩,Z3708⟩,⟨⟨(R u80 Z753 80),(R Z4664 u112 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1848,Z5579,Z1848,Z1848⟩,⟨(R u121 Z2975 121),Z7774,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4072⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z4983,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u121 Z2100 121),Z6776,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3245,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4258,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1158 24),Z5048,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u108 Z2201 108),(R (R Z6872 u46 46) u110 110),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3280⟩,⟨⟨Z191,Z4426,Z191,Z191⟩,⟨(R u91 Z1430 91),(R Z5166 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2563 u52 52),Z7147,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3524⟩,⟨⟨Z565,Z4568,Z565,Z565⟩,⟨(R u80 Z1635 80),Z5347,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2837,Z7538,Z2837,Z2837⟩,Z3792⟩,⟨⟨(R Z906 u22 22),Z4704,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1899 101),Z5675,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z3106 57),(R (R Z7812 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4112⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4299 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,(R Z5075 u78 78),Z1307,Z1307⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z6953 u46 46) u110 110),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,(R Z3314 u112 112)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4462,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1501,(R (R Z5189 u56 56) u78 78),Z1501,Z1501⟩,⟨(R (R Z2618 u52 52) u59 59),Z7187,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3577⟩,⟨⟨(R u80 Z608 80),(R Z4606 u56 56),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1734 u38 38),(R Z5443 u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7723 u52 52) u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3861⟩,⟨⟨Z928,(R Z4907 u78 78),Z928,Z928⟩,⟨(R u37 Z1970 37),(R (R Z5819 u56 56) u112 112),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3180,(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4336 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1358 u89 89),(R Z5102 u78 78),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2386,(R (R Z7012 u52 52) u116 116),Z2386,Z2386⟩,Z3372⟩,⟨⟨(R u65 Z450 65),(R Z4500 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1541,Z5241,Z1541,Z1541⟩,⟨(R u101 Z2734 101),(R (R (R (R Z7279 u46 46) u52 52) u110 110) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3639⟩,⟨⟨Z679,Z4640,Z679,Z679⟩,⟨Z1812,Z5523,Z1812,Z1812⟩,⟨(R u57 Z2947 57),(R (R Z7757 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3890⟩,⟨⟨(R u91 Z971 91),(R Z4930 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2016,(R (R Z6727 u52 52) u116 116),Z2016,Z2016⟩,(R Z3209 u110 110),(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4382,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1397 27),(R Z5127 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z7052,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3441⟩,⟨⟨(R Z508 u78 78),Z4532,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1571 27),Z5300,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2797,Z7376,Z2797,Z2797⟩,Z3719⟩,⟨⟨(R u80 Z758 80),(R Z4672 u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u108 Z1859 108),Z5589,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2979 121),(R (R Z7785 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4080⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4993,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2112,(R (R Z6802 u52 52) u116 116),Z2112,Z2112⟩,Z3252,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4270,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1194,(R Z5059 u78 78),Z1194,Z1194⟩,⟨Z2211,(R (R Z6879 u52 52) u116 116),Z2211,Z2211⟩,Z3292⟩,⟨⟨Z247,Z4434,Z247,Z247⟩,⟨(R u21 Z1467 21),(R (R Z5173 u78 78) u112 112),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2584,(R (R Z7158 u46 46) u110 110),Z2584,Z2584⟩,Z3547⟩,⟨⟨(R Z589 u44 44),Z4578,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u80 Z1651 80),(R Z5398 u112 112),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2850,(R (R Z7552 u46 46) u110 110),Z2850,Z2850⟩,Z3816⟩,⟨⟨Z911,(R Z4714 u56 56),Z911,Z911⟩,⟨(R u101 Z1904 101),Z5695,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z3118 57),(R (R (R (R Z7833 u46 46) u52 52) u110 110) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4306,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1330 u25 25),(R Z5083 u78 78),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R u108 Z2274 108) u112 112),Z6993,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3322⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4470,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1507,Z5195,Z1507,Z1507⟩,⟨(R (R Z2641 u116 116) u123 123),Z7213,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3591⟩,⟨⟨Z624,Z4614,Z624,Z624⟩,⟨Z1759,(R Z5461 u22 22),Z1759,Z1759⟩,⟨(R u57 Z2923 57),(R (R Z7735 u46 46) u110 110),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3866⟩,⟨⟨Z932,(R (R Z4914 u78 78) u112 112),Z932,Z932⟩,⟨(R u37 Z1974 37),(R (R Z5848 u56 56) u112 112),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z3184 u46 46),(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4348 u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1374 27),(R (R Z5111 u56 56) u78 78),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2395,(R (R Z7022 u46 46) u110 110),Z2395,Z2395⟩,Z3378⟩,⟨⟨Z471,Z4508,Z471,Z471⟩,⟨(R Z1549 u78 78),(R Z5251 u112 112),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2758,(R (R Z7347 u46 46) u110 110),Z2758,Z2758⟩,Z3661⟩,⟨⟨(R (R Z697 u16 16) u46 46),Z4648,(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,⟨Z1817,(R Z5538 u56 56),Z1817,Z1817⟩,⟨(R u57 Z2951 57),Z7761,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4054⟩,⟨⟨Z985,Z4935,Z985,Z985⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6744 u52 52) u116 116),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,Z3219,(R Z4188 u78 78)⟩⟩,⟨⟨⟨Z155,(R Z4394 u112 112),Z155,Z155⟩,⟨(R u27 Z1401 27),(R Z5132 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2488,Z7087,Z2488,Z2488⟩,Z3451⟩,⟨⟨Z512,Z4542,Z512,Z512⟩,⟨(R u91 Z1585 91),(R Z5313 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2801,(R (R Z7387 u46 46) u110 110),Z2801,Z2801⟩,Z3750⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4680 u56 56),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1885 37),Z5595,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2998,(R (R Z7791 u52 52) u116 116),Z2998,Z2998⟩,Z4088⟩,⟨⟨Z1139,Z4997,Z1139,Z1139⟩,⟨(R u108 Z2145 108),(R (R Z6844 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z3260 u123 123),Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4246,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5034,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2168 u110 110),(R (R Z6857 u46 46) u110 110),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3267⟩,⟨⟨(R Z166 u8 8),(R Z4406 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1422 91),(R (R Z5141 u78 78) u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2529 121),(R (R Z7131 u46 46) u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3465⟩,⟨⟨(R u91 Z548 91),Z4552,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1596 91),(R Z5326 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2806,Z7523,Z2806,Z2806⟩,Z3762⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4690,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1892 101),(R Z5636 u112 112),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R (R Z7804 u46 46) u52 52) u110 110) u116 116),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4282,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1199 u88 88),(R Z5067 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2257 108),Z6899,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3301⟩,⟨⟨(R u72 Z285 72),Z4446,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1489,(R Z5178 u78 78),Z1489,Z1489⟩,⟨(R Z2589 u116 116),(R (R Z7163 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3566⟩,⟨⟨(R u80 Z596 80),Z4588,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5413 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2887,(R (R Z7693 u52 52) u116 116),Z2887,Z2887⟩,Z3830⟩,⟨⟨Z920,Z4724,Z920,Z920⟩,⟨(R u101 Z1941 101),(R Z5735 u112 112),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z3142 121),(R (R (R (R Z7839 u46 46) u52 52) u110 110) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩,(R (R Z4130 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4320 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1350,(R (R Z5090 u22 22) u78 78),Z1350,Z1350⟩,⟨(R u101 Z2316 101),Z6999,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3337⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4482,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1519,Z5222,Z1519,Z1519⟩,⟨Z2700,(R (R Z7259 u46 46) u110 110),Z2700,Z2700⟩,Z3616⟩,⟨⟨Z663,(R Z4624 u112 112),Z663,Z663⟩,⟨Z1765,(R (R Z5503 u22 22) u56 56),Z1765,Z1765⟩,⟨(R u121 Z2932 121),(R (R Z7742 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3876⟩,⟨⟨(R u27 Z941 27),Z4921,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1996 101),Z5854,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z3197,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4362 u22 22),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1387 91),(R Z5119 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2427,(R (R Z7027 u52 52) u116 116),Z2427,Z2427⟩,Z3388⟩,⟨⟨Z481,Z4518,Z481,Z481⟩,⟨(R u27 Z1558 27),(R Z5285 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2790,(R (R Z7358 u52 52) u116 116),Z2790,Z2790⟩,Z3691⟩,⟨⟨(R Z749 u16 16),(R (R Z4658 u56 56) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1831,(R Z5571 u112 112),Z1831,Z1831⟩,⟨(R u57 Z2956 57),(R (R Z7770 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4066⟩,⟨⟨Z1029,Z4949,Z1029,Z1029⟩,⟨(R u57 Z2067 57),Z6770,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z3236 u59 59),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4254 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5042,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z6869 u46 46) u110 110),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z3274⟩,⟨⟨(R u72 Z184 72),Z4416,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1427 91),(R Z5155 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2547,(R (R Z7141 u52 52) u116 116),Z2547,Z2547⟩,Z3512⟩,⟨⟨(R u91 Z557 91),(R Z4562 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1606,(R Z5336 u56 56),Z1606,Z1606⟩,⟨(R Z2830 u56 56),Z7528,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3784⟩,⟨⟨Z883,Z4698,Z883,Z883⟩,⟨(R u101 Z1896 101),Z5669,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u108 Z3097 108),(R (R Z7808 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩,(R Z4106 u56 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4292,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z5072 u78 78),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2264 108),(R (R Z6926 u46 46) u110 110),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R Z3311 u112 112)⟩,⟨⟨Z317,(R Z4456 u56 56),Z317,Z317⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5185 u78 78),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R Z2593 u116 116),(R (R Z7169 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3572⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4598,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1712,(R Z5432 u22 22),Z1712,Z1712⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R (R (R Z7719 u46 46) u52 52) u110 110) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3858⟩,⟨⟨Z924,Z4732,Z924,Z924⟩,⟨(R u37 Z1961 37),(R Z5748 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3155,(R Z4136 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4328 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1355 u89 89),(R (R (R Z5098 u22 22) u56 56) u78 78),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2325 u110 110),Z7008,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3352⟩,⟨⟨(R u65 Z441 65),Z4492,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1535,Z5238,Z1535,Z1535⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7270,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3632⟩,⟨⟨(R Z669 u78 78),(R Z4634 u56 56),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1791,(R Z5507 u22 22),Z1791,Z1791⟩,⟨(R u121 Z2942 121),Z7747,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3882⟩,⟨⟨(R u27 Z956 27),Z4927,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u101 Z2000 101),(R Z5870 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3206,(R (R Z4174 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4370,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1394,(R (R Z5123 u56 56) u78 78),Z1394,Z1394⟩,⟨(R Z2432 u112 112),(R (R Z7033 u52 52) u116 116),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3434⟩,⟨⟨Z501,(R Z4526 u112 112),Z501,Z501⟩,⟨(R u27 Z1565 27),(R Z5293 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2794,(R (R Z7371 u46 46) u110 110),Z2794,Z2794⟩,Z3713⟩,⟨⟨(R u80 Z754 80),(R Z4666 u112 112),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u108 Z1849 108),(R Z5582 u56 56),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2976 121),(R (R Z7782 u46 46) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4074⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z4985,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u121 Z2102 121),Z6778,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3246,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4262,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1160 21),Z5049,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2203 108),(R (R Z6873 u46 46) u110 110),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3283⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4428,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1446,(R Z5170 u78 78),Z1446,Z1446⟩,⟨Z2573,(R (R Z7148 u52 52) u116 116),Z2573,Z2573⟩,Z3525⟩,⟨⟨(R Z586 u16 16),Z4570,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u80 Z1642 80),Z5349,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2839,(R (R Z7540 u46 46) u110 110),Z2839,Z2839⟩,Z3810⟩,⟨⟨(R Z908 u22 22),Z4706,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1901 101),(R Z5688 u112 112),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z3110 57),(R (R Z7813 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4300 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1324,(R Z5076 u78 78),Z1324,Z1324⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z6986 u46 46) u110 110),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,(R Z3315 u112 112)⟩,⟨⟨(R u72 Z334 72),Z4464,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1503,(R Z5190 u78 78),Z1503,Z1503⟩,⟨(R (R Z2619 u52 52) u59 59),Z7204,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩,Z3578⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4608 u56 56),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1735 u38 38),(R (R Z5447 u22 22) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z7727 u52 52) u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3862⟩,⟨⟨Z929,(R Z4908 u78 78),Z929,Z929⟩,⟨(R u37 Z1971 37),Z5829,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3181 u46 46),(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4342 u22 22) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1365 27),(R Z5103 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2388,Z7013,Z2388,Z2388⟩,Z3373⟩,⟨⟨(R Z455 u89 89),Z4502,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1544,Z5242,Z1544,Z1544⟩,⟨(R u101 Z2738 101),(R (R Z7281 u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3641⟩,⟨⟨Z688,Z4642,Z688,Z688⟩,⟨Z1813,Z5526,Z1813,Z1813⟩,⟨(R u57 Z2948 57),(R (R Z7758 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4050 u78 78)⟩,⟨⟨(R u91 Z977 91),Z4931,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6731,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R Z3210 u110 110),(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4384,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1398 27),(R Z5128 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R Z7062 u46 46) u110 110),(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,Z3443⟩,⟨⟨Z509,Z4534,Z509,Z509⟩,⟨(R u27 Z1572 27),Z5304,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2798,(R (R Z7383 u46 46) u110 110),Z2798,Z2798⟩,Z3721⟩,⟨⟨(R u80 Z759 80),Z4674,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u108 Z1862 108),(R Z5591 u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2980 121),(R (R Z7786 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4082⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4994,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2117,(R (R Z6835 u52 52) u116 116),Z2117,Z2117⟩,Z3257,(R Z4226 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4272,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5060 u78 78),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2222 u123 123),(R (R Z6880 u52 52) u116 116),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3294⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4436,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1470 u25 25),(R (R (R Z5174 u56 56) u78 78) u112 112),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2585,(R (R (R (R Z7159 u46 46) u52 52) u110 110) u116 116),Z2585,Z2585⟩,Z3548⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4580,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1654 u88 88),(R (R Z5399 u56 56) u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2853,(R (R (R (R Z7553 u46 46) u52 52) u110 110) u116 116),Z2853,Z2853⟩,Z3820⟩,⟨⟨Z913,(R Z4716 u56 56),Z913,Z913⟩,⟨(R u101 Z1932 101),Z5699,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z3132 121),(R (R Z7835 u46 46) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4308,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1331 u25 25),(R (R Z5084 u56 56) u78 78),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z6995 u46 46) u110 110),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3323⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4472,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1510,Z5196,Z1510,Z1510⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7242 u46 46) u110 110),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3595⟩,⟨⟨Z628,Z4616,Z628,Z628⟩,⟨Z1760,(R Z5462 u22 22),Z1760,Z1760⟩,⟨(R u57 Z2924 57),(R (R Z7737 u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3868⟩,⟨⟨Z933,(R Z4915 u78 78),Z933,Z933⟩,⟨(R u101 Z1985 101),(R (R Z5849 u56 56) u112 112),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z3186,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4354 u22 22) u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5113 u78 78),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2401,(R (R (R (R Z7023 u46 46) u52 52) u110 110) u116 116),Z2401,Z2401⟩,Z3380⟩,⟨⟨Z472,Z4510,Z472,Z472⟩,⟨(R Z1550 u78 78),Z5252,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7348,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3663⟩,⟨⟨Z724,(R Z4650 u112 112),Z724,Z724⟩,⟨Z1818,(R Z5567 u112 112),Z1818,Z1818⟩,⟨(R u57 Z2952 57),Z7762,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4055⟩,⟨⟨Z989,Z4939,Z989,Z989⟩,⟨(R u72 Z2047 72),Z6748,(R u72 Z2047 72),(R u72 Z2047 72)⟩,Z3221,Z4190⟩⟩,⟨⟨⟨Z161,(R Z4396 u112 112),Z161,Z161⟩,⟨(R u27 Z1402 27),(R Z5133 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2490 57),(R (R Z7089 u46 46) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3456⟩,⟨⟨(R u27 Z518 27),Z4544,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1586 91),(R Z5315 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2802,(R (R Z7393 u52 52) u116 116),Z2802,Z2802⟩,Z3756⟩,⟨⟨(R u80 Z809 80),Z4682,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5596,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z3052,(R (R Z7792 u52 52) u116 116),Z3052,Z3052⟩,Z4090⟩,⟨⟨Z1140,Z4999,Z1140,Z1140⟩,⟨(R u108 Z2147 108),Z6845,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R Z3262 u123 123),Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4248,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1147 u88 88),(R Z5036 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2170,Z6858,Z2170,Z2170⟩,Z3268⟩,⟨⟨(R Z167 u8 8),Z4410,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1423 91),(R (R Z5144 u56 56) u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2532 121),(R (R Z7133 u52 52) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3489⟩,⟨⟨(R u91 Z550 91),Z4554,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1597 91),Z5327,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2824,(R (R Z7525 u46 46) u110 110),Z2824,Z2824⟩,Z3763⟩,⟨⟨(R u65 Z859 65),Z4692,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1893 101),Z5644,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z7805 u46 46) u110 110),(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4286 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1200 u85 85),(R Z5068 u78 78),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2258 108),Z6906,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3303⟩,⟨⟨(R u72 Z289 72),Z4450,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5180 u78 78),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2590 u116 116),Z7166,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3568⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4592,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5414 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2888,(R (R Z7699 u46 46) u110 110),Z2888,Z2888⟩,Z3833⟩,⟨⟨Z921,Z4726,Z921,Z921⟩,⟨Z1958,(R Z5736 u112 112),Z1958,Z1958⟩,⟨(R u121 Z3143 121),(R (R Z7843 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩,(R (R Z4132 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4322 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1351,(R (R Z5091 u22 22) u78 78),Z1351,Z1351⟩,⟨(R u101 Z2317 101),Z7000,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3339⟩,⟨⟨(R u1 Z411 1),(R Z4486 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1527,Z5227,Z1527,Z1527⟩,⟨(R u37 Z2703 37),(R (R Z7261 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3618⟩,⟨⟨(R Z665 u78 78),Z4626,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1773,(R (R Z5504 u22 22) u56 56),Z1773,Z1773⟩,⟨(R u121 Z2933 121),Z7743,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3879⟩,⟨⟨(R u27 Z945 27),Z4923,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1997 101),(R Z5858 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3199,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4364 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1388 91),(R (R Z5120 u78 78) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2429 u112 112),Z7030,(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3417⟩,⟨⟨Z488,Z4520,Z488,Z488⟩,⟨(R u27 Z1559 27),Z5289,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2791,Z7362,Z2791,Z2791⟩,Z3694⟩,⟨⟨(R u80 Z751 80),(R (R Z4660 u56 56) u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5572,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z2973 121),Z7771,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4068⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z4967,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u121 Z2093 121),Z6771,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3239,Z4204⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4255 u22 22),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u24 Z1154 24),Z5044,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u108 Z2197 108),(R (R (R (R Z6870 u46 46) u52 52) u110 110) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3276⟩,⟨⟨(R u72 Z185 72),Z4422,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1428 91),(R Z5163 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2558,Z7144,Z2558,Z2558⟩,Z3517⟩,⟨⟨(R u91 Z558 91),(R Z4564 u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u24 Z1621 24),Z5337,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2831 u56 56),(R (R Z7533 u46 46) u110 110),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3786⟩,⟨⟨Z898,Z4700,Z898,Z898⟩,⟨(R u101 Z1897 101),Z5670,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z3100 u116 116) u123 123),Z7810,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩,(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4294,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R Z5073 u22 22) u78 78),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2265 108),Z6948,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3312⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4458,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z5187 u56 56) u78 78),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2594,(R (R Z7182 u46 46) u110 110),Z2594,Z2594⟩,Z3574⟩,⟨⟨Z605,Z4600,Z605,Z605⟩,⟨Z1726,(R (R Z5436 u22 22) u112 112),Z1726,Z1726⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z7721 u46 46) u110 110),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3859⟩,⟨⟨Z926,(R Z4904 u78 78),Z926,Z926⟩,⟨(R u37 Z1962 37),(R Z5749 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3158,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4332 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1356 u89 89),(R (R Z5099 u22 22) u78 78),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2382,(R (R Z7010 u46 46) u110 110),Z2382,Z2382⟩,Z3353⟩,⟨⟨(R u65 Z443 65),Z4494,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1537,Z5239,Z1537,Z1537⟩,⟨(R u101 Z2729 101),Z7271,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3633⟩,⟨⟨Z676,(R Z4636 u56 56),Z676,Z676⟩,⟨Z1799,(R Z5508 u22 22),Z1799,Z1799⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7754 u46 46) u110 110),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,Z3883⟩,⟨⟨(R u91 Z964 91),Z4928,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2009,(R Z5871 u56 56),Z2009,Z2009⟩,(R Z3207 u110 110),(R (R Z4176 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4372,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1395 27),(R Z5124 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2433 u112 112),(R (R Z7047 u46 46) u110 110),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3437⟩,⟨⟨(R Z506 u78 78),(R Z4528 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1566 27),(R (R Z5294 u56 56) u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2795,(R (R Z7373 u52 52) u116 116),Z2795,Z2795⟩,Z3716⟩,⟨⟨(R u80 Z755 80),(R Z4668 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u108 Z1853 108),(R Z5583 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2977 121),(R (R (R (R Z7783 u46 46) u52 52) u110 110) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4076⟩,⟨⟨(R u21 Z1053 21),Z4986,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u121 Z2106 121),(R (R Z6800 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3247,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4264,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1164 21),(R Z5052 u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2205 108),(R (R Z6874 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3286 u56 56)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4430,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1447,(R Z5171 u78 78),Z1447,Z1447⟩,⟨Z2574,Z7150,Z2574,Z2574⟩,Z3545⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4574 u56 56),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u80 Z1644 80),Z5358,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2840,Z7541,Z2840,Z2840⟩,Z3811⟩,⟨⟨(R Z909 u22 22),(R Z4710 u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1902 101),(R (R Z5689 u56 56) u112 112),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z3111 57),(R (R Z7814 u52 52) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4302,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1328 u25 25),(R (R Z5081 u78 78) u112 112),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R u108 Z2272 108) u112 112),Z6990,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R Z3316 u112 112)⟩,⟨⟨Z352,Z4466,Z352,Z352⟩,⟨Z1504,(R Z5191 u78 78),Z1504,Z1504⟩,⟨Z2632,(R (R Z7209 u46 46) u110 110),Z2632,Z2632⟩,Z3579⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4610,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1737 u38 38),(R Z5452 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2915 57),(R (R Z7729 u52 52) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3863⟩,⟨⟨Z930,(R Z4909 u78 78),Z930,Z930⟩,⟨(R u37 Z1972 37),(R (R Z5843 u56 56) u112 112),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z3182 u46 46),(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z4344 u22 22) u112 112),Z88,Z88⟩,⟨(R u27 Z1371 27),(R Z5107 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2389,Z7014,Z2389,Z2389⟩,Z3375⟩,⟨⟨Z459,Z4504,Z459,Z459⟩,⟨(R Z1547 u78 78),Z5244,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u101 Z2740 101),(R (R Z7282 u46 46) u110 110),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3642⟩,⟨⟨(R Z692 u16 16),Z4644,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1814,(R Z5528 u56 56),Z1814,Z1814⟩,⟨(R u57 Z2949 57),(R (R Z7759 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4051 u78 78)⟩,⟨⟨(R u91 Z980 91),Z4932,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6732,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,Z3211,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4386,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1399 27),(R Z5129 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2460 u16 16) u44 44),Z7067,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3445⟩,⟨⟨(R Z510 u78 78),(R Z4538 u56 56),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1580 91),Z5305,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2799,(R (R (R (R Z7384 u46 46) u52 52) u110 110) u116 116),Z2799,Z2799⟩,Z3722⟩,⟨⟨(R u80 Z760 80),Z4676,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1867 u116 116),Z5592,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2981 121),(R (R Z7787 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4084⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z4995 u112 112),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z2126,(R (R Z6842 u46 46) u110 110),Z2126,Z2126⟩,(R Z3258 u123 123),(R Z4228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4274,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5061 u78 78),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2251 108),Z6892,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3295⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4438,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1476,(R (R Z5175 u78 78) u112 112),Z1476,Z1476⟩,⟨Z2586,(R (R Z7160 u46 46) u110 110),Z2586,Z2586⟩,Z3550⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4582,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1659,Z5403,Z1659,Z1659⟩,⟨Z2855,(R (R Z7554 u46 46) u110 110),Z2855,Z2855⟩,Z3823⟩,⟨⟨Z914,(R Z4718 u56 56),Z914,Z914⟩,⟨(R u101 Z1934 101),Z5700,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z3136 121),(R (R Z7836 u46 46) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4310,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1344,(R Z5085 u78 78),Z1344,Z1344⟩,⟨Z2276,Z6996,Z2276,Z2276⟩,Z3325⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4474,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1512,Z5203,Z1512,Z1512⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7244 u52 52) u116 116),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3613⟩,⟨⟨Z630,Z4618,Z630,Z630⟩,⟨Z1761,(R Z5463 u22 22),Z1761,Z1761⟩,⟨(R u57 Z2926 57),Z7738,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3873⟩,⟨⟨Z934,(R Z4916 u78 78),Z934,Z934⟩,⟨(R u101 Z1986 101),(R Z5850 u112 112),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z3188,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4356 u22 22) u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1379 91),(R Z5115 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2407,(R (R Z7024 u46 46) u110 110),Z2407,Z2407⟩,Z3382⟩,⟨⟨Z473,Z4512,Z473,Z473⟩,⟨(R Z1551 u78 78),Z5253,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z7349 u52 52) u116 116),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3668⟩,⟨⟨Z739,(R Z4652 u112 112),Z739,Z739⟩,⟨Z1819,(R (R Z5568 u56 56) u112 112),Z1819,Z1819⟩,⟨(R u57 Z2953 57),(R (R Z7763 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4056⟩,⟨⟨(R u24 Z1001 24),Z4940,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u72 Z2053 72),Z6759,(R u72 Z2053 72),(R u72 Z2053 72)⟩,(R Z3232 u59 59),(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4398,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1403 27),(R (R Z5134 u56 56) u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2499 57),(R (R Z7122 u46 46) u110 110),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3460⟩,⟨⟨(R u27 Z522 27),Z4546,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1590 91),(R Z5316 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2803,(R (R Z7394 u52 52) u116 116),Z2803,Z2803⟩,Z3758⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4684,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 Z1889 101),Z5615,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R Z7793 u52 52) u116 116),(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,Z4092⟩,⟨⟨Z1141,Z5000,Z1141,Z1141⟩,⟨(R u108 Z2157 108),Z6846,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R Z3263 u123 123),(R Z4240 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23597 ok23597)
