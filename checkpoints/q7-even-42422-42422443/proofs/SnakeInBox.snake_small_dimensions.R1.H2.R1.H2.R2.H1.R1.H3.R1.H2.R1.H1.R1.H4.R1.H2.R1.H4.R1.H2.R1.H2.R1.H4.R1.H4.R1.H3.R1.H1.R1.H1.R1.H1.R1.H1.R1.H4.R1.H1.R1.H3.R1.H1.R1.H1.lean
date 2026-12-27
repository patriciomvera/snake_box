import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002305) (lf 882786896194338836) (lf 57349)) (node (lf 319523) (lf 1144019867797536832) (lf 1071977664975962192) (lf 319523)) (node (lf 141300197728433) (lf 1117018065336205412) (lf 141300197728433) (lf 141300197728433)) (node (lf 108203214782563847118798886) (lf 87970057289736) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1216014782356905990) (lf 3178801) (lf 9445615755937240875034) (lf 1216014782356905990)) (node (lf 7315267629) (lf 125355600674856) (lf 7315267629) (lf 7315267629)) (node (lf 1925339) (lf 806229005626982420) (lf 1925339) (lf 1925339)) (node (lf 139104127590605) (lf 846758103201841172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84122774184073) (lf 3514795) (lf 8191345248612301635616) (lf 84122774184073)) (node (lf 1515699) (lf 7084252369413516525592) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 999897535378866224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131093) (lf 120955675050064) (lf 8121131093) (lf 8121131093))) (node (node (lf 8117414157133615939724) (lf 1638539) (lf 129754989428796) (lf 8117414157133615939724)) (node (lf 35738221912093) (lf 9150611967044938924060) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699579551) (lf 1062971569863491678) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768237) (lf 7231970431693979353102) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1335443) (lf 3227907) (lf 1153002877057892372) (lf 1335443)) (node (lf 6912598055) (lf 85772107743256) (lf 140752253354076) (lf 6912598055)) (node (lf 1728707) (lf 891811141637423112) (lf 1728707) (lf 1728707)) (node (lf 7047274597) (lf 8707709954294892953608) (lf 7047274597) (lf 7047274597))) (node (node (lf 14161240211) (lf 3375425) (lf 140747824168986) (lf 14161240211)) (node (lf 855780697969049742) (lf 17046683692) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302181903) (lf 1062930883906732052) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452463) (lf 10335911962) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10404224882845128286226) (lf 3359091) (lf 882802289357127728) (lf 10404224882845128286226)) (node (lf 4362543157) (lf 8412471988117571960860) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 990895284127760444) (lf 14967070875) (lf 14967070875)) (node (lf 16443547829) (lf 1044957168736731230) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326811) (lf 711652313336627224) (lf 1071964470836330564) (lf 122606352326811)) (node (lf 139100906021021) (lf 1026930677478359080) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010214945) (lf 792710509358350344) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872513900345131196) (lf 122055320911886) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9597689991) (lf 3326223) (lf 9445777882225291624468) (lf 9597689991)) (node (lf 10920940892388331929608) (lf 95667980976156) (lf 9445777921807710224476) (lf 10920940892388331929608)) (node (lf 12027664488512300269574) (lf 96766418903088) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899561) (lf 1044909887320621064) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 117110136283283) (lf 3195211) (lf 96767761055776) (lf 117110136283283)) (node (lf 11215908654132681343016) (lf 136351925076026) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1744981) (lf 12013748250) (lf 1744981) (lf 1744981)) (node (lf 7315726385) (lf 1153009474933358624) (lf 7315726385) (lf 7315726385))) (node (node (lf 18143888236565) (lf 3416479) (lf 999895880608383024) (lf 18143888236565)) (node (lf 16711688377) (lf 7084333436405832597532) (lf 16711688377) (lf 16711688377)) (node (lf 121510733455517) (lf 999907980940656710) (lf 121510733455517) (lf 121510733455517)) (node (lf 13872528070710259417144) (lf 8191020979543525720078) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8191210140627843104910) (lf 954848892238331932) (lf 8781695121958818873412) (lf 8191210140627843104910)) (node (lf 4228243487) (lf 1135012667535654956) (lf 4228243487) (lf 4228243487)) (node (lf 7181475939) (lf 7231763262812585050120) (lf 7181475939) (lf 7181475939)) (node (lf 141304358756543) (lf 6493947549655459119124) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 92919001325703) (lf 3326235) (lf 8191147086930162090010) (lf 92919001325703)) (node (lf 101716705222793) (lf 98966650126366) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044945627757707400) (lf 135804585345118) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 9445795890026731372552) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671562903) (lf 3473751) (lf 8781532972581023940640) (lf 10671562903)) (node (lf 1466515) (lf 123159530176596) (lf 1466515) (lf 1466515)) (node (lf 1098999269653364884) (lf 990879885126164512) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056437) (lf 107761535418436) (lf 2056437) (lf 2056437))) (node (node (lf 121506572230805) (lf 10604339230) (lf 8781650074967428808752) (lf 121506572230805)) (node (lf 1126003273486450842) (lf 9298023790048298139676) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701911) (lf 14898937907) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816747) (lf 9445426598155821203470) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677910173) (lf 1026927928699289640) (lf 8707854103567829532742) (lf 106113677910173)) (node (lf 35738221944865) (lf 1135017069340753972) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307497681093) (lf 8559955857719852957704) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023808577) (lf 8707583860102396117012) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 548871) (lf 141304224751841) (lf 8560172037099036901396) (lf 548871)) (node (lf 12148088995) (lf 1135023667417153620) (lf 1071978764487606352) (lf 12148088995)) (node (lf 141300197695649) (lf 9298276029010826690656) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608643271) (lf 8707583853505326350344) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 86871016292486) (lf 3359031) (lf 8707755000186771390490) (lf 86871016292486)) (node (lf 3288719375) (lf 139649252048936) (lf 3288719375) (lf 3288719375)) (node (lf 14832738501) (lf 882803943187972116) (lf 14832738501) (lf 14832738501)) (node (lf 138554371817676) (lf 9933258772) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 101715094446217) (lf 3539301) (lf 9445723845626832846880) (lf 101715094446217)) (node (lf 2023609) (lf 9150395792063801491480) (lf 2023609) (lf 2023609)) (node (lf 8255152219) (lf 1062946277069520944) (lf 8255152219) (lf 8255152219)) (node (lf 8389566517) (lf 140746884644944) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022454287) (lf 15033524320) (lf 8707854098070271393852) (lf 18144022454287)) (node (lf 68723570810925) (lf 9372062967922403770396) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144037465621446814) (lf 1153057309192093790) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139105067180221) (lf 882783597659455502) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 129752305074196) (lf 1409359877)) (node (lf 15503532199) (lf 102264782405656) (lf 140752387571806) (lf 15503532199)) (node (lf 1459212463387459588) (lf 999897532694511624) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047274537) (lf 107761266884616) (lf 7047274537) (lf 7047274537))) (node (node (lf 46732801155093) (lf 3547567) (lf 8781641055673546145818) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 136351119769646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223439) (lf 1071938083161489428) (lf 6510223439) (lf 6510223439)) (node (lf 139654017630382) (lf 1062934183850901530) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 87421711769747) (lf 3252619) (lf 8560172052492199690288) (lf 87421711769747)) (node (lf 4362543145) (lf 783712100156801052) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 1071960077420576828) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 1062977064804384872) (lf 1040503) (lf 1040503))) (node (node (lf 122606352326799) (lf 1134990677303123992) (lf 127556503011396) (lf 122606352326799)) (node (lf 139100905971869) (lf 9298167911833444024360) (lf 139100905971869) (lf 139100905971869)) (node (lf 12987084341976316379168) (lf 9396355080) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 9445872510601273245884) (lf 140747018862606) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 10134610055) (lf 3277077) (lf 6936696432321592819738) (lf 10134610055)) (node (lf 11879653543) (lf 13423050780) (lf 8707908159957497610334) (lf 11879653543)) (node (lf 127008023044231) (lf 135802840514628) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129425576) (lf 129751499767816) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 117110136348821) (lf 3342667) (lf 8707655924293503942688) (lf 117110136348821)) (node (lf 11879694504) (lf 117660629778496) (lf 11879694504) (lf 11879694504)) (node (lf 51132995510293) (lf 1112511164086730778) (lf 51132995510293) (lf 51132995510293)) (node (lf 8657903697) (lf 11812306992) (lf 8657903697) (lf 8657903697))) (node (node (lf 51129237069845) (lf 3359103) (lf 120958090969136) (lf 51129237069845)) (node (lf 9150449853405299277976) (lf 6862999529118679597084) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218653) (lf 2023504) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812360888) (lf 9445399576558056931342) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 35736342749209) (lf 1008913529384468508) (lf 13288210502) (lf 35736342749209)) (node (lf 12953575599) (lf 1135023662652096556) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 8190993954647226564616) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099734106334) (lf 84672327663636) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 109961364447366) (lf 3211553) (lf 7231970438291049119770) (lf 109961364447366)) (node (lf 8560118009301034123400) (lf 117658348077086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 745551) (lf 129754385711212) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 846754804666957838) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429642899) (lf 3195229) (lf 10738073632) (lf 14429642899)) (node (lf 11363716797751741530132) (lf 125359358771296) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1761367) (lf 1044923081459916832) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 1044942875085570116) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638229) (lf 13087604776) (lf 7305793462074738245692) (lf 103914654638229)) (node (lf 35738222026797) (lf 1117002669220626460) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364451359) (lf 16577790056) (lf 69825364451359) (lf 69825364451359)) (node (lf 16846119099) (lf 87970459942926) (lf 16846119099) (lf 16846119099))) (node (node (lf 123708011454623) (lf 1144021519011135528) (lf 9445777909713082318918) (lf 123708011454623)) (node (lf 96718788228421268288241712) (lf 9150539925943575281722) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307766132933) (lf 6936669400828223897608) (lf 130307766132933) (lf 130307766132933)) (node (lf 8658067577) (lf 7305703368091958116372) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 9518817198302440767492) (lf 1157564759124410592) (lf 108861583835156) (lf 9518817198302440767492)) (node (lf 12080971938) (lf 1035953271707844708) (lf 1153049056546455632) (lf 12080971938)) (node (lf 9445602264933595545760) (lf 98415687041032) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143526599) (lf 96766150443016) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1204243) (lf 3359035) (lf 1044919782925271066) (lf 1204243)) (node (lf 7449468943) (lf 12885426220) (lf 7449468943) (lf 7449468943)) (node (lf 14832738445) (lf 9933086740) (lf 14832738445) (lf 14832738445)) (node (lf 8523735147) (lf 1071938084570775572) (lf 8523735147) (lf 8523735147))) (node (node (lf 828750302635278484) (lf 3457383) (lf 9445732852826087604256) (lf 828750302635278484)) (node (lf 1564839) (lf 8264852999531353325596) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 1153057306105086000) (lf 6376087579) (lf 6376087579)) (node (lf 16980582645) (lf 15838838892) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165839) (lf 15436636262) (lf 8560181070686570725444) (lf 52229017165839)) (node (lf 95509714830349899919622172) (lf 963857187447603230) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329693) (lf 1071986465699643500) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719037) (lf 8560172033800502018062) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1006706695) (lf 3227913) (lf 8707854076080038838292) (lf 1006706695)) (node (lf 15503581351) (lf 123155503644696) (lf 130857722298476) (lf 15503581351)) (node (lf 125908377215173) (lf 1071955126732570632) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738601) (lf 108860778528776) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83418980840614172431630340) (lf 3260741) (lf 8781650062872800903194) (lf 83418980840614172431630340)) (node (lf 35737416622125) (lf 13423247412) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933395) (lf 1112485875318915098) (lf 5704933395) (lf 5704933395)) (node (lf 7449976913) (lf 846764700271607840) (lf 7449976913) (lf 7449976913))) (node (node (lf 102815008776339) (lf 3449251) (lf 108863462883376) (lf 102815008776339)) (node (lf 8120639529) (lf 109961632120860) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 13154803780) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089207) (lf 1153051256375214188) (lf 2089207) (lf 2089207))) (node (node (lf 105014032031887) (lf 878294296783290396) (lf 8560280149878373056580) (lf 105014032031887)) (node (lf 1135011022429913244) (lf 9150620980841263448104) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 141302345474209) (lf 1062926487001071624) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634747966) (lf 9445723835731228196878) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13356032135) (lf 3473689) (lf 8560009910810986151962) (lf 13356032135)) (node (lf 128104984289447) (lf 125354795368476) (lf 128104984289447) (lf 128104984289447)) (node (lf 8486466154191170060422) (lf 135802974732358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 8707854069482969071624) (lf 1925227) (lf 1925227))) (node (node (lf 954862087519248530) (lf 3260753) (lf 8560136014899087638560) (lf 954862087519248530)) (node (lf 1466419) (lf 139650862661696) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 1112518860668239898) (lf 121510330785941) (lf 121510330785941)) (node (lf 13577380159482921549872) (lf 1062946278478807088) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 51131384602653) (lf 3473791) (lf 130853695766576) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 7084387479601361141788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265136760400524181660) (lf 127555362160720) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2056315) (lf 7231817309306648477710) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293657) (lf 1134992877333479452) (lf 1062958370958999622) (lf 53330676293657)) (node (lf 12819325087) (lf 1135030259721961516) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520133) (lf 5682263782215928414216) (lf 59930162520133) (lf 59930162520133)) (node (lf 9408965512754617893054) (lf 9445426601454356086804) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1155211) (lf 3408169) (lf 7305793443383040573466) (lf 1155211)) (node (lf 7181131821) (lf 139648580960286) (lf 7181131821) (lf 7181131821)) (node (lf 876635) (lf 135805659086958) (lf 876635) (lf 876635)) (node (lf 8389501035) (lf 999877191997833230) (lf 8389501035) (lf 8389501035))) (node (node (lf 7895918115861830975622) (lf 3342685) (lf 1062937480238071840) (lf 7895918115861830975622)) (node (lf 12685058197) (lf 139653010145376) (lf 12685058197) (lf 12685058197)) (node (lf 122609976631495) (lf 1153009474127421472) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 13288702022) (lf 2056371) (lf 2056371))) (node (node (lf 121508719763613) (lf 11678081070) (lf 8781532987974186729532) (lf 121508719763613)) (node (lf 33539064504349) (lf 9298113862040845713436) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664121374) (lf 16577839214) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492541) (lf 9445453619753585475598) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123708011454617) (lf 1135002772938129454) (lf 14898937936) (lf 123708011454617)) (node (lf 106115691421857) (lf 9371954901322555981888) (lf 106115691421857) (lf 106115691421857)) (node (lf 134706081079493) (lf 8191047997842755108872) (lf 134706081079493) (lf 134706081079493)) (node (lf 8658067521) (lf 8191147083631627206676) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1597575) (lf 1157564758855778496) (lf 990873288056635412) (lf 1597575)) (node (lf 15302295720) (lf 1135043458626453624) (lf 122060555403356) (lf 15302295720)) (node (lf 565315) (lf 1112477078017802248) (lf 565315) (lf 565315)) (node (lf 9076843046387410583718) (lf 7231970428395444469768) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403094675) (lf 3277117) (lf 122056126218266) (lf 10403094675)) (node (lf 131404458762415) (lf 15033172012) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747535) (lf 1044916485397217300) (lf 7449747535) (lf 7449747535)) (node (lf 8523735087) (lf 846761401736724506) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269787) (lf 3285391) (lf 8781713116566119088160) (lf 1269787)) (node (lf 2023591) (lf 6862945485923151052828) (lf 2023591) (lf 2023591)) (node (lf 16846135515) (lf 12616958003) (lf 16846135515) (lf 16846135515)) (node (lf 16980549861) (lf 1044956069225103452) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572064459407374) (lf 16913031292) (lf 990899676335702084) (lf 86441664369572064459407374)) (node (lf 106115557187741) (lf 8265006123018195828766) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329633) (lf 639588122027474952) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664527069) (lf 8117459183229922230286) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1543626759) (lf 3211535) (lf 8707863083279293595668) (lf 1543626759)) (node (lf 26940786663433) (lf 139648178307096) (lf 8781650099156684619868) (lf 26940786663433)) (node (lf 1026937276696404162) (lf 135799619289108) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835915977) (lf 8781541966586139164680) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516071190675) (lf 3211591) (lf 9445777885523826507802) (lf 99516071190675)) (node (lf 35737416605737) (lf 13423296570) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698602707) (lf 891811142845382682) (lf 14698602707) (lf 14698602707)) (node (lf 8657952849) (lf 999887087602483232) (lf 8657952849) (lf 8657952849))) (node (node (lf 8043618172539944263818) (lf 3187075) (lf 8707755012281399296048) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 1116978477548273692) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 1112518863486812228) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 13872528070710259515496) (lf 6936642382528994508814) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 122608365592719) (lf 878304192388087836) (lf 8560289157077627813956) (lf 122608365592719)) (node (lf 4362592287) (lf 864790088797028396) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668512) (lf 5682236760618164142088) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358985951) (lf 8781695092272004923406) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1188972292462395396) (lf 3195163) (lf 7305703371390492999706) (lf 1188972292462395396)) (node (lf 15637815465) (lf 139648446742556) (lf 15637815465) (lf 15637815465)) (node (lf 128106595147913) (lf 1146999) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960547) (lf 8781650052977196253192) (lf 7449960547) (lf 7449960547))) (node (node (lf 2080579607) (lf 3473749) (lf 107762877497376) (lf 2080579607)) (node (lf 417811) (lf 15436677222) (lf 417811) (lf 417811)) (node (lf 134705007206549) (lf 135800424103968) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007715) (lf 12617613372) (lf 1007715) (lf 1007715))) (node (node (lf 103914654638235) (lf 10201096216) (lf 8707854091473201627184) (lf 103914654638235)) (node (lf 138001528610971) (lf 8412553052910864777244) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298167940976408625308) (lf 130853897093200) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114833147) (lf 8191048001141289992206) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756967207516225564) (lf 864777999202385950) (lf 127556637229126) (lf 10625756967207516225564)) (node (lf 17114325151) (lf 9297996781644673400884) (lf 17114325151) (lf 17114325151)) (node (lf 13134568226422340206660) (lf 7305577260705321746440) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 70927023841377) (lf 87970862596116) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 112160656171146) (lf 3244331) (lf 8191237158922709663770) (lf 112160656171146)) (node (lf 1342130966965370924) (lf 102265856147496) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925325) (lf 693632415926796302) (lf 1925325) (lf 1925325)) (node (lf 8389500973) (lf 1152999579328708622) (lf 8389500973) (lf 8389500973))) (node (node (lf 10330428900450345598996) (lf 3342687) (lf 127554087092256) (lf 10330428900450345598996)) (node (lf 516153) (lf 136354877866086) (lf 516153) (lf 516153)) (node (lf 1108007568553951430) (lf 12013928496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9224480056518695862450) (lf 1062958373106712646) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121508719730829) (lf 12483387450) (lf 12617121852) (lf 121508719730829)) (node (lf 68723570860061) (lf 9150593952646429409308) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025162911) (lf 1112516666074136668) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658419772) (lf 8191147080333092323342) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1008911880453079196) (lf 1144021520219095098) (lf 17180917840) (lf 1008911880453079196)) (node (lf 106115557171377) (lf 1117015866312949856) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074085041039229124) (lf 6936696422425988169736) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70926620958785) (lf 7231970434992514236436) (lf 70926620958785) (lf 70926620958785)))))) (node (node (node (node (node (lf 155653) (lf 141304358969569) (lf 107762072190996) (lf 155653)) (node (lf 811043) (lf 125357748936804) (lf 1153042459476590672) (lf 811043)) (node (lf 141300197728417) (lf 1117019164847833190) (lf 141300197728417) (lf 141300197728417)) (node (lf 108203214755541699262988326) (lf 8117288043145546956808) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1216014783430647814) (lf 3391797) (lf 891797393983979546) (lf 1216014783430647814)) (node (lf 7315365933) (lf 126455112319016) (lf 7315365933) (lf 7315365933)) (node (lf 1794187) (lf 1112477078823108628) (lf 1794187) (lf 1794187)) (node (lf 1135037413930598604) (lf 882786900220870676) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 88520954929289) (lf 3391845) (lf 8560280130087163756576) (lf 88520954929289)) (node (lf 1564857) (lf 837753097467297816) (lf 1564857) (lf 1564857)) (node (lf 1794139) (lf 1112511165563125808) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 122055186694224) (lf 8121131061) (lf 8121131061))) (node (node (lf 8117414155484147122316) (lf 1638595) (lf 130854501072956) (lf 8117414155484147122316)) (node (lf 68723839311917) (lf 9298185919634883772444) (lf 68723839311917) (lf 68723839311917)) (node (lf 1144037465621479638) (lf 1112518865231642718) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224768221) (lf 103363622961166) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1597587) (lf 3318163) (lf 120956211920916) (lf 1597587)) (node (lf 11342766243) (lf 86871619387416) (lf 127558247841886) (lf 11342766243)) (node (lf 1859779) (lf 12013600776) (lf 1859779) (lf 1859779)) (node (lf 66527500755045) (lf 8781496930589865377800) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7748434236364146507923) (lf 3440961) (lf 8191345245313766752282) (lf 7748434236364146507923)) (node (lf 1071961176731410598) (lf 102266258800686) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449862223) (lf 1112518860265586708) (lf 7449862223) (lf 7449862223)) (node (lf 139654017663206) (lf 990876589812842522) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10404368998033204142098) (lf 3391859) (lf 107763951239216) (lf 10404368998033204142098)) (node (lf 3825639465) (lf 8486258964412544385052) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 999902483382517820) (lf 14698569883) (lf 14698569883)) (node (lf 16443416757) (lf 1062971567246245982) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357582479) (lf 864774700667502616) (lf 1153029265336959044) (lf 88521357582479)) (node (lf 106115557138589) (lf 1035937876733116456) (lf 106115557138589) (lf 106115557138589)) (node (lf 12987084341976450695248) (lf 846753704886894600) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445872513900345000124) (lf 127552879132686) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134560903) (lf 3358995) (lf 8781713109969049321492) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 98966515908636) (lf 8781713149551467921500) (lf 10920940896786378440712)) (node (lf 12027736546106338197510) (lf 96766419460144) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474212521) (lf 1062924286098538504) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516339658901) (lf 3244363) (lf 8117360113933724549152) (lf 99516339658901)) (node (lf 106114751783081) (lf 138550948364346) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132995625029) (lf 10335739930) (lf 51132995625029) (lf 51132995625029)) (node (lf 8657936465) (lf 882802293383659568) (lf 8657936465) (lf 8657936465))) (node (node (lf 33537319477275) (lf 3441021) (lf 1044931877553176624) (lf 33537319477275)) (node (lf 12416524441) (lf 900815593455075356) (lf 12416524441) (lf 12416524441)) (node (lf 123709890928845) (lf 1062958375723958342) (lf 123709890928845) (lf 123709890928845)) (node (lf 141303956283625) (lf 8559955861018387841038) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140627843072142) (lf 954870333855924252) (lf 9445777908613570691140) (lf 8191210140627843072142)) (node (lf 8523341871) (lf 1144019866924613676) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 7305550239107557474312) (lf 15504023779) (lf 15504023779)) (node (lf 140204578824415) (lf 6936669407425293664276) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 110511187370119) (lf 3440927) (lf 8560081968405024210970) (lf 110511187370119)) (node (lf 128105521225897) (lf 102265185058846) (lf 128105521225897) (lf 128105521225897)) (node (lf 1044945627757707400) (lf 127555362455656) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726115) (lf 693632417336082446) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893319) (lf 3490135) (lf 9445615759235775758368) (lf 10268893319)) (node (lf 1482805) (lf 138552693194836) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 990879886938439712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007267) (lf 13154484292) (lf 2007267) (lf 2007267))) (node (node (lf 103914386186381) (lf 10603749406) (lf 8707908134668730171440) (lf 103914386186381)) (node (lf 1126004372998078618) (lf 1008916278163537948) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001951) (lf 14899634270) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816731) (lf 6493974567954688507918) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863954589) (lf 1035935127954047016) (lf 8707863110767084290118) (lf 123705863954589)) (node (lf 70922862567473) (lf 1144024268595511348) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906676963) (lf 8707529810309797806088) (lf 15906676963) (lf 15906676963)) (node (lf 8658083937) (lf 8781370836397368541204) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 286739) (lf 141304224751809) (lf 8707745989688981749780) (lf 286739)) (node (lf 15369314467) (lf 1135024763170685014) (lf 1153043558988234832) (lf 15369314467)) (node (lf 141300197630113) (lf 9372063005305799114848) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777095) (lf 8781370829800298774536) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95667109314694) (lf 3408183) (lf 10335420442) (lf 95667109314694)) (node (lf 7449485359) (lf 11677319212) (lf 7449485359) (lf 7449485359)) (node (lf 15906480325) (lf 891811142442729492) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598604) (lf 990873291277959188) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 101715631349897) (lf 3359079) (lf 8560289137286418513952) (lf 101715631349897)) (node (lf 1564851) (lf 900822190256504856) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 1112518862144634928) (lf 6241869851) (lf 6241869851)) (node (lf 7852564565) (lf 14765097052) (lf 7852564565) (lf 7852564565))) (node (node (lf 52229017165851) (lf 15033983072) (lf 8781641074365243818044) (lf 52229017165851)) (node (lf 68723570810909) (lf 9372080982320913285148) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144036915530088606) (lf 1071984266676387944) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139105067049149) (lf 107761669537806) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 130851816718356) (lf 4630585349)) (node (lf 11745419427) (lf 105563317338136) (lf 129757942218856) (lf 11745419427)) (node (lf 1459221259480481796) (lf 1062947927477813256) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500754985) (lf 8560172030501967134728) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83417800140907063963435012) (lf 3178821) (lf 9445723842328297963546) (lf 83417800140907063963435012)) (node (lf 1071961176664227982) (lf 138550143057966) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 184724396580942) (lf 1153057304226037780) (lf 184724396580942) (lf 184724396580942)) (node (lf 1144045712696983726) (lf 1071941383105658906) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 102815008792731) (lf 3375481) (lf 8707746005082144538672) (lf 102815008792731)) (node (lf 4362543129) (lf 810733698323677212) (lf 4362543129) (lf 4362543129)) (node (lf 53332555817045) (lf 1112497972765573188) (lf 53332555817045) (lf 53332555817045)) (node (lf 974951) (lf 1071984264059142248) (lf 974951) (lf 974951))) (node (node (lf 122608365609119) (lf 711654512359882780) (lf 129755526299716) (lf 122608365609119)) (node (lf 864795044787683484) (lf 9371954888128416448552) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 141302345490653) (lf 990868892963012616) (lf 141302345490653) (lf 141302345490653)) (node (lf 2089087) (lf 8560280120191559106574) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3326229) (lf 720660608143589402) (lf 11208351879)) (node (lf 11342766217) (lf 116558702215196) (lf 8781695136252470034526) (lf 11342766217)) (node (lf 1035945575462789314) (lf 108861046964275) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1049465172316979368) (lf 130851011411976) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 810733705035423890) (lf 3178833) (lf 7231970441589584003104) (lf 810733705035423890)) (node (lf 12886352046) (lf 123158187999296) (lf 12886352046) (lf 12886352046)) (node (lf 64327135043605) (lf 1044919782925033498) (lf 64327135043605) (lf 64327135043605)) (node (lf 8657903665) (lf 990888684440748080) (lf 8657903665) (lf 8657903665))) (node (node (lf 51131384569883) (lf 3383707) (lf 122057602613296) (lf 51131384569883)) (node (lf 1531963) (lf 7084360458003596869660) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 120958292295760) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284664) (lf 5903651735997144842254) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53328528793625) (lf 1035935127148740636) (lf 990900775847329862) (lf 53328528793625)) (node (lf 12953575583) (lf 1008923970718318636) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 8559928836122088685576) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099734106302) (lf 8559982885914686996500) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 109962438189190) (lf 3277089) (lf 103364428267546) (lf 109962438189190)) (node (lf 3959808045) (lf 123155906297886) (lf 3959808045) (lf 3959808045)) (node (lf 876623) (lf 129751768293484) (lf 876623) (lf 876623)) (node (lf 1126030764565946594) (lf 882783601685987342) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10671546503) (lf 3244381) (lf 990879885126402080) (lf 10671546503)) (node (lf 12685090997) (lf 126458870415456) (lf 12685090997) (lf 12685090997)) (node (lf 12618104422856248672278) (lf 1044923082466983968) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023635) (lf 1062957273595084868) (lf 2023635) (lf 2023635))) (node (node (lf 121506840682645) (lf 1138732) (lf 107764756545596) (lf 121506840682645)) (node (lf 35738222026781) (lf 1135017067730141212) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364418591) (lf 15839158380) (lf 69825364418591) (lf 69825364418591)) (node (lf 9372081034554964132026) (lf 8191075022739054264334) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677893785) (lf 123154631229484) (lf 8781713137456840015942) (lf 106113677893785)) (node (lf 96718788228421268288241696) (lf 8412724209487914467392) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906709733) (lf 7305604282303086018568) (lf 15906709733) (lf 15906709733)) (node (lf 70926889590881) (lf 792714903646765076) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1138823) (lf 1157564759124410560) (lf 8707754996888236507156) (lf 1138823)) (node (lf 15302197410) (lf 1117018065000661092) (lf 1071986461069115472) (lf 15302197410)) (node (lf 9445602264933595480224) (lf 135799082385416) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143297191) (lf 8117360100739585015816) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812111379) (lf 3522875) (lf 1062934181703188506) (lf 1812111379)) (node (lf 97318524477583) (lf 1638444) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480269) (lf 990890334245060628) (lf 15906480269) (lf 15906480269)) (node (lf 7449960495) (lf 1153002877863591956) (lf 7449960495) (lf 7449960495))) (node (node (lf 828746454143238280) (lf 3195245) (lf 8707908125872637149216) (lf 828746454143238280)) (node (lf 1564823) (lf 9371657643955939688476) (lf 1564823) (lf 1564823)) (node (lf 8255135771) (lf 882808893070671932) (lf 8255135771) (lf 8255135771)) (node (lf 16712114405) (lf 15973056622) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915343) (lf 16644137080) (lf 8707755023276515573828) (lf 52228882915343)) (node (lf 95509714816837451367415836) (lf 1008893184392396830) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332690051105) (lf 1112519965682810988) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224653533) (lf 8707745986390446866446) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1543577607) (lf 3260681) (lf 8781641052375011262484) (lf 1543577607)) (node (lf 15503515783) (lf 125354526933016) (lf 140753327095916) (lf 15503515783)) (node (lf 125908377247941) (lf 1071931486091722760) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121032745) (lf 8117459179931387346952) (lf 8121032745) (lf 8121032745))) (node (node (lf 83418980840616371454885892) (lf 3293509) (lf 9445732849527552720922) (lf 83418980840616371454885892)) (node (lf 3288719405) (lf 123157382692916) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 846775146571595802) (lf 14430150867) (lf 14430150867)) (node (lf 7449976881) (lf 87970326118432) (lf 7449976881) (lf 7449976881))) (node (node (lf 120409073901723) (lf 3473785) (lf 8117459201921619902512) (lf 120409073901723)) (node (lf 8120639513) (lf 954848888547016732) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 16577495108) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023655) (lf 1153052355886841966) (lf 2023655) (lf 2023655))) (node (node (lf 122606218076303) (lf 85771235459100) (lf 8707854102468317904964) (lf 122606218076303)) (node (lf 1135012671898681500) (lf 9298275998224501112872) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 140752589668572) (lf 1071933686255829000) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711704186634616894) (lf 8707863079980758712334) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7305658333200028598407) (lf 3490073) (lf 8707583863400931000346) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 126454307012636) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035945575395639430) (lf 16577036368) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 8781641045777941495816) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087519273109) (lf 3342673) (lf 8707709967489032486944) (lf 954862087519273109)) (node (lf 434227) (lf 14228717652) (lf 434227) (lf 434227)) (node (lf 117112149942421) (lf 1071955127940530202) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007733) (lf 1071953477733564464) (lf 1007733) (lf 1007733))) (node (node (lf 51131384569877) (lf 3506559) (lf 140749300564016) (lf 51131384569877)) (node (lf 105016045559963) (lf 900822190524940316) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811344028) (lf 135805256138832) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8523849851) (lf 693632413309550606) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625612834976808796184) (lf 1135014318951071772) (lf 1071965570347958342) (lf 10625612834976808796184)) (node (lf 17114325179) (lf 1144037459110920236) (lf 17114325179) (lf 17114325179)) (node (lf 59930430971973) (lf 5903624711100845686792) (lf 59930430971973) (lf 59930430971973)) (node (lf 2105473) (lf 6493974571253223391252) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1171595) (lf 3457321) (lf 882790194729222170) (lf 1171595)) (node (lf 7181131811) (lf 11274649640) (lf 7181131811) (lf 7181131811)) (node (lf 1486246157188972610) (lf 140754065391744) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 68726792478821) (lf 1044913188271620110) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1253401) (lf 3162463) (lf 1153009474127659040) (lf 1253401)) (node (lf 16443220149) (lf 126459138850916) (lf 16443220149) (lf 16443220149)) (node (lf 122609976631447) (lf 1153009474127978528) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 990900779068653638) (lf 1859795) (lf 1859795))) (node (node (lf 103914386137229) (lf 13087653934) (lf 9445615774628938547260) (lf 103914386137229)) (node (lf 68723570860085) (lf 8265105201110486532124) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424395685918) (lf 17180917811) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889361469) (lf 7231916388498450808846) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 864779649745649816) (lf 954865384912748602) (lf 15570108496) (lf 864779649745649816)) (node (lf 106115691323553) (lf 9298276011418640646208) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443613413) (lf 8559982879317617229832) (lf 16443613413) (lf 16443613413)) (node (lf 70926889394241) (lf 8560081965106489327636) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1204363) (lf 1157563659344150720) (lf 1044916484390387732) (lf 1204363)) (node (lf 1368103) (lf 1144050654123114616) (lf 127558113624156) (lf 1368103)) (node (lf 581699) (lf 846775145363636232) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 103363220307976) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 3309885) (lf 127553684439066) (lf 14161191059)) (node (lf 131403519221903) (lf 15301640236) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465167) (lf 1112516661242298388) (lf 5436465167) (lf 5436465167)) (node (lf 69826438291503) (lf 882790198755754010) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 32437673631771) (lf 3441009) (lf 9445795903220870905888) (lf 32437673631771)) (node (lf 2023575) (lf 7084306414808068325404) (lf 2023575) (lf 2023575)) (node (lf 14832853147) (lf 12617932860) (lf 14832853147) (lf 14832853147)) (node (lf 16980549845) (lf 1062970467734618204) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615255) (lf 17046790270) (lf 999906875724660804) (lf 88521357615255)) (node (lf 139101174472891) (lf 9150539910550412492830) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313297) (lf 666609719791747080) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527037) (lf 9530114062) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 8781650059574266019860) (lf 2617368583)) (node (lf 31339370061833) (lf 86871887822876) (lf 9445732885811436437596) (lf 31339370061833)) (node (lf 1026937276964839618) (lf 98416626597914) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136904835915945) (lf 9127460872) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 117108257235091) (lf 3227975) (lf 8781713113267584204826) (lf 117108257235091)) (node (lf 3288703017) (lf 116560715481146) (lf 3288703017) (lf 3288703017)) (node (lf 14430134419) (lf 98416626106394) (lf 14430134419) (lf 14430134419)) (node (lf 8657952817) (lf 1044923083876270112) (lf 8657952817) (lf 8657952817))) (node (node (lf 8043618171440365453450) (lf 3219847) (lf 8781541988576371720240) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 1134992876326191132) (lf 16711622837) (lf 16711622837)) (node (lf 12839492372788973043740) (lf 135802974240838) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 113643749955258445950943288) (lf 7231790287708884205582) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7010483411371519295630) (lf 864776899690758172) (lf 8707863109667572662340) (lf 7010483411371519295630)) (node (lf 8523358271) (lf 1135006070465789996) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652128) (lf 5903597689503081414664) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358985919) (lf 8781713106670514438158) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9740061028098481635332) (lf 3244315) (lf 792718202181648410) (lf 9740061028098481635332)) (node (lf 12416524425) (lf 92369580261406) (lf 12416524425) (lf 12416524425)) (node (lf 128106595131529) (lf 2023564) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255299691) (lf 8707908112678497615880) (lf 8255299691) (lf 8255299691))) (node (node (lf 5838675991) (lf 3359063) (lf 8117450185926272122912) (lf 5838675991)) (node (lf 1482931) (lf 16644636792) (lf 1482931) (lf 1482931)) (node (lf 134704470204565) (lf 10737836064) (lf 134704470204565) (lf 134704470204565)) (node (lf 811091) (lf 990895281510514748) (lf 811091) (lf 811091))) (node (node (lf 121506840682651) (lf 13087473688) (lf 8781641067768174051376) (lf 121506840682651)) (node (lf 855787295844221082) (lf 9150422815860589019164) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 135805658841168) (lf 1826911) (lf 1826911)) (node (lf 16980599019) (lf 8559982882616152113166) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756967207516225560) (lf 1008893187278503966) (lf 129755660517446) (lf 10625756967207516225560)) (node (lf 9371810785588751483038) (lf 9298023803242437673012) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604257418583777348) (lf 666607517010395144) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 70927023841345) (lf 8117288049742616723476) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13691363466) (lf 3260715) (lf 8560172040397571784730) (lf 13691363466)) (node (lf 1342130966965354530) (lf 105564391079976) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1679499) (lf 1112485874513608718) (lf 1679499) (lf 1679499)) (node (lf 68726792429613) (lf 693635715870965780) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10330428896601853558792) (lf 3375457) (lf 129753110380576) (lf 10330428896601853558792)) (node (lf 466983) (lf 138555109113976) (lf 466983) (lf 466983)) (node (lf 1108007568553951382) (lf 16577331248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007157) (lf 1071965572361470022) (lf 2007157) (lf 2007157))) (node (node (lf 6936696433977169445004) (lf 13087752250) (lf 120958896275516) (lf 6936696433977169445004)) (node (lf 35738221977645) (lf 9298167905236374257692) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862815) (lf 1062970470351863900) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658288700) (lf 8560081961807954444302) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1008911880453079192) (lf 1008911878976176192) (lf 999920069864292432) (lf 1008911880453079192)) (node (lf 106115557171361) (lf 1135030264822464608) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 7231844327605877866504) (lf 1892455) (lf 1892455)) (node (lf 8657838145) (lf 103364025614356) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 155655) (lf 141304358969537) (lf 8117450179329202356244) (lf 155655)) (node (lf 1368227) (lf 126457260564582) (lf 1044957166320730192) (lf 1368227)) (node (lf 106115288670369) (lf 9150593983432754987092) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118569510) (lf 8191075019440519381000) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1216014783430770703) (lf 3473717) (lf 108861986488346) (lf 1216014783430770703)) (node (lf 59927477755949) (lf 136350717116456) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925259) (lf 1112485874916261908) (lf 1925259) (lf 1925259)) (node (lf 138554371817700) (lf 891794099475628052) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 88520954912905) (lf 3424613) (lf 8707854082677108604960) (lf 88520954912905)) (node (lf 1515687) (lf 954846689523761176) (lf 1515687) (lf 1515687)) (node (lf 6376104027) (lf 1062946276330856496) (lf 6376104027) (lf 6376104027)) (node (lf 8389566565) (lf 127552744915024) (lf 8389566565) (lf 8389566565))) (node (node (lf 8117414157133615890572) (lf 14228676692) (lf 140750105870396) (lf 8117414157133615890572)) (node (lf 68723839311901) (lf 9150620974244193681436) (lf 68723839311901) (lf 68723839311901)) (node (lf 1008928926708973726) (lf 1071978769118249054) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224768189) (lf 8560136005003482988558) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1597603) (lf 3326211) (lf 122055723565076) (lf 1597603)) (node (lf 11745435815) (lf 10200907800) (lf 129757271130206) (lf 11745435815)) (node (lf 1613893) (lf 990890333439754248) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 7305793433487435923464) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1220629) (lf 3506497) (lf 8560280126788628873242) (lf 1220629)) (node (lf 1071953480082833550) (lf 13423198254) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6375989263) (lf 1071938082557026324) (lf 6375989263) (lf 6375989263)) (node (lf 131407344877742) (lf 999883789067599898) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10404369013426501156891) (lf 3473779) (lf 8117450194722365145136) (lf 10404369013426501156891)) (node (lf 3825639449) (lf 9150341751067296202780) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 1062952878165819452) (lf 16846119067) (lf 16846119067)) (node (lf 9298276040562678857908) (lf 1071978766501003358) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606352326807) (lf 1008889888743620632) (lf 120959433146436) (lf 122606352326807)) (node (lf 139101174472885) (lf 1117002670025932840) (lf 139101174472885) (lf 139101174472885)) (node (lf 12987084341976450695200) (lf 882782501905924104) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513899808129212) (lf 129751902421006) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208302727) (lf 3195157) (lf 9445795896623801139220) (lf 11208302727)) (node (lf 89464347826477860678582280) (lf 102265050841116) (lf 9445795936206219739228) (lf 89464347826477860678582280)) (node (lf 127008023060679) (lf 135801498337328) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 1152996279988125704) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117108525703317) (lf 3260747) (lf 8191147090228696973344) (lf 117108525703317)) (node (lf 105564995961000) (lf 139650460008506) (lf 105564995961000) (lf 105564995961000)) (node (lf 46734814781461) (lf 16577151002) (lf 46734814781461) (lf 46734814781461)) (node (lf 8657936433) (lf 891809492638416944) (lf 8657936433) (lf 8657936433))) (node (node (lf 51129505521691) (lf 3473789) (lf 1062946276331094064) (lf 51129505521691)) (node (lf 16711622825) (lf 8412499009715336232988) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 1071965574978715718) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956185273) (lf 8707529813608332689422) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191210140077751713934) (lf 963877533110681628) (lf 8781713136357328388164) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 123158724870188) (lf 8523341855) (lf 8523341855)) (node (lf 15772459235) (lf 78074452492296) (lf 15772459235) (lf 15772459235)) (node (lf 140204578824383) (lf 7305604288900155785236) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 110512261243017) (lf 3490079) (lf 8707655920994969059354) (lf 110512261243017)) (node (lf 128104984289417) (lf 13423067166) (lf 128104984289417) (lf 128104984289417)) (node (lf 127556839325832) (lf 135805256433768) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846266603) (lf 720654015100354574) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429659287) (lf 3539287) (lf 891800692518862880) (lf 14429659287)) (node (lf 11363716799950966136882) (lf 123159664394326) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9003002017000365523092) (lf 999887084515123232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007251) (lf 990899679557025860) (lf 2007251) (lf 2007251))) (node (node (lf 121506572230797) (lf 13087522846) (lf 8781695110963702595632) (lf 121506572230797)) (node (lf 1548349) (lf 1026930676673052700) (lf 1548349) (lf 1548349)) (node (lf 69825498701855) (lf 16577708126) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 6936696425724523053070) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677910169) (lf 1116999921246863400) (lf 8781650087062056714310) (lf 106113677910169)) (node (lf 70922862567457) (lf 8412670162993851039802) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369789637) (lf 8781316786604770230280) (lf 15369789637) (lf 15369789637)) (node (lf 8658083905) (lf 9445453623052120358932) (lf 8658083905) (lf 8658083905))))) (node (node (node (node (lf 548883) (lf 141304224555201) (lf 8781532965983954173972) (lf 548883)) (node (lf 15369412771) (lf 1117015862219309152) (lf 1062977062656868432) (lf 15369412771)) (node (lf 7121298999747529801888) (lf 9150621013826612281444) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407277777063) (lf 9445453616455050592264) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95668115988618) (lf 3424567) (lf 990876586591518746) (lf 95668115988618)) (node (lf 3154436111) (lf 12080021548) (lf 3154436111) (lf 3154436111)) (node (lf 13758931085) (lf 135799618797588) (lf 13758931085) (lf 13758931085)) (node (lf 138554371768524) (lf 1044916486806503444) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 6789122479188201341064) (lf 3408231) (lf 8707863089876363362336) (lf 6789122479188201341064)) (node (lf 1466535) (lf 9371810764144247308312) (lf 1466535) (lf 1466535)) (node (lf 6376087635) (lf 1112519961656279088) (lf 6376087635) (lf 6376087635)) (node (lf 7852564533) (lf 14899314782) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022421519) (lf 15301959780) (lf 8781695117560772362300) (lf 18144022421519)) (node (lf 68723570745373) (lf 7822176178857304195102) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 1112519965414375528) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 8117450176030667472910) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 140747421515796) (lf 4630683653)) (node (lf 15503515811) (lf 13423018008) (lf 130857453863016) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 1112518859460280328) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032805) (lf 8707745983091911983112) (lf 8121032805) (lf 8121032805))) (node (node (lf 83418980732527781374738436) (lf 3195205) (lf 8560289133987883630618) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 792718200235491354) (lf 1728595) (lf 1728595)) (node (lf 7449976937) (lf 1153006176398475290) (lf 7449976937) (lf 7449976937))) (node (node (lf 120407194837147) (lf 3408249) (lf 8781532981377116962864) (lf 120407194837147)) (node (lf 8120705081) (lf 837755296490553372) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 107764152664132) (lf 68725987057749) (lf 68725987057749)) (node (lf 974935) (lf 1153049057351958632) (lf 974935) (lf 974935))) (node (node (lf 87421577519247) (lf 878288799225069596) (lf 130855037943876) (lf 87421577519247)) (node (lf 1135012671898730676) (lf 8486529186987256873000) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123710025212065) (lf 999876092217769992) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023726687) (lf 8707854072781503954958) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 87971265249306) (lf 13355835527)) (node (lf 15637749927) (lf 117658213859356) (lf 8781713150650979549278) (lf 15637749927)) (node (lf 963880284776317062) (lf 108863664783430) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117020816129196200) (lf 8191345235418162102280) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 954848893111279762) (lf 3211601) (lf 103364830920736) (lf 954848893111279762)) (node (lf 105564995961000) (lf 136352327729216) (lf 105564995961000) (lf 105564995961000)) (node (lf 12544308438262509879316) (lf 1044919783932100634) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7047094321) (lf 999895883695505456) (lf 7047094321) (lf 7047094321))) (node (node (lf 33537319477269) (lf 3408255) (lf 127555160834096) (lf 33537319477269)) (node (lf 4228358203) (lf 900818891990007836) (lf 4228358203) (lf 4228358203)) (node (lf 139103053652125) (lf 135804450734160) (lf 139103053652125) (lf 139103053652125)) (node (lf 1121531563521933496) (lf 6493947546356924235790) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53330676293663) (lf 1116978478823964700) (lf 999907975236288582) (lf 53330676293663)) (node (lf 17114341567) (lf 1144031961552699436) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 8707502788712033533960) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881521099733975230) (lf 8707556838504631844884) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 900812294652502150) (lf 3326241) (lf 8117414153830718210074) (lf 900812294652502150)) (node (lf 3959791651) (lf 136350046027806) (lf 3959791651) (lf 3959791651)) (node (lf 745539) (lf 135805524869228) (lf 745539) (lf 745539)) (node (lf 1941613) (lf 9530605582) (lf 1941613) (lf 1941613))) (node (node (lf 14429708439) (lf 3277149) (lf 999887084515360800) (lf 14429708439)) (node (lf 12416622741) (lf 136354475212896) (lf 12416622741) (lf 12416622741)) (node (lf 12618104419007622332438) (lf 1112516662047604768) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056419) (lf 1071964472849842244) (lf 2056419) (lf 2056419))) (node (node (lf 103914654638221) (lf 548908) (lf 8117450201319434911804) (lf 103914654638221)) (node (lf 68723839311931) (lf 1144024266984898588) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364353055) (lf 16577822828) (lf 69825364353055) (lf 69825364353055)) (node (lf 2072701) (lf 8560009904213916385294) (lf 2072701) (lf 2072701))) (node (node (lf 123705863938201) (lf 136352529055788) (lf 9445795924111591833670) (lf 123705863938201)) (node (lf 96718788228421268019740704) (lf 9150593972437638709312) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443580645) (lf 84671522357256) (lf 16443580645) (lf 16443580645)) (node (lf 70926889590849) (lf 96766955749396) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1204359) (lf 9482770506747171569856) (lf 8781541973183208931348) (lf 1204359)) (node (lf 125356406538402) (lf 1117019164512288870) (lf 1153051255569743952) (lf 125356406538402)) (node (lf 9445602264933327044768) (lf 639585921863368712) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266394310) (lf 8560081958509419560968) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 82814444134824463330082835) (lf 3178813) (lf 1153006175592775706) (lf 82814444134824463330082835)) (node (lf 131403519221927) (lf 14227767340) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465223) (lf 999897533499818004) (lf 5436465223) (lf 5436465223)) (node (lf 8523735143) (lf 720660612170121242) (lf 8523735143) (lf 8523735143))) (node (node (lf 828750302635278472) (lf 3244397) (lf 8781695102167609573408) (lf 828750302635278472)) (node (lf 2023615) (lf 756690502258327580) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 1112496872717058108) (lf 14967087323) (lf 14967087323)) (node (lf 16712114389) (lf 17181016192) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882882575) (lf 16644595832) (lf 8781541999571487998020) (lf 52228882882575)) (node (lf 95509714830349899516968988) (lf 1144001175226777630) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329681) (lf 1153051258992459884) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653501) (lf 8781532962685419290638) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 9445723839029763080212) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 126454038577176) (lf 8560289170271767347292) (lf 8486285992611741450374)) (node (lf 954875284611965122) (lf 1112519958971924488) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 128108608659657) (lf 8191246156226359771144) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 83418980840616371656237060) (lf 3342661) (lf 8707908122574102265882) (lf 83418980840616371656237060)) (node (lf 3288719401) (lf 138550545711156) (lf 3288719401) (lf 3288719401)) (node (lf 14698586323) (lf 882803943590625306) (lf 14698586323) (lf 14698586323)) (node (lf 8657952873) (lf 10738565152) (lf 8657952873) (lf 8657952873))) (node (node (lf 6862900449933387776138) (lf 3506553) (lf 8191246178216592326704) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 1008892084880769052) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 1112510067393658948) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023639) (lf 5682263785514463297550) (lf 2023639) (lf 2023639))) (node (node (lf 122608365592731) (lf 878297595318222876) (lf 8781641078763290329156) (lf 122608365592731)) (node (lf 4362592315) (lf 9372080988917983051816) (lf 4362592315) (lf 4362592315)) (node (lf 123709958095008) (lf 1152998479548645384) (lf 123709958095008) (lf 123709958095008)) (node (lf 115457138711701987074490430) (lf 8781650056275731136526) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1122313) (lf 3522841) (lf 9445453626350655242266) (lf 1122313)) (node (lf 12416589993) (lf 136349911810076) (lf 12416589993) (lf 12416589993)) (node (lf 128106595147973) (lf 1146931) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255283307) (lf 9445723832432693313544) (lf 8255283307) (lf 8255283307))) (node (node (lf 1237015) (lf 3375445) (lf 8781496943784004911136) (lf 1237015)) (node (lf 483379) (lf 15034024032) (lf 483379) (lf 483379)) (node (lf 134705007206597) (lf 1112519960179884058) (lf 134705007206597) (lf 134705007206597)) (node (lf 958563) (lf 882808890453426236) (lf 958563) (lf 958563))) (node (node (lf 88521223397525) (lf 1138755) (lf 8191345257408394657840) (lf 88521223397525)) (node (lf 138001528627387) (lf 7822257242551085383708) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298167940976811278492) (lf 129754385449040) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8389615675) (lf 84671925010446) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756950164884652056) (lf 1144000076588236828) (lf 1153030364848586822) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 1144050653250650156) (lf 12819226783) (lf 12819226783)) (node (lf 64328745918533) (lf 6493920521460625080328) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841401) (lf 6936696429023057936404) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1269899) (lf 3162411) (lf 107762474844186) (lf 1269899)) (node (lf 1342104577880981538) (lf 95668786282536) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1679555) (lf 693632411363393550) (lf 1679555) (lf 1679555)) (node (lf 8389501029) (lf 1062927586781134862) (lf 8389501029) (lf 8389501029))) (node (node (lf 18143619751945) (lf 3211615) (lf 120957017227296) (lf 18143619751945)) (node (lf 16443154581) (lf 136354743648356) (lf 16443154581) (lf 16443154581)) (node (lf 118211661586583) (lf 882802288551682096) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 999907978323411014) (lf 1859763) (lf 1859763))) (node (node (lf 121506572181645) (lf 12080734260) (lf 108864268189756) (lf 121506572181645)) (node (lf 33539064438813) (lf 9371909845535072895004) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862875) (lf 999920075568562268) (lf 140202833862875) (lf 140202833862875)) (node (lf 68726792364093) (lf 96766553096206) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1008894837821505688) (lf 954870335869190202) (lf 15838576720) (lf 1008894837821505688)) (node (lf 141300197744817) (lf 9372062987713613070400) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 8707556831907562078216) (lf 15906676933) (lf 15906676933)) (node (lf 8658034785) (lf 8707655917696434176020) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335435) (lf 3162371) (lf 1062930883168305172) (lf 1335435)) (node (lf 3154452519) (lf 1144050657881211000) (lf 129757136912476) (lf 3154452519)) (node (lf 1614019) (lf 882803942382665736) (lf 1614019) (lf 1614019)) (node (lf 9076870067985174806694) (lf 8117414143935113560072) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 3326269) (lf 129752707727386) (lf 10403111059)) (node (lf 131403384938639) (lf 16643981356) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989319) (lf 1062930883168067604) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 891797398010511386) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 50031738740763) (lf 3457393) (lf 103365904662576) (lf 50031738740763)) (node (lf 9076653869361316282518) (lf 900812294920142876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 12617441340) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 1071977666989375580) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357615247) (lf 17047249022) (lf 1044942872669454404) (lf 88521357615247)) (node (lf 103916399665309) (lf 7822257249148155150376) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332555735073) (lf 693631317556019208) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104664395965) (lf 1044913185855504398) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4764852231) (lf 3260687) (lf 8707908119275567382548) (lf 4764852231)) (node (lf 57727649128457) (lf 92369446043676) (lf 8707908158857985982556) (lf 57727649128457)) (node (lf 1630279) (lf 135800021942298) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 990866690986868744) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516339626131) (lf 3342663) (lf 7231916398394055458848) (lf 99516339626131)) (node (lf 4362477613) (lf 123157785346106) (lf 4362477613) (lf 4362477613)) (node (lf 14698569875) (lf 135800021450778) (lf 14698569875) (lf 14698569875)) (node (lf 7449747505) (lf 1062937482385784864) (lf 7449747505) (lf 7449747505))) (node (node (lf 8043618172539877081226) (lf 3375485) (lf 11811815472) (lf 8043618172539877081226)) (node (lf 12953526441) (lf 1144000075715149852) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441811996) (lf 13289021510) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 13872528070710259515448) (lf 81373390077966) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8191075032088930599054) (lf 109961632899100) (lf 8781650085962545086532) (lf 8191075032088930599054)) (node (lf 4228341791) (lf 864793387331960876) (lf 4228341791) (lf 4228341791)) (node (lf 1859683) (lf 6493893499862860808200) (lf 1859683) (lf 1859683)) (node (lf 141304358887647) (lf 9445795893325266255886) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1188972293469052934) (lf 3277083) (lf 96767358402586) (lf 1188972293469052934)) (node (lf 15637881001) (lf 10603560990) (lf 15637881001) (lf 15637881001)) (node (lf 127556839325892) (lf 120958292688988) (lf 127556839325892) (lf 127556839325892)) (node (lf 909419) (lf 8781695088973470040072) (lf 909419) (lf 909419))) (node (node (lf 5838725143) (lf 3408215) (lf 8560172043696106668064) (lf 5838725143)) (node (lf 1532083) (lf 16913072252) (lf 1532083) (lf 1532083)) (node (lf 1098999269653364932) (lf 12013797408) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 111830139851395718072385586) (lf 1044938477039059004) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86322065875085) (lf 10470121500) (lf 8560289146082511536176) (lf 86322065875085)) (node (lf 1126004373065261234) (lf 9297996768450533867548) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690034775) (lf 140754065293392) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980599003) (lf 8707556835206096961550) (lf 16980599003) (lf 16980599003))) (node (node (lf 10625756967207516209176) (lf 1134993976845107230) (lf 130855172161606) (lf 10625756967207516209176)) (node (lf 1581121) (lf 954873084245606452) (lf 1581121) (lf 1581121)) (node (lf 130307766132963) (lf 81372987424776) (lf 130307766132963) (lf 130307766132963)) (node (lf 8658083961) (lf 8191075026037589147668) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1171471) (lf 3309867) (lf 8707745992987516633114) (lf 1171471)) (node (lf 1342130966965370914) (lf 13423149096) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1794243) (lf 12013649934) (lf 1794243) (lf 1794243)) (node (lf 13429788191944845590572) (lf 720657313635237908) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10330428900450345598984) (lf 3440993) (lf 130852622024736) (lf 10330428900450345598984)) (node (lf 516135) (lf 139654620758136) (lf 516135) (lf 516135)) (node (lf 1108003719927611542) (lf 990890336124108848) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389599349) (lf 1153030365654286406) (lf 8389599349) (lf 8389599349))) (node (node (lf 8117288054694580748428) (lf 12886040640) (lf 122058407919676) (lf 8117288054694580748428)) (node (lf 35738221977629) (lf 9371954881531346681884) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699612375) (lf 1112518865097424988) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672121417788) (lf 8707655914397899292686) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1008911880453062808) (lf 1116998270033264704) (lf 1044956066809086032) (lf 1008911880453062808)) (node (lf 141300197728441) (lf 1144037464077221984) (lf 141300197728441) (lf 141300197728441)) (node (lf 61029942616135) (lf 7305631303900850290696) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002361) (lf 8117414150532183326740) (lf 141304359002361) (lf 141304359002361)))))) (node (node (node (node (node (lf 286727) (lf 141304358772929) (lf 8191237155624174780436) (lf 286727)) (node (lf 1859747) (lf 1117009268907638868) (lf 1062971565098647632) (lf 1859747)) (node (lf 141300197695665) (lf 9298167936022699835476) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777123) (lf 8560009900915381501960) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9961593105864873598982) (lf 3522869) (lf 8191246166121964421146) (lf 9961593105864873598982)) (node (lf 1433647) (lf 138549740404776) (lf 1433647) (lf 1433647)) (node (lf 1053962173263921290) (lf 846775146168942612) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 130307833233612) (lf 81373256351764) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 101715631349909) (lf 3457381) (lf 8781641058972081029152) (lf 101715631349909)) (node (lf 1515671) (lf 900818891721572376) (lf 1515671) (lf 1515671)) (node (lf 6241869907) (lf 1062947930162167856) (lf 6241869907) (lf 6241869907)) (node (lf 8389566549) (lf 130851279847504) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 14362894422) (lf 8560280145480326545468) (lf 1302559)) (node (lf 33538661785629) (lf 9298275991627431346204) (lf 33538661785629) (lf 33538661785629)) (node (lf 1144037465621479582) (lf 1112519964743286878) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139105067180253) (lf 8781496933888400261134) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 873787397950750854) (lf 3514795) (lf 127553281785876) (lf 873787397950750854)) (node (lf 11342766215) (lf 95667712540696) (lf 130856782774366) (lf 11342766215)) (node (lf 1459221260487139394) (lf 1112510063367127048) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8121032807) (lf 882780299124572168) (lf 8121032807) (lf 8121032807))) (node (node (lf 46730922074131) (lf 3522881) (lf 8707854079378573721626) (lf 46730922074131)) (node (lf 1071961176731410574) (lf 123156980039726) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731087) (lf 1071955127537877012) (lf 7449731087) (lf 7449731087)) (node (lf 139654017663150) (lf 1044919785341386778) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10404369013426366930962) (lf 3539315) (lf 8191237171017337569328) (lf 10404369013426366930962)) (node (lf 8120639541) (lf 9297915703657241051164) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 1112518862949941308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991351) (lf 1153043559793819742) (lf 991351) (lf 991351))) (node (node (lf 105014166282383) (lf 1134990678310223896) (lf 122058944790596) (lf 105014166282383)) (node (lf 139101174472861) (lf 9150593959243499175976) (lf 139101174472861) (lf 139101174472861)) (node (lf 12987084341976450596896) (lf 76974941405192) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9335178535360133824700) (lf 130851414065166) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355786375) (lf 3227925) (lf 9445804903823055896596) (lf 13355786375)) (node (lf 10920940896786848227336) (lf 105563585773596) (lf 9445804943405474496604) (lf 10920940896786848227336)) (node (lf 127007083520135) (lf 135802303643708) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117020816129425608) (lf 120955406614536) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117110136316053) (lf 3293515) (lf 8560081971703559094304) (lf 117110136316053)) (node (lf 105564995961000) (lf 13423345728) (lf 105564995961000) (lf 105564995961000)) (node (lf 64327672045637) (lf 990890334647713818) (lf 64327672045637) (lf 64327672045637)) (node (lf 7315529777) (lf 96766419140656) (lf 7315529777) (lf 7315529777))) (node (node (lf 33537051025429) (lf 3539325) (lf 1071953475720052784) (lf 33537051025429)) (node (lf 16711622809) (lf 9297942725255005323292) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928797) (lf 1466448) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058410315284712) (lf 8781316789903305113614) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1318945) (lf 1008892087766876188) (lf 9445795923012080205892) (lf 1318945)) (node (lf 12953575611) (lf 126457259802668) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 8117206978352254140424) (lf 15369789603) (lf 15369789603)) (node (lf 140203773386943) (lf 693635711844433940) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 92369178402950) (lf 3178785) (lf 8781442897289941483546) (lf 92369178402950)) (node (lf 128105521160329) (lf 116558836432926) (lf 128105521160329) (lf 128105521160329)) (node (lf 127556839309448) (lf 129751768203315) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943843) (lf 792711609138413582) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671546515) (lf 3178845) (lf 108862389141536) (lf 10671546515)) (node (lf 93091568025198314593337364) (lf 139652339056726) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 999887086193197088) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007219) (lf 999906878811783236) (lf 2007219) (lf 2007219))) (node (node (lf 88521223348365) (lf 11275427880) (lf 8781713125362212110384) (lf 88521223348365)) (node (lf 35738222026805) (lf 1035937875927810076) (lf 35738222026805) (lf 35738222026805)) (node (lf 52232909938719) (lf 15570722920) (lf 52232909938719) (lf 52232909938719)) (node (lf 16846250171) (lf 720654011073822734) (lf 16846250171) (lf 16846250171))) (node (node (lf 123705863954585) (lf 1135014319756378152) (lf 8707908146763358076998) (lf 123705863954585)) (node (lf 70922862469153) (lf 8486457139288823463994) (lf 70922862469153) (lf 70922862469153)) (node (lf 134706081112293) (lf 6493947543058389352456) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023611969) (lf 7231916391796985692180) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 548899) (lf 141303956119745) (lf 891794095449096212) (lf 548899)) (node (lf 15369412777) (lf 1144037459983581280) (lf 1071984262045827152) (lf 15369412777)) (node (lf 9445602264933595545776) (lf 98416626425882) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608413863) (lf 7231916385199915925512) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 783713206178758790) (lf 3522871) (lf 999883785980477466) (lf 783713206178758790)) (node (lf 4228243471) (lf 12482723884) (lf 4228243471) (lf 4228243471)) (node (lf 15906611405) (lf 9932529684) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 1062930885316018196) (lf 1957999) (lf 1957999))) (node (node (lf 720660063086346376) (lf 3424615) (lf 8781650066171335786528) (lf 720660063086346376)) (node (lf 1466519) (lf 7895918118056491204636) (lf 1466519) (lf 1466519)) (node (lf 8255168603) (lf 1153019922709741616) (lf 8255168603) (lf 8255168603)) (node (lf 7852433461) (lf 15570403432) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636831121423) (lf 15302418532) (lf 108864805060676) (lf 34636831121423)) (node (lf 95507501207548606221221916) (lf 864777994169057310) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332690051153) (lf 1153057309863182440) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719069) (lf 8191237152325639897102) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1105927) (lf 3211529) (lf 8560280123490093989908) (lf 1105927)) (node (lf 11745419399) (lf 116558433779736) (lf 140753058660456) (lf 11745419399)) (node (lf 117111747322053) (lf 1071931485487259656) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258153) (lf 8781532959386884407304) (lf 7047258153) (lf 7047258153))) (node (node (lf 83418980840616371656237074) (lf 3227973) (lf 8707863086577828479002) (lf 83418980840616371656237074)) (node (lf 26941189365801) (lf 105565196386356) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 792718204798894106) (lf 5839167571) (lf 5839167571)) (node (lf 8657952877) (lf 792721504743063584) (lf 8657952877) (lf 8657952877))) (node (node (lf 102814874558611) (lf 3424633) (lf 891809488611885104) (lf 102814874558611)) (node (lf 3825541145) (lf 864776894657429532) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 135802840023108) (lf 53332555767837) (lf 53332555767837)) (node (lf 2040055) (lf 1071986463082397804) (lf 2040055) (lf 2040055))) (node (node (lf 122606218076311) (lf 756690508633669660) (lf 8191345268403510935620) (lf 122606218076311)) (node (lf 1135012671898730652) (lf 9150611973642008690728) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 141302345490593) (lf 1044912088491556872) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634747998) (lf 8781641049076476379150) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355901063) (lf 3408153) (lf 8191075029336124031002) (lf 13355901063)) (node (lf 97318121824393) (lf 123155772080156) (lf 8781713156148537688168) (lf 97318121824393)) (node (lf 1035937878814244998) (lf 108861047365702) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117020815994978472) (lf 8560280116893024223240) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 954862087250813074) (lf 3244369) (lf 8191201133424225517600) (lf 954862087250813074)) (node (lf 12886352040) (lf 138551351017536) (lf 12886352040) (lf 12886352040)) (node (lf 121510330785989) (lf 1062947928685772826) (lf 121510330785989) (lf 121510330785989)) (node (lf 8657707057) (lf 1044931879969292336) (lf 8657707057) (lf 8657707057))) (node (node (lf 51129505521685) (lf 3441023) (lf 129754184122416) (lf 51129505521685)) (node (lf 4094124059) (lf 9297969746852769595420) (lf 4094124059) (lf 4094124059)) (node (lf 9298167940976811344076) (lf 135804584968272) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153058410315186360) (lf 6936669404126758780942) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 35736342732825) (lf 1116999920441557020) (lf 1044943972181082182) (lf 35736342732825)) (node (lf 12819325103) (lf 1117015860944044076) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 8781289765007005958152) (lf 1876069) (lf 1876069)) (node (lf 9445881518900173848766) (lf 8781343814799604269076) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 109962438312073) (lf 3375401) (lf 8560136011600552755226) (lf 109962438312073)) (node (lf 7181017123) (lf 138549069316126) (lf 7181017123) (lf 7181017123)) (node (lf 876611) (lf 130853897338990) (lf 876611) (lf 876611)) (node (lf 7315742821) (lf 990869992743075854) (lf 7315742821) (lf 7315742821))) (node (node (lf 14429642887) (lf 3293533) (lf 1044923081460154400) (lf 14429642887)) (node (lf 16443187381) (lf 138553498501216) (lf 16443187381) (lf 16443187381)) (node (lf 12618104422856248573974) (lf 1112518861070893088) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056403) (lf 1153029266142658628) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682637) (lf 1597484) (lf 8707746011679214305340) (lf 121506840682637)) (node (lf 33539064504365) (lf 8265096193911231774748) (lf 33539064504365) (lf 33539064504365)) (node (lf 105784551419033653416149022) (lf 15972810803) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889492573) (lf 8707583856803861233678) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123708011454621) (lf 1116999921649516590) (lf 14764703824) (lf 123708011454621)) (node (lf 96718788228420168508112928) (lf 9298167925027583557696) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 15638241477) (lf 8117261021547782684680) (lf 15638241477) (lf 15638241477)) (node (lf 8658067553) (lf 8117360107336654782484) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1335431) (lf 1157564759124213952) (lf 9932767252) (lf 1335431)) (node (lf 15302295714) (lf 1135043454868357240) (lf 1153052355081388112) (lf 15302295714)) (node (lf 9445602263833815416992) (lf 806229004821676040) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266394278) (lf 8707655911099364409352) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10134659219) (lf 3195197) (lf 120956614574106) (lf 10134659219)) (node (lf 105015240155279) (lf 14362001452) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376005711) (lf 1044916484390150164) (lf 6376005711) (lf 6376005711)) (node (lf 7449927727) (lf 792718206208180250) (lf 7449927727) (lf 7449927727))) (node (node (lf 828750302635262088) (lf 3309933) (lf 9445777888822361391136) (lf 828750302635262088)) (node (lf 1368215) (lf 6420223628153316507676) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 891816092325429308) (lf 14832853203) (lf 14832853203)) (node (lf 16712114357) (lf 999920072951316572) (lf 16712114357) (lf 16712114357))) (node (node (lf 86441664369572614550798358) (lf 16912572540) (lf 13153992772) (lf 86441664369572614550798358)) (node (lf 106115557187765) (lf 900818892124225566) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332689952801) (lf 1153057310131617900) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224522429) (lf 108861181181966) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4764803079) (lf 3162383) (lf 8560289130689348747284) (lf 4764803079)) (node (lf 1384489) (lf 136349643374616) (lf 8707863122861712195676) (lf 1384489)) (node (lf 1026932878649893058) (lf 98416223944724) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 128108608659625) (lf 8707754990291166740488) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 86321931657363) (lf 3162439) (lf 8781695098869074690074) (lf 86321931657363)) (node (lf 4362477615) (lf 105565599039546) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 1112496870435356698) (lf 14295916691) (lf 14295916691)) (node (lf 7449944145) (lf 990879888347725856) (lf 7449944145) (lf 7449944145))) (node (node (lf 8043492070650799079562) (lf 3539321) (lf 8560181059691454447664) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 1026906483658686492) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 1062957276212330564) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2039929) (lf 6493920524759159963662) (lf 2039929) (lf 2039929))) (node (node (lf 122606218043535) (lf 837755301926486044) (lf 9445723865418042146884) (lf 122606218043535)) (node (lf 4362592303) (lf 837768490630152236) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564941984) (lf 5460875831733246869512) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985967) (lf 8707908115977032499214) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1188963496369373188) (lf 3162395) (lf 7231916395095520575514) (lf 1188963496369373188)) (node (lf 11879653513) (lf 138548935098396) (lf 11879653513) (lf 11879653513)) (node (lf 110514274869385) (lf 1466508) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 8707863076682223829000) (lf 893035) (lf 893035))) (node (node (lf 1677910035) (lf 3391829) (lf 882793493264105504) (lf 1677910035)) (node (lf 417827) (lf 15302459492) (lf 417827) (lf 417827)) (node (lf 121510330671253) (lf 98417028759584) (lf 121510330671253) (lf 121510330671253)) (node (lf 958547) (lf 891816089708183612) (lf 958547) (lf 958547))) (node (node (lf 88521223397517) (lf 10201686040) (lf 8560280138883256778800) (lf 88521223397517)) (node (lf 138001394393243) (lf 8264979100320919928860) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298154428528259072156) (lf 135805524607056) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523833403) (lf 8117261024846317568014) (lf 8523833403) (lf 8523833403))) (node (node (lf 87046201075363972919820312) (lf 1144021518205829148) (lf 120959567364166) (lf 87046201075363972919820312)) (node (lf 17114325167) (lf 7084387492795500675124) (lf 17114325167) (lf 17114325167)) (node (lf 13134604257418583777378) (lf 6936642379230459625480) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 8658083965) (lf 7231844334202947633172) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 10470137994) (lf 3195179) (lf 8117450182627737239578) (lf 10470137994)) (node (lf 1342130966160048162) (lf 98967321215016) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794253) (lf 806229005224329230) (lf 1794253) (lf 1794253)) (node (lf 7315693613) (lf 1071934786035892238) (lf 7315693613) (lf 7315693613))) (node (node (lf 31338296188937) (lf 3318163) (lf 122056528871456) (lf 31338296188937)) (node (lf 9002857885867424759956) (lf 138553766936676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 882802291974373424) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 1044943974597197894) (lf 1728691) (lf 1728691))) (node (node (lf 121508719730837) (lf 13087703092) (lf 8707755018878469062716) (lf 121508719730837)) (node (lf 68723570860077) (lf 8412724189696705167388) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862871) (lf 1112511168515915868) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419804) (lf 8117360104038119899150) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8265006124671624773784) (lf 1135009370007896122) (lf 15972810832) (lf 8265006124671624773784)) (node (lf 141300197744801) (lf 1135023667752697940) (lf 141300197744801) (lf 141300197744801)) (node (lf 16443547845) (lf 8781343808202534502408) (lf 16443547845) (lf 16443547845)) (node (lf 8658034753) (lf 8781442893991406600212) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597579) (lf 3195139) (lf 1071938082557263892) (lf 1597579)) (node (lf 6912548903) (lf 1144052853146370172) (lf 130856648556636) (lf 6912548903)) (node (lf 1630403) (lf 1112496869227397128) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 8560136001704948105224) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3350935) (lf 130852219371546) (lf 14161207443)) (node (lf 131404458745999) (lf 16912449580) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731143) (lf 1062947928283119636) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 84671791235098) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 50031738707987) (lf 3482023) (lf 7305793455477668479024) (lf 50031738707987)) (node (lf 1515577) (lf 8264898035527627112476) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 16577429564) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 1153042460282191964) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282395) (lf 702645114081869848) (lf 1062957271447371844) (lf 105014166282395)) (node (lf 139100906021045) (lf 1008916278968844328) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010313249) (lf 720652915320291336) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104127525053) (lf 120955809267726) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4764917767) (lf 3293455) (lf 8781695095570539806740) (lf 4764917767)) (node (lf 10920940896786848227366) (lf 10469343260) (lf 8781695135152958406748) (lf 10920940896786848227366)) (node (lf 12027736550504854511682) (lf 135800424595488) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835899593) (lf 999873890375827464) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117108525670547) (lf 3162443) (lf 792721500716531744) (lf 117108525670547)) (node (lf 4362477609) (lf 126456320278586) (lf 4362477609) (lf 4362477609)) (node (lf 8043744303020015894674) (lf 10335182874) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7315726417) (lf 1071944681640542240) (lf 7315726417) (lf 7315726417))) (node (node (lf 1286173) (lf 3391869) (lf 990888681219424304) (lf 1286173)) (node (lf 12953526425) (lf 6862972507520915324956) (lf 12953526425) (lf 12953526425)) (node (lf 123709890978005) (lf 990900781685899334) (lf 123709890978005) (lf 123709890978005)) (node (lf 13872496543863466164280) (lf 8117234003248553295886) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8191210140627843104918) (lf 109964250284060) (lf 8707908145663846449220) (lf 8191210140627843104918)) (node (lf 8523341883) (lf 1135009369000722476) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 6936615357632695353352) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887615) (lf 9445804900524521013262) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1188972293469052932) (lf 3293467) (lf 8117360110635189665818) (lf 1188972293469052932)) (node (lf 15637749897) (lf 95668115193886) (lf 15637749897) (lf 15637749897)) (node (lf 110514207752328) (lf 135804451127388) (lf 110514207752328) (lf 110514207752328)) (node (lf 1007723) (lf 8781713103371979554824) (lf 1007723) (lf 1007723))) (node (node (lf 10268893331) (lf 3424599) (lf 8707745996286051516448) (lf 10268893331)) (node (lf 1466531) (lf 17047289982) (lf 1466531) (lf 1466531)) (node (lf 990909030104334484) (lf 16577200160) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023669) (lf 1071960074803331132) (lf 2023669) (lf 2023669))) (node (node (lf 103914386186389) (lf 13087506460) (lf 8707863098672456384560) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 900825489059872796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034719) (lf 14765416540) (lf 53332690034719) (lf 53332690034719)) (node (lf 16980598971) (lf 8781343811501069385742) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357631641) (lf 954870334661230632) (lf 8191345269503022563398) (lf 88521357631641)) (node (lf 35738222010401) (lf 1008916279774150708) (lf 35738222010401) (lf 35738222010401)) (node (lf 15638241507) (lf 8191020976244990836744) (lf 15638241507) (lf 15638241507)) (node (lf 70927023808609) (lf 8560009907512451268628) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1215997190170861574) (lf 3326251) (lf 8781532969282489057306) (lf 1215997190170861574)) (node (lf 4094042157) (lf 123156577386536) (lf 4094042157) (lf 4094042157)) (node (lf 1925315) (lf 1112510063769780238) (lf 1925315) (lf 1925315)) (node (lf 139104127639781) (lf 792714907673296916) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 88520954929301) (lf 3490145) (lf 140748226822176) (lf 88520954929301)) (node (lf 93696104730989123072213014) (lf 139654889193596) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553853078) (lf 1112510066051481648) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131109) (lf 1146960) (lf 8121131109) (lf 8121131109))) (node (node (lf 8117414157133615939732) (lf 13087801408) (lf 127555966140476) (lf 8117414157133615939732)) (node (lf 68723839311925) (lf 8486529180390187106332) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612319) (lf 1071977669606621276) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792886373586534460) (lf 8781442890692871716878) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1335331) (lf 1135012668542779456) (lf 1062970465587003472) (lf 1335331)) (node (lf 106115557105825) (lf 1035953272043389028) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029808136231) (lf 720650712538939400) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002337) (lf 8560136008302017871892) (lf 141304359002337) (lf 141304359002337)))))))
set_option maxRecDepth 524288 in
private def p39937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e8a9d5c1510a714ea620e848d0bde10da9d3c07501324b929d2c0732747010404453a18132148409b539f892201cc96b539d8e6a1cc42c5539b88ee4e6639a87310b054e5e23c93958c161a929c9c2e30429217648c885c8f231ef42c347858f0a1e4437c5391808e115c227538f85421aaa9c6c4790c161a8a9c5c91711dd4e261fb840906394e1e23a847b270b0b8416f8026a70748642ce90f6a703182c22a844ea6ff1ef4408537d91a623c425584690a6d4dee133810900d94de624484d708694dde0358069068604429bac1a3034e0c729b9c21f24a1245e47b8916a6e312042c2536f81d213ea97fc73107a64bfa3e6c7310f994db61a28268a6d71d4c39487d70d321ec250bc2db01860ce417b4a0180ea0d6e16e835a8fc3285c3f089ff0faa28023f0c7e10fda287a96cc28d25b14da60388ec8a6cf015c41bc837127220b29b2c3070606071297bd2f713254d8e2d68554919323242395361915a23321adc3d106b54d7e1e6840e8e971cbc3a552b98e5e4ae2418c92910614d764c987eb13114c8e0c989608e9f1cbc3a7528f854208c435149a38906161c4d1858293b74c8c4a449139276244a4ecc72f251d26961a3928e934701d403983cb01da06ea4d0c9a113f6276c4d249a193b226844d149d983a227621a8c2d502360d429adc2d506a14d66183830303754d5e4a58948a6ab1cbc1a28748a6a714440c98122a6a30c4c20a534f8126048a9a6c839115b24ec45652b98c8a4ae29a5c0ed096613f29a4c8bb125220ea9a3c8f31272232a453c8a71152251a9a2c9610392255a9a1c0a905cd22464a58890934307344d049db839207444ed534187aa0a8299fc07500e601c475c8e950326399299ec07526770e7c97142b1856225c299cc97d13261f844cd533784521862999c3c926654cd698982e6a5fb1cbc1a292fca667089416182a0a6631cbc3208748a65f1b3c36286bb24254cb639792fca62b1c9c1939314941f0f5c35249fd93fa1fdc3fa89fa8fcf283c3f3532b818e154298ec7270e0249b439f88dba646236a942c23f05fe4a144374a0fa63a283a505c1531d45221e1e98a0a905320a444342e785a60b9a994c7310eb21f2246bc94111ad4c9e3fb89baa64b0b6c1d283350e3a0bda991c94b12554c66198872726314bde4cb87ed12f921ce48f8872941701d416e876506c5277606d80d914164bdc4ee4a0f94021fe45075321914624be498892ea63f1c643d149d983962762413c82712694c763ef87e113f54c1e03a82dd260d4c6e3ac87a0a633091439f893390e6247c499531785b60cd417b53158e7e0b94989c883125907061ec81ba837b06f418981c0a623052474a530f927621a297bc3d925ed413e1a7904ea61b1c743d1530b8e3a1d643d153098b8617e2983c3c706b54bde03a807301da4bda470c8e11223247c48849218e5e1c5c19d8748905720ac49086dca60b4bcc42653039106213a980c5c30c31220e4a08882a5ff1d943e648899056222417f490b9296242a97ec7110e91247648f891ca5f71bc418e52f98eb21be2506c73107ae1f343e786f1052a0c724fec9fd0ff62832429c0f10639209e4138852a5ef16040e2526585ba499250dc2dd0e621d9437c4a17942e286c3ed89fca4cb1d9493252f59216252c43752f39296236a153c7590f950a961528311054d4bc697480aca5df037c08952ed81ca044a975c20504694ba6458884992322122973c4b309c54b9628d81368f530b741ae86e906391e963d486e10f494b8e16e875f06c14b8639a80e5096613ea96fc72f0e264ab296ec2dd06b54b6e38d87a6a5b30edc1f682ff250a2282954c72f2551105e399822d0b96185a08bc6e10dde1382087c117060e043a209c4170606104a96bc16f00f14b5638f85f8a5a7201c1e687cca5a30d0c13452cf82ce4b360388078a59704540d5831ca5930cfc0f28114880f101c1fa831ca58f01c4249807a922b2454457c929115d4b1619e826925870c4420744ef8e5a13ba960c49102ea01e295fc3410e9d113e20f844ea57b1cbc95c52bb80e2123403d52b9868a1d3a3f3ca1b141a1f9c4fe44e7867a0d0c0fd44df89be1b9427352b78dc21bbc26e52b586864ace0728114a5630b840739266a55f0d0c17080df24cd186e114861aa55b0d143a652ab868e1d3a954c3470e994a9e039808aa54b08c42e18616a5471c4c3a352a180e60224045806b00d203b41ea834324cd21d649c8874a53f10642e9802b08554a7648c88eca537062443ec03d09420202411c82310f94a663308486a52f147437c526fa4de09da43bc93b10ed4a56041926fa4de21da949c521090d4a4601b8058a51f1c443a5528d84ca01aa945c33f08294a2627586dd11ba250449148b7927222da943c01700d54a164a58888a5070f241555281850e0b2293fc25700d549f607a81d4a4f700f4041527984be01aa935c3d90eb249aa93bc939106d49d6081831ca4e724e442b527190b249be49d883891ff240447f526d895e13aa935c7310af61ffc3e65269816e009a933c73304520c72932c3d306c5498e1e9876506bd49861058026a4bf123421b525d867e07ac088525b8e621a8492cc2310c392ec6310862f1761495e1148616a4ab18842df85d6a4a7039427d425184c6094418e52518b7e180239cc7270e712c26190832b1611) (ReplayFast.packedGroup 6 0x420e244807125ad2f0e23489498eea14e203cc07922f21254363917690cb11a49d9485784ba0c72045c07300960a7404544fd835a0c72046c5170df101e603c808d281601e404691c881ab4f8424e849f2411023624a84970d8e478a03cc079035203548e88495093e485c04687a509fa09fc54f408d80f206a406a91d1092a01cc046849f242e0a7c13f808900320ab428a85ad0b0e507c34f84870a9a2a7c03c80d523a212549cf85ad04fe510c9978a9881ab01cc03c81a901120124025808d01aa215c9dc85af23a6127c6ac92131ab64e24360920f27aa16bc9c481fb0f821ee418e93e709ce0d1c3d386e30e324964324485783524ebc9cf91d3093e3c1a06ac079092a4fb48e9407980f2474424a827f287a0f8415693e480f325248418079027e0664a254079a10609fc4a4846900f2061c0d98bc30b1a03541f0885728a2219242bc3e108d243941a7812510ae24e443381d8a1cb42343ba909281ab513406a4bc3a10650ec13f8079030e06cc15694010eda03541f08bc2a0974fbc3514cd9a71619f25e1d415211521968468bc328190356234941120960adc9d9407981aa50ec3de908312920ab403c858d274609fc66c83e12392513c4324cd9a74609fc872944d19b101e60398089002a023414f87bd2802161c23b85210a3e01e49e992db02fe103419f8335019d4f0e0c08a3e81ab50ec3de827f0d1e25243e982ad27860f8406a53c3a1063aca474c8e9127621a40ec426784ce0c72841c495288903562ad807d00e628fc0c081b3011a0a7c06a494980e6514c9e193af0366252409f9083092201e2841d40f1d652526a2993c304fe4ebc15685ab280206cc3de90830ab6127c0dc8948a883208c42f4949a5ba0ab4a2087d3147e2a845488a8f0a961ca41df87b5081a202c54a8949067a2a744a58a730e0218cc4958738a8830f84547834f20954f0e84194532881223e17f88a9111d420ea2985ab055a474c9d7827f2802061c0d9876d2786420aa29c5ab092a1b1c25491d3275e06e40d992dd21120d3c55e53d3902e4f4c40c545183b24c3c29c5411a82a412a66cd451092a219466c485992762162432c49500e611a4432853911de23a447b893b113621a41c881dd069638ec07a9017069e422c290815d02713366039846919b243ac29c88ef11ee226c1c8834b069e412c290813d2822162aa28c49507c243a2a27c49510ca1dd48fa544da1e21dd4875544ba896052c0a8904aa89743ac0a1908ca8930084067544783ba4c3e98788e8a88b1b1c8ed5443a3a212543628f08a883127c8fb543f88be192a997c7ef2429485e9979216a87b43c436290f2a3db097c10c5083a1ca420c1f09414a3a350f48e886cf23d950f636286c723a950ee8e9849f092a47da8e9d1d323a212648f551d38d661b1c8e9419980e614840d98198a7433ac474c81451db5498e2108486a2e7107421b43e787ce46127abd16d0ede45ca79fcf3f0296054c79a4f3f9e7e051c7ab4ea580ea4e8248cc2dd24c523b64768919116106660cc8136976b3c5c0a58ea497671d8c3e64ba997662ea43ef8bb4a8730c0c1515437819e060aa1ac7710eea48eaa19c04100cd50c619f942fa80a04321afc2dd07a20d7a74ace95028605447514e959d6e052c74a542d8dda19a430c86aaa85705940dd54298b3e14e2a13c2dd06bd50960889423860a0a8aa10c02104254fb60d493b889fb4fb48ff877309f94fb63b8877524064ee60398089009216bc3de93b927d913f603980890092355c90a85af0f7a4fb42c4851d09f9243e498890ea83f07e40fa833f081d5076093800b04f5506e25986f8a833096c0848066a82f1d14409492392461b72a0ac34f281b11a4a06541382ba02640684bc3869e42325c7c0170425219624a91ee86bb005c1084199802a022206ac181030a04642908099273a162c09e82dd06ba1bbc3a884fd01aa0c1c2068b8f17860f1439487af0332254c4808864a823028404e84fca81f050c74f540d872204949398894a81712748f854018f7a5002a04c7c30df14dde0709376a80f4efc4665401902e20441a0840d03720a7c2c384810d4d2116244940080bf24ec422405d80be000402e540586261032a00c41d2802153aa01c4d5099e4fba964c0e125910e3e1a5838ea803135426793f0a6974ebc3de85830e6a4d2a423c929108d4ffe049812691fb24bc47e53fd90ae24e445548df9262237a9fdc22505454fe616e835ca7ef215c49c8866a7eb0d1c18e53638a2a4d8a9f9c04100d521b644f886ca7e3121c9f7c6690cce1be29f6c1a90f214fae039808ca7d30f840ec53b3a7660d3c43d885d02494f9e9c4831d0e8a206a9f2c41315214f8e176831ca7c34f7c8e984a323994f7e24c849723c94c6e28a93af2636161a9eec16b0aa14f6e07980cc8f2316bc3c853d98f8e161a9ebc7bd0d4d4f5640b858710321d749e9c7110f4d4f463af835ca79f108c37c53cd82ba026406548979276225a9e5c33f08194ece23593b2a793042418e534f88d24d3a9e3c10500d14f1602092a6a78743940a19082a7830d3c1c84899923222629dec7bd0a2a12440ba85ab0aa24ef42c1486b923221aa9dfc93b11d14ef626884fca777161c9dcc589276f14749dac73509f94ece1a78278a76314542c353af8a2a1ef42d58586a75b1c6c3d053a380e2)) (q (ReplayFast.packedGroup 6 0x5476330929380ea4a4aa8dc3d1115154662fa94aaaa2f17d426b551586720452a89c03100ad544607a8056aa1f124c966550d908e216aa85c79313b1539638b94e4aa13122c2f49172aa0f12940c98084aa0b01d404c80cb0412009aa81c0cb0e4603321afc75f06bd54060d493a4a9ff022c9ba93a4a9fb16c42aa54fb8cca198c37c40b18422084c2f982f681230084048821105c602c2a7cc443050e53de2fd86a4a9eb122c2fa8257087608641098723002e019c082810b05ed53ce04686f90cca121aa78c65d111953be2e7842aa9db10742458486a9d7185c37984faa9d34c0435254e7846e0162a61c48b29854e563309394a9a71294a6954e586761d2aa71c09b097d5386221934924f5537e29186f8a9bb4a8414d808b034e068c9ba8251080a0b32a6dc5bf043e180438594d9921a23142eb52638f321e1c04692630df1535e1e788a8a9ab215448454d383260202a68d277296d533e26480aca99b093c03354cb8f1a1be2a64c48f298f1e4c34154c58916115ca61c5f522e553062648428a97f1db434154bd8bea10ea3e8c81b10321d643e854bb87a61d943e854b98b86185a460c5d711ee2302a5bc28924f552d63fe87a2a9670224024831ca96312cc27d54af90ba11caa56c5cf0d0d52ae3308686a9531444464886102454c5612b82c9242e0b3c14a92752629529e2828536a4eb042c93a54a589ee03c2a51c8b7115552862f58686a93f1c6c3d1549d916e20b2a4dc48b0bd21a1aa41d483292152663de938ca92f097c03354958f221ef4a3354938f7a160aa48c0930292048aa47c76906bd523607380eb004d522e93b8080a913217441e8080a90f20e4040526f833e04ec9fc88a90dde1b842718556810f49bc04354858e3e1392a41d3fd08595206305844aa8ff22ac2858842a8fb011c013547ba5c21132a3cc28928ee20e4041547790ee195c144888d001e09da412c825119151d69dc842aa52b0a2494a894aa8e751b413b547191ce14daa37d21300cd51b643f88c8a8d709641675469891a4b32a33c4810d45181e1038606a8cb102c0fd54638f8e0c72a30c8f31219517e3178058a8bb0554a05545b8a0a2322a2cc205004d515e2858124a8ab134c37c545388160b32a28c4710a7149460aa9250a89f184c975544d8a421e42216c4c9085951163de8816a887040c127543d808e115c0355415a4e6142ca0a8122a8770bfc4a7542da4e6142c0939415801a210a9ffc50b27fd50462fe8442a81f095c033540b813204da942c3f325095006082806689af122426b843aa7bf0a6c95353d1834a0c729b9c03101014c569428066a59703fc083831c8c0f177c30385cca5430a6c9f5526d809a023a928c0990199252e32b828904f125063b283d327f124fe0c993531277001404049398042032a498c60b089d093e1278261063924a60268088924f12248b9492581c24b2a491c0412541247e374942c920f1c0c98a49058e564dca481c72b24a1180e39586028c0b1cac30246018e561802214c419085110b620c842c884f1064213442b883210aa275c72d09d52406396926c8e7b1c9c39e47418e4e1d0239dc7270e751cfe393873e89db1cb427647b38e521eca3dac7290f691ebe39487ae8f631ca43d8443f883610fa221c41b08850b9616982e485d30b4c174444188361102454c2dd27a1035606a849527bd224e454889290ab22a442a42ff92620bfa44fc9311209209644f8824913b227c44e487f913e21fa430c89f10c1212e44f884a9083227c420488d92762232008c93b0021238e48088e291ef247c48348f39282248a463c941127d23164a08902812b252c04a489b91ee226a410c929104122ee49488ba908724e4421481d92722072461c93911e51b7649386dc9183249436e4473918a11ca45fc8c308e5223646084729117231c2394843917e11ca17fc88d05fd207e44582fe812b210c04a4011903e0042412c825002120864108010903b207400853ed80ea01cc0de53e782ae4b3423b8136a4f7128493d49a58e5e26929b5c3c326d54cde3999336a6df12ec9b742a78e620a9a998c34526614c063999300a5a71cc496952e580ea4b92955c72f25554a8e39792a2a57f1cbc95f52ad8e5e4ab2952c7332549186e399861a827301d409c413580ea04d209dc075027504f603a813c88a7107c229444b883e112a047c073011d1f2639887c896130cb4584436385ba0d8a1b0c2dd06c11f4639887d08f971cc43e5413780ea04da25fc421097d01de03880768e9b1cbc3a647498e5e1d223a3c72f0e8d10d620e84348f9f1cc43e740a385c2028a17bc2db05ed18663998618a4b31ccc92c461d8e66187230ac7330c29495e39992568c2f1ccc30b4451883e1142226c41f0899173621185cc8877107421d4439883a10e2044c073011101ee038807aa4a71cd492944f98e6a13e2280c7350a0113ee39a84fa89ff1cd427f53b3883a4eca9bcc41d26f14b7e32092dea58301c4960525f883a497a9f2c61304694f8618e810727ab0bb406553b9915a20ba9d9c48909aa17dc21d408d8a3202329c5c29325d54cbe149831ca5eb122421bc41d08ca10da96bc29b0d494a1620292138086484a90bc3f305320b32325c5fb0c95484e022831ca3a70cbc94251d18eda140c2a75177a5ea08fa872c07109224b5a41ac89f1069) (q (ReplayFast.packedGroup 6 0x5b2eb658bbd06e62ee2b65c36d06fe2edaa9ec5632a7951d601594752d8d5b2620181f881c7038c06f8026ad8f00ac02b56c58936020a9b3c49b00624d9c04156c382e21e5c2a9493fa4e649dc252893ead83217446856bf81d2009ab5ec2150dc60bdab5dc7330e621aaab5cc0e7004d5ade018807e91f74d5c47d56b589360212b59c02d08515ac624096af88ee1a0aac2c7032b095ab64148946ad5724bc48d56a9912224f2601c6330c52300ab53c4812d4b1ccc39886a2ad4700c402c56a1809e113ab4fc6390e995a76a839271a4e24d4aadec0d3019a0b6cade4ba1974218bc3198c0097432e943168ba0a74b06cc9d2569b830e1612b4cd5e32d2f233445694c0ad2b011c22656938a0a125c4464559807a110a2a9c55308ee1562b48c3d5054554960a09524ad1f03ac0708068ad1b4a7429e568b82f24b32b44c3ff05955a1e0ad92e4ad0b00f422056838a4206842c2568188ae248aa66d275299959fe9ff80b306e614eab3ec7750a7552462859490acf723b429d489d913a23c2b3cc86111e159de214967591da14da937d26f026d59ce46584aaace3195c13d46738ce614e2b37c0370881563e288958eacdb1414b02566b85d24c0c07d56698c8a4ab2346c6ff0e711a1634284790d19599e1188616a5a71d642bb92d2accb148409c5663804e4e14115831c8eb71d6c3ae8486acc30d1c08a565f87861ec2b2ec6231205596e00b8216acb30a7c0d393eaacaf0a2c13c565588b2011c4985653883a12242435651892205bc2a8564f9032205cb26c7112559592e0e29649809a4a9ab23c7530f61209e38080f9104e1cf2b22c7db07760faab21c3a9142d590606c80a901f158fe3308688ac7b1d643e6563b83261444ae08080ac73145424356378f7a1aa2b1ac4bf2b5958ce328876d0d1158c616c8010ac5f22dc418850691bf1b4448d86db921e237c30086db09d51f2e9b8858307b21f2a100c201044209da101c20304025872b16c8312511141e01b85050a0d58ae4398884aaeb55d4a05561d847e58742eb56298a5610a2b13c7bd10315356a6a85d6ac4b1204343562382b6588628d8550ac3f4954b0ec8c510e1586e2408550ac33012420356178e764c841f456158b56524aa88c0292a21584e26d9454ac231484b07c15d281558362f782590876086406492ccac1713a4a4955e1abc212aab04c16f2a1d581e03d8ed8a917522c416560588e64a7429a560382aa0684a0556018e5e1922affc5ef09ad57f6205946aabf706a4044556f8a0a55baafcc4810d0519ae379866aabef199433184d5099e1be2a4dc661293557d620582ceabe71674af8c1892bdf126caf384aaabdb210446955ebabc657a628588431195579e465927726e5521e0499486abcb062404055e38b3a12aaaf0c83511a5577e3de8588a5234a4422152f58bea4bd2aeec8a90279576e45d88cea9d3198414d808b29d21a1aaecd4070a79575e285888ca953024ca5455d583524a82ae9c1a90b0d5746950829b26ea101412a82c4a52318949484881a4ee2202acbc0072b2d573e20f93f0ab9b16ac20955cb86720442ae4c5210385571e2e79392907f0a04018894b0512208c41f807ea52b0a042509294ab8b22b421455c38cc21a9aae0c84111914d3601584a126e64d3421555bf83663a92adec097063956eea578126ab7311549d455b7a7f21d9c24354278ebe509aac7c6571192218443f958eab6b009c05e8216ab6708dc16454f1893e53c2ad8c83500b156be0db8088ab5b53ec34355ab8b861be2ad4c85910ee563eac78122ab4f195c42155a5ab22000cab255a38b6a29aa944c02b0852568402b45078a12141c015844100ae036c94455a189824f6a944c4290856110422184c70b7e4a22acfc6571119542622d9508ab3b1ef4351559ba7460f549e2559983724e8aacbc657050209daacac2892b27195c13b551b8276546c09b5591ab0e10a2491c047089e248c226558f801609daac6c4912b170594966558989925304ac3c8ed294d5616193873aab070a4493d5581862e0a8aabfc8b1116a212441a957baaf602b2abec5550aa21c6c3ad86f8aaf7001402b5579812654faabbc76507a61f2aabac3d10275530601694c0aae706cc9d15571918e1de2a4ec03700525044a4e9510aadf4a742395525805200c4a88882f105a216493b9524a6ef4ddc034556d83124dcaab5c5ef0429521e20d803d03120044a43556780824cbc1279566aad30c74ab3c1092865099e1298266aacb142ca9f85932ac749cca3855618a22557e2518842aaa30104aa89558a65f022499792a6aabb0ce417b555b853a0a7c18e55598082503aaabc08f2aab06dcaa9c1b90639554604492a702120404997c3d5265d553e020927eaa9b12ec9da54a78b26529aaa5c1612a93026409d5547890e04ec3b393f889e713cc25f55458136550e27884beaa830834013553f83161444091551989165462a08c49f282113f60d884fc91b312bc2df84cd0bae23dc46c553d895e13ac26688d711b954ee4a0858aa7ef4fdc0ea54898a160624a448122aa7304249095537802e0852a9ac58b0b0a1ef42dd553381ee223c472553189ea12faa97c41f253154b60c881d4aa5721ac41e552982020c72a93c051063954862529520aa4b06249a78080aa47024c056552183220202a8fc3d127f1) (ReplayFast.packedGroup 6 0x1c143aa86750ef14e8603a80711d2b3a549d0577d8ac65c02bbdc723018e5572bbbc2210d2e240abb9c3830cf61de24d1c483134607942c357718dfe18c4b4ec3310e751d0619886330e814a3e2428073251e0a92b0bc0ed038953f606d80f8a67b250c497873c9e971fdc8a94a1f865218cc38187f72c2d27fe1e782a093ef1bf4319873a87d70cb437e836d0eaa0fac4f8c8a70ef1277638182e493ab202c1a089d893a3030c08849c7818605ea4dbc07500e63d941a78f4a934f05c49a248a58e065bfa43ac257042520961eb87ce8e531d4c3d943ef8fe20fba2d3c3cf0d4d0bfe00e94e5257a0852093c87524e609e413a84710016049a057c96b00e2209478880af1e2a1b0c77f40af80e25dc474480751d42120c23d85a7015e04fc0a081491d6a53f478540af8e5201c44128f110b4e22941ce82811d9210043e9836500ea3a84bb88e89012601cc7368c5518b202bc33c89ff134e27dc19583b504d60fa44f888a311424d5cb4e8f0d0eae287c3de83d713ba0aac10d82fe914b19e44e845a78e5201c44128f1105023b2420087d306ca01d475097711d12024c0398e6d015e4cf41d487971e1605244db89bb133e0ed4135832b07d22284452935711fe5a74786875713aa1ef43ff8f13138e1ac40e885a6904b1ca4242847b0d121e54a7280711e2a1ca4bb88e8900ea3a84242847b0d124c941d4879f104a0524785472980e201cc73680750e523a82bb8c07100ea3a840398e6d05e21ca63948ed8a9f326bc31989cca68b1e5c2aa5327862e0aaa3abc7570f654b660c890989ae75dc41f64d6f8e464b9a500c717140135861e584109343071c9f689a099b70cec17b4a0186761d324b8c4a129f1221e242847b0d11209699389cc8e5302bc2418075069e25e44439307267a280496e83cf133625f44cb934512c225c439488250fb6064c1488d6f19b635cc3c88d6092af0a1c166482592ae0cac03a836d12f2221c50092dd079e266c9a2896112e21f6c06c828925b109c639180c9262d02be138807100ea3a8405780c3018e120c23d88251db20d3c0a589791e164cf42ab482585e202ba138c0af01862572136c26d04e22092991d3231ed2062c7d053238326062487b40af867201d40388ea1015e0bdc76c86e1069e0d844bc40afaeee01c403a8ea11d125dcc241847b015e04fc0a48f0b2ef64d8c2aa8f0d03ce4c8abbdc0711d1201d475080af02923c2c77f879f0f2e5de678889558d863c52423c59b1e2902bebbb977300e23bfc24d8e89015e1c74b21895c815f01c403a8ea1012603cc171801d0026006c4b5895512ba265c0b881ed073a3c2cbb689790a1614b413888bf108e02babbbc07100ea3a84bb9833902223ad4070818912c15dd63cf8688aee701c40398e6caee34c8439e576f82923a82b72c41f08425b92bb6c98b1312009abb5c7fd13b14d7e1a0880526bd50be19f81eb285d4f9e0ce93e72d1f0054044537787aa01a4035968f26ee0424112831caed31c5495457678f8206ac2c35741ae8215ba47cc84111f15d96a5b912aaec706749d1576185d6096c108575f849a183c975479d8f3a1be2baec51d0b055d6e0268026aeb3057496656cf894a5b3ababc6f927de108cb1c575583620264aa3527d829e49f2237c3e308dd595e32e9656a3a3024c02f8859112e02b4093839109824742ba9c04700d55d4601e9410a85b0d3c32e942cae9f501c29c5193a3264714ba6c29b2c9100e601c818d0101522ea458056a8bb0264a2e852325ca5d2ea8184dd01995d2604595d0ae8f005c20b844eae8b011c22757438b861852ba0c8f910820202b9fc0f30b1a07eab9ec50b03120492237c773072111b6236800d08de5cec1a7885f104609eab9dc34f0296049ab9cc09d033604dab9bc16d00ed5cd60a893e8ae670bc4108573182be56fab97c16908060ecab96c24b040a0842b95c0970202033ab94c28901055c9e12b82ceae4b17cc2f186f8ae47078c494572185224d9ab8fc499092e46f2b12c4772c495c7619c80c702254a4601588cd1196233c45688b710624a44215568589425a1232dc6530cb62302b8dc5eb092652aaa7cc03d24ee22dca7c8082ae33084c10c820705e61be2445c65705060d3c239888b10ba208c093800b2ce15c5e2858145024525260a885930a0a2522b8ac02b08515a1645b9277007a5a1404084e92d3508061008902ae2700dc22157118bd61a12b87c52109e2028425f570d835224a2b85c28704f95c263ca8684ae0f0fe4b82c255059d5c0e22a9172ae03037448056ff864e1cf2a93c04f2a4d5bf62468434ac430594b1056fb86860432b7cc0e10b095bde28a8582adeb00c424d95e1abc2015ab79d449042d5bc611f873f92661cfab15d62b05d15bbe9fc813aaddb234425556eb883e121a41bc03109364dcc41b96c6add3013422656e7867e1042b72c0e527695b8e189830302295b8698982e8adbf122421d551f8276547c09b56dd819e5b6e0108214adb3165c25556d786d22abab6ac4a12d095b4e5108a430152292ab68c49b09555b3e0c99372ad9b1e643c79232ad171c0439e4c0389225a2a5ebc381070e0dd45eb4bb7976e2e945958367165d2e965db836b06e22ee25d1cc03174a189c5d14bbd8062522c02c4bb7965a2edc1be8bbcad9705c41d74bbfad962f045dd8367177d)))) (q (q (ReplayFast.packedGroup 6 0x842c3ed419063961ee0a193e8a7c706e40d8c29f24d905860398161274e026406881ad03624f8aa67c145005603d404994cead1f06ccb47813cb0ef142cc3b587985e205cc1d85877828a14dac3ad17900f261a2c39c09900e611d423b80272c1e081427e556faade2522c38c0e1013a4b92a38d7910a0a164c0a784c928e1215e1268856a82b5054465586f813a04f2c35c65330d5183630692eab0db0bb4108456f831614442b7586b8a2252bcabc58698286222ac33c76d0eea45e40b183aeb0bf053cc2f58658132057406658638132057c06558618a0a053c239929d30bf1324a53585d82ca616e28d8138afe71484bf9585985e20442c2bc5ed0df16156abe8486ad2324a4b489648b0a707fc109537780824e8c9bb93c4b0a30574bc0530f82a2164c4a4930f27d15d5628d9754aa97146caa5584f80e601049c2584d852e4fac1e582cab097086499282ceb0930b6c16f8216b08f0954176821895e72bcc3138af4b08b0614bf98180ab5f0124ad758438366023c00a813cb0831cc439a81a90b1560fe20f8461130560f61ff83b2b07711dc2408688b073012c9975837809a24a40d1932eb06b1ccc39a804d08a560ce0ce8138aacf17ac12c960104320b6cab35675899259d4a60583189661372c17c297034e023ac16c50b0a0a37c29fed4c127fa5242c15c499092e48e2c14c3ff08164612ab3d56705260a5ca598263880a098c1675567a54e4fac1648049034e0942a19c495092e38d2075c29b2ff2596433086a701d60b2c378840b0f9944462c7859b222109861309649052e0a4c494841f008201ccbf09433270a0424ab397eb2d731ccc229426184c20994b248297052624a420f9785008201cc9c297eb08a61ccc20b96b8b04f0104c12c45d00d553ce24794f2b047123c34184810a9d608624f966eb03f1254948c0372521607614d981b8cc24f5abe6d7cd2db1606624b98178a22210aaafc5050cba557ac0ac0f52a2200140555411806e5042c09c2552fe960462858505211d603e288818b0249603616d82dd0761602e17082dd0275602624c902ab00f039c07080cab00b165c2d0923ab00702240d6932eb00306cc04457ff84b6019abfec09902be0bc406854df8a4a537abaac073274e0584baa57fb88ce113abfcc1a927d55fde0128210afeb0bac10c57f3813204f2bf8d4fb0d155fbe1d6815906c552ce9ba94b281d70a6c33092d727be1a9c16482cb27d603ac1ec833d24cd5fb6328827cafd71cd4076831cafd30eb409583b2afcf1e54b1e56018e665802bf2c685074a0862b5cc04100e65ae412757e3880a0b3abf0c10128655f7e143825705915f7622e954eafb75e44465536188564d84bce578381c20442bb9c2f104315d2e4669766acd703a4ba549f18fb627c2a2ec15528b950b60a5942c864b0c94b35563b894a58eaa43c4a1290d52260a29488a90700b4a415477850251da277c70309dd2f5e3829772943f0afc50f43eb8fda0faa5d2cbd717495d9e24a95e2904f0ccc4135641864a590294ac03d252955960a29564ae7b0c9cbc1573b8a165ceab06c1452e790bfe95182fe93ef16bcbb3446d8fd227da007c00f08d95296246960c9297013ca52409585b20252483c281129510b6016842c85a70b4c48356ff87965bfabbbc6212eed277619389dc8ab312842ac4757877e1d5ab4fc7152d3d5b0e2d896c2acc30394b30544d834251329ffc14927fd2416312890484e30e8c13857d990122692bebc48d0875590e38e96428c0f199c303536f8e6a4dba998c71326615f562478688afa71e7c34257d195fa2b443f68afeaeeb123cbba57cf87fe0b3abe6d36108555f1624782650bd60864a558213040a081c34287932f9a005cbe257cd88b21874be5d4e50c915f16be2806caf9303840e157c78a36056c2aa57c5934a193abe1c3c905515f0612f806eaf7f1a642b85347a68e15c2bdec69301055d2e07284f52e95283e50786a2af77170c31b9256af7316b42a857b78b3a14da9d3c161274d5ed622b9172af6700dcb6357b1892a5c4aac4c14f2b115ebe0ac8353033e04d2a21d7af00d2510c03557af808a010c93a824f00dd5eb60d0852102b204dabd5c6610d495ea6082940ea51b116c94657a7ae720c729a7c141269d5e96b6c96c12af1565e4659277119a21dc14495972e515e8e26f8a4aaf4302e4013579f81d2114abcec4970b1e12aab6cc4972db14f8ea2c93e2af3700c4a9057998a0a14e29e7c421279d5e5e11e95b1253d5e560c38088aaf30504abc579382ba026494454bf8a721944a5f557b88d212aa425c59d0056132407a814f26fa20d4425957aab7f0574adf55238282548a9f8c7150e8d14fe20e84cf0a7e4fc2ad9c2872b655e4620d8505093a210ab01c5212c055e3e2fd9712addb14dc24b929d2dd952f624594bcaf1b115c21a55e78936579caf15621915622d493b883501060ad402c548f89225882099c133291d5e2ea6080f8ae83064425285930a0a5d02bc4c139027a02640c257878936578aad8d5b111695e1602093deadff0794b7344ef81b65bfc46d84ee885f150c21784deaf0727749899584ab770d3c32e95baaf03026409a5459883e0144a2c4433886617e424784e4ac8b039408850cf8d3e121a4f8c75313e25912827c075209d41268248193219d1dee3aa877aaeff) (q (ReplayFast.packedGroup 6 0xc743a28648a3a362dcaa4807323a21b3c366934f2db262e424a922527b601e420f804d270a48ac305845309e248ccc3387bd0bda412a9edc0732456181c8ed841f009a4f8c305938508a613dc27888572aa60bac10c85ed27de1be43e186a2a69f1b34367868f0056233446588cf11a64d3c45688b7106221b4b8a842b0982173c38595a5205250e48c0986731120f8490e93db2f29619e6b591db245648cc02693e30c161ef422986a309ee13c442b93ef2b331d0c32453db82a2057404c93db03b94d3e46688ad31694746aa48c032b325b6436791d1244a01cc9a784ab00f2107c0269385246616acc33534f80e616346b5923320524ebc0db986727794746b6c922518061b3c8c0814d07c203d4248802b23a212ac0ee886910b24d3a8e8c14d07c21634919827f275e061c0d981d3213a21a41a791d0b0cf107c24885152c72199c814923302ea524c278957ca69f48cc9d7818703664d3aaccc8cf11a620c44369599258240a2bcad09d244a165cc3d55a5892a00dcb898059047308e46875599980603d4a88805d005e0afc8c0814d2f2a074aac7c58f1c0956063058452aa931b1c72454d98f861daaa25c6a108a550e60b982f1284b0344a11c021042d34460ae95489a1f16fca6c8600921b23cc4868904845754447444127824e3524093822b1aa2343c9d181872846342c398872f0dd21b7c18a8309081a1b0cb528d1108f2206440992cd0a921e9aa11cc0319fe01dc0b98163190a4ff46584d518d8e35b2687c319062a0a8c9e24a778222019a13bc7a7102508ae62d812794ee44f453b8d0f3106354409393c521d25604020949728720444c3995810082525c12f943902224b0403995732b320a8c115973322f2103413b83e112fe49a2a0cc51111153546a0c8d51024e4f1414394252b02566ca119872a84b563c9d14d51a78a56bcacc81270082109403982a3060a089411580670222609c20f926900ed09de8bc840d07c2512c5234127824e354413b8041284a0404a4b42779aa2049c9e282872746010412f949701c2044419c8347067e62acac685b504ee22cc48bd5a5202d09de1408657122e208c13b827903fe0d2c10a85cf0cfa1b143b698671036480aad2d4c123dd35466a894198d8243ba6a8d3c5050e049c9d1958f25823544acd808b274601040399419284a623c07398af2e56601c260813f0d8248148fe95a52121563ec46818708320a0436092052b1247f42488c032b1a4b348bc9091027e2194ac74127a1d2566c04593a30832049cc5f9655258255ccacd808b2746097cc3e82df1976352cb99850b30e962fe6a8987c824f049cb2a9376b11b1b0480d53778d8247ca093d377274606dcab98187278a0a1c020807304be525c088901721160d1c19c802d050205049fe91ef09221454601988d22f2173c1a7842b024e22aa9bbc42526ee35463608d50a7ab04249ea58bb840a0852c41ca771dfd554eaad808f0c1a554a687d1f514ef620cc518a771a1e1b1c86058738082566cc5582a302ba0c34c3992ccab030c4cac0588d842a0094243869d0c914fce28895ba9a1f1b1cc6486b11a1e4fcc084810119f245449d1808b09fa62aa9f9c6c73192343c9f95425a746022ca0c98aaa7e74e8cacd80e1319d343e36198c90d8e62349e295af2b320104039825f284a62fc687972d0545343e12f93f32746566402080730116623cc5d93851a1e18d4c625425b19a5092c68c7bd0b562062c46c42508ba6232a1cc3052871633e0df958d22963fb4ac49148b19b022c9d181872b3255cc82e8cf9311e3fb49fe91493197124403d5425a78a56bcacc9424b1774f149d195af2b320104039987d317e62eac46d88d27e563260208425318f01a4a4b845cb18b11fcace58c3813a009ac60c9330e7562fe08480c301724b3423a9662b17b0b6cc5dc2df042944d624a8497226962ce2ce9154b157566c0df93a2b11b0104c598d95a70e01ea53bd0fb229e620cc5198ab04be620cc518a7727460104033818701e6365443588d1311936566ca98890b6a076c15f8a7ea8330104a0c815d270e4b3253bca77229d62e6af1921c94ef62ac53b98b78d7a48c2c54c499092a47aa6cac491259a04fc0bc98b694ef56bcacc8a771ad6099a53bc08b31524e8c0c395af2b32187c02080670d9e365453b9627892a476a6cac31d02220b6c16f86e70de2365496082152e661e9c3de863f081a204a53bc6cf01e60ce41a3833f2c4e12ac469886d03b60afc1f08a852e7a29dab13c58d2c4e48cac5bc1d307c24602c5ad4c1243962ceacc95af314962c60b98076a6ef11749bb58af8412009cc56c47500f562ae212845d31530104039937713064e12c53c101012e0332c52c25b04960c72c51cf1131431b1c764589f89b21be2c4ec15f0275623ec3e9419311d6256070831cb123040404b80f0b0f7062cc3d5461a8c20802989d3131149620ec419891312a453ac4dc50b0296222ac4cc6bf0d624592c4bc50b30d16256c48841f309e4ddc22c98938d7e4532927c6bd0d9a493a9a7d34f21396246363841f309e4ddc22c988ab11f5f840df588dadb24892c45c6cd245562262cb9382b10f130421358839d92620c7885885879e0a8ac3ec041036e61f2a0cc041283213f2c41d8832caa6202c41c6c11e1d620635e8f12b0db096cc36587f8042) (ReplayFast.packedGroup 6 0xbb40694cfd824e628c67e8d971a0d4e4e9da858a9b2f1b1c0db4d0799fa62dc8a74cfd9b2e341c67e8e109a03106432b88432c0a22ac33a842699fb596404580412746068c68090e519fa4ace28284971a171064681d59f272533f667f8cfd24ea511c0334d01aa0210946818d0128c1341e0459659084a385c6858d0728c1365e3638e4901165964212804121ca4e8cbb1818725661b3c2b4927503ce079439787311032365aa30d2750ad1511e67f8cfd3149503639a87310b114e4e466979ca567333c6bd938727fa4b3c64f4d5184ce49d40374b0da9823a5cb018e7e9603239442a978a922b4b2c066423b80562334456842b2e2a1c2c4678831119622dc01b981f2cde110cbd9805901b616fc11d94d52f1521ee40082a690670674b43469faef60bdc38e85528adb01cc20f96491252069c9ba966304624dbc22945698082144cc638067083e60d4494824b309e4dd2289c10b2ffd074e285888a82eb0f242074127824e05d46a881d322790e4621589150cf9076e0ff939283a743a41c88e3b23ea144c8f881d303b645e41f0802b0ad247bc8458151277202640ae95a12b2115a60c5930f23dd144e96081d283b700ac0b98c03256621ec96688b5005e001423a883525d213048f881db0a2603ccc3395052115144e601887b00564acc45588b5106a4ba4017803723e2017411b986725c2109420c91c923de5e54aaf91f683b755948f741d38d3e043ca06917923e20f8444c802b083212440e9882f105a20cc456886b08521304289908b0a360594a4785570b1a16e43ff880d03b62c3432b856d0ad2210a289c18b0a25074e248917923e20f8444c802b311a623c01781d32116146c0b291c922f20f8444c842500e61acc20f9179202e47dc0a6979516024dbc09d83c72a8d074e0a181d2a81b300c34f53c18966494c06553b98b2625240a89446a01f1634a4741d38316015c0e9800510d22164a9f4391872243a243dc02b25664ee402c8057046e03ccc3343919c760e4443d95bf211521ee087869f113200ac03984910a2a300c8bc83e110f6130421488b3116222d44118849106a623cc468007005e00149e08fc7201e06cc20f985d011e121c1a582872fd94f060a680ac90f722648bc9017211605340b2948f2b9a2c02289c14303a50e4671d91f50a2651841c888b3115622c445a889b24e64a7441a887a8c6b18d4229487ba3de0514c3c9179050a0f8443d439180564acc8bc828507c2050c1c8882f112e47bc43dc77527810e4601592b322f2050c1f08285085647bc3ba9875069e21ec1c8940d00ae226c0e588ef178561d620c9896a8c338ec8fa92c10a27144c34fd1ef299e405a289c89900e6124428a8c0322f20f840a18513083e121ca30883310d6074c0ee81870b1a49b42c3869f2caf1acc8fb5461980645e40a183e1050a2264015988d000e518445988b1104621ac0e9818724da0a1cac9546190f610aa44cc0f5202d21ee003814307c20a141a7967110f6226433a83908a27144c45a8835311e4722289c0790056106494f8429085617542e891c9006e623c417882d10ee22dcb3784430e5a12bc8bc82850cae61d41a796710a26595c16b9460b11f00dcc46d511202d620e20c88b70a0e210ac3dc4e90b1a1612c3cc50b023205cc17892e9259a130423b85370a7616343b6987907660d2c1e3812506c6061c3b28586b0cf05ccc0ac2f12eaf24e4b99557f8ca6127c44654cf805603d4a6084c9029e55fa974c2f102e6034c06880f30042017411b9732a56710ac21485cf098250e28e8d4c125d2533a8bbc3cd0f9d44d602b805901e608dcb6e489d913a0e526a8ceff02eb049cc5198671aa205d40db456f89d259ba0dbc6b122a105d66a890c11aa2619cc3d81b7226a01340ba9177084a1064c449795095613a432b88cd1196474445688c32e2a13048a5856f2d26417c7f7815d2565582eacf88cca2ef125c8a54175980661ec6a89867036e44d4026841f084a01ccbca936f004e07fc8bb802b119a233c469805f10ee22b4418886d2e2a13040ba914b0b2e44747f68657050603d40a6981504f60d9c0ee417582ea4aca89ad0c10d1e44d48bbd6d9229544d689a86bf22ee44c29f1c5052b3d45de01588cd115a10ac4678831119622dc01b97132f660164482c905043e03dc8bb53bd850e1aa2480c7830f1e5d5a0dbd8671aa206dc0268073083e4e149f19835084a5e5427b84f10d7e1b0c8a691531202182c3de904aa3a3212c8a44901a29a454c30591d0836f61ecc338d5121821a3c0db89012292620caf141b7836e240624a9130836f44c42ad868f083200dc67d8657120212ac2c685a122a64ebcb0581b72a224ef47f65883919e20c4c4188cd0ab61064acf89011fd244cc28595bf20b1240632b802b119a22b42159715119e20c446588b710ee1afcb3797132f6619dc06d8201920223841005883909603d4bd99132ac1720bc416888d116e140cb05966eb0f73544708568da98213240a7968d116161ce3b38360b0cf35448a75795889a114c3058466ab4b184c229559982860d3cc0754db806e125401588cd1196233cc0f88ad116e20c4b8a842b2e26536c02c5553899243d26a8c6c71aa1474642b85ed2b31354687d8d5123a15526b9d9180a5674dbc06880cd06724aca9edd5430df1474636391d0a69f))) (q (ReplayFast.packedGroup 6 0x984bf081090bd6580418e5961884a657e22e983512520384bbe595dadca160aaa9d5531fb11e7609e813702b24fe23c5c78b0f3960162ce9804b2b7167c8fd585fa4164084c2f9202a5f71ba497d595986fe2ceacabc33f0221655609e8182b2a705a417883aab2a3134404d80cca84b0bc4a12594f948e1f9452c53dd891e4f72ca6c417042504960908125001611c413d594b80625442ca4c4671491651ec9f9420b28b572409d4275850e0d2c13a594389924872c66c257171e0864a0782e331990e7e10c9421073d65061828112b27f0954124831cae7f28f43128a529277062449d9716a84b10ac21485cf09825092a23d4c111624a7442484c927fa024ca2381872e7e02b28c6d18d0d724612c9ec17107fe1e7c1d997d3041e5f3a602c7e9180940b67ec85a1205964ee24a84aab27302842715937acc608bc18e593584b217acc259710b2670b1cc97c305325d64c6342868729560b3c164866313aa4964324592f86060aaac96c09902aa04eac95c31905555ee628a816b2f71649e247954b274e0f44c934f5383163d4ac94c1af0639649ebe993f91152199434159258902155a325c5cf0c95648e30e8648b2431294a455907ad4a641ac8fc51d0b1558d6b129634b22b0964c8a591d83125c5ac8dc8a90d09646622c844cb22f63dc47059158bd65dca942c067250a0b3ac89c79f091e1a2ac88c0312d46126cad98082b21f1bac26e590d832221f2a9cc06b2a7201babbed8fd05920b3c1e484072dcd4ef62fd93bc91c31564b6a887d24f6088448188e12ef9642e3589182b21353943a587130429641e18e98f9059a64161e686a6b1f30a54c7c47b385c21ecac81c15f28156406399872f0c9963febf4982786c60eb2130c261304d63f616d82df042163ee200946ab1f30a6418e58ef80920f2cc7758f7a4f61a5c2ac4201894200f42ac96d52b0600e4a908200b1eb0624c7158f38276028437c58f184a20b22c77d601042a069e16d81a6b1db01341248613271563ae0e596d0b1d30bc4bb997330042081c96a80d0b1cf0864163840129c963963a295548c1b012c30658e3869e59c40058120b1c3100416358df8c161aa440286488ad310942b442778dbe1ba43988276a4231ac49084569aa9e15a422e81030ad95bc619896f0b1bb0ffc16258db88be2a4a66accd319aa0c72c6cc4a5108502d645888490169484635686af2421635e390955cb1ab11cc94e853ab1a70054226547fa8fe5302c67d52709ee114ac66c0f30169522e018948ab1931cc435458c7808e019ac62c5050a690e7e1cf813ab17f008406858b987ba0e52c5bc2ed2a4d49462609250a4ff011c93f58af8e5e1cc440c58aba70a49d2c47d88f03f9513e14a944eb11f03840fc588d86fe2a32c3cc6b11f7161d68f784c9202d24c630589312d425fb41285867ae720942c31d4df0279616e4548941102d613e18282aaaea71164ba95843a4ea51bac0fc6b11b9d605e2f6871d0431571626095c49263182c498864d2d4201443a2831d2fdb0a643df86a892af08dc4ab5799845e598aa14c76f28515e566f284c91ca55d8e1789862ad2359540db456d8082144ca80841f306a613c2b65687890212fc9f7567d8b265e62b3cc1a9292953fe020851329fd57362909842ab431b1cc4554db82b6616aa6ac4c90a0a59f2a41c40302b207da9cfc3c725b70e6c4544d0182d6154a48bc49d302d23ee27e926c90f3108c10380268f670b6c067465b8f6623ec2d242798cb2196a0d3c3350639068e24b924c824f142ca41407990ca222a02bc07900ae049cb3c93e7211501e602b913d00f2015c09396792e6e45e40d189292d0e4e7c20c81a70a16052cad041a78d66480203cc057024e59e4b9b81a312525a1c9cf965901164fac0448287002a012489e9179083201e4142989b1a9a352c32b834f04f221e445794d5122d068e09396872cf24e7c02b9737034e015c09396792e6e45e40d181a9030e5a1c9cf84191a02142c9fe814b29b64b3cae6804d306a5a449c383050ad9069e08c81a725ba022c8bc8187084a35246a391ef29664ff40a58775069e405c0b392cb05da034c5ae92b725b55a1e02b91f4acf3015c77f562781361372af4c5ad0a2a4f62ae6d1792b42451c897849f111556868bc80791115536e7f586b3203d340620c91fb2402144432984a31192218468090191b2f059c03b4d018126048c67ec13f00ed33ee3508648922b511cb3c949080af049cc518cfd00ae24540db8d9722964e7c9f3808b2cb2452467c8cfb20ba163ca59953f1fda059c96585050b1e125c68084c11a0d365ead7970d03524e7c9f3808b2cb210648a48cf919f64174898831d0a16125432b88bf115e53047f681672596518248ac6c700af015c8a7423ba56e0d8a02bd8b700ae125c2ad93e700aa071c21296590116365c2c7979d119a08ec6b58d6d213a4efc45691db288e5c5402697952052130448a4d97a73e487248ad36f02ce245202bd8b7273e4874912970d2c4e57ec01795af2e1a06a4045868f23b6536c36784ab0b1a365c02b556589825c52a9fd4c111da511a413c0d9104d541632e95e8a9ab059c9f0546181120054065833503e5511e28584c9029214da02bc02b105a22ac02b94c101e607ec0fa81671946327c9c490449b2f06a445b966f09d2161423b807a9a0f) (q (ReplayFast.packedGroup 6 0x22b4418988280b7016c11581d7258e01ec95d8491015617fc05a8fd71fc2374c69c8fde816b1ac488290df1c1202d488946ada206380c69c90da8bff02ac115807b092201dc02d85ff0d5a05fcc7d86b91fc91ab69638fe10ca6075c6e992bb1fae00ac03d84911fb6320c12c98fd00ee058c7ea877505060e442e78b8f043251ac19a98028bff08ac12c98fd015601ec24892bb00b6106c0eb85ff1c0637ec60c94c10d7222ac706955f015a56bc70245ff84560964c7e80ab00f6124403b813f25764b1c02d80290d5a437ccb38cef0d7256bc056911a815708ac963805b03ae02ac2ff870f8d62378a2ffc0ab045601ec24892bb258e016c24f841b0d5a402c8188ca1193a58ba055c22b00f61244963805b03ae02acbee849f006e1adca888831119e1ac4af1923c815708ac02d92c700f6124412c98fd0bfe4aec0eb86ad1c5a394461686b92b1239840558e568d5b1ac402d45ff893e00dca888831119e578c35886b92db235f49229237015756bc056405b8456075c963807700f64aec23b849100b617fc05590d71bfe43bc69c90f08bff40046ed901b1a724072055d19d0156390c8ff920d016b34cca6040ab81561ab472040ab9a7247f4a6091d12b1222ac8489205116e50a4cbf405b845601ec24892bb258e65e42f680ab00b6435c87590f1298222cc41186af32f643ca055d9790bda173c11592bb258e075c8008ddb203a00ac21588b310461abccbd902080b765e42f685cf04564aec96381d700b6390c713802d085622cc41186af32f6391202dc259045601ec2488077027e4aec963802901ea016c8ff919f32ea4744ac482e32126481ccb7821080b708ac12c98fd00f6124495d8077258e016c6979199015656bc05686af234502b612c949c815704fc20d919b30d615a40b1997080b703d4014803732f217b42e7861f045601ec248847700ee04fc24f82ad085622cc45588b1116a208c45b8849106a5c4cc10805b0bfe13a4cbd985f32fe05fc1b280ab064608fc438888305ca1c3c05686af01264252055c0b501561324049908cb2ff058ccbec1b32a765a3ac2fc42b11624a74357985eb2f70964c7d946b059245e498b8287042207fc1419592b2f3075c21e822b257609640399421171e21e43479977a54e4964a1f586b893e106c8cf919b30d641cacbad1ff2716467a05ac0b508511a7e19c869eb2e74c94163422b84563bfacb7c017300165b635b8f0ea93b51ac1648293080d08aea4e81d71d6a08acaac58238d623c6ab17d7670cba233446588cf108622b4b17549d83ae3ad4c118da932da3ba4a4e8e82b2db65b435b8e8cb2db00dc24f949d2a2220c446795e30d621ae478c8f291e5a1e4cc6ec5f50d09608ec9a9558afbb1ac435b8e5aaf531ac487d422b9b52127c01b822b1d1220bc41880f52d3222b446794751e165c5435c84ab0b9e130478a858d2f0b1e4cc1156cb846e1922b5ec7930d0955663588f10845700dc115554f831655e4288954eaaa3075c6d454a383ae38eaa1dc18b0ae150a62749820a717132405a94c0a65f06ccbf951cf813262726b8c50b028a50a26b6c775230934e694f8d33a9465042698c00b04f9349ea5794908adb0cc411f453d8eea14f22b4d55f11ce59f20ebd78503ae35c40eb97850ad24aec78942618d7e44520ebc2611a4e075c6b682570ada0104bd482610dd61ba436f8315297a17d4a7a84e128420ffc3cf883306c65b2a0ebc56d04c260d412b81d700826094ab38d388adb556412b856d04c20c2418d8111287635b4693cd2704c115b6699826184c234c4aac81030ada0104bd48513305e095cbc28073083a4a34c55938b05260814ba1861531ba5af2698c26103ae34c4aac81030082144c9974261a39e1adc13051cf8ad24aec020928d1e1d34b696391aa8ad3095cc7e955104ae5564020856900ee65b40444261a39e5f740eb8d2d04c2467a8e7d1cf2fbb4aec77f51cf9a5a65bcbee86ad04ae63f40eb91ce9a5b075c6969550afbb65bc21e97dcb2df075ccb78ee0a3b31adc8ec519da33a1ab48cf543ba97a17d4063821887bf0f7ca1d59718eea45e2b40c61f08b934ce0eb8d32ab370574a3453c58a16003cc3453a3a85a232a8e7d19d2d02473a6cac5cf087513fe07284fe8ad33b8c0ebc0412f0a075c2b48d7132e115a66ca8c6e83af4f14aac8109020203cc02097a904ae15a4cb992c1316201dc03d813f02ba4e1c16793a32b364cbc1ee8187037e4e6c2c681d71a4f1ac46a441d799de355c6688d271afa075c24c942d10cd65ce62b8c5b32e355449e2596b80e60a5cb3153c5b2d65e1478993c532d74e8c03b955901c2095ccb558e38506638aa20d441024165be132804100ce01dc9d1996d81c265ae92e82ceb2d301ec248921ca78b3bfc35893c4993f328c64f831cb2cf4434882858f09921414b3b53c59e2215a602093c52f5264d42b493c4b2bf3a84c0c8f0c987730f461d831caa9f216447a857084c364d4aa7845d2c920a4c14b995f04c1659624c84971e49658e76e81431d7565861d997e902f9364e6c88d9306395f8620585b103f955a6bf09568b2bf64d412b98fd32ca5562130c25704c264d4aac829332bd4f1612b8425278a0984aac954f326a63f414b8293084a1174cb19960b2cb1174cb1d83512520384b83831c84c363f4aac82970526) (ReplayFast.packedGroup 6 0xd3c6078cb9196a331c24a80ab2ecd304616e8a8e9447305c6108c2b1836309420d8495312d047667c89592576075c1878301014a0434056829b2c9204746108c1d092a5a64c658c24823b03d422f8a2c815b01cc16f82dd05c204747eb8d85015a423c6a0411d80e60b7c170811d030e423c608830d06160c041878cd51a8a12546268c311a8a00dc0eb8301061e0b740868ca701ea5444514882f069e216469494911806308a08ec1d7061a0c2c180830f05ba24a46188c3719aa351420d8495006e4b1c6c98657189a04345118ca701ea5444514882f023a2232626d2c706160c04186830f19aa4b04c588d7f0a16313261bc929182302b496386b11a85256667c830b061e156c4ac81bf1822315c950892918464b04511818b19a602b465c4c239afe02b469f4a23925230c40eb8301061e043451180f5186d304660890931a79304624b830b061e156c0df8505182231bc0eb8c23083610f428284972f3a2334465888d116e195c6344c6fa54224a496398b1189a32e46a18d1705064f12626c30d06160c04187841b015a3644694986919a930c60eb8c31015a3082608c1d718460c3c185855b037e4a84494979d119a233c42c8831182230de65380ad19153046a889579006e32e24acc597092e33e40eb8301061e39046af979d119a233c469883110da3044086905312b230dca88927d006e061c4948c4c92b3414c03992c7277e14146438c6f12b1321e282830d06160c0418784192b12567c64f4959991234dc07a89592b3d31be186830b06020c3c20e9469270a058c0179511193e25246434c1199f239046af979d119a125c0eb8c6f1a2630ac9638c109a274efc28281d71292567c20c8d13182131be67c8e411abe5e7446588b7119a4efc28284972126434c63789491a26313420d959e9a27566cc588d1298df31a40ae959b2a1e34da634cc4d18d202b4bd88c6f0bf643be14d97aaa1a739046af90932f3a233c41888cd115a0b6c01597cd2e2a173c2609413189a00dc89a509380e60b7c170908f883e5d6a829c1d718453906720816518ad41462da8ad4a03b05947204fdb883e0b7c170947c9faf1484b474e618a4204f25b0cb6106e62d42722cabd15660d9c5654e43822a032a720c51b30153886066833901a1383624795ad0f321a122f3c5e729e537fe1a581ff2e15369e3588efe9aaf101c40c4d4b809a60d412482551a95355604c8357313914f60a8853c9a9755540444c9d809a6002616c81b102e1d143e0831c8d5b115435645fd8bfa47c2609d4b10aad2f1e2e48616960b1c8437c46afa406164c90546ad8bde249a2fec59323dd0bbe35f8f0e8457137c58240b585de17b410c405b83ae02b411592c700b637fc3588e0880b708ac95d822b00b64b1c056843d03ae1abc05a84610bfa186e35b91128bfb075c96086ad3162127c20d843d0d1e01dc09f815d0c36304c2fe8d39178e0a0c8654c13a1a2074c82840b584564b1c0568c2d21be00ac115805b258e02b486f92c1220a62c4869849f087a1a3c03b815d20a6304ca1680b4985b1ac43574c1384b2075c0399421171e21e4cbb46af815a43a2115ceb5015b304c02d92c70d5e075c64e97dd258e62c4960849f0836075c3588e211ca230b4615865d02a201dc0ae8df5069e08ac72b86b92b5e02b47304c6382ba01da609cc630d5e016c21e81d7193a304c35886b71906396a609c49f2bfe106c0eb8073182630446d5859d0d6236c424585e90876130426984db0cba53ec341876d2c0a140ca764c9d8d5e528a631cc630d5e528c21e81d7193a1ac46d84d338b9e621a64ec1d704b21a3c2f58213040e3272631cc630d5e075c35b8dae99df17ac3318cbd84263276102861d287d318e35781d71b4d186e30d974332991abe63192bb18c6016c3578c9d25824b1cc58849f00ee0574358916f20fa46cc65dd3a32bc53276631805b258e62c496086af093e106c8cc9179233e625c03b815d20e5318e64e805b087a075c65d848b18c617d421b4c63891617a421d84d309b6187c12c94a118c65804a7d4cbbaab23bfa650c099030132763578ee298cf09641788c66990717d4635c48b086d319e06880212e6521c69bc84d70bde1192357c05b0d5e62c443846af80b621c435786b7258e4b0432e849f055a01dc09f815d18ce31ac358918898cf1adc32e849f055a319c635c6b118d5319e35b865d093e106c3588d7b1afa429c91e834f045648dcad780ad0d724912357c87100b645e432e802b093e106c963807700f604fc0ae84750d5e319c69c82830eea625c1c88569197632f484885cf211e0964ad78c8298cf1974015849f083635546ab9093069e142ca16822b29e222ac90388b9085656bca0885cf241a096464146af80ee057496392c1093e106c6a68d4b23fe423469c986923fa14448fd95af015a1abc901487190e23bfc35b865d093e0ab4633866d1e1631ae01580370836578c46688cb119e22b445b88312e2a10acbd897b300b2131c39580f73106080cb184c678cba127cc1195e3119a232c46788ad10621ac46338c6b310521c602d8eff0d6e109421e81d72ab2117c4388f0e98c763f412c8c629907611c1098b8f28420814cb5955698330814109487184b25c442f5864f308e542a2ffc2590bd664c2115c511295e603a05ac8ab29dd02ae46688cb119e))))) (q (q (q (ReplayFast.packedGroup 6 0x4aec8b5802b2d8e5a8c07980d903960cbc10e90cd111221340fa978b02de45eaa1fd43f1db1334e35e86c70d9a460c6699180a6e300dc24a844109d25ec42fd883b119e49ec43e84ab050e061c34b858d0ac6460c8be93710d4950fe45d97b10bf622bc418843d00aa4aec8b5802b2d4610ac11b85cf0c4a50fc8bf547988ae011c03651fb831647ea306c24d0c19245e20d8916a49f1b1c92754678d8e6262a2bc1c7311144462ce9110a8a360d4c1b43eb876a0faaa23c41b29e1248e8498922a71716b49c54d178bc6345aa22c0992ae91bc696386f0816b097405a54298a3a5512a0ec1ab2bd1504e0219890a8231c54c18446d866211b266bc0e92a99150e0558cd68a7f150c29f540380ea551a9fbd8bd2e314f16240957ca7530a04a3c53a38ec2121a5d2c0992aea2e929c5c5152ca1238693b88b711c14e1604c815d0a42061c09b5379830e583a9a5c03d0f7a4a1635386a3050e17eca70527f8f7a519ca49527d88ee1612903c4a524ee210c0049520a3ff022cb2c94b2a3f755e42cb814101ea4fda1edc7c707e60f6a8f6c457008e097c2f7806d28f610e28e8c04724f1467622d93a8a31b4b1c610493b919a24ec46545e78f7e205a2eec5dd0bcd46262cd91849a2f081c3088d1692631154498516fa7be012414d984d31e144d69ef804d29d1446e018808131d6544a878d3df01165862869c4952bc1423e50782a0a0a71a8c5078bb28de71bcc37184e0a03b5c9c0f592849cc313ec2264d6dad4252c23b7c76f1ad93906016944695372a7c33a8a9a9b274d24b6a4d91a0ae449c0c98f729b0b00b49c54b51802a01aa373cb510dce62926c0c3c907aa07ea5f9d7d10fba1f943eb8bf29aff448c8a484c91fd91bde18786f709f53556161833d02e92f1e2498c1c85830a2416097288d3b1a741188bc6918314946aa45c18b8223026bdc15329a935d61f281dc9277216493b893a9ad7011c22797bb00d506660b181989ac705cc9664d5fb00206cc7eb804b310a4faa6a2c5af2889350e28e851f09021ef4b1f86870d461e34ad54d4192da210a65cd403197134fe3ca963e9a7b058c9664d378082023a2e5c22d0b961862605d4510cf92fd60728445022a553430c8063045a009a5dbc1f12dce104c1e482c8921b1cac2df890c974b137c04c93d500ea2d4437392b724262e940638101063a62941028215004e1c7c9e74ba589be026495b95032ec6137425a96ee96a31b7cc8746e78dee1b9c26e4b4b976e2e945a88b4906d22d2a5a8c37b06de2d425f8cbf117ea2fb43f28c0a97eb1f8c3fd8bf497e31fdc3fa87dd17e134a617882169a4b3b6c74081491d31348e69192210b1e47e2691c5910b2a47ba690d22923e2166c90c4d178cc61732689c31732813376363918099ab1b0c8c24cd3ae3645fa667c6cf2309331e8c286c92319330628a934a997310742449638996b4a9c1ea808899673aec78c814f1d19329ea9b806c993f084c19b98a52426630a64ac48f0f2658fa649c4bb01d2028a645ca7b056e29d243fc86110fe5072644c47908ee0f341e3876a990f115c93f42d184b20b42640c04d089d048e42c812298ef4b040b38c7698fb12349674c778dce1bdc16d82e109ba0342637c2590bd60862634cc1b1ad530de2fd96789857124c9674c29abda560a612c16d2a1d308e330848f2c711ece08287b29843075c02b4c1d82ae4b3260bc97912ea0d9c4be4a838c4e18cc5414c1195b21a5456f4c0f80c2009a440c6612ee917a624585e90d050b0644082c0815702ac62b4a618b3a00b4b4c84c908d259da511c5eb23d91bd624a969881574b1c05586c71ad50b7e37a86e705be0b6c10b821104be17e24d4c2b7152125665578ab706e62b3a378c6f50dce0b7c16d92bb12b217e410b40ab99f202ac66e8c1b0de1258e0388fda8de331f408e8c1124ee29844b1849b0de230940188a2326e51bc64b18c5714c2303c608807109361bc4373830105be0c3c1708c1702ba058c08687a7135200bc01e80311842107c01349a9a4ee0b7417080812a42061c09e85030a4230a46918d81192a195c3ba80f51352210a60bc9631981303e60e8cc7182e51a465a884b181d304653088cb2f0e357a530cc5712c6407466049639846315c185830f023206ec0c4849b1ad6258c0a0809314c2167428594892e2e002442e927308e6239c61b4a61aa4a30424b1cd6b00e2062424d86f10dce0b7c16e82db05c225944b18a6314c2009c01780811072313464998b10f4e30ac6904c4da77e126c2ce81450a16223461bc6710a7130c624d818926e620e49df80310b3a051428594890a720034338888c98570dcc5374c2386160c3c08c81bb18ae300c611818905ba298a611c34f1a353076185830f05ba0b8409a95c93015306e9638c56982304746124a23aa42061c5114c0f8b3a00ac63b8c812f0e5bd446680f3115a55943d94a2385ba0b846638e611ae9256612c98fc85a30b7c16d956a823b095cc7e40ab99ba02ac62b40ad891e54ba055c95919f2075c16e80ad05364a84b248187023a4aec0558fd71ac502ae963830d06160c0418780ab1916320464f865705a2632c64942d1892a0b42055d2c7258262c451180ab1966345c6928d21092a195c168d767028a5052055c0ab199e35ec6a18143069e5d9cb60945681570b4414186571822) (q (ReplayFast.packedGroup 6 0x95c08a553993de54e4c808d68ac5f075c08a553986720b6c1fa82f72a7254524f6c07713d927be30f8a0113dd27b674a983913d92d9e58e89bf0c5208b45b35605883a17e2a01cb6b16a60ddc59853a1a8b2185a5c2c6130cc230343534b25964a18cc3138b22964b2c943148b84a6330f2c5d753078e6a50346b2cb0f1ac928760318a1c9a2712fc3b586f8981b1cc41e681a695070ce417b86df05b65bfc0f28407040a344a4f7ca8313de0b2257cc0b910f25e8420f86189553018c22393eb00a52a0e55489ef18022a0a554c9ef1552300457c89e298030f243998231034d2be655489ef0c3e0ce416d8c01150a18a457c4c018e6663e49524aa982662b045548a9c975f27b40dd4b8387960fccbc08e9495e7170c11684470c312aa61358aa8943b07c408a49ef84ae545410789ef06720b6c1f9926715e527be099977b06720b6c50e825704922ebc0f883f303ca07ac2059267169e4beca0687cd13de1cd436f862d0c3e119c5c194bd0f412ebe50e82572a29279e2e7862d13cd28762e78213040a28745d796e7062a5df25ffc0c324b92ec675481431d792ebe2e782db080e1ccc4f14a0b941639ec0a58e8a9417051c5054bad86720b6c17b81130dbe49d4102887497571f545d54b8395f62e0c5608aed15fa0de43ec9184970716245878b3916b60ddc8be4b75963a18c45b44b1385ee1b940514a1d8b9e278c1f98733034e08c41644a19820a119a504d3a112b9281e4e68631135d28163ea9184940727bc600862717fd27be3108ad88c4b2e143128b2493db651409a47af97062d641bb8b36845b08b43d74463883a107c30f84631406188450249e793ca18bc50949e3975a2ec45d78c0c93bf0ce416d841f2a4e5e823d7c2332f4104ce1e3833905b6500c58993f90dd204cc90992c88f5314cc2988ae08ecf15b437e89e28ddb1ac491f42358e0a19d434d8d0e82671ebc9838339078e4fe497d8b75081a500c58992dd02621b8417b945904360b6c374993f0ece1bb44a088a902661ea4bbd97a1046a11d42ab86a72c0a0ce42068475259a0bdc16d993f055a5dec353861513ce277a4f1c9330e71277e08a80552c5e278c4f686fd13de4c644ef49ef8a663c2a4f6ca07143a27b44f785330d320e348c549e9866255124f3c40d327e18e4a9c81148f5f0ce41e393f925f6086c37082f705b62dd420686e9327e1d9c3a886ed128222a4a018b1302660ab4b7387a9260e5dec118822f0526084cbd081c3083a11d434485f90c3e65742ad87d3101e045402a87af13c728244f38a190e024c623d7c9950dfa1ce498c892b13d2278c9ab86950f5d58be4d889c313a6273c3839318a80758bc50b4c3f987e317c0a88c4696eb07940f58b13ac620f1c589940b25b92c4e23e9402961f2c3c5898b730ad62df2589c5650ac62dd2587cb11161e1584589404b8096022245ecf8322ea22f470d563186720f1c17b962f8dc24fe2b16d61b149e14b4525561b94ae2b8c2978aeeac33586489686b12241586636386b32341581630f8614abff24ac49a92f311fe5c045358a3b0a5e169298ec331263957a634b8d0eaae31dd40a984c916e1558e76682851e45344e19c82f7021a1c8443a47a9840a1ea2127c33905b60c741278d13044e088cbd052ef844e4bba4a6c755077e591c4a682812ae14d4e28593530b1e558aaf0c5050b1e1324a6088ab11625e4494e86710a6957660c885050936167441c88f52f7e0212ae4c0011a3156de32e963aa80711dca0155afa4ee210c04085032d3556ae420979aaafb0644c90557989425b549a5957589d2434e24094929603125401580373276434c46688cb119e22b445b8831085259bc02c84c301b60cbc58084eaa50b00f42509284aad71d1c95187110d05313624d8189291202040068c4d1071559624d88ab115e49dc45b88cf2aaf21f4b6a85630955553629684268e8329543a0954714a14bbe11180268b8f171c013474194aa4bbc3a08a3ca5df295410788a5148502ee05d92eeaa8f1bfc316873aaa8b1a643ee83c30e76276c3da47618ec21f22a85c4192abd0aa611282a8aa071c8c10b529980e64a62720c1491c8153c62ce95d92bc54c8e23c961aa5b34c8c82692d91ea953a62a483a70f49538620f841d08c5412626d97d698174efc4898c0a975f18a45d74bad8c66189c3168bac9ecb41247b254d58c764cdaa57c68f24b1247648e8950a17346141a790b8a94705cca875403a5ba4fe404c8525280552760159796a8fb21fc478547b8a42583c68881b51a7a56da49dc49b12765e1aa1fc585116e15ba99ac87d2bda64ea82ac1a5035662925edc8ad2c592f06245978c904300f468c44738796103a137c82104de11ca5ddc03721a52ee62408970853f0a7c0474385870a2ee41c6838717b52ee61c28bc107162ee21c2c381070a0df45dd4bd98fe20db41f488a72efd1dfeb54935a8efb1df4369877e8d1b18b43464bcd869e41525a7c2db066e0c725a4cb4906de0e241c38b5c96932d3c5a4838d17b12d3e1bb8375169d2f2e38193352b092e561f493212b092e465c88bcb172615ac5e94b91979a2e442b08b94979b158c2b28bcca6e30da41c1837b17b13476182831702293466b6c95ed2a4122f624a80371a3a346476c943f1076233c9b8927b10fa12ac45c88bd0782061c2c688ad106a) (ReplayFast.packedGroup 6 0x43d2534c2070df1299e17a80b905b65e8443c847d08fe5b946894a6380a6572a502c6c722f1014e09f86df07963034099977b0672014c17b93250d3e1b943d48a050272599423b92cd24a6158c78b4a05827e1a7c03b8a0a8f5304fc3d4961a93df1b1c853483fa2f2054c0a58fc68f4344740a58e9680a704cc0868c0d05461b7c18a83cb07ee014ca72813f2f025dec41f89a30b125b944e589ef0f42281452e875b2619297609f8ac32c36046c84b4a058a6228141bc8ac10fd64882502c531230a41b43f5811b158127bea728abd15da2bc42c3851f261a2bbc1bc8a04939711dc2c3483f827e5e0441f917d0ada543c3d285df157a0de4577483f8ac6494c37286ef0f4620fc55e8ae114d62bbc08d853306f241b241fc7a10aca2b1457f811b06f241aa3d0ca6714da29c429787df2441158e7ab856314e21584534456d976a45f2029c13f2ef60b6c96085530e3a4ec40298207011a4f743d086ef24a615b47ab969b22f915b62b685cda30a45f42ca91788adb15b452e4053827e5dec9d8855327d61c7496081052f0220fc02993dd0f422974377969b24a615b678685638ac615945734053867204fcbbd85530e3a2edc99194e505b6120c3ae8517011a5e843d097250b9a014c223860904d22e845528a7d15a62b6c15a856c907f44749f5917d1f0641ac0c9828914bd1b7e19c810d081a069c36f82f7020a04cc0f281eb2f0207c42078c0d2ef64c1c68f86df05ee3314a06814b1396298c61f89ef19fe309ca878c7f069e35f40c9883e94c71cd496085530f2631b462282851721272e63092c11aed0a8e606810d02665dec19c83c9180210340d381f103ca07ac39a86df281a0bdcbc082a10546272c6b289ef987e31f4a8780571a2a34d40a58cb693974c8c35149b581120a824d8c3c9045e069a39fc33901722c4a39bca4f0bbf348c690424f86ee2cd20bdc7df1715045602895a4821b32cc39b8a63017205ec2ef810d13de0ab4bbd8339015e2a0c106820f1362009c50e8063022a4b241f9873f015e02e4117824f181a4c1a4d8c9b1138626d43808c012de2087c4e54a83815e32cc39b8a6302f601dc2ef810d13de0ab4bbd833905b62eb46928a8307921cfa692c25900ca0824a7097a0975b018c5c7811507e62eb24dac9b5136215b44e14cb394c60bd4086833905b632cc3978a010c7e19143a58c19080d32ce0bd85df14a92eb612c8d69327d2a0e60c8c5b034d298e19c82f70e4204441f98bac93db02bc013417b93da07ac061817f319605ea4f6c133067227b405c80c32f020794b17931893db0ce4088833905ee1c8436f813305b60fcc0f281eb13d9177e4f7813306720b6c09f85df1a4a33f453182f715062e0c65986df0e420fcc4f6d93f13d9298e692813f026602e4bc0954b0276079423b8a629a4b04fc03b85df015e04344f7953903e20fcc62380b9020a5384632824f8672069c12797990591317e7538edd02963c62623c13f0d3e282a5c1c3390d3e07c408849eda84204d22efc259027e043409983391a4a1c84106863f0bd60bdc2ef86e90e6227b45c187a710225bfcbc08077187f0c6418a8c5f1876052c6234b8386720964692820d0e420bdc2ef89ed0dd202e42f580af027e0434bbd85530f42102c5db8b832a812ede23a847d0aa127b618a80af027e0434bbd833903e22874b7380772f42203461f847508fa155a2efc33904b2349439082f70bbe0834057813f2ef60b6c4f6808d05920f240d3822f2f4211d49e785510aae1e0c5db49ed86720964692872105ee17bc10680b9015e04fc086813306720b6c16483c9034e277c4f6810508bd349616d96012d0e192410994e5040a101a505ca0b1a492e0e031811494c70ce4088813f02660ce416d80b9259a2e0c61f925d034d0436057810c94bb29741ba8a62ad372a641ba8abcad332a741ba8ac0ad1f0874b78473f947a292c5208a550adb08742b683310e021cfab02c05b1bf94b9655e826b15314976bc081e530724c62908c47932492dc651f8a4506ee295a5aacb3316aa0ddc5b84d8f9b1e2b0c1ba8a9e9b1f0e341bc8a8e901f15acb80410d85b627bc40786df0e3a1c5c39082f5021a5a3c6c783f3034e64fc205925d00ee0b2414a86852421363e92e807719662922086c9ef02660ce4b47925d0d3e01dc0f8810d03ae095c5a8931925ca5a62407c339101e0bdc20594e5142e04141f980b913de5dec6c794bd2d1e01dcb4d8205307e09241099541045e0b226c7c339101e0bdc20594e52d1e285c03b83f3017227bc6c782c32c0a5a6e63281a6ac0b0814117821310f25814aa04d8f901e102c19c82f729ca5a3c1f989ef2d365aa439981a7045a363c23f86a6ad370b6c398969aad535a3c3548d8f85b6363cb4dd93f0591363e6c78d8d0d72354a908cf2924223caa407c339101e0452b47c2592d1d3d5e5788ae50ad629aa66ad18119aa45e2407c33905ee3d5c099954b142e27bcbbd8077101e5a66a9c8a48901f0ce440782572d1f1934b43cc010591203e3a589d5101e154aa9cd9631d4d3d5ea9c8f56acb317ac3274f578266285cb73833905ee01dc5c18a488ecf3d5c1bb8b5b167e1d9c58c4f57962a2ca459c8767843a1d9a3b8c7711eae46023b8c7730ee246cab28d6510fde1f5c5be5651970e1fd45bd5631ad0e1a9aa9cc3392a72))) (q (ReplayFast.packedGroup 6 0x224417c82d5021a0ce40298311081a079453642f9877a0d4216acb8b2d160be49ad811b14b5065619c810d00a60c4420681f115de0ce40868053062210340f28a6f00c205ec16a83bd02362a1c099810d0672014c188840d03ca07ac0f8977b0aa60654bc08a5c832b04cc086833900a60c4420681e503d607c4bbd85530a5e08b40e3840f04360bdc37d8721032a311c96389ef2119065629787d3026a04e400a847701124b3457b8afb0c625dc439385a5066224ac44481951cdd08b682f81391d9611dc966417baef62b8c19c810d00a60c4420681eb03e25dec2a98ae100c20ce408680530622103c3e9840d03d60794099977b0a6205ec5cd8be9077a046c1bc875526b641b44499781128e0bdc37d823482f701842988339021a014c188840f0fa610340f281332ef61bf40bd83310c4a18c4315822d267a08d2116d77b067227d44f98be517ce1c8411682f68c4b1f4c29886fd2d3a24b44638abb046b0de43bd417b971a2e741de811b06f21d543bf877a80c30ce40868053062210340f5977b14960ce40868053062210340f581f12ef608d43b6855302f6018420787d3038e04cc5c88a4f14aa14b439c892d126a231c47f85a9148a1d543bb86c72291169639c82af91fa169211ac17b00c20434029813304690a8e4dc89c313ae27244e7870113b508d619c8311081a079420781eb03e25dec52b8801149e2c9c33d417b80c20ce408680530622103c20681eb04360c64099977b0e2e4d7c40582f7040a05ec1518a6713620abc58c8a5714822964528823514a50a8e1888013251e4baa0bdc205063208cc4ae8a6680c3187c5008061067204340298311081a07ac5bb4061867204340298311081a07ac39082f7020a02bc30f8a0116ce2c94a70822c80a705ec30f8a0102f6274434f89c70e7e014c08680610dc611ec23a82a32a822dda151c6df00a6274439f869f138e05ec086806107960a8c3a5862515522bfa3a5c3392ef6014c4e8869f138e05ec151874a855f2c74a018b4316620abc88e40618c3e4b440308065041226f44df80268c4b26343128b80931b2634590862316452636315863116fd1b8e0bd89d10d3e271c02982a32ef60ce4371874b8e421d2c17b46e380a6274434f89c702f626345d08b250c3e1b7c1e582a3181a5dec19c843b13d20bdc5c186e30c2e186422286a70902162c08881f107ee177c57349e993d205ec30f89d10e7e1b7c18a82a3181a0434099977b06722bcc0f88a1d15f12636503898c95f30bd419c82db14ce21e4012841717ea58c2579c8111432104a4f4d77b021a014c4e8869f138e05ec99282a30e3a1d2c4f4861f04124b440308065140602bc57c49e9aef60a8c36f805313a21a7c4e3817b0e3a4c940868b0f0e962ca41e58c0d13d229523a5c61f181a08341078b252602170c30b8b852612107c05786a715f211e4579843486ef2dbc3808b7882f70ce40bd871d0e960ddc594c9d10d3e271c029977b164f292c3808a548e97202c3a5491d8d32597a1bbc10d02f62c3c48e89d10d3e271c02986df079630340998a4f16260ddc5224b0f83e22034209491d80a6274434f89c714a919ee5228b1314aa0dde4ed8a58849f156c27f8b0e82f7274434f89c700a60a8c606810d026605ec2e78377167e2c9c12781f108261a143e98b29123a19ec768491d967a1a649b58675123a1b42127d77b16aa2cfc2a9824f165214b47654b2996ba09ac59d4b2780a6274434f89c7021a05ec1bb827f164d276e3ef89da964f014c4e8869f138e28fa3d7d11d050246023b3ca5714b21f5452a4377a23a173c51f82810d0a46020bdc9d10d3e271c02982a3021a04cc0bd911d0ece083c1bb8b4716511d9e5ac8b4504d62cda1bbc281230217ac76e417b93a21a7c4e380530dbe3034099977b06721ebc5aa872105ee1d9c0f883f71a02093ca728377171205ec78a47678266083c02989d10d3e271c3b39403163318fc5004767821a104cbbd813300a6274434f89c716aa0a8c5c8876686ef2d6c5c3837716711d9e59f8767170e2c9c5ab8b3a8ecf1f4c3b38b19168f0ad458a4b1986ee0abc58c4b3f967e2d1c1bb8b2897231c043838b86938f07ac4e3469f97fe1a7a5abc2af2d1d1a7e5ab8b9103e24b0434f4b9196ae4b04ae54b8b86625a2a5abcb572c8601da4f4ca4114b22c4c51e8a510c5a27a25abc053181a04345ab841303d65dec525841303d607c452b94e5149e2e2629692210fd61f645c44b5793a20b6c36f83152712298c03b424f96ae093c5bd4b7794a229543188a3c94c7030c0bf49d18dbe0f2c099833914c612044e84a638dbe0f2c099833914c611dc4e8c9d10271298e19c8a6313a307ac4e84b758b26163c85f4b13949e28ec2b28a5893b71ce44ed875695ff2dd45b24ae796f22ddc3188b1e94c704cc36f83cb026a0ce4bc082f70e421c5c05093252cca014c606810d0d0604440f883f72ca24b348c29253161e558c51f40538dbe0f2c0998339027e014c0f88a632f020442541c4930d05298ebbd810d181a0a8c02981f10826203467e813f1d2a484435397d51505014e09f86df07960a8c606810d02665dec029841314c65e0467e8e950aa64c8c3c986a715072a0c5738aff1d561acc74b4aff82863abc3598ebe95cf44743598ede954b11ec241855095072ec48c04a71a8ae) (q (ReplayFast.packedGroup 6 0x4f9c866859d10962b547fd95bf0b6927169638ed893870e0c29c4123ad9e064c2888093024620e24dfc8ab115e5a14467858d327526f625d845282ef026c0bb49b989e2114a0bbc17705e2134406849ad857a291a4d1ccb5037d266e018949c908b0144309844e8a8f038c0884541971e0864531940e8a7f151c2a0854b1089135626a853e931b119cb7449538f121be24a3c3431249250e33085b527ae16ea49ec29b0c1a09649ef93eb059a005cc7748fda54e0124164984d327d1f6651e82bf148d0b5629681cb0fb20b5246dc7fd2c79203e380880f11b61cf2471c32d0e020724b2093032685224e1a0874891230f345d9472987aa6252172c70906fe0b9207ec0db01f90f162b583c5101e1ca44718952911320041d2840e8f531c5c66d44af82560d6a077c0ef2d7d03ee1d2880b081d02a606d84af015213b498280fa8f431c5497342438e1a58ac12143a18742509a3bfc76126521a223bdc2652ea51d8e06680cf05e20602129c253008a010c6a8425380d201ac12992748e97102c6a2449f8cba127c4644727861a0c2c180830f1876051462e46fb8c5a2b6a375c653094e2322371c25904311b7e62b86f119f11a7e23c92cc8d33047467c42d199f21a641688d668d33351c35f8c688cf74aec62b4531809a5fea231c3672e79069e0b69468823f0f0406c88888237004408f9670821b00c4a3a406195da2bbc3ea8af080a7014c08681a700c2014c1d18397074a0ce429881e507e2100c082820f08c619ec031811a8cf7154c107872100d610c427184210a2e12dc2aa847b2a81118e0308531020a083c390805305b619ec231865b008a01aa33dc053034e14c4b9b83a3074a08cc785411b85b601ac5a88045242604d4606811a8cb710c426f464d96d218cc58e462ba18a2dd486146258a42473a2d4c7d5151116961e687cc8a670f344028414828314cc7518e8b02823ada116c763252d0186030971d00a601840638723045a0ce416d82a30222118e1f892750dd61382030c4630672018408845338a664c4473e4533829e051473d406180a60e8c1d281f104660182099c1491d2d018602983ff026608b4030973705023b2a030c061152504ce116813300a6572c0f883a3074a5cdc1198f1a89ff10042dd42f984ae0be21dec0572255069e029833907790186029833900c2014c29883f103ca07c427f83a3072e0e940329421183204d4606811b034d14c6029833930b113fe029833908066162231c2f100a508b619c8053045a0ef60f89858845b014c1d183a50aa65c7411682a384963062116c05307460e941cb82db181a08b40f283f124ea100ca6d811ba81a046a116c05307460e941de855282670b6c19c8053074a0e5c1d18133181a08b41519858877b0ce4063811086f3062c48a43518326245217ccb8f00d50a8eb5881f103ca0fc493a84030272065408d422d8266303402983a52d620e8c1cb951503e207941f88403027206540d3811b8e5e1cd42b18cc91b12046c116424f863260e211acf192136051475d42338f5258b2117cf1f02923a4a08dc22f0466046c52787eb14ad08ce56187eb157908be53587eb14dd08b652a8ac1023629b2113c59d2469088e744976f1e1504ce0998c18832b272cafc85868267092c029810d86720186178811280a7043419c8053062210340f881e503d6018409981950496044a0cad77b0aa6088c11380a50172065411687a913da11d49668f0a845b02bc97796e5138626b44e989c9138a2e4429680dd2a7906561268a008267014c03082290446089c19c810d062210340f581e503e2103c18c81332ef64c94400880b041e092c12680b9032a02bc4ef92ef049e118c1514195862210340f281eb2f0207c4117817b883a60fa030c339021a014c188840d03d607940f8840f02665dec16d806102f64c94400820501725e040ca911d045a08cc2b182352dca01441174233a0c2052c8aa92c11d9908b6bc089cb259a5ee43d08eca832b0c4420681e503d65e04102840f101620043e981f1038e0c640ca822d045e549c11986a9046a4eec0828f0d18fa543c22f864d1746493c90242358ab613fc2b1422faeda009c03889a313362a944b085650ad908b64b982b512d106561888319045e4a3cb3196e5130a26544b489870ac657fc5c5417b80c20ce40868053062210340f581e503e204ccbbd855302f61c5c9af82f72f02065411682f90f5208d217cc20506220c64117928f14cd08d611a837920da046c52f82b514b508d653c82b5154508b619c810d00a60c44206820503d607c4bbd8553063204cc88e936906f2299c4d882330d521ea45628aa30d32456a0cac339021a014c188840d026607940f581f12ef6154c0308ac3032a586c11641958672014c0bd871705ee08140ca8a86845b08b408d8a6e832b02e402983191332265c01382b513622aaa0bdc339021a014c188840d03d607c4bbd8553026605ec0ca8ac302662b040308133046a29e216ac7530aca0f1432d4235867204340298311081a07c40998abd021a0ce40298311081e10340e385330e0e1f4c5c5892b125a24d448588c711fe16a48a48339021a014c188840f0fa6086c09986330d8e0ad435e877715461b646008601157d06560bd8339021a014c188840d00c2103c3e981e5032a14cc38383790eaa08d44a1893d125e) (ReplayFast.packedGroup 6 0x633a6b0c479278933062d58cc094c3053c53042778e5e09da6a8c41b2afd10ce38f84329a6b047498a4d158846107ca6a4cdd99663374690898325723452692c19320993486690897e9a470f1c19a8397081d34864cc87f11965347e20e842109b933fe0128cff042d346e211841d0bf21904bfb4c3b865e30ea68ac02506826422689c47f13cf0f24c8249e193ce278244fc41d0032107cc12983e848f45e41a790728483091c17d82408bb3227c2ec4b7596ea0a441458f72942b0c149614a11942a18b45084b5988fe108c20f8b589a031cc43ac93ce85cb0c841724cffa662084267cc7e5133933764ca87e91331336e274953a99a7216443b98e299934cdc4c848a7867a229a662c71f1309279693b88b731ed18a6313862913c932de114861c996b264434a899c996762b478a4c7fa406562490549e193c218cc5094c5d86ce4612623c733062a0c64398938e988b25c44654c3f8d8e48ca61dc21d023e21bc11f4b2786622c9a613c41d083e117c4c14a5f828e00b452f4c0f8e3217e22fed4570bf93006183935097ff011cc8c4bf585225ad25b0ce9f1d0e05247804b5d96c20d9c1bf8b5c96572caccac8b2e97d301d428d80ac97cf137c25f4be582b22f6e0d0966497ab1edc3b54bd3973a547a5e7c49d007a0644040952b27d12f2e2a780c90aa9034e069962701952ee617881692ead2ed63678f2c976300ac9b04bad8f8a570a5cec2e101425c925cdc30505ee5cb25c8c19b30dd2cf636686c922a51b5659e86d502a205347454b8d8bd63c3a5c5c7330e5e2e8a5c4d67b08592e1e4058892970b61d48cb4b838a3a5c925c0c51f2e492d9e5b38a7c96ff31a40464b5b96b62f4c3ee8bce96eb44b41448f9496cf18cc56d4b5b8fc61fd45ea4a7394e60ad45454b598622186450745c78846171a5abc29927ad2d56252850527512d4622a9480919310644644b47a6b235825a2d0f302ae3c22579c34315e504ce0998eca9687152ca4f4b3f879607842064b3d8daa39f40a98eb68f4f1d7c3d34b3986060c141808309060e533259bd86d00424f52594c25b00de4a1c19c82108dab3ac436a8eda964f63041234b2580ea010cc614b23a29e3e940eb8e4895470cfc1e48729063a03942c547eb8e3e2a8a39ec6fd0fd61cf2453c3c9058610523bec2212bd10fbe1d19316822719e415e83ef114e1df2071c34301c6303c08943a182560f441d0493783d64f2a36bc62d2e7913ae319973c87db0cb41f693212a8d0cce19987df01b653f4426885525e624dc27586d70e790b9e38187df26260b9a590d52708a52c7638a88929633006c0654b0f81fe014a57fc6a304621a9a47cc48b0bea1a1a36ac14f02a23a022e5c5cb0c32108c01346918a0a126c2ce95d92d261a4c348808511f215c22edc6610d4517662ec86d50bb50dce1b98b2a95f3198424796a5279e023494c4af78f2a0bc4b974af3844a1ca2534c7890f3652f42fa84d314d234a2573c5b126892b8e1ff89c495c31b1c84e4ac38806351255fc4cf15770234c2a4aab8e6a1ccc2254aa9811a133c9f79652954b0c1c18181c2954710c4973467f8cfe1a042434a8986060c1c0f1812b037d29be1938bca94db1e043c693ce94cf1c7417b4a5f8126142c26494c1115622c49398849253a59fa52ec16328d1296e3ad93ac92070c4418182688d37088434d8902943b0f2c0e148339066067400a808e934f14544d34a0789360204af697868a6b22c4457929d119e55ec29a49f5916a20d44559277322127ce26484190a6e239c4758843115e1944a56842c93df4efc44696330a7127b6281853493d3148409b49df805600dc02c86292f61274e2c785052dd927168bc88bd1c36347c12b89c500ce005c0218211059226c416749c59db245e445e8e1b00f612448bd8077257645ac12b89c503ae274cb9682c925060b3a4e9c0f3027e0b8c0618d851ff5271676c89d322fe27148bc42f984ae0be4943806f04221c8450b49d3a2f222f470d8ed91a3e346c13289d3219a407403b49d791562ee44df49d3a2f222f470d81d71f06099476c975322ea00f49639181093634648be86c3230a4d2c23c807a93a3173c43a49cf808e116403649c58d7e4b1c8c048bd917a45ac95d8ed8927b1b3488e48bd917a3b6245fc15d2a1d22f645e8f8300ee01ec248917b117e24f4494906b036606740ae917d219a56247fd48bd8056015403e8031117a3b644e2911d139e10ac4eb90cd13a62744b62936724ee03d44658ffb2f0e4b048bd49d39db2273c4eb90cd0062126c01580591062233c4e98bbc93af439403b917b02ce53047fd49d383125e1c835958d22f5274614385cf046e18bc163821922fe0a448c1860b31be5f2a4e7c9c5223a00c424d802b115622d493b8835010656ccb5149c599a63b6249eced9127a3e0caf990cd138a44744e394c11ff6059ca878cdc938f00c424d802b2c41271649e8f832be643344e2918109264b3c7fd8e412a7e102c8c449c5927a3e0caf990cd006222fc20c86bf0d621b0c8bf9183230a60a47208ffb0cae4b3cb1d938d0f7a45f249ec8bf009a27148c0805727be642a45fc02b083201548ba88bd092a271c835850b138a460402b8ed90cae51fc45f8ffb115e4a7c215917f0b9e01dc49e816700b6460a4e4c09902ba2f6a4e3c42500aa117c45e85291db2)))) (q (q (ReplayFast.packedGroup 6 0x8c23e817b073604ec1548475259a0c0418584150f2e1c9c2a142fb88461084209856106621be418082fa86630c2418a840c855311d41db92cd045205ec23f847d08460094210801900460ab41988801101a102c20086df130a5db44ce895f0e3609142b086f90e665a949cc82a88ac311f4011875f0f0604ec74a4331855a05ec36f85610e3634041984561845226121dbc17b0452107421089850e36152c26e432b82f632cc452880b13290bf6211841f06561852114c22902f6108c01284210032008c17e8cb3076e1cc43ac85cb2eda15843fa86f90e2226522e5c17b076e49ac4b292d3130e03741e682fd2c7a156c3ac8731045208dc21184210ac21be438c871113c24c744ca45618b961b7a1dbc2fd066332cc0bd899d0fba27544ca42fd845205ec012801900462004406880b133a5db44ca863306621c04122954513b625cc4bd83c925b50aa665a8d86848b09141db422982f6108c20e80250032008c4b4822910f6191c4ce8991196a15843e9880d10165db44ca87010c4e1ce4495890b26ae0aa44c787191306190c6c58d8d14da17e2154c647132205ec43d899d00321a6cb2e897305fa0b0c1e482a90f6a0914044456182f632cc3ee899525fa19144c1422992d211fc114832b0c7a1a8a114cd130ac20cf40bd847f0846006420f88012c7a1054afd93330451158623f8423083e0b0c11442fb86161032122c55b0ac21c4c4c3417b848a0bec500860102f618e44cc42458c02091217dc2fb0c0305ec4b485cb857625ba2b2c1f125150bee17d824582f625a412289988a0f1c0c68d43b78aca2592195c47f003e0064011841f15fe172c35142fb82f6227c0bd8025042a006431f806b184d05ee0bd89990cf225ba133ca5f213905ee4cc85070fa6108c20f817b076e083c4ca896f12ee0e24b9e861f0c4e33220bdc9990a0e099c211841f18d218040bd82fb1a2a496c40942fb8a0e1f4c211842112b625fc4c7899106561c1492a8909118a23dc414892d128a0b94aa38977132a1c5c39786f912de1d445eb417b88fe11d43418267044a05ec20e82fb2f86015c89591c50d7a467a17dc26713320894211841f131e186417d460198d2099c0bd86010792181217dc7050d1e141c23f80250032008c3518991100a201c3109255132a5db468788c505f624b439e4605844a11fc00c89b527f65a9457946018c02097c6134601803231a413386010e5e2bcc044822502f60a845ac82a48c0331a44cc850704ce08940bd801910261cc41eb8af31369168e7048e511cae38b4ac48de28ad728443108627142511b62b5856c84cf11fc13386a70c8e26644ce897313221f5c9b5894f121e24bcbbb898f076e26543139585041e25da1dbc64108d9099e13383cd1a421f042d1880313320edc4bf45a38e62099c185842308420f3469087bb0df21efc4cc8d7312e5099e0bd89990a0e099c40388050a0e1f4c3988019254e11f420e8025004625ccbb689950dfa2f6432388891322156c3dc86970442189c39c892b125a24d448588c711fe5ddc3008605131e1b642d189830c863ee48e09467137e55343bb45a38a0e1f4c21184211ab2168c37c852d19892f6623f8423083e08a635282290c33186431ec63d13052226a5d897b04d625ba323c423083e32da133c9990a0e05ec23f80250032008c4bf8973056e222413383b71a2a200c35289912eda1a5c8a3859722c10ede4b982b7076e141c3e9847f0846107c4ca86fd065a2f6435282290c32187c31e86370e765aac3234bd9865a1bf428387d3297625ec1b68bd907d2263c45197bb125e2644313873a84cf25fc15b86df0a0e099c4c1488982f625cc4bf82b70dbe266428387310846108444487bd0f721be46b985af218135ce4bf82b70a0e05ec23e8475004a0064011881b2eda345438a89910a9e261434b852d22b522264b9897f056e0edc283801902f611fc23e8475004a008c7438d7310365db468a86a5132252ec34b897b228e45841b6858f223a22248ad4d738a0e1f4c40189950dfa0cb46b94e8782f64302133c731083a0064011841f08ba117c743826700ca15ec2bb80f09d0f107420f881b0c8a11726b2c307062e09a227cc47d0842107c27c93b501da161a68dc3272dc22292389c421083e03b428041d1804a0064011897f2eda07444ad446d88fe11d4211841d0e261a242fc417b88da05ec1328c268c8f187c28387d30846107c4c786470cea187434786d082f705ec12b846c943b095c0bd446d855a25a44cc8d1b048b2654236863312564d5c50e824500aa309a50ec5070fa6108c20f82fd043a087c50e89731322267492c868f2c8d346e156889f0c73309c30f896900320154035863f0c72263c4c887050cea587c1204a1d8846107c10e821f12e6496c4c8493381c22872122c331048a24cc23647cb89021f2a187c30f1ac92b9e3898d1a911305c4573433b879a222207dc33b01f5269e2d589a6893f106c24f422d8e6208b273ec1d71c3536262f797028e7f0d1c9764533868214ca06fc0df0e7d31de40694e88c1b31f463b429d853a18326c2c0512ebd33764e2911c970f1c445c3487b879a21ea283c76d19b911a62348506993f0b6c64f4c2db15e30b20dcc1b930f935de250934a80c7018cc554d69850663d2083c10728c1359e25193f29a8711dc6a14d65860e) (q (ReplayFast.packedGroup 6 0x3aea33ac6b71d7518a69d798e531a109861308eb4872731bcb8882590c520a6ccb94261b19643648738691258e0e4c33a82610d6e1ac4889467580560ab424a841b015643ec35f86c3220633ac6768ce9222e1b647b6808109565e742c68675221622e46bb95752cdd1b6614d88fc84c3098488c4393a58e5ea48738691258e096430f802b055a125420d90fd0db243ec87a83931ed214bc255979d0b1a1c046bb8481292619d427488b92da91c060158037092a106c6728ce70cea20bc41c97b300b25b1461d887c8ceb22b4b14959e8a5f00ac02a88cd119622b445b842b2f62117c32543938d86096436c861f00560ab401b849519e633c47b88081095644444eb842b085253042e786750cee23842978fe50dc65084bb9882d112a0b8c9449185072605745e646d985360b22369c16300ed1a6e8698d768c8300ac24a9583010220e432084aa8d2f124ca5082592e3633ba34ac5152c291a4632186452181191e45b883108d1191636390fa8c874b1c75a4641915a58a4a23428fa7fa4132146c6e50a4d03663c094ca810300c424d88cb119e49dc418808301025a8ca89828f051a03648e9463f8a16413231ed4c32936119221bc48b0bea10dc12c99308c73075cb028e0a8c6f040402946298cc231bc14d82590d4e0b1c3ac991510024c3216cc2130432081c39186f885af0b5c16c881c8c331d3440d46158e9a2042138d46904e25f5a302c723262d180645e8e1a8b9701d429295ce8ad712e425d952f2741158638f941a8a97050c6b44543a24e0e2e02b8f78870f0e2c1c38a9e8a0300641eb9936854f1ff415344f997464a945d0447f80322ecc9d187cc88fb2e849808ba286ff0dfc0bd44758806206a236c1910d21108e1c58a6e8843163c99a441fa1f648940c88fa4883b30847d243e9892a64ecaed84428777479c8898fb72492208490643b78c662c9a1dacf8502e63d0a1d0d79d0737542c465437da41248e47da910f127642c21b8d21d22921b1c8f7432b879a0d04402841085fb089435242fb9e323aec7828a611d190b9eca1902885cb0c1ca0242afa1f603d481442a98b263c2a122cdf51ca2382449d8dcc84530c2418a840e83a33f0488e814b1fdd05ee38482e52d5a1de207dd3330d4d008e1b782d2803f0da488e4019803232cc00f817b12fe008c3fb89950e223404180976a80470064659801f19f225fa00cc019003e05ec23f842308421f4c40487ff048a008c2fd86a301f60cb411482db0e3a0744173899d196a0eec15783e905f61be43af82a885f73434a358d8c85cf17ec314820f0ad50abe4509357114624bc12283bb01f60cb401187d30e761b4c34a87b0845300640bd87ff133a09141738977048a0eec07d832d00461f4c31382af172903ee00c817b10122652011c01902f620240118994804b1c7437c4023804a008c4c880fb0452091400c817b0ffe26744bb89690776287c157c37b12dd08a607d82450fa618dc4bb898f12de0dec36b41d185ce091207dc01902f61ffc12287330e3a108c21082db0df21d7c19587510fa6107c07d892b26ae267448e87b1295e25ca07dc17b0e661c74211842105b61be43c18245065a1f4c20e873b0e024adc4c24023803205ec3ff8022804b00640bd87ff0c3e008e17e89908033007c4bf82af02f6009400c80232eda08a46598793055e05ec17d854b130a108c2108cb30f1e1e0c0e88977064203ec1b3897b05ba0e8450d86f912ca267439a872f130e203c4ca40fb82f60abc3c1878f0f2e03ea17dc2af02f611f423a895f0aa21c6c17d8cb30f2e1e0c3c981d112ee0df407dc0fb2302281436f41d182f60abc3c1878f0f2e007c211842105b61be41848a6706e207441cd854b03fa337a1cdcbb702d6337a1b8c47d08ea590c99543338eb21c44a5a42af803e0abc167825914390cc60d08a0a855f007c4bf801f05f632ccc57817b0846108417386df0f0a29b4198871d0f4e0aba198c2e7003e0bec65998af02f61b7c536802506622b9c10b433185ce007c659817b0dbe009440c8d010e32085a195c3bb076a27e217dc22913150b9e15e896e855f4474154c96f06d225ea122c01f12fd08a600f87fb12fd03ee012802300325db40bd847d0846108468086f9133a4e64122917c803f0aa4114817b004a0064011898505ce071c17d801f2ef64c9419a833b12b602944ce82af01f6103c4ca880d2eda091419984f9130d0abe154817b003e0cd419d899d264a0bec11489852ef60b9c1db895f08ea4b3423e8421083e0c4c1e59445272607d44b285010a8a11b44c3401f85f605ec11489850e360edc4af82a908ea11fc2118025003e006401189771a3e1514bb682af06620c5418583c724c625ec1b887af12dd0abe0128023003205ec11489850e360b9c68f85452eda14a44bb81c70fa620044ce8245055e0caa198c2fb02f608a44c2871b055232cc2078301068234044ca87df13390bee173817b0452261438d8423083a00941b283a5080625dc68f879f19fe085c4ca85f90c3e0b4a173c17b0452261438d83b712be0aa423a92cd0846107421082fb06620b9c1cd8415062a1be43c592b687370e9419e97f685cf05ec11489850e360edc4af8475259a0aa417d83311a0226741d2897706ca107401284210032008c406880b0f2e5db44ca84e5064e02941734331876e) (ReplayFast.packedGroup 6 0x391c8c68425092a00ac126464780fa260c02b424d806e17ac34396250cc64e6465e823704ba093402c9555287e20b2238d18d084a01cc130993b119a4efc5ec83e72a1e1a5c2f5813f08e2308c4708c27127e1af43234c279c261bd46ea4471aa1e04fc238865115061db429c865d1ca5308e24a841b127e575c6fb86bd1bcd2f66c9d88cf1062232c45b88cd115a00ac46c97150856131c07b431b86360c540dd939c8ae7061c3d5857297af47ec7464bcd855a24125ddc07311463c425dbc1d71d912ece07a8f3c972b2874716412590b221dc0924b598cc2531a593c0571f4918a68788628964b015c7db4af381ea5c824c5c05b00ad0f9e610898b00ad0f961f3915307ca4472573c49100e221fa55fd1fb20fd236601b8495005664ec1f48bbb119a232c07a88ad116e5c5421584410e16236248ec91d0b15046e32b887702362232435c86b11a2578a55dc48d0b3a1dd40a895e329e223342608d951815284e32b8283142529b653684772eb129be03b8a99153e31dc1674a6d82ba0264a8d8a5694b7057404c89e922bd27e649d8a07030e27e250fc03d0b3a471437a93351a3224ec8218187249a584485d4a1d9f26075c8954a138eea1234b7e91730982173c66c853c9423125420d85052b826432502d60f0a06567a4fcd00b20fa58448dd49e185361ce24edc77527552756260853c933b1ef46bb84812926161c27481872cde4d2443e4999ad4e4e624cac0f52af9264602d921e931f5f5c82494548c97117c325498b80b6397a4c3c65f1119241601b802b17765ec402c8905085526169a681cb0219260e921805b1f590b5e20d802b17765c5416b95332e0125be079896e92b704fc260895a8c97233c41880370056539c32546478b3a125420d86f52ece37946548ca5119a232c46788ad0c8e27ba325c8cd119622b445b842b0c96110a4bfc66112fe39bc4b88d1911963c5cc9d86390b423c7a4bfd0ef0bf60fa42d085971e3e607478b497b8eb6257a4bbc4930e5e44d24b9c9e5105925be260986492d35cc49fc496584c25d9c46588b70b3a1984212845f15aa16d42dd87bd0d4617ecbd88da88a5f233c4188425006e00aca73852e87cf0f841f3495fad4a4a5c243489d82a22274b3e495b8eda53c24a7c0f5177525162fd83e88b8310ac214870b098617022dfc151028a37a207bc03717765ec402c80f70b7e087c68786bd2c3924fe72986bd1c2524d624494bd0bea133cafb868b0f0e0b62497c7892c7d24763de85bb2d09006600c8b248cff006433f490f80322aea071c01901c5242600c8a5a91ff0064a4640ef803203ba2a3c0190a8d238600c947a91930064bd048c780324a62462c0192a39229600c8c9e9147006461145dd80321772031c01900c5228600c9540913f0064baa4895803253ca444c019219d1d6e00c875a90ff0064b1c487b803256d2414c0192525203e00c9260890f0064243480b803249a2013c019004d116e00c845b0bde097c40197c108724a1c0099537018e0ce42a348078f8a1daa402c7bd0b69200e22d92788fbf444488447cd85e2288a3ddc09f2e491ed6b12951a8f17095c0eb85eb28d60b2415192828eef25c42cd88cb327509861308eb48e2f3a549e1464581ca16ec2c2454184ae15022f2c87f11910986c65826086fb49c4a694261a576439c2f28645258e1ddc13098b100ee01ec0b18477209a0df428587170f6a437a38bc28f0f9a142c20d849b0cae567ca3f883924f61b0c1438fe504ae63821bed1050d7e440cc7d86c32211098686c85e50eee191413087bb258e0df438b807b18c611dc23c82570f161f7c3ba8283153e1e94167880125091f7e8be95e11fa91e2e4df878b0eea0a0c54f8d770f491eee2f287770c8a09841be8717209a142c3dac41b0936567c41c87afafbe49ea38bd2c721f50df6963910500f611e43618971250a442446587bd14e264ea130c5e50c8a1ddc13090e7258e1ed438b98b100ee01ec0b18477209a142c1be90e10f5e1adc41c90dd24f61ae4132828731c2438a1bed04d051e1f34358837d0f763f8a3e6cfe1221a1eee4df94c08e2f4b1c38b90df0d62438238bd2c70f6a1eec38b86b121aa0a0c03b815d2aa6137c54a47178e2e20e445694c118c63f823ddd2c70f6a106c24d904d21f61ac43dcd89b21a91ed688386b12209191686092c70c891ec6bb98d3318cd1ebe86f8d5121c11e9e26485368f17432ca608fd48f0b5344465477784c23da234fc93f119518e63308d7688431dcc2cd974f2da10a3e0c9842084c309843bb81d7051e632c701428f84c21ddc0eb8639258e38249508187053637f434f8df931624aec03b8dd31bf6058c147469f8cae061c24a841b31361dd482681b31c0a14142c796932f2223d447385710a721eac09f869f0d4d1dde95d87768ef35104b384777a58e015c86f86c721791d463b483608e7b14142c78538801f003cc4d473b8cda015cb0c45e584c2380229fc4bd2e49135600c93b3091201cc8b984350bca14fc26a8abe8c0b096416786e30c0a4c945e4449f8cba142c1a7887f093d1ce639998c88e5f45bc03d84792d491c9e09f81228e47051c091471f885625c44554717a232016cac18f6e8e271afc87c4705900258f2130ceb525760982381c02901011c0601b9277116e5b149de97b08c431884bd846918d7e))) (q (ReplayFast.packedGroup 6 0x22b42ce8037120a00acb8a97b1085601642638238886f098405584370c7a14dca8c922a8a6f5c6c8ce8e490bde5f5c260859d092a578c46693bf30ee233c41886072e3600dca888537230251a40b981631f9914debeb84c10b3a61dc246807102a214dc4e98503090e19a4814848d00e2263c6c188e119a118f6055843714d218f48c689828c7b09842ce868f092a02acaf188cd1196233c45688b7106218f44bb91bf0d2e396a31ed2c70c7929a6055971b0e5e18f602b91aa886f10dc7d6971b1f5510de21b863d233a0a2a31ec4370dda18f491e46edae36487221bd2c7247a35f48b7805723650106020843704fa098461492bb30f200f43768c4d0d6229a2635d1290dea3fca61ed511201129a62ce803d238229a485b86f5266a346481f81871d4a492a614c261257630a261cc48d294a358c88e4c298d6230a432391ad007a3134395825f0dea5d9c465927724f60a1c61c94b705923fda61cd767119649dc93d82870b3a4cd40c3803d1a323134395825f18720b24833961122c130e63c297668e5700f43958e2f20fe5d9caf38d19119e061c8de88310a425444b07900c8e57167401e86f52ece0fa499a8d19119a232c3958187031a063c4569277116e49ecb6a822105ae37dc6f296111cb130a67cf86b1185125be0ae8d632ffa11dc5d244698b3a11a46dc815d259a11dcb0781870f6236fc0a8853d12de07523d8c2590f6111a62ce80372e2a5b1c26080f325d2619463a8f4f08d2276a614c59d1f2a1bd4bb38f47119a4efc03b98b110f23e1c28589da943f1b1c4824437808212541308a1f187210dc78c8f2b1ce630a4af144379e2212541309509086e3c2caf188cb24ee39b4ac194b71da530e60208a1f04c23c2c7368c3918525d9a61cc03d0b3a3bb437a9767266a346449d8e911196061c7928eab116e5fcc29096d5179b640c66d4a1fa576287c1264a69a3823ee437a893b207e057485b4a1f84c24b1c4c59767119649dcac18fa493f316746e68e2d266a1bd40c382452c22378a4c5ca1f1f7521e67a3815d1ebd11c64fc8f92849b4b1c90e40f7971a31aa020c261049a010407b8f1300b621e428284712ecd21e635e8ecc849b010478580f784c2093407b92bb10f21ac424a841b13161414acf974a931746f48c68e5890f319b420d9767119621e402d898b2abe1b1c8934879aece233c41888cb116e2334456866d0b3a125420d869727c646f234bcbcd00ad11c6a2388cc81ef4aec126826101ee11c496383e7235511c6130859d08365d9c465869708e2557c43c499180565f3243ccbd923711a5e20d898b2abe46ea238c49504c25d9c01b88cf1062544446693bf0b3a106ca8785eb027e11c443c86972cf921e65ec907902ba401a07bc0f7258e0f9c8e240f78b3a5d9c46688cb119e22b445b883110f203dc15689050e0f4b1c8e240f7aece232c45b88cf106223349df859d1446543c09f94a72cfa264438391c1005603dc5d84991806e5d9c46788312a2217ac4c8902a9447015c8e24991aece23342ce84950836543c238815d213d21e65ec91bc8c8f1ac490f428ba58e48f2126d21f00b61af48a440418082093413ec6b11e250106126849508360984785804104fa0a2c7958daf2bc6197446695d7274a3a9a145c26105163cbc02d86bd1da10a2e2ce84952a1252f46d984c100b6578c46693bf30ee357c6ce427d808209841268f0b0b3a01cc0558055006e5d9c46688cf277e20c4a88827d0516320c794428b80b61254bb388cb116e59bc2748037119e20c4a8888cd277e3c442ce94bd098261dc145836502a214dc281997d0c8d0a2e2f780ab1d120a2c0d985211fae136eb98953a851752f426d84d309163a6461e8a692fe109f66388f2f1d2252f426084d309b661dca7d8eab0a4253b2020c261049a3c2c64f8991049a3c2c1f38b8d00823cac02d86bd1d9d0106789805b04c23c4c37a80410d7a39fa020c0ab04c21bd4bb388cd1e2609f44658073092a0a2c020942d0c8e06cc99780991a6e009c10298848c8f1af474b428b9e261af46d0427d90ee01cc24a841b0c8e366c61c8e7f1d02010412f8a231832508417582f3042621e432e828b2aaa07fcaeb827d1cf60d2cc314647892a106c76c973105e2288c3238d9c993f16745ec89919dda016c39dc6bd1d85191e32e95d6849b0984126807b091a191c4c8873b092a106c02d81d71c5e195c37a97671bca2334adf95d71bed2646323807b091a09344c8805b18ef075c72949918cda015c8d24647806e01ec246824d0cda0984323859d2ece233446588cf277e22b445b88312a22264436389db0a16308c02d8905201a56fc83f4c2380ae3f9cadf9056932312344c880372ece233c4189511119622dc46688ad0b3a0ab402d8905201a62c48b84991aece00dc46788312a2212343368057200619b402b9767119e20c446693bf0b3a1234adf899125d21304c3b8c2293231ac48b84647891a264433680570c8d30ee69e8dd698471b1c82b424d849a24fa4c1d2c7237d24fe95d8d2c8d2f1db4b884647a36a1af48924471a77e543c09f95d70a16194429c876d15050936130824d0c8e16742384647a47e016c35e915688e34634c9d8bd9119a3974727805b0dea3784adf865d18450936130824d09260f9c323859d17b109368c68261015611c42c6859d0c8e) (q (ReplayFast.packedGroup 6 0xeec12c829b08d217ecbd886572d26575c6d68d9d03662e3c0474469853609642f792d70c9211e4c73843b13aa581a1ddc28b00820114c504393919e20c446588b7119a22b42ce868f0726366450f8e6a8727233c41888cb116e23342ce849508360e4c14d83bb1b4a1bd432b8d9b2bae5a4c6ce8dad03665734b98808f128200bc4a286a887770a6c33688ad0b3a1a3c24a841b006e5ec4a8886970bf63a0c96b86a90cae19a4aeb96931d363b9cae687c712d10e4e33680570d8e3b0a145c041008a39b4020804505160e4c788428b919a4efc13082010b3a0104022828b1e2201cc33094bd0bd253b4260876d13d90a2e02080450516015c775428b80820114100828b12ca3692145c041008a0984100868f04723b8a138d903128108060208f0b008b125413083bb0b3a11a4100827100ee21ac09f807b08f2578c021c2571196234c93b886d24f60a1c16283dd03ba03cca078017008601145c7821126023034355427184020ab41dd8261051611a43478495015609c444495e304c200f4626859d092a106c46688cb119e567c93b88310a0621f40c3890508ca284a482c48d120a583c52e8fff2a22387a482cdf320de54446b18fca911300f462684950836578c50388cd1196233c0c388ad2b3e22dc4188503111241ec715960f187922262ce86f5120a3784b078df284e301c424a825904e21674444815105065d9c3ba8259119a232c44b8c0b24ee173c93d86e3050e0b8cc5c82c691135d9c4448259055a00f424a841b119a232c46788ad2b3e49dc45b88310a0649ec43e8287030e0b1cb07896f1422058c09c8137072e61fa508ce192a223fe24b7c59d0d1e1bd4238890518752226bb38259055a00f4626859d0d1e233446588cf115a49dc45b883124f60a1c44498e112de1b0c840496f855a167437a89050a6e3742444c8cf1062232c45b88cd115a37a4482906884e312342f794a52fae1b8cb008117098209c416c95e312de0b1c25a88cb11121c02238c479188a5d9a100c3bb04c20a2c234803d189a125410086570d8e2844831915d0a4211c42468d3d223a0a0c55d44718b3a31ac9bc9334840302ac2389767119649dc43e8187092a106c466959f0a0622dc32b8a110d8e4674b6a84e90402449c2c587bd15071b0c8a94201919622dcb6a84e924ee21f40c3841b092a2334acf850310ee4efc32b8a110b3a1b1c01e8c4d0dea2a0c88e877502a20a0c29e820118152a0e12f8607166e583c0b18c851fe259944f4835715052cde7e08cb120c2504c17881732e5a2cdca31858a95070284c2b942088e34aec01e8c4d0b3a1a3c24a841b2ece233446588cf115a567c93b88b71062565c281887d030e11c47078de72c1e309a238c9052a22415cb078fe688d30eec145849508360984055847108d2075c03b92bb10d63e4437a8f43076a318cc4b8f5a90d701ec23c8077027e095c2ce8983059e5a941ee89b1281e03cc43581dc9363005c02189b1042111a695d82ad0b3a1a3c24a84692bc6233446588cf115a22dc41886251f2224146e5462580f64f7c14d8479005e53dc22144698e5e5d9c34782ad0cae09642ce8071092a106c46688cb119e234c9df8877115a567caeb9693116e20c4436850308d200dca8889052f623cec7a88f8f0bf6344447084790c4a1a8c1b2894088d3370460a86f508d236da312c68f006e544448297b11e763e047a88f8f0bf65ccc3128dff0d4911c613083bb051611c424a841b2bc62334541919d0cae575cb4986c71ef6452cab9906295071254af188cf1062233420d8a830cae575cb4986c71ef63854831915d006e5444adf8ff295071254af188cf106223349df848d0b3a17bcbeb84c130ee14f454180372a221b1c88e8c391a7a3f02541c5ef2fae1304246896f892a578c46693bf0b3a14f44b78d3d0c0125be24a95e3119a4efc2ce98771bd9256e3638f7288e30eec13084952bc62334145841b0156256c32b95d72d2611c43639057224e55cc7b9447188361254af188cd2b3e140c32b95d710ee463437a86c71e9a3cdc63d896f08e20a0c88e495b8776098424a95e3119e20c4466859d051619b4347841b0d8e195caeb969312b6383c7b99127006e5444611495b919e20c446588b7119a22b402b89051b790eee130828b12b60eea534c6c722ad256e01e8d1900f611e436192191aee488229bc1730f610eee95d828b0cda02ac1dd8fab1af246c436c805687770a2c05583ba88e301c40ae80991a224f54a22834b242659c40ff802687770eec3978f9e87770eec21bc6c722490eee33680570d8e3dda145c49504c20a2c23883bb0a6e48aa1ddc47104c210dc145859d00fa4b1c8df86f507764cd449d903d030e584485a447184c210dc14584952e3611c42f7919d2bc6232c93b927b050e256c12c86e304e20b1a4adc8cf1062232c93b893b007a1bb4acd898f2a223922238d71b04c210dc14584712e3600f424a95e3140e24ec465818724ee22dc93d8559050e17ec4c186ed12b6263c37a9764931f52dc7fa498384be0b224add60f12de614424089410d551bb6a5b906488e300f403e8d1908e227e472b4471892a578c46788310b3a2f64a88847085171bb4145463d8a3e19a424345378cc2543c2fa94bd12b62a0a21bc4370a6e4b1c7db4537ae363e9211cd767119e20c446588b7119a) (ReplayFast.packedGroup 6 0x3fba0e8cfab03ae393a0cbc2670cda071c24a841b032e530435f88ab115e49dc45b88cf0d861ac436386712f3a1b7c39680dd2e6e428420582771eaa51ac36c90b6832f099c100819703a21afc7e582590d8657d47e841d184021b1c7e0419784ce071c10086b1032e1b1c35f86df03a20a3c1e086c3071d0f0612c82491e86326cae8903e871f57d41648f490536411a147c49500561afc20d828f13ea2c04b8a842b0e6219bcaeb41d1892a00ac35f841b0d621b1c33680571fee3cdc1478b011fe20e3c4eb86512e2a10acaeb8730832f099c20d8201092a065c378973700ee074412b8425087a0f04c128017171e084439083ef059d0f0612b86c32e4e57d413183f303d632aca3741d1b136375a0cbc2670cda080402b8f3d04ce106c2858201092a065cb9b81d1111644720cbc03d0a1612549d440dd90fa49ec2ac96d50782088406e81970db6218a396c0571e9a419c4eb90608ce31324285947f029219c43378b8889b7569c455426784ce0932210cb8f3049099e26d92c72e6e4604133872d00aa01ec23b8077027e4b1cb9b918118d21094100843d19463f342108f4511fa613496e8293069e2ae4a59826308c11086285802b006e071c1478421160240e4822858d2d0a57d441694e68e5b4b1cb9b918104ce01dc09f92c72e6e46041008de31f9a463412b850b1e8a1084afa9044843f22ac45b97b1005600dc45a883500b2087cb6384952cde036c4ef89c713ca237a26dc201258e015c396906509b63d7435e95652176275c857472d84025cdc39691808e6320e445c99168e5b297c8144701a956275ca77437d807a0df2376d2c7215d1a5e52f98291c8119a68a48fed2a7e163c8a5465faa7e297c720859b223a100c8a945e9ad2e5e7226dcfcd2982429a100d2c1040108e632b963a840308e410092bb258e1afc8d5449fa58e136a20ec6cd225508e62f48425047210f420e98b100ee117417c441da58e107426d92c7083a08e424f441d84021afc32f85e9258e107232fc5e9092a10f432f8d9704c2578c46592770f5d197e01e8201258e125421e8d9704c2578c503893b1a32232c0c39277296e1afc52d86ec840310f41004625aa1e1af443c45e9887a365c01f86bf0bd2197c21e8d97007e02ac13092c7047212547288d7d25221adc36496d93276490c92292370b1a1ef43128fad0536022cc5890f1123e4f4a312c495252264ec0158037130a1c04416945e8bd3197c21e8d97007e4b1c35f83e7887a00fc13084952bc6232c45b92910bd2373431283e68bd3125421e803f04c2578c948842500fa17a232fc43d1b2e00fc96386bf0c97125421e803f04c2136caf1929100ae10946e685e993f200f468c8e5689b71b3435f9158893f29a491e44719a0e56f2234c6c72455116e24a843d0c95110e01588cd119622b493b88b72e2a10ac93d8559098e1df2220c43d0a5e373221fc66d00ae1b1c7ba43bb88ee1f1c0d5858a872719b466a989b21010e3e2ad8b010b3635dc8a943338cae0caebed979c864b147c24342d7a2e2626c83f42cd8ee246da13ac14b093d08e621e861f0403365c01f40458d7a3b22020cf4725363f3a01fc041008a03dc01f845b1e1d00fe07b8261040201040228f0f2ece08e401f88cb24ee49ec143898284e31cc404c98631282286cbfe84b5320508e601f88cb0516628a01fc03f2ecd06361ec95c2807f00fc0c682390d8e399a11cc66d031f015c771403f807e06360eb8e6c807f06345c6803e831b39d46108eea807f00fc736818f031906e615d8d7e831f232c45b88cd092a02ac0dc8001031e17ec21f872d1dc622b420d8f0d18aa5a4c32f85c0831f0a7412f96010cc2063a0dcc25f053a580433084950156110c2fd818f941e55a201fce6d007e063677186f51d1100fe3e688d310da232c45b88cd10ee216402a859d031a001c0008005007e063c7618ed504fe5cd4b9d81871d3634dc13a932e831f0294469886d119a22b444b88590b3a10a47648ed9098e09fc1f081512e7607747508325071e4cba0c6c25f053a580433084950156110422184e90bf619242ed833303721ef434185bb24f903de13082010082011424a80f7007a06346d797672bce57cc68c88cb119e061c7538f21116e20c4290966f2a2213a41388e8c831b01040228da904c20104022820101ee06342f79767119649dc45b927b2f620a1c2fd818f04b21c0432482cd31ce0caa0c7c261040203dc0208045031a62840c7949b1b61063e01e84952ece579caf98d191196061c45b966f09d20a2c7548f230a4254d20c6c03d0b3a125411c8c4d031a36946ce86f52ece4cd468c8d9b1196061c6d697f3116e14845e68440831b00f42ce84952ece579c68c88cd1196233c0c3818d031e22b493b88b7106249ecb3797b12a220884274872d05ae3a6c7738e830a4209c62c582712fe508e601e82391b6224ec68c86611b3a36b4238882884731a3cbb3823911963bac145c66112e103de1008041008a1a3c24a841b04c20a2c7398daf006e5d9c46688cb119e22dc418966f2a2213a474683931dd203dc79486c71d9e0a6c32b959f2d26575c2818f211d4e06cc26d95cc87275d9c4678831119622dc46688ad0b3a08e4336869685170984100976700820114736826100820114100828b072617bc46588b7119a4efc2ce84950836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b1c8188e51051e46ca10fc1190086127a08cc0f70082010c21e803f02ae543c90e40f7887a01043b8808382ae01da021c201092a10f495d80f700aa020c03b92c703ae01ec09f847904ce04640ab8261007e1674af1861f119622dc8d58a6107825d44021898a823301dc21e826702ae1dc2041c08301ee080424a841b087a099c08c821f231a0e2c130803f0b3a578c53088cd119649dc45b838f1e8a3cdca878493027e18944628f410a0a27ba1c7c201321a5d444c78493296e3fc44628ff68717099c0ab80f7183a11dcb9b8083178e460423c821f231a4aec100838b1e8a13240a997a287170ef435e83932461087e49f8083887a1dc4b9b92bb0402099c9f38157183a11e4041843f0d7e04640e387cd08d1020e4ad8495007a087c041828716ea1b1c336911d0eea054c32b8a5706561e949eb9126843f1b1c7f340f7a576080424a843d043e0e2c1c7826101ee167425582671196046493b88b7083a29841f3929109260f04c8697511bbe2314395441d8402107433892c71c591076963900a871f01dc0ab8040871710f4396807702ae09b210fc43d043e03dc1c592bb258e192c20e421f843e0e2c95d826727ce055ca878f9304de1bd459286bd08823eec367979d1f7a51347d9421f87164aec100826702ae543c1c7841d0efa530436695651c2e1b2410f438f84ce055ca878119038e0e2c95d8201071e10dc684912b1a0a385c22194c10c825e7436d443782321af437891aa871f402c6f18ff50d7a0e3c21b438b887a1cb435f92bb04ce4f9c381870107161b1c166438b8cda1b1c7b995e10d860e2ca2691528e0308043804703a7ce04640e38495007a11a4041870316ea1f36af094c111561ac406e47038232071c34786c708861b0cbce915301ba513445594c1224d110e46688ad2982383c67b8cf50e05020e041883924ee1b0c36388ad1196454ca60979d088658623d7c0a102791df63668ff48ee31afc01f472d8d7e03da390d89b1f951c063638f3688d3080436384690cae1b0c1959153289a3fc237ac6cd1ef910de24a843720851bc6a6088ab2aca037236dc0dd115511a63588ff68887513489340dda4ee22dc06e438f938e110c36794c1071d10de22194c109565e742cd821e877b3fd48ac912b298255944df915e87271b3c4b888ab119662d41c7d031208a5e74a26903886fb4ecc30385ef155210ea166c6b11efd09ce963914e84df0ef47be426db19601020a3c6cd007d010695d843d008200fc35f826e8083099c020907704024014049827304da19b41c781d72e6e3e348b6814706fa46bc358834f050646d454792e3153e1d2c166438f8082099c21b826c84e7099c020843d04de5cdc8b6828331b509be020826704db4b1c8d94267a5764b1c1398041087a09b4130803f04ce1afc83e4267855a24ec28584952bc62334100841b04ce19c4acf8b9484db010483a804104e64b1cb9b82ad0402125420d826f04da095c0eb838f143a626c7c0438f8126125420d838f10724a0493d426d88361254100973704de0e4c24a841b006e09b21c9ce2d31363862137c469201509b601481490126142c137816d04da28fa137c38f105e233402c84ab046e166cafa8393238d09b613693ff10b621741374469b1363fe2139c27308d24b1c310c6bf229d11be04f98a488d31b34139438f8a162164acf954884e70e3c0208495083610f401f827308d2417424a841b2246069c88e989b229d11a682e950f027e142c89194bd0bea130447c86850ca21db4c6a427384e64b1c5704273a58e09cc310919d08d109ce0a4809304e61b1c0d3918104fe5cec1a7827510be216c42e889b117620f4468846f296e5e747d28e49246248cc9128c372f6109ce0a4809304e61b1c7168f932e6e460413f973b069e09d442f885b10ba288c44d88bb11a211bcbd8979d238e17ecb3c91ba84e7024c24a841b007a1b1cb948e2d107200a442c95d7002209cc9ff469f8d7e1adc8b34671805216744a746698b3a0982310c6c723550e3e1008fed04024b1c363902884cf567c80541978d3e5e72020c43d032e0984055803f00820e3c310828f0d7e19a4133918d0cdf4b1c7d642679b8e016c1334669887a065c01f826100820e3c310802d0d7e00f468c8669258e01ec853923708ee521c4df81ff13a210aa334c43d032e00fc01e86b704c2346403e80410c4200b435f828f048a393472984930e01188610092c70d7e40c21c7c43d032e00fc24f8041887a065c01f826104021254af186f525220e3c02086bf07830f048c692c71e890f069638de280831254af188cb116e49dc2ce861f040210f403e893b2ea201046e8807700f604fc23c8042871f10f40cb803f0402098437a84952bc64a441c786cd1baa463479b438f892a578c46592770dea080449d927b05123f02147c0372a2203d44169475116e1882133ce5112ee394a0cbc267032e0a3c1c786b10d7e01ec23c86f10d860f041f792472bfa48fa1f7d6a50db10f067d595fd1f610e3e147807b08f201dcb9b819704ce0804358838f0d7e429412c86c32bea42aa1c7c13f071e024c1be86bf0d860f04920923f1aee48d21e0c2592bea48821c7cffd20660a0c1a78a8f12324a12147c19704ce0a3c363905e851f19b402b8f9f0d620a3c363915b040210943348d7f13ae5aca147c2010d8e) (q (ReplayFast.packedGroup 6 0x37430f803f087a1cb4451898104ce0f94209897c84cf1984c8985f508b9037601f804101ba123c0a3cb8d2955037601f848f012a071c0558041295658fc64a85f30bc61e1c57c86c91cf100fe21e8095038e00fc35b826d087a02540e3803f0082051c06e86bf1e35037621e8095038e00fc06e803d0082051c68c82670d7e3c8a133c095038e037424a95e3119622dc2ac85fb2daa13a493b927b050e00f449d8041028e106cb1b87030b761484ad786571d51051e21e8095038e00fc020814704ce1b347654267828e037401e8095008225fa0a3c095092a578c465828b01bb010473680411e1610f404a81c7007e01040a386b71e26025421e81c7007e1254af188cb116e5c4c30f805508ca167406e90510bf60a6c04a81c70b3a58dc2dd8ad4828f0104aa880dd80823b2404a843d038e051a06bc50f130d02560208095087e19b406b80dd04ce1cb4bbc42678666099a06ec0d706660cac21f866d012a010424a80dd0956099c2c6899d2ef103760208f0b012a10fc06b83330d1e037206bc041087a098404a80d706661a3c3128f0c81bb195c24a841b119a232caeb86bf01b90cce21f8041092a106c19985091cd90cce21f809501ae010462d82ad0dbe10f413094dd05dd0cae21f866d01ae0ab436f8095087a0984020833307d2110c12b832b2ef2075c39685b128a6318490b829524ea51bcbf0946502b64d92221c041087a098404a80d706660fa421f8dad09621cb422143e9887e125420d83e90a131c04acf85092da2232c93b88b710fa159cb6a45098abe15743954333866610fc06b804107d2046412b895501ae025421e8261092a514c143927b107649dc45d88cb2daa12ac274858d0d36099a258cd992baa36b2221c6c31b690cce21f804106663c2a21fc509088610fc04a84b1072615be0158661091e52ac2e7871e89630e4c21f8095008219842588f0d0c7225c446586708963035c04a866108861424015843f007a10f413080412aca10ac2e7868512e24a1441688cb2d46517cbce993b046e3c642ca8f1f08161ff467d82c68887010478884430a12109406b8095087a09840208661091e5284a558b8d08ba046469a82571715110e1c9843f01ae025421e8261008219842958dab0962110c6d6452b8cc25a9469a44b1887e02543308041096236aa284c0410a123c4404a80412a3219842478c9529423bbc3648ee88a1310fc0208f11012a010424a95190cc23b9428487390b3625c4b3945098cc212c6622979c887f010421e8261012a035c1c980eb1cd9035e0208ec90d8e010478880950cc2035c020843f0bd653243678f14887f035c04a80410d9a2e345da848f16b10fa604a843d04c20104195ce6d18b6315ca7f8da881af0fa406b8041012a3c2c7888ec90f0a0104367979d1e2a18e478640d7808210fc06b866d031e39b206bc32b0c3e010421f8c69012a1a3c21e8261092a106c7858e6d1d92316c62a8ee318b253fc6d480d70d9e5e74c9d8f0d1e2a14acb3c88b92f1d10fe1f4809506560104a4d8f1087d30104c50438babae3a82195c0411d921b3410042038b1e631207cc38b1dd5035e0158037092a106c46688cf115a142429588312e2a10ac1f48059098e130c486409584da025432540a7899e52f204ac26d0b8219b463484950eee17ac04a848f014e035c3be971104b25af43cc94212c0203e410189e51156560cb8a883b098222ec2b796348407010435c8eee81f3010435c8e7881af17ac3368c690efa0964b008934814f17ac02080a72f8a5af435c8db4814f17ac35e86b92d7a454a04ac7770bd6187c2e0866d087a098424a841b0f9a10fc01b8641055a589441e8973065600acbd98059065e279445588cb2e2a10acb68870b0e62080c00884b1014e035c07c884d10a2213c04a88f711ae175c26686592bad0cae020849508363b94ac1865d107220ec93b832b2bae22ec4658ee71d3659bcb6881a130f520f62e0821e8c8310f413085c10eee10fc02087cd0c3e20f435e8ecb1882310c3208ec2887f01043e688470f1636946d58d990082125420d95830cba20e419595d7115a36b46ce94c1087d211e0208495083620f435e8ecb1d86560c32e88390656575c4568b0d1d9920f602086bd1ccd1f362f5866d18d210f424594bd0efa31bc12c94a11832580433286630c3a584c32494e52e121ea23bbc04132d9170602087771e2514ae01588ad0a125c542e0852b11191dde21e82610eee559c3bec04100890c9633283248eef010478780410d6e3c4a3b8cf2711463c7a284c509130d1ce677386391ddd1cb69d78695030e13a4395cd9310f91c0e45b96d509d249dc43e818712391c0624a883911722334aab4437886e3e7a37ac6b722a11bc6b2795f48db731dc7d74671b276211c78546258c4a39b2325c0412ab11896aea8f1289ab1ac435c8f30893f1f7456f4469855a1b7c7998c7329b9110e31c87771b69110693a8852887f580c6cd443783ae391a20ec6b924950f9e14d873929b90ef614a87452fd50e4e0208f10871f010478a438b80ae39d2147c781102509b60208f1284cf0104786421f808239b2100c0411e1d04660208da881ef146c937404389aa0df42324041808256341364041887a0104021821f010601dc369803f25765a0417c404381ee01040218201087a046404182612576) (ReplayFast.packedGroup 6 0x1d468b82ad0dbe5a9421b89770be6537c33f809d12e214aca8c89832bea0b3c0f784670bbe26124aac9550b2a163c78f495592aa3c5a4c2cbdf178a0e245fd4983a2fa57d41679185112607bc2ca846717f61fa45fc497f919649dcb6280311b4525de04e86612d4a1a14b12821912e619c614c819f0ce125cec9f88a91721027633096a5004202740508211042e5c9412a993f31f22eb24b8c4370cc25a9415686df1a2e1ed42f994df17a65ce409d894106b22bfc97d993f2fc525562cd8f26809f1984b5282ad0dbe546468b809902aa013c3da8299033e17cc13895c2886f10dc0c2895512ce25be34287b514ce0954a1049678be6083c98b82ce8f6b1ed43424955886e061436a89c5129f28fc48b8a4307120dbc52b88a9148910de4e280750cc25a9415686df1a2e0264a2c8955129e011c12b889f123e259c17a82ed10b62284a6f831d027e0324342869f0eda061c07694e30df21d6435382871e1a125c25588cd11964efc93b873d2d6a10da4b3c257123e011c29780750132516433096a5055a1b7c4b38968923f0a6448f4967aa32095c68b82ad0dbe1984b5282190be6537c4af813f00ea19fc2e7809912cd25a6a24972b2791259e44f96a509824adc46b9863030e2594434c869092e274c25588cd11a622b4436842703b2436a434ceb910d207624b2c3dd26e22efa434c86910da22b49be8427235d257e04c8ba501a1253e03a809928b2271433096a5055a1b7ca8c894e92b7165c701495580ea0264a2c89c50cc25a9415686df2a3201544a7c917127e0bb4a9388a10d3e2516233818c927f119c49a493995662a641c4836f15de22a455e493595262ac41c4836f15ba22a455c404f81320ab436f885b01a2032c23392e1089a005c027993f0421247eae183cd058d2476c5b88a0922f0a64ae183cd0595063633096a5121a0a640c6490dafd62416a93844c90b7026403a82f505da537ca22951b2a4e2284342470594ce1a12075c29b24da570c07581d700e6546442d83d9037e23fcc03820d04121a1438282c68fbf60143ef48fdadb25b04acc48f38f361a2a46fd53f1c49080e101979c91b338ac6f98a5f1bc1235e4a085a727f116260d587c70b1122ee233844c913f4e0c2c78a709137054cb3a48898b3a563a2bfc29b0afe49b4ae183d92c7921e6a6f952e90d72a3454783671521218e30886a28997122c265868290bf1fd485c485d892e4d1c255457f8536231c936857f2b85216e2c0898c90a71fa457648518b02114a427c5b714fd21362ce8eb4908f064c2c795ee907b447ca8491369077268c044483397260af45cc482dab925f32410d133127641623d3c42d11da1e9a3fec1a512951f3608a831c8f470c1c27d47858306282c4ae40f7973a03da3bec29907e60b2a3bbc5910ee31414b3a47398b5e19849eb87bd0bb608c46c082a0840723349df82028e635fbcc1e472d91fe0c72395d213013e009a07bc48f02b603da38fc4030b651c0e3ca8ac28e03297c6db469f8d0a5894aee469ba58e00fc77f46718b8204f224ed1f1093a5c4c71d46598a42570c4a097888c97052c74f46418322349231ccd652df5132e265843a8c5306ac9ec44cb8eb6584a262c4c5099623ca312c63d12bd175e2c88f088b832504ae1459f85e25bca2b7c5df0b662b522b3c59f21d1157e04d80990a4d15763ac87ff0f4515664b382bf12f914be03a8099004d14263ff963c8963423c352428d8eb60a343d144659e823e3ca678dc888b70b9c8d54443aa465434a48443f819e3284238443d950218b454243e986020c3413498fc872700acad8842a871f1a7c8b1437d853620ca199c5b303ed09b62fa97d2845b08b42c4426784ce454c364915684cf1b343679240843f4b54c5f42018d7e46a20c7c2f102d2032a0bbc6bf204d051e35e914e82331adc35e914c81f34c5cb9340dd8d92453204ac6cd245901160b48d2905e2041449c4041891e52aa01fc0950d620104022803f087a0374788848f0bfd03763bb8094808b0104022809584da02540208119007a0ccc01f80f901ba010421e81470bde5b7c6609778828f099c0208147023200fc39686c31e59046601f80f9091202540e380ab0082046410f807318b60df208cc041012a071c055803f01ba099c07c8119091210f47398c6500e605dc0eb804282ef1b1c7674119891231b473a8f2900e60df207cc38f012a010407c803d066503e61c78267007e02540e380ab0082125407c818f023239ac7748c491dce075c30396d90cae369446588cf006e22dc48b88312e263a6ca8885fb1d064b5c0bb8479113d04661c782670402037404a8041087a0e4c08c852f2db23c321c9c041184239b207cc38f04ce037401f8529012a010473a80f91dd63c8c0eb859711b236c21c7c0dd07d200fc39683930d860e3a1f4c3e90082063c7368267007e02540e380ab00821b0c787829d087e31243148eee887f010404a803f03ae071c05582671e1e36a414e80dd08b664ec2c689990c525de20bbc1772ffa2304c4f418f808239b406e8041031d0fa606e803f00822eec73a43339a323c32195c2832ce1099e35f81478726037601f8041091e051c06e803d007e14a404a80410d92099ca8c8c951dde15bc68c8db50ee2095c145c01d015e0842133c6cd01ba0254020826710423b32133c095038e))) (q (ReplayFast.packedGroup 6 0x1984b5282ad0dbe54645a58edd0e96095443d874907d91d2e29586612d4a0ab436f82c7050e25fc2c686c9230a1d2c6a194930f0213c4b924841809e1ff45059519031a17cc29a852b2e9a210410793172aba0bdc1639365050e07dc2c6846712fe2d4c598836916bd1ff60c685350ffa083415686df0cc25a94107891f12e20bb4a938027110e54644a2840b161e4c3495b80cc928b063429a87fd041e0b3a420c535009e5d34a8c87fd1416210414c83f32b8625045a5917d1cd23b6c0cb89d320d213247e14841809e14d40c687fd141614ac33096a5055a1b7ca8c92dd108225142029527129e082cc9f8d552b8658f444389a2929f253c4e6c681263e1d6c4dfc01d0421253e4a7837396922cec1b98b2c928b2d2c4a74841809e4b7429a852b2e9a1984b5282ad0dbe546468b840b169645f44df894504aa64fca938840937f14d4205818d0a565d3433096a5055a1b7ca8c8887128a0954105993f2a4e268e07788ba928b0b1c143897f0b1e3b6a3fec52b0cc25a94a8c877d07b70ab436f89710196119c1dfc8452595063629a804f0cc25a9415686df29561a1423d92e3031a0efc0c1984707b625c4a2c87fd06390f6e14c81ab07b51ff696587fc877f063434294ab08f614d433096a52a320efc38e894513464c5cb828a6693571ef42d7881893470ab436f984712e2516446281a527c10efe0c6804f0d0a4b8c29a852b0cc25a9415686df2a32596c10c8255077e282c43d932d07da0fcc4cfd93f09ee22ea1f6cb4b230a119c1f6487b8cc22d5c2d7840b311e64fa1dfd65b042e62fc233871b13390636027868525c614d4295974d2a3206340c183bf10f60a641f995c316961efc4a7d1850d923b721dfca0b03064b8c3d4871d262e5574533825526ca2ddc0fb855d077e3cb47468f211e321ddc77443ed96be1fdc5b443bf838e0ab43e9846716a62d7c5b28b6d16d20efc1f6487b809e063450581830d0a4b8c29a852b0cc25a9415686df2a32345cb2d8219327e2104b1e86a705862d2cca7918490830ab436f878d0f0215be37c84f51175063629a877d1082611ca55847b0d0a14d4295804f2e9a1984b5282ad0dbe546468b89712a4e516443d831d2596063407884f508ce0b2ca2482f50df21e042b742cb8e3660c20c6c6612d4a4b2ca9381e303c2585c0c682cf0596114c10486a128925a7c40c894f12aa24e24bbc5950b363c5a420c6852a3210dc4a2884092cf052c756494f97e246124a2c2992b861efc9854841aa32611ca55847b0a6a14ac33096a5055a1b7c4b888c528b2251221bd423086d14d6027974d055a1b7ca8c8d170cc23a540c0891725ba14d442085f3129e25dc023825709be267c058821126b21ea4c6b931700d20b1c4b38625114211dc649944b130d267e33096a50042007431284770d0253649ed4977809e060474a95193291253e4208535009e5d344a74967933e27344d589af137618cc0e48eba929f06f40c08e9512ce28ec4a78f6522fa064473448418a6a5d3448b804f0cc25a9415686df2c4a21044bb89a304aa64fc27b830f0b161a843de84110595268ec258684930f1a8c222858a92ef1a1448b82ad0dbe54649ac81bb14ce0c5c10c818d04ae119a420c1bd03023a5444f85b525b22c4229ac04f2e9a245c96e81811d2a1984b5282ad0dbe546429a897112ee210415686df0cc25a9448b897126b22ebca938317061e0384c03818d0ec6083c450969f139a26bc3198b8c92ef06f44204971802a008404b993f04220bb418e98f927c9210615686df12ba23144c182ed059e0cfc0654535ae9a245c02781811d2a1984b5282ad0dbe5464a5598470d0a589423d876d12e25164462831d030e06f4bf580e10ec6130495b949f3036524c143858d1e164df429a88412d6a39aa29ad37d0a6a210443084292d6a000c73297171cc525c604b9946918b5164338c31d2a4e59ac226941308cd10de065965b0432034412b92e11175013e33096a5055a1b7c68b804f118a148421b9603289a068433885f30d0225c404e8b9d0f524c5c3e18bf30d461dac2c59185025e11144c389739d26054c78f49718342148403a96a5026e618c4a088d713960d640f7896f93060b3a338c6612d4a25dc4c28970886f013c29088c50cc25a9415686df086e06144b785f30d022f4c3e1876b0ce2027409887a9262e272c40985ba8ce30ab436f8437030a25bc4b3804f0ce21984b528437030a148415686df12de2f4c3e18aff026e06bc18e80751306231434086d5059e101c1a0894f14ae29543f4918492df1ed44b7809c886f013c33880750cc25a9415686df0132516421b891d055a1b7c33096a500ea013c338809928b210dc4c18d172a32148434f85f30422005c4b9896592d20314033495992ca25624b9c099055a1b7c16782c912e65b9c0678467133b60c422649738a421ef42038aa3035e252a34fc09910b62f4c95b80d0886f0264c2384368ce30a640da8658886f64a434f404f855a1b7c21b852b009e19c44c2897292ff39a44bf96d0931f204c2d9498b9e4e3bbc78f8bb11b69261e5b58b3107062d7a4c2c303123e299c107868492e71984b52896712e31a14b12932512e60b3a338c4370cc25a9415686df1a2e02744bb85f329be19c415686df086e25dc04e80750cc25a944b8898384aa549c40749718cc2) (q (ReplayFast.packedGroup 6 0x30410a464d863a139c10c443d887a18cc3178af48baf24a46b2846717421a945329091240a064c7ce4581898204fc0f7850912b213768bc911d03931b3435241ad8172013c0fb84230cc25a941df96f28117013c0fb8423003e1984b5281ad05da549c0e48181011622ec10dd7eb2c2e160457f408b811652ca0e4c1f70cc25a9417680bd084601d4a2c81c8835b013c0fb84230cc25a9405c83bf035907de18681f6835b013c211821b035a504408a81c2835b086c05c801f03c2055496e804f0cc206b40d4873909ba15b657f82a10d4d13763e18b4304e325640e2c98522f106b600f821b009e02e40f081e302aa04fc33096a51a2e09c46b281c52c96013434284dd1032175c40c84c103591376350892d0966114a138c4230cc25a9410a8349040a0722120c99f22f1086e0278423003e02e40aa8661019e5b7400a809701360304182821b05420714ae185811175086eb8684fb1319080e40d87b7299502e600f804f1a2e060403a809928b207dc05c842312520a8410195c30cb2033c13892d10dca54dc23392530899080e0c0809900ea516468b82a12b86250413898450e365ac205cc04f003e060404c807528b202e4968821883ef0c0413498bc83874db4a9b864c8173007c0c0804f013201d4a2c80b90542570c10c8d6503861f0c3de887a8393119c48641ad967a1a9205cc6612d4a007c0c0809900ea516421f812d29da04ac0268fd7035a268a00fc6612d4a345c12082db05ea007c50783d5039207dc04c809b01721be43e286a7079207cc0238e9500d2111434296250b161e042da873683ef090416d86612d4a072402394c5003e0f540d882ed05ea013c68b83ed0c26280410d810500da033426084dd096a090c386856d02ea192c24b83d503ee16342d984ab0f7e204c46688cb0d4e1db44569277050e080c3a08f8d2a0e41da3a0c42900023b2cb948e6e8e1b2ddc385cf050d4b3c844e98f1884373a5410d46138412009c23d868684372804023806716ee18dc3ec914c8393007c33083d504820bb417a82db2d4a013c68b81c90c26086c04d80b90df207cc1918c890d05184e330848b297a1a0cbbd83228437345c12082db0cc25a9400f83d505ea0fb402781c91206086c17682f50cc21a141918a1925522e8462f432383ea07cc406855d0645086e5288a3d0c5e28fc15d8ece8393013c00f89030cc20f5412082f505b65a9468b821b0132026c05c8e950df228845288a3d14761f1431786a70792291c3ec81c9218d086e49482db07da3a5451e8a3b1d2a2944317871705763aec83181891ef5007e12082db0cc25a94176804f0846086c309801f2a4e5002325c64b22f1184e17682db2a4e0bd410498a50202629c343847b012e23fc3a5401f8482013c16d801f08471984b528d17091652f4265868309a624b41afd28f0d4d086e12082ed05b61984b52821b012e0bf618e84671089086e027824105b60bb410d86610182084c16d82ed05fa1984b5283bf003a081446282a10d0a570c935833b03f90bf633096a505fa025c18e955b0c261a9217ec07328b24dd4462421b8cc2013c12082db05da0304b528d1711ee007a060cd6505fa09a200fc24105da0b6c33096a5009e345c336868f003e025c04c80c1063a3a54525821b0c262944529870b2e7e343a00fc2ed081a0b6ca9383d9003a2314342885b0e2e0d7c74a8a45148e1f6400f43d98a5e009c74a895c85d3011c3a042418cc2013c3368c6913aa1ed418183d504820ba408281f302eb0fdc0ba83cd2b850c8e0ba86a685d30c0c18880a504d254dc10a98bf08ce19345d0844d0596292456e8ab115b61fa421142418f6a0c0c1888313009e19b463489d512fe011c1208685042e0084c5f80cb05960194b4a417b9486291452b8a4716ba1d540bd424387aa1f1c4c342418cc20f5402a80a5042a019cc5f9769256e235cbc08e9516ee28f45218a5106461c341748243110a08744398a4104820f243ec43d587b20f54353497f84d208540108e428f6b013c3368c6913aa1984b5282170042081406587b5259625fa4eac6612d4a345c24594bd2f6a132c34184d3003a2c64496821515fe4b424e8c9ab134752c445d42fda4ce0bf24b3c9671e3d267e40d8985999e4472496c71b25f123de50484ca8e83025cb358101300e03c2190ca4314a2291c386832105d2221444188f7125a4954529861326da29543fb874092ff3a544c2897f0ce12616c03831d12ff4f54ca4494f88ce2e8a4a2c1e1059d192e3258f0090f71a145a196f2877f28641df45d7a2f214d449c404f809e3bfa213c4271e023c0cac38eb28a6b3c042eb8f0287db537c09b424984ae631a0c6c33f00cd013e33096a5055a1b7c027818d07da060c12480bd041e0bb448f9527015e2282124c5350efa013c1f68183031a14d429586612d4a0ab436f95191a2e25c4124840503d6549c43d4249855a1b7c33096a5009e0fb40c189712a32063429a852b1a2e0b3c12a82492a4e4b2c43dc0cf10834adc3fec56111751d2ec1880f08c9b504445d43ed8a6a1ff4326829907e62614ae1894107d9193602787fd141654640c685350a561d2c10787a9171a119c326474b809e4b7442087fd1416063429a852b0cc25a9415686df2a320fb420584052a4e267c4a743ed9082013c3fe8a0b031a17cc29a852b2e9a) (ReplayFast.packedGroup 6 0x450c7f986d11096176448d40258cc25a9400f804f0d0a1e343c08025298a011c033806904b6092c26f812d03ee12c42228367064606e49a088012b850d9e12d8a670cc25a9468b818300ea3f6cb1282170df2008425f41b98f1a198419181fd26821ffcae1412d8cc21a143c08025003e011c033825b14ce235c3c680692cd2013c36a8185025a20043a0840c825b1f4c5288a4714aa290c522862d08c5009634286610fa6007c0278367004a240c37d81b9030601d43d781fb025a0674a768c1b01820c141a283370962596c3ae87b285971304165436f86de21aa3d9c6e7126a2b6cb9e8ab08f5f240c33087ff2e4615b237dc80108122bfc13441b9804a0d9c342866103fa1ffc4048aff03711b9e37d8ad686435b4c19041b9809e09a418089030cc25a946b28b4f0f021f4c00f8d1711ae15f450588f91696119c37340258d0a007c02780250372060a3aec445117506e603a878d0cc25a9468b8c1b29be53b426f846715a629f40dc8a92804b0d9c342801f004a07f4293d325043100961b386850f0219843ff880d10122bfc35381f30cc25a9400f804f1a2e235c9a080250a4e282c245994886cf1a143c087d3003e013c33086d5030a306c5288a210eba240c0608345066e0cf452a8a43148e18b4b9e836711ae29123aeca51147a18bc3aa82bb147d1d5670a90c701ea3fca3a0c3c90d4d0b8640d881103c2250409e986f05c24e2239cc84512191c363868edc8e6f205c40d87bf27e91c6e68b8661317a537c37c88d70f5d1c3674681531e310cce027890311524b14c19819d0a420cca385c0751fb615f2373cb4d16ca1b5c5b44659a136409c90d917f14be46a22bec6612d4a1e343c094df11ae63ca293c661003e345cb5281b1115200945058b770a4e5464233452780e61d6c33096eb14160134b528d170cda113463484b90a4e1be42be878d1e5a2db43ee8b68804b0674c1981350a461d7417080252db51936c52844d27b24dba2e0d459027a250446b86a706b20a8215bc137027651649a085c083630f540d842b58c9a0adc15a8b1a8c9b2c5c15f8b408c2725042d392dc8bcf179c60487f717dd179e3f887ef0fd22fb216acbe117c62e5c5ef8bdd05aa2c1a2d4d2c512d64ce413f455d8bbe0184914451f94f20fac53d447395822bec1b68acc87c707d423981fc877f2a1c2d48a8486e72ea45d58ba684ff454c13f918485530314a5e83be853f147ca6c428f929616ca0e1cadb0faa2b7a0d6d18512ce0dca05cc60122f102de39a96b8811760d4623401f8cc2007c04580470172500405b80bd0c2502de05b808b008e02e402781ad020a19841ea829f03861ce459e913d0d963c220e1c0b7017219840d683d501160414027830302ea07ec0239401003e5a94185813f1a2e16cc3df86a7079e0a3c956871112b2070a147c28f0136033c26082a8816f02e433081ad07aa022c082804f060605d40239401003e02dc14f855d0f8e1ce495c917f245e45341f185808abb013c00f813f0116011c33081ad07aa5a9418580b9020a0c0c0ba81fb2802345c2d987bf0d4e0f3c38584c1019e026c147964d12b245fa147c28f2996204a05cc661035a007c04580b706160f540278d170302026413880b90dc20bd406788d700ca6114bf984770b6a1a0c388878d087a104c2ef8e4522fd02de330830b07aa011c68b93c700d2060405b82710dc2589446b9844835b022c023801f0cc206b405e80c30c26019a0d6c08b298a013c33081ad0aba175eb5281f7008e50049e3824b09621114a0998a50dce1eca2aec6612d4a022c0d681f7003e055496e8105008e531409f804f03c25004289824b09624ac406784c10dce0694165c70b05530aa41b782cb22f10dbe2ae836f2dad1576556837b156d0b2e8be89d31db50aa643581c283ef424ca7f41ad8116011c00f86612d4a060403a80990a5e3f6ca2c896903ee060403a8fdb0132531433096a51a2e4adc46b81ac83ef007c045818100ea3f6c33096a501325164023852f12d20314260813f009e019cc5281af0b6a1c2c0e18939113e3c0c1548eb2838724f48bc408b803e1984052804f1a2e07dc045830307aa240c0e182f5017a032406194bd04e206040ba8a01087a0b2c2658f2d0b023b3c1f1855c8b032b343ee8ad08abb2ed48bc44cb838e1f4c2338a6515b628b44138ad2859719841ea830302ea07ec3df87c70b6509c61ea96a530c60d6446b41c3809e022c33083d512060c0c188831303ee007cb528d172a6e0854010801d099615740ba82710386033c0f6874d0e9e1c442f342718b0203140fd846713a2113495b82cb11ae09c22c0c0a5019e07b450c8ad515622b6c3fa85068abb013c0458903042a00840fb801f1a2e02e4b7180ce8173060433083d52d4a02e435383cf035b618cc22871b2d5d02e633087bf12821f14c228b432d5d022e02781f7003e1984b528d17011602e417a82ed017a030ca9381ad03021a14211c42315fe26d43534423867615740fd41ad85ea646cc3140b9809e07dc21186612d4a02e41df8659035a4db40e196dc835b198402781f70cb2007c05c815525ba108cb5283bf011606b405f8929054212c4ae1858112961ce43e1831d16861a0c23b82710b0a139c222843d15aa2b6c42f8ab884e307bc138458189824b7409f85810bae193232cc305040a)))) (q (q (ReplayFast.packedGroup 6 0x19840948180833b58fc23d983b009e0fa40988661038a03fc309963f08f660ec3308129813204ac49485c081ff04fc33096a5003e013c0948d4509ba13041c09459019e07b407f8736825345e409f86612d4a007c2f9804f308a06041ea812928b2067426e85b50982267c954843e833b4cbc9a0981a82f71984b5285f30bea345c340867f12f61d6c2af87fd019d04c633096a5003e17cc2fa804f033a306c0f28131262e0e140bd86810cfe1d6c1089725002e12e445d417b833a007c2f98131262e19840278c1b070a05ec15bc2b7070e2ad41c68a8c856f290c51f838914ad05ee8bc911d067604d651f82bb147904c6027819d03ca306c33096a5003e17cc2fa8d1702f60bdc10798d7060604c4340867f12f60c843ad88a909ce5c940f984b908ce5ba49b24131833a007c0bd98d7041e1ea402781e518361984b52983b06660cc41c186d503e6282c09a8131056d0cce0ce801f02f6083c3d4804f0cc25a941b58331b076071419988130f6e2f4a0bdc04f033a079460d86612d4a007c2f98d1702f60cc4340867f06421d42198c33122f2447415f833b8d9a1c320bdc04f033a306c33096a5003e17cc68b8b4b223a05ec340832114160afe4d68a3e82f72d2c330866d307607143e9817b17aa2f4a0cec661003e013c1f4819d057e0db430982dd85da19844f3840d161e5a948ff95270be60fac19d82dd08450fae33089e72d4a58fcc1d847b05da1984a93840f11420e0604d8bd52e490db600f82bf041e013c1f4819d06da4cec199836b87d60dac1c08375156d0dae547836b15210fae52283eb147d139e74a8717066629141f5c369148d0db600f82bf041e013c1f4819d0cc2184c1998d8f148a291c1b68a56866745e488e83330fb10afe02783e90cc25a9400f85f51a2e0afc1c28211002e2104c5f438592060cf406042bf803e013c1f486612d4a17d415f868106f65c943c0875b0eb2273417f85a886f7026c0688467096a260433f42bf809e0afc0e28331870a1574523837b14850afe027801f07d20674330866d0fa6184c0bdcb4b02f5067633096a50be617d468b94df0d3d04d603986612d4a17cc68b94df033a60cc33f9739026e2504198802107d61ea4107931717e6204c8a9813504fe2c5415f8b2e87d708441a2833d17e6204c09a827f165646120bdc17b22f24474199c6cd18bd0c8603a887885cb04f45c8819f314904b612d8019314a0cc41ea8138804b2fcc8c2827f08e62a4454f83eb151d008e5f985d8803f04b4023801f00461c1412d833900cd008e0968047016e009400f804f0cc21a1c3429625042e11ec0108023030a060c0fb82e50b81008e10c868525fa5894330951b1416184c51f8a5114862954522862d004504b60968661009e007c60d890301820c142938025064206140c182e512520ccc27343378b021fdc3f28afc86670a84ae185090eb215d42bb95190f3a119cc694321825a013c4818527115204b4330804f003e306c48180c1066e009495e92c50642282c5238a55148629143fb8c5c864304b4330804f1836240c06083370a4e0c8423b94232a350c860968661009e007c60d890301820cdc1a183050a4e009496281e50cda1d6c414949f08fe0c8435386d506660a822ecd1850afb09fc2aeca91311a2a7a1c1ca4714ae0e0c51f45278cc21a0c245812d009e007c60d890301820cdc1a18345060a0094962866d038a25644a093f90d4e2fcc37786e1054225cc272804d01120d6c09583208a3f2af4565836d15dd118e22485630ab90d9e0c18f2d168a18c44c543598a3e2a1a191ca910fda2a7a0f2c0750f0904d64b99184825b009400f804f025a04d4191942f03ca07c419f8175283d0c8e09a832306ce1a12198c8d70eca0d6457f92fa864704d4027801f004a4aac21e870d0fb2291c7a58a54826b04d400f85270d0904d6027801f004a04b433096a51a2e04d40c1868505ca306c10c871d261a537c3af942102790b9633083d503420674b1e82dd95fe4d043534135809e007c012812d0cc207f40f9813524d62bfc35385b32e1a4d0209ac04f003e009409681f303fa1984341848b0b660cc4ca4412d88261b540c287d9147a2944523862f07ca431a012c01f0cc25a94012812d008e0b941a1824b00ca5d1422680e52c8a0c8c0f581e507ee4e2495782dd1fb604d43c24323825a009400f82e506860194023844d2c8a0394ba286610d0a1e343c092a91356235c9b784fb0dee12e493383d532aa345c3858a0b14910b9609694c5004a1984b52801f009e62f4172810306464e2402998ba8647013c00f8025025a531417286612d4a118c0c181ed03be0c8c3c687810e35118e027801f004a62f468b86850f1a15f49548a0b0fb22ddc8a642e58daa061423187d905ca655a231c4df037335fc525412d804a013c330812d25a20d0c481830d018104b6347866d009e007c3e98025025a19840dc81e507ee24a434288010ad906e6347866d009e007c3e98025025a06e40c181ed03be0c8c1b3d64304310c8eb58881b102e1ea43df87b72db61e720dcc01f004a06e43c6955d043106e6347866d009e007c3e98025025a1984b5296b10d0635142458c69064606e4233801526de1132191c81b311e1cdc39f81148373079c09b8a0b329104b636a818514a250c431c8a3d0fb218bc70a90c722ae) (q (ReplayFast.packedGroup 6 0x1a04bb998492cb61be445d84b3256a167a051c48b08ce007c34286612d4a033c0b4847b08ee122c05182f1108a037c1f480ff13ce0e14b998017089a060ca24833f01ca0c720c1c01f0cc211ec23b848b0146033c0b4868501be0fa407f83852e66005c22685f33061060615d82b314e904b65768ab3109e18cc169412990a62bba07fc01f019e05a423d84770916028c34280df108a0bc41d680ff1aca240c9b681bf0252005404d8e60825311ec330880f0b6a206c97f84630d4503fe00f82f1075a033c0b4847b08ee122c051868501be211433081e52e66005c22680eb2cc2039441d85b510364bfc4ff86a681d717cc245849330621d8a06fc8450be61984b52848b092611ec15689170dbe25c44c19733002e113416783f90e720c74072874b0ec5033e00f82f101be0ec423d84770916028c68b86610d0a033c2f98aff28b2026c50d40df803e0bc4245879b0d0234a421b80210195033e33096a5003e0bc4c068685076617cc06783850261033e00f82f107660ec41e3980d07b60fe407581bd0ce1028e17897630132057cc8197fd288a5164233980b300e4b84555873927c25ba4552401fa58e007a031c7df009f43cc8108c7f2345007e00f85f30252038c0678047016e013c33080a3262e279c06f80ff03d6040c0318c1b3149018e2f980e3008e17d4035806300ea282c1544063808e02dcb96806281ff011c05b85f3262e17d434d80670416306cc5280190306282c3c284df00aa03bc054ca4314aa28845258a4d064e02a2051c01f0be604a407180cf009e028c0c240e3a552011c96f80668147011c05b85f31a2e19840fb851305ee06e408180a30306077c0f6807502aa3f6c23b818100ca193440740a38372040c02385f503e6082c0328c1b01fe113407184bb025a028a0f9c1b90be6011c28982f7016e345c330972d183661fc93a82711416184c3ec8b4b223906e60238513016e17cc2fa8d170cc2019c125820b183606e40c1807502aa0064a6f880f0d020c745ce812f100d06e60f980ff07aa23fcc524185819e04a400f85f5009e1b540c282bf0372096c10580ff0a8d06e626f87d903710afe0c286d5008e01542fa869b00ce01a4107865b183603fc407812d1926291c5218a211496293458480a8825b082c02380b70be6345c33094df02590aa6a7c86588483011c05b8fdb004e14fca97418180ea61fc2e040ff89be01d450589b31376270415e8d7e80db011c05b806d089a082c07798a4819f04a4023801f019e03fc31b820f00cd03fe09480cf003e013c02385f30bea19844f380df020a144c0698b3f0bad037e20693cb2ffd033e0948047003e17cc067820f041a14bc0339401142e037c1ec40cf8252007c120972d0be617d468b86610552060408280ff0d020afc98f875b256e006c06742bf8252011c12086611a2e007c2f9972d05520604027940101fe4b8c34092df020a04fc4d58781057e006c2af952e857f0b2c06740ff8252011c12086611a2e007c2f9972d0552013cb1f983b08f64e1c309895901fe0712154c047016e01d429780991fb6082c13889648483007c2fa81290be6013c15492a301a604142dd82410d024c7c3ad92b700360342120c6613076257c3098b4b04810aa6094801f0be617d40278d170cc2034c954810503f61a040aa86131d2a2d2c15f911c83f7206c402881282ab011c05b80751fb60c8209ecd8f16e104c6c3f80cb81a2119c065884525a2084400b899c8253007c2f9804f1a2e1984b5281310252279c09e8c1b030a060c98b838503c261fc494815530c505ee27a80f0827b013c09881290cc2279c49b801f07d20e1409e939f05ba084400b801d02f504f60988661009e04a41f4838503ca279cb52801f2c7e11ec48e81310cc2013c09483e9070a07944f389372d4a007c2fa8d170279079605e987e827b08440678017108104a609886612d4a007c2f985f5009e345c3368129183607940c28183038e537c33f80b903f61ea4107813d025e2e7414f876b0f6e11cc1ac82a904fe1fa43fb8ace855306140e3832306cd04f6094801f03f6345c33096a5009e306c2f981310306537c0c281e51142013409e81a10b8104f6027801f03f604a40f288a1009a17cc17b8303060a1ea405c8d170cc25a9460d81310306537c33f818502aa04f2146c98b1e1104f633096a5027a078c17085df0a3d07ee05c801f009e04a40f28d170cc25a9460d85f30262060ca6f867f12b204ac097892904e205564a0856c825304c433096a5003e17cc0278d17014a0fa409482ed018602f4064815503f61a041908613051a25e44be836912d50a3602783e90cc25a940988d17003e17cc3408321030217d4450867f12f6549c14683d50e9a132a0fdc0c9017a030c17686612d4a007c2f98d172c7e60ec23d88a12a4e283c1ea8271089206041dd94e303f65c9450087c5131d055610786612d4a44742ac88a12a4e283c2238a93057629f2094c04f07d21984b52801f0be6345c09486810642184c1b7801f02521a0402783e9026217cc68b8661223a067433f897b0eb6157c0aa419d92fa0af44b541559a2e007c2f986612d4a1a041908181027e013c33f897b0eb60a348be84dd2e4a130425c80cf03be07b415487bf0ac504a60988661033a256409481550c2504a60ce89592c7e11ecc1d804f0262) (ReplayFast.packedGroup 6 0x22c0278d3f00c201340528c0110750296c1a83fb23fd018600f80271a7e013c2f988930bea0c8460d808b0cc2033c0de80a5047a54bc448806101960504178813101d30cf407440cbaca22c4c3ef920a80c3224444983650d1e293c0308141072e1da42af80ca814b033c190801f004e34fc02785f31126022c1b2868f07320e8c0be80a5044a54bc44885df00c32bc45768a99157a2bbc03086fd129a454a112c993064e141c4ba40cf8642007c0138d3f009e17cc44985f50b9e306c045866107e20fec067823d08fe03a417b828d2ca2089403042f785e204c211ec01b1312257411282f10195033e027801f07f60fc419080271a7e17cc44985f50b9e306c330813f02d20a34193847f00c203a40678955077e3c1411e82f6864f4d744cb4321809e007c0138d3f1a2e19841569519125e52acb1f83ff0dbe5a942e785f3074e0e945c385b706421be4a87837b02820a3452a87f5149d013e00f80271a7e16cc027426784ce44846c8885d224d099e76596751cfd013e01386610d0e007c0138d3f009e173c2fa92c7051906e68a982670d9a445c8e18a612081028e3ef86af21e5022e00f8d170cc201d4a97808b0a46149460d94df2e4a23ca027c0270cc21a1c027801f004e34fc33085f501461e241f496a500c65c94a9784b920a626340dc43238b32164487541b98cc24b1c0dc932d06060b86bf3856c83730cdcb1e86a1120604b476780cf0371028e2fa846715ba2b543f98ac680c70bfc4fe404f803e009c69f85b31a2e1984b5282ad0dbe009ca5585f3064258fc3b6801f1a7e15fca8c82e100e2543ca518c252a5e04fc28180a300c6013c1919109215640d491d91fb1ca90c8e29c929d11a25b44bce84651ee10bb62d091110b2a4402170c0272956173c00f8d3f2a320a34051c0a3055a1b7c33096a5004e52ac00f892f2e4a27f4a9784bd05871984b5282ad0dbe245c4b740a3804e52ac2f9801f1a7e1d1a013c01f0cc2009c3c486810f2a028c1d285a504322bfc353833d058609a2051c01f004e1e6c34087950466124c051963d07ae0b8417642f79c4e38fc71e87771bb50bb64818181087a3b3a170c01f004e1e5405189172c790b763fb862d17d50b6e36486a48147009c00f87950b66028a147c47728422e3c25f842f089908ce49093550431028e00f80270cc2124c051823318361e543408477051e4cb4074821907520e7c2ef82d597e2454c07d8b1f05762cd2147c01f004e124c3ca868109160d94bfa82eb25fa177c5f8828d15da1b5c55941c983923c22119c661004e1a9c57f96a5003e1a043c4879b0916345c156981305321b7ca93856f063908965b0897701f504aebd797a682272ba45598aed15d6188c16940e9920635941349267044a1aaa067c28f0b22166c8a040278146122c249847708f6007c68b86612d4a1a142f980cf05b60bac1068113072e0e8c4f39527004e04ac074822f0b4a224c37784330b6608ca0c0c18114e504ce0998ecf167a3faa119c23305aa454c78486cd24810b56094828f0d9e14d2147d1550b2a44fa074d6a513ce549c20085a50dde22ec07484fa82571984b528aff0ed61eec18e4113803e1a14067820d05d60b6c2e786612d4a122c249847b022604ac117c7b70f7e5c94a938027013e12ec3e6412b8926122c34280cf124216cc095412d99160aec539412b8b9e0a342ef85e68227044c50088128227248408940fb845e3ab2067c01f0d0a173c33080a30916124c07d8c1b019e0e1448180c107660eb41a2834302264bfc40d8a8906ca119c26f8a65158e2ac456d8a2d11c62b4a089c8130305033e24980a301f6306c00f86850cc25a94245987f019e044c4f3812b025a0ff43db972508ce0a3a15fc62b0b2e62ca09aca21026a295451e86330ea90a3ea9388450e720c74087817a825b14cc1b285b7057e04b2095c1130926033c00f86850be6173c245812b0b6a0ff434285f30c2904ae2db889305960a32089c49301f6033c00f987f0146306c34285f30cc25a94245847706ca0ecc1d6817d06a604ac1ab89292e4a15b497f81130b6a1862089c929060a12c42da831f0fa6137c25f844515aa299456e8ac715a62a4c0e6852d0225033e00f987f0926028c07d8c1b0d0a17cc2e7866109160d9406783f107f6100c3a4828f25fe0ec40f7828d02520afe4aa8534851f5a9457f831d057e07a42b2828e857f119c15f42cb83e604a215fd5270e72113426f85df25da0b545cf8bfd17f22fec3eb84ea819f122c233801f076605641d686850be60d9433680cf24ca071c409874d063e2b7456f8ac715621c244f840cf908a007c1d6849301f6198424592ff019e1a9a0c1cbf30519033e1d683cf0766033cb9182a0819f1a142e780ce81f7007c34286612d4a028c249847b055a1b7c0c18255057e245c4c1993f2a4e027404f80e702fa5c9404483b107661d9407d42bf8306095400f868504160ab436f86612d4a122c23d82a90d4e119c13842a987fe0eb41e98765030909c614c98f92a4e03bc22641f38fea1f8c57e41b995da18cc53f418587fe1cc20c1c48b08ce007cc3f891f055a1b7c34285f30cc25a9405184931a2e5f3c16785b507f2100439c85df01fe0fb40a08b6281ff05f41cc9862819f177c95185e70519028e00f80cf02d20bc42458d170cc25a94051879b0f12))) (q (ReplayFast.packedGroup 6 0x3fe00f802700c2013c20085df03ae03ac2f9874d008e4e1c340849308ee11ec05b94c51a2e137c09489330a8e0444010820d01ca03fc1d8813725fe0504b288b7316fa2dbc58883c516f504a6124802681d717cc030801f004e1d34330804f13ce011c9c3868108f602dc29584030bbe014c033824b0416629447f89b50252037e06f915280a7040c029972d24e9018e36586cf1e09018602786810926173c01394c5003e096cbb082eb07f20d041fe83fb067e16dc2ef8061302a512409f84c1256e169403181c922a5018e5ad837305b60aec03140618bbe16dc340849300c206e426f80eb0d9635fa075cc05180d013e0138047270e1a0423b847b0be602dca62801f009e1d3407585b30b6a204c57b822f0f6e1efc26f8021040a5c94a98831c81d717cc027801f004e1d3402393870d02124c23d80b70cc2206c07582b104ae083c125880f075a0ecc09792ff02fa1a9c04b955b13fd0ac607585f3009e007c013874d0d02206c2ef85e7008e4e1c24980b7298a198416782b103720bc4080972d075a0c7497f85a68563631c01341b983723c22075c5f3009e009c3a686811036177c2f384930a5602768a98f090d9a48ba027c027008e013c28985b4809f009c34085f3009e038c40d4063884e4482027c027009e007c34082eb075a096c1818493008e02dc33092ff254615b41a481f702126584494406185f646a2027d707003d009e330809d0d0e018468b801f013a013c60d802700c603ac147c6612d4a1a143cd895281d713c408a82692ee60a3a030c09d003e0bacb2d83091836122c0138d170d0a1e6c3c48060813b009c04e8c1b0bea119c5558981026254ba065c625033a25f47a58992813b17d403180270cc21a0460d96a5013a279c15880eb01950ac600f806307f60ff42dd409d8cc25a9460d868108ee17d40318027013a03ac065822587aa1f1c2c540eb8cc25a942fa857709e208943539725079e0a7a04ec681009e009c00f866106060bac15887bd013a5fa4494856c813b007c175804f060a1a0404e802705621ef40fd936d30fe17d423385f325520ecc1818661092605f407596e90ad90ac604e85bb00c50a865128a9d152e13bc546427195922b3455784ef145508f611e87f10fee2bea11ecacd0fd22b3a04ec01f0d020bac1d983ad08ee11ec2f985f500c6009c68b86610e0605640f681e302d24a8c233834909be02742c5844d1436005425f409d8aee324c3518449101d018e330809d0d0e007c04e804f004e306c03185f31a2e19841c286890c4a0e944df4063803e027469f804f004e306c68b8062826314745c040e985420ac48a940638be61984312806301cf06748a940c1867a5fd204ec493009e04c400f809d2e1204d460d8027273611dc68b86610d0a1e6c3c486f909e204542c283d501d2030418e9773035e038407340e9804e4e6c00f8c1b013a1a143cd8d170f121be4278848b01d1089627b82fc826b248495e82188263007c04e8c1b004e4e6c24584771a2e1a143cd87890df213c408a85850b12069418e80e985d6596c45d40df95320acc55340a5814a1fec3fa8acc814b2acc57682dd05a5027600f804f0926306c013939b091611dc23d86610be61a0404e80a513ce0e1406f81150b0a160c06787c330fe5c9425f846709be267400b973281cf05040be813481bf198400f804f18360e144f385f3004e13dcc1884f108ce5c94422829f25f60e641ab833f068211c40a08134814b013c340801f1836009c9cd848b08ee11ec33080a5022a16142c183d50f8663fc067c2eb041a1cb2052c66109e2119cb92829f0eca205c9518bf122a62b1c15e8a92813b007c0278c1b004e4e6c23b808b0f8e1f0cb9284f1022a16140d2831d07f6007c013804f1836022c3e3939b0f865c94278811508ee16140d2831d05d65a0c3409826811711dc3308aff13961a9cae99340809f009c00f8d170cc20ab4a8c86df2d4a022c01382ad0dbe029402786612d4a546400f8d17013a5c2434298130f361e2437c84f10b760eec065c4671209027623d8027055a1b7c052804f003e1a0406584ff122e1984b5282ad0dbe0b3c161820f12e20ecc04e817c81970ab436f951908ce032cae182c9041e0aa2065c3ff0cc25a941679707041609c2052c6612d4a01c4249952f0c7a2e0ca55404f803e009c33096a5055a1b7ca8c8d17009e022e49794ab2e4a17cc2788625002622ea027c01f004e0ab436f89170cc25a94a8c8d17009e1a14c09879b0f12549c030c6f909e222ea027c01f004e0ab436f891708f61984b528d170be601841fc804f01161f0c37c8b9d09e2260c59086a10591022eb528aff3252272a027c027003e0ab436f804f2a32022c23380de811705040be994880c30ab436f891708ee11ec33096a5059e0b0c105993f01ce03bc2c2404f88ee1984b528d17009e1a14c09879b0f121be427881150b0a16249e8404f8cc25a9468b85f30d02013c5f297ad06ae2e72027c4772d4a013c57f89cb0b060f54b8397ea809f0ffc3e387c305520d8c37c820f075e13c44a28584804f007c0138d3f0b664b1c190804f003e009c69f8661183601843458789074a1694074821880c3007c1908c1b009e009c69f8d170cc217d42f980610f120e942d296a5070a084435186f9002e00742b588ba80c3007c1908c1b004e) (q (ReplayFast.packedGroup 6 0x824b1284bf0982137c5f880d322a604fc0e440af808e03940768069088a26d45758aed15d22a9c11086230dfe343a054c01f009e5c2402280a30b6e009cc2482a3008e02dc68b97f504325dcca10831d05e64b1c03380e10d0a0ea41f68141149d018600f804f2e1204d2022c027003e013cc2482a32e12011c05b94c51a2e011403084df026a022c06580a924ea0c740d2894b013e0a3a054c7c70356018c37c84f1323d018e330878906aa0a7a030c01f004e013cc2482a32e12011c05b8d1700c2018c1f89275314a16cc0578217015200840ac819b2e720fb43cd96b0815f08241d180af11fe07d2054c063004e011c05b804f003e531402282a330920fc426f9709257e49d4b9b805506ca1a6c34283a701ba088c05440dd808e02dc151984924ea01a42ef85b3088a044a031c01f009e5c242d9806281970bcc3cd872480c7345c00f8027008e02dc027806101960114b8485df00c5032ec24807502b2032c179820929be22941a9819f0271032e0ac9849042e0ecc1d580210f360d4c1f6819b3149018e00f804f2e12009cb9b806301f6011c05b81f72452488485091f9032e3ea2031c06315961fdc576406380c2007c0279709257901860138047016e007c02798490546018c1f8806080c7013c3308687009e007ca1097f5004e61241518047016e11dc03181590255018e23b8027298a013c00f977309be5c242ef85b3043224841799421008e02dc29597373092345c330806301961e241d486f9141e0b5425f844507ae2e8476782b501f61b3c5b040cb809e1a12031c027009e011c05b82a33092018693a8066809f009c02380b7003e013c69f806100c64a8c2dd810b04ae096c065841506160f341e581310b0d032e69f85f31a2e198406e80ca80c70184013804f003e34fc330806301c6095c12d80eb93ce1052071c0630cc2279c07140a381460bb4191995b21d903a63208f531ecd038e00f8027009e34fc0318061008e038c0c6841481c7007c0278d3f004e63f42ef85f300c6224c03085b71a2e055402380b7298a015433082ad258e075c1fc892f2c7e06f42d283a715fe19c426f8141163e0ddc5be8b790fba0eda031c01f009e34fc03085b7004e011c031820f04164cc407180e90482006c9f6976d12c225f44c981cd0ff21f7c87940e98f120d541d640e384ae082c69f85b70cc2177c07187892fce0d7c12040e39a7e4cc4105824b041e095c1d692ff01d61f8403989fb01d227aa06ec699033a3f6a031c01f009e34fc03085b7004e198495185df00c6247c1ea81b101ba345c2f9815522a64b6441940639a2e17cc0aa806331fa011c05b86612c7e1e24bf3972515fe1a9c18e809f06c601ec167856d251e231c45084b507565cac0be406386060bac1a480e302121e241b183ab258e05f2030c0270be6013c00f8d3f0cda01843a48063025e0fc40948c69008e02dc330805302626294b7581a50036252a097c52b2e6e345c2f98155008e02dca62866d025e06e4634824b008e02dc0fb866102625bac00d963f0f125c942788225088215ec2b641b99a7e1984c7e81312dd6006c00e82112e66137caa197250f120a7c3e1839d0fc2454c07d89af13660ae44dd412f808e02dc085820b0a5634fc33086890f1209044fe80e682171984c7e813105165baa031c01f009e009c031852b008e02dc0fb83f1021504a61f88047016e63f4029806682171984170868880c7007c0278d3f0b66018a075d52f0ed20902071c211075a00741b187692a5d01b615e915280c7007c02786610d121e2469f80270bbe17cc0308749008e02dc0fb852b2e6e345c0aa94c500da27f45f8952f04821eac97f8503041a654c1d5813f00c6099a036d73701390186951808a809f17cc0138047016e007c330847b08ee1a049c3804f00c203ac4a185bb0f7a2bfc071874d03f6279c2008aa300da261caaa934081c7013c0138061003e11ec23b8681008e4e1c07585bb0be60ff407181fa81d717cc02380b71a2e198407589e700a607a40348067130e203cc5287c30f7503ae02380b701d6083c40783ad076607b40f18069130e090c2378a1a81d7011c05b806b00ce090c0f39275130e15dc08a408b84b60bac1fd810b06910186013804f0d0217cc00f866100c203ac3a6808b13ce04a49bf84148253198400f8027009e01840758047270e11dc12b81288117011c9c38681092611dc23d85f3016e531468b86610252083c40783ad0116026c04b972506aa6292094c047016e01ac033824301fe044418e82052e6503fe27b96f881d7007c013804f00c2011c9c38681092617cc05b94c51a2e0c14181825b2ec20bac0c680ea81bb037436586cf23e5037606e913c81d70eb41d9808b12d2057c11d408b87660eb426f996102fa272cb878a1a80c3011c9c3847708f602dc381852b0c52022c95187c32e4a13c408a858524ea033c0d298a5063a0fec1a4404f803e013c030871f0b6901862f98061004e1d34330804f13ce0f7402393870d02124c23b847b0b9e02dca6280eb01fe1054408822f0f6e0084102820d2e4a0c7427a84bf0982137c1749413027e061c094889f084e17f486b412990d2109c86b9199233623a4a5340ff81d60184330804f13ce009c02393870be602dca62801f03ae095c07f82f112e25cccb96831d12d204043a597630379) (ReplayFast.packedGroup 6 0x1a142f9801b00d64d5410783ad2aee2fcc00f406b984a04c409586850be601ac1818749047a007e060801e80d704c409580230d0a17d4036808b00d5030601f8f0880db1a142f9874680471a1400d97430be617d423080c115ba01b4563889322ee008c0528c11007e483a036c7f100d904ae342801b2e8630942f985f50b9e0ffcb93846102561f3c09a9355030504d63e783ff026a2fcc5d18f2c826b0ffc1628133b09e1d22098cc250d0a17d40988aab016e011c23341318d0a17ccc1d801b0262123cbba817124221dfc24294fb0cca155425b93f1327a0a9409983fb07e207a43ce952706c622841d8413387662fcc107812d22a504c634285f30bc6006c098848529f604d4152814107f60fc4a93813902650556029946e828304d400d81310ec21a142f9874717e6027209cd257137a203a09ac1310cca1a142f994fb090a178c2fa801b07fe5c9c09580ef030a0b1417596670556549c22984bb28b104c634285e30bea006c344847b02620fec1f895270bbe16cc09a805300ce495c407979f314904ce00d91770d0a17cc449983b0302454c16581e903de07c43b38bb9026604dc09c8d2330fd04c609886850be61d1c2ef85b30bce027209ac46715a904c6344847b0d0a17cc2f185f500360ffcb93812b0f9e03bc162874708ce599c5f9812f974648ba095c3ff0d0a173c181874902560b1c10782a9030504ae181831307fe28340c140ef8416095492b993f01de2c82094d1c9231e475c08eca61202104560f98af10fba2bb2089c49f15b5042ec1a88fa8213519c1c741018c3e13e207fd2a3026903f62cd856681f7156c2fe40f18e6a158206dc30d01b503ae28e9542813f147404f40e7883251fa071d83502c103762188d6a81b70c5c127407580ea238204fc09f09e5034ea7289d904ba086200dd2c70035032e209833d00ca0f8a00dc69b00363bc2060c461152502c6184831904d102b6490932d2a6e0d1c03340a595b6189c56c408daa6e144a035d2133049018e12d820b0e566292030c06b1652484a027c92108ba4af49558ca6808b3bcc74281491d39010656e8ab115be2b1c3a987db06fd009e0e18adc80472b7456d87e9003f47548f486cd22a500764ac820f17460b1c118847c803719b400d801d18d2182c2ed87590cc2283cb5285eb1a2e007c18787bd10ae1924a7287112a6e26e437c401f8cc2182c50785db2d4a17ac9ca8d172c7a142446d880119f6080c12e885709ea2c8200ed711003719b4634801f003a228c01380230f260bfc3cf8be925c61e1c3cc801b00e6145402380b71a2e1be427895430a8a13442c2804126b22d1c03040418cc200740138047016e007c01187870f32345c37c84f10a2a228c00d95430a8a08942c2811524ea41540334023803e123cb1f401d8cda31a40228027008e007c00e80230f261e7c027841280470074022801f00463254046801e8047007c64a8027008e02dc00f801d008a198401180ad00360104027c513009d0106247991302e20fc42ab855500a607a40c7806700d21fac07898a48047009c02380b7003e123c33080a2803b011400f8be90082029403980230f264b8c00e93ed00c5007600f802300820294022848f0cc20074343406193fa299c60b9184803b007c3c9802705fe2fa4971801d008e02a410780e713fa15245a5819d2239008e00f8c95014a120c020801f091e198403080230d0502be2a78bcb1add01860228061003d008e05280410be61d1c00e8045004e011c00f8be90152083c011895925ee4612011c919004502a62899401016102960138047016e007c2478d170cc2498cb7580a38a32145cb928682808b009c02380b7003e2fa42478d170cc24b1c44081d704ae047469a94ab2c7e011448b8c95058e06f42f9878724c658f42dc956b0df2006c00e87e7014663e4058810102f5028e00e821106722684760408d8cc25dd42094045891e198444094ab2d4a279c64a85f308220954022406392c225f44bc83e5136e41347b28193209d018605693ed12fa25841f2933e8083220400f4027804e010400f404f82ea103a022cd1706020cd404689bf0159009e2f985f5003e345c336802716fe119c00f89810159009e33096a4803f198400f8027298a011c05b804f2e120114030813500c60304051825701d5028e33082192ee65084992839709be5ac414f954327ed018eb8485bb3092011c05b8d1701461f1c03180a50df213c4bae40a585e61e6c1d683d10329028eb8485bb0146096c12b855b30920a8c02380b7298a0d9468b869b063a13dc22680650d0a1e6c3c486f90a3a027caa184df05e202948a98271057a0a82051d849008e345cbfa82192ee60bcc03381112f0613dc11680fe80c3011400f804f2e12009c2db80a300c20304bf28257114e105455383c725c9018600f804f2e12011405185b7004e612402380b700aa0d9468b869b00c202a45658aed065a02bc0328a3101962b9434280db0f361e2437c84ad09da2374472888310aa277407e8ab3039e0ea452740cb888a4dbcbb68209022502be00f804f2e12011405185b715a902a60548303062601140278027008e007cbb98a768153018400f804f2e12011405185b7004e61241518047016e531468b866d0d1e02a412b98a5258e02bc22680650d0a1e6c3c497e70df2027c0bd93ed11fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1162f59331265a2484032404197361a1c331861c804f013c0548f04803f1aec907401d804a006400d82a5003a1e7c022801b003e007402080190f3e009403085eb00a6009c1148e0c80a70064012801d008201842f5801b2652014a030c79f0f321e1c00d932900c22e1c0138229258a5c9421e914c80c31d1c19b4041803200743cf802500360a940208045a2a609fc7848a8b0d7a0a247df4041808217ac00c801d0f3e006c9948053273e034c08a85490172022cb4c87dd15420dd4562404180320074012801b054a4ca402285f5297a01842678545022a454c0208e0c808b006400e802500360a94994879f008a454c13f818115164b144d440458f321e7c0228233066e4c949628218808b1e7c0778045170e119c0894045866e4bf4490812d06de447200ec01d004a006c15280450031014e0698336808b17ac00d93290b66177c069811501bd01060588180803b009400d8019265201140208b8701960072022cf0501523c22020c041003b00748a94041a65203fc19b402782d6654404d84d1161e0342012c019004a17ac12c8c6f2c02009c706946b264a05ac5879950804f00942f582592c020064c0b801b004e122ca5e8d89183256b426980d30de6648a013c019004a09642f5962518de006c3c58041058e009cc97804529ae299cc968f091e3e39e47938db5108e3ab2022c01b003200942f58041004e0964a109601302e58943c4991501823bf406986492cb218242228be70df1010612c83f30426081415582c8804f00942f5801b00324ca40698026804b006400d8053091e1e640958025008208cc343866300c6011479680a324ae119c0524063891e1a1c3318799046604ac00d97271e5a018c92b809680830064029812b004a006c0208b8700da3cb42338b672f760292020c01900a603bc3cf812b004a461400d80411e5a0404107836e82035c9c095801b058e119c080412b8f3e17d4a5e84cf09ae53d470692f501ef0c2405b8a672cb5009600c80f7170e04ac02280251e0a119c373412b803203dc5c383f300a61e7c00d806d004a45e4095820f127d04ae782846716cd01b61f9825700da64ac16440258036009207bc01900364ca40208336812f119c5014063ae4e018c10984672e8e025a077c79f0f0e4b8c454815b0a360c545e9404584ae011421040a3b29a278a036c3f3080a04ba029c05300363c2479686b71e65014e00c8053003601b2045ca550fba2962036cb8700d74ca40654063858e599c4f140538032006c994802700834bf4c99932c804f16cc5f840258d921ae479540238d72454200cd7110031007e36786bb1e0d007635e8f328033008cb0498dd003a008c2478019008208a40318053163a006c012801f22ee11740134063891e1204051402580320074020801b22ee008c95f8a1500365f0c247868530761a242f194b90cca03dc02980f108a6011c96280250302454a029c54f03de155a020c01b003a1a142f9889300821174ba180a5012d010600e86850bc60fcc202888700360104233804587e6011ca0780b700a50106555952701de01b2012c08b027a331c8bc401d8082006400e80230036123c0e3866d0d0a1dfc34480f70049010600d866d1242018c02292a30081011600d806300d624843368044803b008c247801900365c9c342877f0d1217d42f9812b08c204c48c2874701ee007479640f78cca17d49fc83d130e60c549d380f6826303fc5f9412b8046123c34486850bea006c3bf983b2e4e006407f8bf3230a119c09582c702023cb2095d7bb041e112cb5089591826056cc394023a58e008a032c35d0a25008e00d802322ee019434285f3112604aa097c25702a904ae0658f09007e3bf2065c5b30229008e963802281531ad43659146809f1b3c59e86b922c9010602784610081025e77b803f1e0901969638097298a011c00d801900464afc342983b016e17cc6b585130b6602a412b97bb041e0194065840f08a60f1c9b7983105ca50da054c6850be6178c00d9177003202a40338021041a07acb7f805307da0f1c09581ac812f1a142fa809708ce2aaa095d6510c961b2462f40978d0a178c01180190036025c962888707e603ba04bc01b0032008c95f9177012e2854be1818122a64474045813d1a460ada04bc6850bc617d400d8023080a0fcca93846700db113cb3382c880d74a8c95e8921008e085420b87470e9e114c37287a280c71f3c3e483030dc21d22030d3f12979011623380408047008c34285f3003207140229355041e08f42be40458d0a17cc022874704790116011801b22a60a940c040238d0a17cc2fa801900365c9c0119355041e01145f994bb12b217342d985e6808b1a142e7828c80475c9c34285f30bc617d400d82c7104a599c01183030e922fcc4a78f2c8047006c34282c7104a5c9c2f985f50b9e04cc0c14019826200646128c51007e314a00cc1310d0a17cc2fa801b0032123cbba817124221dfc24294fb27e2117402283f107fe008c0318060808b1a142fa845d00365d0c1d98bf3041e04ba00cc131184a04ac011806b07e2014c03698a5008a006400f4045812e063a00cc06b07e23094098812b004601b4c528685041600642f98893003645dc0458767008a00fc5b0408b83de0b2a036c06b07f604c4095802307e2484c34285f5304901ae61281310256) (q (ReplayFast.packedGroup 6 0x16bc0ab8c1d034259944a089ca8317297c845418182ae14840d0818113d104162d792cf020a059c3068477273607f40fa89f708124154a3740d988b22ffcba284f709e21824307938901b230b20c2d0170992465a0c1c4571ad6249a0c0ccd70b0905f6123890682f74ebc43f81e10a9a35120bad3ef0ad9044e01d92c7022505c601f91d682d7142c282908682c3163c3b84159807e3bea0a9c03f23b9050624584572f1a5ed42f880a909c1044e764803b1dfe006cc4040ff8dea4532058c6bd235901b670b91450b1e125c137912b108e12ac0159065119a5bd445680f329825c549288ff48007163c282967700064d4a01dc03b006e453a01dc159007600dc05881332b72624a01dc037224601b401b815901fe00ec89e90c102a6058402b91491eea064408995ef1c21044e20c91530d7e044cb48849720c65b64288960a82274534b2a8113025500ee036803702d644f201cc4a50b2614144a4803911ce194c9034039832214144a4815111ce23c493b88c3240e21b4a908039010a15c432a81d90076597c1e183de81ff00dc0ac913d01fe05840a084552dfa02340db4141b12644f207fc06d006e454c0ac8141224644f40b58e1100ae0dc4601841922923dd401880ff047241720b5d2b32245059628284971a050586099913c82b300dc76441538b2e43020a0c0b1006e03ea09ed14d2caa454209cd0c11c2203d47f641358e661142099c03f226103ee35f803f22625a448a640b1a27a00de01b80b101f646aa05dc0f52005010e2d896c30086520cbb48745017504bec1a8d2a81f71b1c01b9197016304bc593812f026602c407d806d026a04e4ac692c10c8204f407795ee827b38246fa97a51bc504e60998135016204bc0368db10062346487d413581f643940978f10826704cc12f80b1025e00fcba991da826702c4097988a826302fcb2a9230825f1b1c058412d80ae3712089cc0321ca0594960987102220c0c5528745067e6174a5d88a9102502c605891f48203571c05940e9a88a5f24bb140b180da03ec089810100ae3bfcac680e9094a422c28880b08257097c4e7411381f6439477f40ff82de12442d8851b291e5f1c3c7951b013264e207dc03701fe46ac07f921d00ae03fc0368113025a04ac07d979c825b01b4089805701fe00dc0958fa50b1e5e7446688ad1c9200ac42395ef2e2a5bd484e818705ce03cca2e412b822603fc08ac0bf0d9a00749154113a3ea03fe3638037232e03fc8f7410180ae3e6a07fc0571f3601b420c84a50a0a195c140828928e6001c5aa40d39af623b4a6040b1a8ee0a2441c8084806f034c0588037017f00fc8ed40a3808e02fc06280a281f7232c93b90fb1c925e6c7d240ef8b2e43ea06fc58f0b2e4412069c0d3006e02c435e84550bde10e4046923081a700dc058988a81a3163c90e40cb807e3bc2060c5971d6902e62c7895a81631b1c01b40a989665a5201bd1f5006e4dda053c865001d01669b793c101a1010e2d8879708e900de77f95b91dfe02a40368043210647240218e3b23f247bc0d39179091a17bc21d84c1006e31f480b40378eea14146a38d49006e00a40a9853b11ce23ac45b88310d66127402c91f70bf608dc324874523fe2d547cd4043891a01c471d80a721d221c444c8d491a8e405c014957d1f36010cb2b40a79c7616d424691ef21d2029c0588d6322f20a1498783e10eea062c9dc889d211603cc17193cc816343a40878899146102b644c8e3a8153467477f40a781f643a203cc50b00f1029602392e11926028e4079478813b089c885409b89b213444874097a90a540c272408d88aa182c6b68b5081171164491406da296489436391f080d70ab416893b3091617d405395ac8097122cbda80dd1781011602594b2804f006c9164019803247c400c801b0d72489a00cc019091e01ec0464019a58e01b4013806b003245e48f7808b083205443b985688033009c2cc806b0032023424994a3012e1eb4251950f027e058c022809b2032553c846409b883227cc4f78fc711ea50ea04bc01b2402562480f408d80d63bfa045c01b1e0d006600c87d30b6e009c2cc806b003646848cc87ad09463b8424994a30efe40040a7954f16fa058c8394027803201ac874401d88b2474200cc01d23e21b3c00e801900361ae4013956722c1007603186bb00390116c08851121190076035801d2c123bfa00ec06d083201ac0318019003a45e40228ec7227e4f9c615905b1fd620fc029404589461ad4ab38044803b006436f806b00c60074ab3913c803b1ad46a9801c808b3c148fe849327ce30ac2c8883f008a406a032c26328a100763e9801b00ca0072036d19700d71ae40314065ad120a5c14997072965018e00d92c71e2500663e9866d18d20062030c01b1f4d014e0498d66809f48e481d8a5f2161011628289f28083006c8fb40278d921072012c4a724ee5ef4c6c401f80620a44b62401d809e02a400f914280334b1c0138019003a009412f8f09007e3bf422c89cf134a5962012c025013a009e00e8025003600649948045004e041402987870f3e05acca880412e4a3832020c229066d009e00c801d008a006c029848f0f3e1e64030802704be1924ba98040804f009400d802680c3009400d85eb004d014e00c801d008a006c0354045808a014c12f89d929ca0232029d2fd0159) (ReplayFast.packedGroup 6 0x346475a420b8036065e1778f1083171b7c0c58196815f123c039851509e20c9424386630d3a53ec92b926d0f3215e410580af01e20862113c4670445089602680730bba13c431a96e88447514464096e9060e0c14a7542178b62102c026970d28a260bc3a287d080d701ac7714215a64a64cc533420f8f265c42106c03f1df1068e24c81a2841714542788579112a1e642a742099b4e3c4a101c03f0d623bea0fac6b7243503de35b923c80d7032c014827d00d603dc0fa41358e6a04d20fdc4d51e5d03de1368f1080d707d4244806b1b1248ac35b923080d7545c2fa806b01ee63720fbce730d6e39da0facf1b0916362478e86b71e3107ce75d8ea717ae3c82060c0c11e1903be077922481bf037c91b41e788d601460a2850b05060142014c1e70052448a05ec1f3017a51a20f9c8a128d20324beb41f19da61ac476841ef82a2052c82641e98036453a0f3c02925763b220f1c1cf22bd06de0db914e83c3454c361914e839f1b0c01d40d9893603620e6cda31b3a003c6d840398d8600e20e5c03f1c61072600d8e48838b50b46fa41a59bae377c6e989491bc5063e2ce8e00805300a40d2818e83871ae435b8f2c813b163c04e40cd819a388468e8924834b4aec0d241b9835a578a0d8c6b72169069635881a532da1154a618f10834b1ac40d280bf091617fa0d6c8cb035749dc00f41a5807e47620cfd2bb0195067607a901082a75d3401f8152831f00a495d818f03373c4c0cbc01b1e21063e95d8f132576032c95d86df03171afc3618c5b1e1e24c478a405180a2276a0c2c01b2139054e00d91da827b006c7d2412f8a16126432e801f10722164446800d2e7500a677180290d6234b2014c0291c51033e28292068177055c0d08521273a27a4b3280bb12824b342c584790d46182c66b40bb82ae0ffc96682cf0efa11dcc334051869e51f2014c029027a46b2014c6df1dc604bc0c2803f02a646b40288029231d02d64f49665014261fca108357160900a67c586d321b20804305802900eb148403a8d1108f22504351402984b2167433680bb00523fe43ba828314dd00a601496f4802b11e412c860b0c0e4e5cb528015141e1a8c229830f0f8613c4c7c80b50df101467c590d9186241d200ac521002a005c0288b8f13d204ec10883d1019d06160c2813d0e0d06160a9812f0316063cb9b8083030a126c01f9169001e41c20c7c083030a5cdc03d818f032b11e412c860b04c64e5c90b96a5061e63e20c7c18f0d7e41ea0c7c49b001e45aa0c2c5291ea25cdc6cb850b0cae3e040c28f3f069e0a0c254947d1785062e7ca97370106126c8b8800f20fd054e0978153031646b400d8f932376437c0188d1883171c1c00d80831b2e402c7c991bb2e6e41f48c0814b0245054e0978153234e3e2c0188d1921b1054e09780832e6e054c8348f5120f21dd414180770a0a195c4b6813f31b2239c39e4185801e3e020a9c153092e2714007c283001d054e8be8f8f0506126c007412f825e38bc60f86d8827b006c8d5412f825e04f40a9872f2359054e963803f2326054cba696491a9614c420b92a5042504f603b92c7007e464c09e872f237a4384b8f86570a0a06148b88949050635044734185b162058c55f900c827b00fc0a9974d027904be097841b092a4f9c963973700f611e40c282d723890616ba4829b2d7504be09793e7258e5cdc8c99749232a45c483f970d05065c7c00741818c162144354417d850e58da0a9c6bf232104f635f91c0824f024c016850b028a1e9c216812703964bc2074c0e9320503ee3e9803a81b312647bf40419e723d14c4d8f34804704f407d80d90082006c011413da27a010606c86cf01b21aec02080fa8227126c24b8e7081f7044c8a780fb0d860362089c0fb0d9e036207dd13d23ea1b1406cc0d9257605f406c80fb22a64b1c61f40fb81b24b1c07d4105807e3e5a07dc1130b5e0364a8080fb027a3e2c0828963008e1164ba9844f016e0612082c0fb0226540406c85af03020414872817d031a00fc7cc413d81f603648728113020a54040a9818b027a3e2c0c68fad0d823eaa0c6cf551e7a297c72084031f05062e2d7815703425b240c6415381f603648728113020a16bc0be950103023dd47c58f9f0d9a063a07dc1130b5e036407d8963008e02dc0c58152830b0614129415382a603ec09ec17d02121a3c310813c82a756840be40fb82fa03648728113020a16bc0c0819501f635fc891849b0b5e065c45c95792292054c8a7905d1fda194c0734197915a5acc7f641958d8e02fa0c7cf5b1e86297c72084031f09054e7fb865f20cd03ee88f913320b23fa452f8e410806447206ccf1502a605f407d866d18d2006c089813301b203fa0a9c11301f605f43368c6902a6036400d809481b3011c05b85af01b1025635e809482a705f407d801b0d7a054a08ac6b1227503ee08a914f022a03ec0be411582fa0454363817da27a3bfc9638eff022605f495d97372346063c81090e5240648548bc87a5032a297c84a4195a042439490191a302ae137cab8418fa1ca480c90a960302ce4254b9b91790f4a1dbc0a58a5682fb3bfc95d8eff2e6e044c77f90e523de0414a80818d02f9062e22c975304a65d140c2c7c107ee18ec40c417d907e06148bc818b233e3e2483987750a1614ec477882302f9062e0c59016831b))) (q (ReplayFast.packedGroup 6 0xa5c0d492cf02ce11dc0839841008900960128081027a1b7c00980e7004a046c0408075045a1064046804102ca3d044258f6a8083023400d841901065cdc03b81b1027e125c2c785052cea0102046c1ad01761b0c0c68fa880eb020408d802501ce004c36f822d00ea10640b28fa080eb00fc7cb8d9700e2182c7b4859d00ea358c0b98537002a319c4588f5509824a74c3b40758cae01d47c180511ea9020608d802501ce004c040808d013904be7f085e92219027600d802b03e90236018801b1b2e0234097893b2f0e346404e90ae825f00c488688472f3a413404ec8cd1392233a046c0c90036061449d90fa8103004c08d80e7011a027404041239a324092040c02b0d7e048c53097871922323c04041238056554c4fa9714813b004c24d802b0d7e039c04e80832e6e27d4a608fcb001e3ffa04ec02b2e6e27d410a842a811b00ac35f84191b2e048c046815d01924b3423b940b030e0274af7408d811a24ecbc38ccd19960202046c49b209a195c00795d70d86434488b84010119048e6cb81230062227cb6895ef119a233c4e492d88247032424d802b0d7e048c49d9787198632fc040412388324134285800f2b4e433445585368237009407380131f3e006c01580310236048c097801b243a00ac35f90f502e2486c305902301ea1b0c9b3817d2441048e08d8195046600ac35f80832e6e01dc4fa813f0856085491a902f0246429210ac5cf04c61b8c53386771535065600d921d007e1b7c35f807b243606548eb411b8062006c015811b1b2e04be11186bf025e346490c412f99c2338c040889f2da1046e00d921d0192365c24d802b21ea046c0b99425115622d44579277106a233c88d411b89361afc018812f04b2046c84b412fa30e08c4852411b8062126c01584192ada20e4456842b0b9e19dc10981ff0235032624d802b2c22061c41b937301e620e4ae29864804b03240738013004a04ba0d8d17d1e82297c7ac412f825e3e9a0c0c419095606c4466412f830204bc0d6cf6914c23cf2097c12f092606040158499083222fca87813f035a08542ce95e3119a22b421585cf03623d5210ac6b71ed906c69df850b297e575a0d6c49309321064a5086511ed257ac7aa41819b2e04bca8781571e7a1ae434b8f54825f1ac47d240258192039c0098031030204bc01281ad221e211cbce904d119a233c456883129825e4c7f141ad8062298449d97871a3242c446688cf139240ea012c013035a00c420c802521ed06ae040979c825f004c07380c9030204bc0d590fd14c240aa0d5c01301ce03240c08239025e06ac45f90fd1276427a0d5d11914c224ecaf39043270a42ea097c6df0026039c06481810472085409781ad036253040d588aa83631adc7ef412f8056106411d8429085613042e79439036222fc0d6904d0d6e04bc86841b18c3624ecaf381872c2206c210ac259047a090463797112a1e0ea410a4241a1f62984814423d84b200ac01f8419047610a421584c10b9e1b8ca1082f5047a124c45f96012b5a03ac130893b210908f687d81ad835a5e1a11dc031093622ac4579277119e4dccb629787030e1a4cb08863f108508e635f86b1047244545308c312bce40fc9c290b684731ac411c94c1205600ac20c84290a6e130411d909f2c2201acc32423b893630c43dc4239915e233cbc390fc8303060401592c71b2e07d64fa82e70851060601586b11b2e27d4a60902a8193039c06481811f5d06e6a8884cc83031ac433740c9819200c407381b903ea060444f81ad0955088e8828d19246d07d68838d19247106e632392c71b2e020c03b923720621c9c85340c98026039c06481f5243d032636f864704b200fc212921d0926543c63785eb2e225284b00871d284253ec06480eb23ad032606484de8303126c24c8fae81cf004c0dc80e703023c2cba6803f00363bd424b85052f3a233477c820b8832567a0c0c01b1e220bbc0658169853601340c0926c81cf039c00981b900363c2c0cb861f1cda00ac75a8c5518b20204bc340e78372004c0738f0b003610647888f0d1cda1414bce865731b2232a073c1b904163c2c0dc801300363c44073944d2ef1039e20c86571cda3a8424d850b3136039cad38ed91d1222ac0b487b082971974285814b069e34c4add41b98372004c78582231e2665b430f802b093200fc20c8c551d6a316477895e3119a232c45684290856131c261823904f232741c54239aa163c32111c1b90dbe004c13e8f11007e1094ab384671de25c3411141b99e2609f40098f0b0472126473681b91d6908e620c8e6d1e2200c4cb68239004a3c3211cc2390d723c5211cc5eb2c4a096420589f7058e306415540258a0a5e7401288ca811b00c441788392d46255cb62406b830e03cc41b4029892201c443f866702de4e2c2d693631ac224242788694802701ac891806b011a004c01440ff821e28a2009c0ff0036453c01f9131002603fe01f913104e619b43568108811b01ac01480ff0036453c09980138dbe624c244938116a211540098735086a32e404640ff80d600a401f80ff0d5a3b12014c06b00524522057c53108ce02bcb74423380364872117c49b213600c4a9281892bca08bc7ff423182860624af2822f99a620e2035c06b00524aecc6591a4845b1afc7d1418b8d7e486a035c06b1dc6062c06542299e1a) (q (ReplayFast.packedGroup 6 0x1b7c0218053007e017477c803f0056369c77a8c51189e312c77d849713225b6414d86bf0b9e17542e888cd119e3bdc43b88ad041620c414e84290a1a1444287882b0dba3a7446a81b9000e00bc01a8033011e13f418f9813111e3b5c1a6832a80bb1b7c00980250022010c0298f11038e1b7c6d3805d010202344c896d90b2e1afc03c85cf11a63a340f9829b31da21b407a926d0216061cc0981d5029a3b72046c6bf1e4102060268f0d092e5b642cb88cb1186082414d95810c1649b427485730d510176ba68da70056106479296d9119a232c45686570852606426080e31d55014e02980bf00a60984040841900ba0df4787929f1156195ccaf408187ce080a02ecf131de234e4787405380a60204212805d21f5020687d974d042e07ea029c053084a1a4402ed74d044d014e02686b127be3afc10b86c308d1010e0658f110022369c789816905dd0046012801300861244008805300ba4b040408c03259a563409f808d01ea3e844c896d90b2e47ec2e788d31e9e5af44368d751ec10206b048f6880bb004c01280430022014c0408491005610649608c03259a563409f808d01ea3e8424b89912db2165c8fd88cd119e234c7ae8c7918ea22b406b883110da1744214951100ba07740ea84c5006a00cc19483b9103d02367a08f3911fa3cd2040d0e51ed1014e0088043004a004c01880532582020468c90250062346401580f52a4a5bd408685a10b9e5af4ac690b281034b04b048c032b1a4134040904d003600c420c8fdd2b6e3f8a040d0f70e464332029c0110086009402980311a324b04ac680812a4a4262040c0310245014e0088043004a004c01884910832439402990f70cae58ecac5904c80a7439487d4011804a010c00990e50022014c7b492c10036043c7d392c1176614542488071084a300cac688bd1eaa0d3c24398731616119cb8887930d723ea2029c0250086004487292c1021e3da4ac684912582300c5d9851500e23e947aa88bd090e0d3c141987316050046009802500864394008801b2582020487292c1005656340298af31f9257c435b902d041e409a029c02b0d6e007c41c9277115a232c87c84292da21ae42f584c10b1a5e1487f401180260094021805321ca0094960849b0a2a1244009802b0102004415796f52a26522c2c6882f030e22b421484c10aa2153c0bc931b21f61684b664011804a1244960849b002600ac21286bf18064b34ac6813f002208bc12c808d0b9e10ac08688ab01ea49dcab68fc8811b08643d486490c9e182c22f4011893600ac35f8031209a004441788392a265a8c9b996c5065e08740c386c3047e4ebc4378cf119e6047a008c02b0d7e00c420c88ad0856173c7ec809321f2004412c9852810300ac0408429098243f481580f52a4a5bd4807909e8103126c45588b5115e49dc41a88cf26e6544cc7590fc80a71ac4872802b25820abcb904029892205bc9b1938b0b5a14540389399121200a466040439cda014c02180310451010e02980250026010c00d8f1332da109400c820f1e29010e021819680f33cbc03ac6bf1e55010e02981132ab2032c01280131e223c4cbbc860b005610642d897ed0086061c9b98bbd107208dc78688ad2b3e10a421585110982173c75096230c92056c9c688db0aa5010e30597ed081616c401884191e1a195cb1d8ea10a36056c09b94db0086616a029c05300ea014c01286df01963c4462d85eb326a3834268942880eb65b40cd405385de00fc77886df004a1ac4789866d0c165de42d593af0f7a1a54b1b8053133203b414a8d5680a74ebc34a96372fda0ef2027c4f10df24fbc4314045a472006c91b4025804a01140a9804501ce009400986df00ea4b1c029804f0346020403c808c8103013cc58918100ee057487d909d11fa489203cc12f14c2578c1cd903880eb1b7c00980e7004a0114029804f27ce01d404092c700f1020601f816b01aa47ac8f284931856543c09f803f0056163c9b096750b9e06047e24079807e0e848f1407581ce009436f9451125201dc12a894480a700fc03a8053009e1064494818700f201dc963813f246e441406f96d90cba232c469956110da429c0ea815d01ea40c203cd2c72485014e027841927ce01dc9638d972e6e04fc91b9243214e46040299030809f00fc212824d010202741308079009e4b1c8c091eb315232ec844407984c2298401f84193162066403c98091f8a5414af1409d884a0934040804d125260040c38077258e04fc87d909d2462167432e8499282a12aa046d04310964462040d70d0082117c26f8ad3258e116a03ad2c723c1011607380250dbe011403d847907dd011607380250026011403a8647010262c403b81630d6201e404689290b1e061c84f89152055020602280750d620202046d10f14c240ea040c5b5113e460c1418a9880eb011407380250026191c03a98b103321ac403c8929213e061c9fe902a80f300fc1308a61202901d620c804f00ee04fc358909f117a01d4130866900a3195c0284075ac9224a41438187050601e2027c03f2b7e06cc494811d04c1011607397370026039c012804500ea4f9c20c8d9702ca45f4358804e80eb5cdcc1593e7007e106403b813f00ea020435890a881031444358888b231501d685191df22fa0d3c494828306b62a3a022c03f2e1a1ac48ee4041aff2) (ReplayFast.packedGroup 6 0x381424d85051a15010e0098011004a00cc00f80351c02010c30080990a420574a8d815103921dd452b4041803639f4ba692a104c238dc0d98657286655bc71a4035803e00cc01280190022004c0208e01009e01ac01a8e5f1c4630cc6178e590072373a01ac4190d6200d2035c04f002600440128033003e38040358e5f1c461dd40a88a6d14c23792035c04f0dbe004c00880250066007c700806b14c21c3a035c5212c2234440da93f92c22057404c84250dd24adc06640018b3a578c46688d3277e22b443681d501e66194260853d085237340008a06809f00cc00f80130022009470088bf008729846ee4041807e39f496380411c721ac471b40418082167420c804d3002318c0218e5f2f2a396432b8775092e59b2021c4250d62168a020ce0b04c20134c0083a11c0900d60208dcc8067009400c8011008600d46f78e1d069e380c019804f1b8e126c0c480531ca6006c72882830462001c002877880a719741488bf51072216443b8d310241013e01f8e332e9a4b1c72986b11ca100d60218011004a00cc00c80130832013c01a801b00a6091466e8ded0b3a0142029cdbb1bf24134704849b03a500d60088ded0026106400880250032010c027805300d624ec01a406b8026004400c80250086013c0198cdd0832014c035893b1b9d01ae285859d0832126435b95bb285a197400288e72bae14e441c876d2bca1a142f58dca80a736ec7058df9209a126c28582910cba51b40a5404f807e00cc73e92c7009e5d3413086691c6e01446f5404f809e014c6fb86b11be9014e2ce805300a2397a029c50b0b3a00fc24c86b11c6e07141a7865d1252219c47385e5030e270c0ec404f9c12382c8268499001d010e0088dab0026004401280431b3e006c6ce859d1b4607340f38db0808736ac6cf8d9d0b3a36cc20c84992a0a12aa020c6b108da395a01ad81f1b9900ce0198e1d1c06050c6f7403383de16fc6fc4025804a00bec65801e804b337400f802f0022004c0128083083200cc7268def1ca2125c2888cfd111500ce7248d970066297c00784971bbd00ce6e880d31be1009600f802f0022004c212802502ae580c0d08bdb259a25044e585af09be1e947238e492ae23772012c019003e00bc00880130dbe391c0128e490eea10946cb80330936003c6e882830cae00b426486bf072223642e7860480671c046dc402580820092017d2c7003d00966f68a5f1bb9007e0088da880333844008c02500220784008802501f6007c0088013004a015c01a802f2582124403884250dbe14542d5801900664ebc34a87bd10fe4e6407684b30f42199c48088151ac20f2ca154033802600642609715116a20d400f8011004a015c01a802f258200ac21281392a2600ca00cc01f0b5614540098035005e4b042488071007e109436f854f0f1e010c34a887f27324fbc278801904c1010e00f8515005e12442d5854f0f061e3c2a88179291e156c0088013004a015c01a92c100e21f4c01f84250dbe010c0279399090e04e408786f9054a4b8c07f8a2d0b7a17242e28a2708ce28d4519861f0442180c4858911125625443ab8a390f820a9c3468a36809f1454278970f013e5bdc0e08584806b1f4c0088013004a007c01a803b02de124403885b100ae109436f85152716269c9b180290f1e1e0c021810913ee121c027866b09c5013e03885150922121c9cc809b0b921714152830f10ae36149a740358fa60044012803b002600940088057003e1b7c01a81f10d2a12cc28a85b127321ef49d7941d009e1e3c0ba404f896651343de8d451022102438a93ef043500d6008801f004a16c436f80350f1e1e0c02986950f7a2664027803f1d890176278860b2095014e0088025036d010e01f8115227100d628a85b10aa6153c23d847902f606da019c2cd04dd007e00f802f0022004c012914900ae109401a82bf006612ac46688cb115a49dca60805318c63fc4021979b1fa5014e01588ad0856109401980570832014c7b1806b1e9900d602e8057218200d40648f74806b015c01a802b084a1064af188cd115a10ac82e806ba77e1674285893b028a575c339826e80cb00fc1308a611fd101768608a611fd90096963802e803f007c0089148803f007c0088025039e004c212806d22bd014e029802b20ca41846568caf0d7e06aa029c84703c5009600f8011004a004a021cf790bd23cda012c01b22960e848a8401f805e0044009801f00860094099404380ae00d624d8f74804b06dc02b84251eea453c35f914d0c1600946bf971511561b0c93b915326e6061ca4a4025ac064174007911d1506059c2d784030049007e017801b007e0044009803501b23dd400d91510832007c32e88392bae543c0ab905c806b5c3489840338936125c2a1402f80223b22012c1f900d607f2008c0253196004200cc45f021e067451640118022009400986df005e032c01a8033084a006478a801b32ca071c01584190f26030425588cd1196234c456886d085210ac26085cf29921944908813f1252061c0ea80f51d12649ccaf4035803600d40ac803504c2559ccb64035806600d42128eb50036089a01ac0330036109400c8035042e3ad201ac0651d8100ce01f8ef100361094c1a80af306a089424780730a2a121c1928d4b2e225af4706942109e203ac2a287ca805f004401285290026)))) (q (q (ReplayFast.packedGroup 6 0x3ffa040c41901021c8481740818832034c0e890a50cae064ca54406dae6e43948be86bf246a020c6cb90ad14be40da02cc6d3037900be0298059005e073cc658001008e00640eb806d0102227c2da8077281e04fc54c80f30956233446993bf10da023c04a86790e79025600c91a6811f3e348d7952d21b50206000804700ee503c039c1eb2e4d01b600c849709363e3a034c2f900ed014e363805300d204ccb48800080d3014c363989280a7014c034806d000201ec23b807700e202040338073011b000400e82610113006401f81288103020402580893162318c03589c4811300040eb8713011229844e286d31e7a24ec35f8fca81131dd42ce968d02ed0206040818a80e762c463180728103000400e817080cf01ec03b825700e25cdc0418d97002e503c03381ed2735005e12b8017171e08442f680f880df01dc12b807116520be403792873162151a03cd8b1138901d6264812680cf11dc59c82ad0d32019c08181ed03d6077c16289cb0b0a324c280406d800201b400e805880e7095c156869903ae0c6c0bf854103ca0b3c16483c91362503c40588a1018a08144b4406d80320802035c001003201dc1b282f908ba011ca07807b016e012c12b8071055a1a640bf854114c6079440580c50b8e5cb44b485f9181e1b841b0895907ea0f2c1e685bb1395012e000807b00ee095c156869900325cdc6cb82f908ba011c05b940f167207b40f581df0096610c16283d7139501a617780638002032cb2a827c80a7632c0298001019659541774059807e00648c74053b19609f2027c047055a1a6412b8513289e610a025c20510ea635cb96404384ae0ab434c972704c60552020c313264d00be77180198032006c0008041033e5954c458019005e07a4020c019008200049c88611008e115c09a844d005e008c055804300e2123492f96fd0bee02a4078863d0b96029405e80a300b1010e01798a0808300bc01f86c7226100de09f94451d2900ce0eb8104805f0004643819e803f102c3de85af0de1006601f801925763bc200cc00103064aec01f8ef10066007c01792310066007c00c8147005f012c00040198002531401780190066007c92180f723da0002017c001005e3c4c000802f0066007c01b8ebd2a1219d201bc019000200bc01981d7003e00dca8481f70002115c24591730bc22f0426095090156011c09a81412c261adc79085052bb24efcbdb8151046a230476e40378002075c7918e750d6e11b479480092e8213a45ff4019803200ce0008457008e04d4011928d0cf6510c9e3943d06224e44a5c92570de610e200fc01f0d6200048f68075005f115c92f80dd2df9007e00080470d8e19b400c8803021100660008457008e113427b93910156095c03480190b8617bcba3861704220c1408880c7119211ecbc6401988ae011c22684f1026a10e416c8219018e045a00ac84d1e15004eb99817305e2081c10f82188003000400986c7002a02fc0208015802a007c24680190002004c6c4988a803f3c4400cc0150916006c00080131b12025200ac0012356006c00080b10025004606892248003013c36380010022300c00f40118022391c0298001005e013c03680370936004420c801500c612ac46688cb115a530400c86bf0066381a00cc04f006e126c008802f002a018c25588cd115a53044658001003201b420c861f00d600ce03e86572b3e033c281982d1bbe058c0744015800200bc027806d006e126c008818f0956233445694c1002a1afcc588de0802b00dc24d802f0022063c25588cd115a530401f8033000201b400c80ab00e2187c035893b0a6e37440b18d3d002a3762019c00100da006401780ab006e00440198043084a30d47059787127629844668df71bca22b40b18099259a11dc29b98e92ec6511409b80e1327d01b600f80538d8e013a017c04f0d8e00ba027c04f00220722027c0110066392a01bc0430022013c01b801100320004017801f00a637149ef92a1009201dc0b1984d037d014e01b801f005e000400c80110066010c20c8e591c16397c24b98b11806379436d865730c100de000801f18060044000801f007e00bc21280371b8638cc0cc8669316237ac46f8dd8806f004400c80330002007c01f80372e9a00446e240379c72373c0268199011262c46018df7030e37949fe86da8023010c008805300da00dc03992c100561b1c157828926cd00de0298043002201b403c8037138e5c5436382e7019243ec90e893b213901e6008804300e71b1c788406d8022010c01b80110d8e010c01f91db00221b34021922b008600cc00880532462182c634802b138e10ac2e7849b0d9e48cc3de85af292a49fc4cc818700ba2ef43a196ca80a700443638052806f0ab4367803680a7010c029801080d7381c29b8dd280671ac402180331c91018e05c88891c99014e1568b26809f0ab409640418082072a021d2c70036010472586bd003d01060198062806b006c8ee40338d7a0042017c0012e6e007a003c34f0312049441c95e5000e0014a20827a800300bc0004025869e062402940018022391c00f8033004a00640088013083200fc01a804100862224027800100da013c00d806b11122984b689407034901b600d84250b4500060e48601003601ac24d815108320004b688187140a2332035d2b31b91013e00d8dbb1c12) (q (ReplayFast.packedGroup 6 0x2c142803d09421b0432b94b7058201b441c82370eea244c43b88970cfa56541ca85cf03b5002e00b8021013a053412f809d050a00b414494b71072017c43b88ad2b26002c0ff8019099204042164021802e00f425082df00421b049d48037008a142c036403784be0a2414094b7107221dc456959303fe084c2e7842d0031008603e85211a7a058c23c8c47006e058c3608281252a01b41a584c9029e04ec05e80210142025a01bc60704be02d40c3887d107221dc0d781b50a4200f4250865705120a044838087069607fc09d97610426028418e85ed28122bfa01ac50b0312349a017c053005e00d4042803680a700ec02980730cae51c2001c08100060182003c6c10071000e0088c03013a000c00b8033029a0a14250806915ce1944003809b0d8a02e401f4069802e01ac07d8bcf0b3200fa021c0c300220184027802d0002010c22e80692e6e01ba021c019011201dc09f8257055a1b7c1648299008602fc00a959100d5013e02780252caa020401c86c1002d013e06280250a5259540238257009e005404084df007201840338011029e174c01684c900e201d4216940f013622c407986d310920274c6680910eea0a0c2e38c0f1791031600c80c3b1960042060c4df08ce007c3d2800117ed02de0a48b328053300c014403b8d8a00ea027c047016e095c90b804e817f097c03d82cf059211dc23c89b1052a525c551833f0f7a641c3948644810b0a240c884a50a0a0214a3b8838817b058c59940b98b563304a47404b8a425d8cc81804b1a3a251a058d5d710725792057d737013902b618280da81570c4c18740a9ab5220e2003c143000d00060008b84814b000405640a38002226204fc0011a99027600091788137000484540958002351a047c0011ab902360008d5a811700046a7408980023522040c00123e901ce000913e80db00048fe406b800247c2033c001232d01960008d2e80c7000464640618002405a02cc00123ed014e0009140808b00048484041800243aa01fc00123f100e600091f2806f00048e640358002472a019c001239100be000912e804f000469d4025800238ea00ec0011f35006600091ee802f000489e4015800243a2008c0011dfd000e0008eff21ca43a2000c0030002007404580170002000c008918d00061af45db800080230054000800303ae006439d4003800600449638e6c803b00bc00e802f004a000c00d800103ae1b348a84025805e00440308002802b4b1c001401180064b1c001801b1e261af40128015000600cc2f5800104be0864a878027038e00440958339018604440728bfe8023000ca8780350022009c01f81c72266019445f8820806b000c01985eb0002097c10c80110c3e00fc41e812b2c865c42012c6bd00060054a878c032b1a04fc012403380220462012c011004e4474012905c802b3b24008c027005e000c2f596252e22000412b9601054631bcbe292c7038e005401999150196116409580112cb2030c01b97d916c500ce00197110002095c63797c5038e01f400d9325058e0104c97811102560222017c003258e65b2013c001004e000c9638eb500064b1c000801b0f16095cafa81c2804f008c3218002803b009c0014017807e00d400140118002116402380030cda31a49bd9529139d000e00880030d7a005c09880008023005cc458003802e453c000801700aa2c8c01780010006005c01f80390066187c008893b00a600748098c63211100ce01c802f0002095c0018017003200cc022893b00b2004c3698fcc80b33a3c754804b82be63a2022cf1b002640c2019c0010096011c0018017230201140a8978711a621b402c940f01e600ca02cc017230200e4017805300d6318c8144045802e460401c8003005e3c6c8188077027e057403590a7004a23f4022404b8006071c00080170032083422e806e8073005cc658f10805f000c017801714c265a47884033838e00040178c21002e03bc20f81d4802347843bd923c8007005c00180532e6e43ea001c039002e014c87d80172302365c041800100f6124403b813f005e005c02a82e700960044019805907823f34001903880b3297c44d85050dd9012e00080670095014e00b8f108073005c0008023219100ce00b90fb1e22439490e402f802e00648d5401780a6073c017801700021dec0194017800200e4017877b00a6016400b82610b2e0644000807b0922075c2da8a6b00c606f200bc039000201dc01797371b2e005c039949680b3014c0178039000201ec248877b00b2098401f91df00c624ec843406380f61244631808c80b3014c0178039000201ec24882652e6e57d48be85df0f4a16cc141943517a100e6031802f80a600bc17781cf0002308403686bf00ee01ec24892230072020404783b500b262c46319187127641ba02cc03900ee023c1da807b0922488c0408fff00b20252047d223000201ec24880390102165c02a808f0da606f404a81d106f23d6a04ac59700f612440c895a2811f01ec2489589230d020604780948073488c24b800100f6124403b813f083201541b2809b0072318c04085410b9e20b40e8989b1eb5026e069921a812b4344c588fde811f440c8688f6d0b1e0d44369904c80733f7c8178c971e86326401c4081a8324132036c00100aa4394b9b806d092e1afc03b80831b2e04fc040918702c2) (ReplayFast.packedGroup 5 0x5c00186b30101003600694888007000c02c4013803a016400980210102632c6d340218026123c03d8010802700840eb802500b20064011801500b600cc00f80811b4e01dc95d807b2c9224a40338477050e061c01580133162058c0308001014a110c04d4013830e04fc00a8019013a12bc14180131a22029c04d402380b20044963973701020274141801927ce026c011809d034e05b4c58806109be000405b4023a7ce026c0078275094600ccb86806a8043007c04080170d66016200fd2c70021004e08780a5000208aa001c00300174aec008400380ce000c003c01b0101000e016800b000e0ab40118025133600e4001801100261b1401f9499259d004e156866d0075001e00580030022005400380251336008401c800325820064016865705120a04362803f29325d64966809b027e007a003c02d2caa001a005c0030016365c008400b8dbe004400b800b013600540178025006202243368419005a000c03e86572c7601ac0148037007a00e494f85d3116622ac1c9882324e6004a01ec7bd0c1602acace96372fda120414a98f904a206ec2038745282e162c324871900b900de00a8019028a062401f85bb01fa35c402888e7013a49dc939817300fe58341358b348017000c04492c10032057404c8015005e00943368657001601ac2909611019a3444a2292b727f2012c001815d005a02249608099005e005401280190cae002c0359611019a4b342608187005600c421488ab24ee4e5c143807e80171294ad5800a805f00b400180472caa318c9608019316202743ba80710cda01dc12b854103ca171c1418c0f153d00b6008802d1b2e000a016c0110066005401e84a1003602040338419000600a400c8c630136195c0584029a582000a010c01500d64b040428018803f142c0c480a92d6d004e11b854b00260272005c41928b5000e00d806701020184010800b00060154008803913364a7c00b88b5106a652c00a98cb00325cdc060801f0edd0086010800b000600ac20c8031005a004400b80290032000421488b3115622c445a8823109220d4b518237005e026c0498149103a02cc0ff82e3042100be0ab8bdb0696241a014c095005100b602a8017002a043c05182811449008601082ad0dbe002c001802d002202ec04d8a5f15c63902016c4c90a52015400a84df021e028c517402180320ab436f800b004200a400840218006004400a84912a4a562c04d400b80c201ac00580c30022006406980ae801701ac0618003094a00ac20c89950082141426d94c080070094033804f00860044001808100c2013c00580230029002e0178033002e008404e814d07c2))) (q (ReplayFast.packedGroup 3 0x160008003000a0ab436f86d88013000cc268008800b000c002805b13c20232004d93f059d001e00180012baa001cafd8049009a06a43c893b70b5e577a003c03f000e1b1400b4005b06a009a000c0010025000e00e800180220004c658018800300440048003094e0004b9b809d001e0004041809a8003005400080050006129c96392bb0102194c00680350135003620c8066800b001403040018da6027400285292576137c00092c701020a0c54a4005804201e400281510029001600a80090eea0d945368003000a026a004d2c7010100160028009094e0034002c50b0ca6129c05886eb000a2184c8e4021a58e) (q (ReplayFast.packedGroup 1 0x1cc65807725765cdc6cb813f001a00240478063011601943bb809e8013000c056984d29660c1c2028008801b000c056984d081609dcafa82552965) (ReplayFast.packedGroup 0 0x580010036019c0018057003e0ab436f8011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39937 : (runProg 6 (evenMask 217) (s39937,get4 s39937 0) p39937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h44 h56 h66 h72 h82 h85 h86 h103 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s39937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3294,(R Z7249 u104 104),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4550,(R Z7806 u104 104),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1647,(R Z5776 u36 36),Z1647,Z1647⟩,⟨Z2616,(R (R Z6786 u44 44) u108 108),Z2616,Z2616⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3545,Z7361,(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1099 21),(R (R Z4793 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1901 101),Z6170,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2796,(R Z6906 u6 6),Z2796,Z2796⟩⟩,⟨⟨Z593,Z3763,Z7474,Z593⟩,⟨(R u91 Z1378 91),Z4910,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2222,Z6474,Z2222,Z2222⟩,⟨(R u57 Z2949 57),(R (R Z7010 u6 6) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z721,(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R Z7715 u44 44) u108 108),Z721⟩,⟨Z1514,Z5180,Z1514,Z1514⟩,⟨Z2427,Z6678,Z2427,Z2427⟩,⟨Z3186,Z7118,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,(R Z7271 u104 104),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),(R (R Z4733 u8 8) u72 72),(R (R Z7822 u44 44) u108 108),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5994,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2648 56),Z6836,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3614,(R (R Z7382 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R Z1195 u85 85),(R (R (R Z4812 u8 8) u72 72) u86 86),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1971 37),Z6223,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2850,(R (R (R Z6925 u6 6) u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R Z639 u5 5),Z3833,(R Z7644 u104 104),(R Z639 u5 5)⟩,⟨(R u27 Z1395 27),Z5082,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),Z6510,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2981 121),(R Z7027 u6 6),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z754,Z4054,(R Z7746 u104 104),Z754⟩,⟨Z1536,(R Z5376 u36 36),Z1536,Z1536⟩,⟨Z2455,(R Z6719 u6 6),Z2455,Z2455⟩,⟨Z3206,(R (R Z7153 u44 44) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3390,Z7289,(R u65 Z115 65)⟩,⟨(R Z1012 u18 18),(R (R Z4754 u8 8) u72 72),Z7839,(R Z1012 u18 18)⟩,⟨(R Z1787 u36 36),(R Z6053 u6 6),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2688,(R Z6859 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z495,Z3663,(R (R Z7427 u44 44) u108 108),Z495⟩,⟨(R Z1222 u8 8),(R (R Z4846 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2117,(R (R Z6266 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u56 Z2872 56),(R Z6945 u6 6),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z672,Z3875,(R Z7662 u104 104),Z672⟩,⟨(R u91 Z1427 91),Z5104,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2362,Z6582,Z2362,Z2362⟩,⟨(R Z3077 u44 44),Z7048,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z774,Z4154,Z7764,Z774⟩,⟨(R u27 Z1570 27),(R Z5462 u86 86),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2493 57),Z6738,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3247,Z7176,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z175,Z3449,Z7338,Z175⟩,⟨Z1032,(R (R Z4771 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1867 u104 104),(R Z6084 u6 6),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u101 Z2729 101),Z6882,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3721,Z7451,(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4869 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2166 u108 108),Z6325,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z6993 u6 6) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z704,(R (R Z3982 u8 8) u72 72),Z7680,Z704⟩,⟨(R Z1498 u85 85),Z5146,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2388,(R (R Z6633 u44 44) u108 108),Z2388,Z2388⟩,⟨(R u121 Z3142 121),Z7067,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z806,Z4292,Z7784,Z806⟩,⟨Z1620,(R Z5615 u36 36),Z1620,Z1620⟩,⟨Z2573,Z6760,Z2573,Z2573⟩,⟨Z3271,Z7199,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3302,Z7253,(R u1 Z11 1)⟩,⟨(R u82 Z911 82),Z4616,(R Z7810 u104 104),(R u82 Z911 82)⟩,⟨Z1651,Z5850,Z1651,Z1651⟩,⟨Z2623,Z6790,Z2623,Z2623⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3572,Z7367,(R (R Z348 u72 72) u103 103)⟩,⟨(R u21 Z1151 21),(R (R Z4798 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1936 101),Z6194,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2803 u86 86) u120 120),(R (R (R Z6910 u6 6) u44 44) u108 108),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨Z605,Z3783,Z7478,Z605⟩,⟨(R u91 Z1382 91),Z4988,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2284 37),Z6483,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2953 57),(R (R Z7015 u6 6) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z726,(R (R Z4022 u8 8) u72 72),Z7720,Z726⟩,⟨Z1518,Z5191,Z1518,Z1518⟩,⟨(R Z2433 u103 103),Z6688,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3193,(R Z7129 u104 104),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R (R Z7275 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u91 Z971 91),(R (R Z4739 u8 8) u72 72),(R (R Z7826 u44 44) u108 108),(R u91 Z971 91)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6010,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 Z2654 56),(R (R Z6841 u44 44) u108 108),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z475,Z3620,Z7386,Z475⟩,⟨Z1199,(R (R Z4823 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u56 Z2019 56),Z6227,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6929 u6 6),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z645,Z3854,Z7648,Z645⟩,⟨(R u27 Z1399 27),(R Z5088 u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,Z6526,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7031 u6 6),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z759,Z4115,(R (R Z7750 u44 44) u108 108),Z759⟩,⟨Z1545,Z5401,Z1545,Z1545⟩,⟨(R Z2461 u44 44),(R (R (R Z6724 u6 6) u44 44) u108 108),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3210,(R (R Z7157 u44 44) u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,Z7296,(R u65 Z125 65)⟩,⟨(R u82 Z1016 82),(R (R (R Z4758 u8 8) u36 36) u72 72),Z7843,(R u82 Z1016 82)⟩,⟨Z1811,(R Z6064 u6 6),Z1811,Z1811⟩,⟨(R Z2695 u120 120),(R (R Z6866 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z504,Z3670,Z7431,Z504⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R Z4851 u8 8) u72 72),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨Z2135,Z6276,Z2135,Z2135⟩,⟨(R u56 Z2876 56),(R (R (R Z6975 u6 6) u44 44) u108 108),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z678,Z3880,(R (R Z7667 u44 44) u108 108),Z678⟩,⟨Z1446,Z5115,Z1446,Z1446⟩,⟨Z2371,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2371,Z2371⟩,⟨Z3100,Z7052,Z3100,Z3100⟩⟩,⟨⟨Z783,Z4164,(R (R (R Z7769 u44 44) u104 104) u108 108),Z783⟩,⟨(R u91 Z1584 91),(R Z5479 u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),Z6743,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3258,(R (R Z7181 u44 44) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3470,Z7343,(R (R Z189 u66 66) u72 72)⟩,⟨Z1040,(R (R Z4776 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1879 37),(R Z6090 u6 6),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),(R Z6890 u6 6),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3743,(R (R (R Z7461 u44 44) u104 104) u108 108),(R u91 Z554 91)⟩,⟨(R Z1331 u18 18),(R (R Z4883 u8 8) u72 72),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2170,Z6333,Z2170,Z2170⟩,⟨(R u121 Z2935 121),(R Z6997 u6 6),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z709,(R (R Z3988 u8 8) u72 72),Z7688,Z709⟩,⟨Z1502,(R Z5154 u36 36),Z1502,Z1502⟩,⟨Z2398,(R (R Z6640 u44 44) u108 108),Z2398,Z2398⟩,⟨(R u121 Z3150 121),(R (R Z7075 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z813,Z4312,Z7793,Z813⟩,⟨Z1628,Z5677,Z1628,Z1628⟩,⟨Z2579,Z6768,Z2579,Z2579⟩,⟨(R u56 Z3275 56),Z7229,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3311 u120 120),(R (R Z7258 u44 44) u108 108),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R u82 (R Z930 u66 66) 82) u86 86),Z4676,(R Z7814 u104 104),(R (R u82 (R Z930 u66 66) 82) u86 86)⟩,⟨Z1655,(R Z5954 u6 6),Z1655,Z1655⟩,⟨Z2632,(R (R Z6822 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨Z406,Z3589,(R Z7373 u104 104),Z406⟩,⟨(R u21 Z1164 21),(R (R (R Z4802 u8 8) u72 72) u86 86),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1940 101),(R (R Z6207 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2808 56),(R Z6915 u6 6),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R Z614 u108 108),Z3789,Z7482,(R Z614 u108 108)⟩,⟨(R u91 Z1387 91),Z5066,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),Z6492,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2973 121),(R (R (R Z7019 u6 6) u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z733,(R (R Z4032 u8 8) u72 72),Z7737,Z733⟩,⟨Z1524,(R Z5214 u86 86),Z1524,Z1524⟩,⟨Z2438,Z6702,Z2438,Z2438⟩,⟨Z3197,Z7133,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,Z7280,(R u1 Z89 1)⟩,⟨(R u91 Z980 91),(R (R Z4744 u8 8) u72 72),(R (R Z7830 u44 44) u108 108),(R u91 Z980 91)⟩,⟨Z1752,Z6022,Z1752,Z1752⟩,⟨Z2662,(R (R Z6849 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z483,Z3637,Z7390,Z483⟩,⟨Z1203,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1203,Z1203⟩,⟨(R u57 Z2074 57),Z6248,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u56 Z2862 56),(R Z6935 u6 6),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z656,Z3861,(R (R Z7653 u44 44) u108 108),Z656⟩,⟨(R u27 Z1403 27),(R (R Z5092 u36 36) u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,(R (R Z6542 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7035 u6 6),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z764,Z4128,Z7755,Z764⟩,⟨(R Z1551 u86 86),Z5409,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2477,(R Z6728 u6 6),Z2477,Z2477⟩,⟨Z3233,Z7162,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3436,Z7303,(R u65 Z130 65)⟩,⟨Z1022,(R (R Z4762 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1815,(R Z6068 u6 6),Z1815,Z1815⟩,⟨Z2700,Z6871,Z2700,Z2700⟩⟩,⟨⟨(R Z510 u66 66),Z3692,Z7440,(R Z510 u66 66)⟩,⟨Z1254,(R (R Z4858 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2150,Z6284,Z2150,Z2150⟩,⟨(R u56 Z2881 56),(R Z6979 u6 6),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z687,Z3884,(R (R Z7671 u44 44) u108 108),Z687⟩,⟨Z1470,Z5127,Z1470,Z1470⟩,⟨Z2377,(R Z6614 u104 104),Z2377,Z2377⟩,⟨Z3105,Z7058,Z3105,Z3105⟩⟩,⟨⟨Z796,Z4182,(R Z7773 u104 104),Z796⟩,⟨(R u91 Z1591 91),(R Z5492 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2547,Z6748,Z2547,Z2547⟩,⟨Z3263,Z7187,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3509,Z7353,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1051 21),(R (R Z4783 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1885 37),(R Z6096 u6 6),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2755 56),(R Z6896 u6 6),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z560,Z3749,(R Z7465 u104 104),Z560⟩,⟨(R u82 Z1350 82),(R (R Z4888 u8 8) u72 72),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2207,Z6345,Z2207,Z2207⟩,⟨(R u121 Z2941 121),(R (R (R Z7002 u6 6) u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z713,(R (R Z3994 u8 8) u72 72),Z7695,Z713⟩,⟨Z1506,Z5163,Z1506,Z1506⟩,⟨Z2406,(R (R Z6648 u44 44) u108 108),Z2406,Z2406⟩,⟨Z3173,Z7081,Z3173,Z3173⟩⟩,⟨⟨Z822,Z4414,(R (R (R Z7798 u44 44) u104 104) u108 108),Z822⟩,⟨Z1635,Z5737,Z1635,Z1635⟩,⟨Z2584,Z6774,Z2584,Z2584⟩,⟨(R u56 Z3279 56),Z7233,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3315 u120 120),(R Z7266 u104 104),(R u65 Z27 65)⟩,⟨(R (R u82 (R Z935 u66 66) 82) u86 86),Z4724,(R (R Z7818 u44 44) u108 108),(R (R u82 (R Z935 u66 66) 82) u86 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5972,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2644,Z6829,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z437 65),Z3602,(R (R Z7378 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1183,(R (R (R Z4806 u8 8) u72 72) u86 86),Z1183,Z1183⟩,⟨(R u37 Z1961 37),Z6219,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2815 56),(R Z6921 u6 6),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z618,Z3823,Z7486,Z618⟩,⟨(R u91 Z1391 91),Z5076,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2310 101),(R (R Z6505 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2977 121),(R Z7023 u6 6),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z750,(R (R Z4044 u8 8) u72 72),(R Z7742 u104 104),Z750⟩,⟨Z1529,Z5261,Z1529,Z1529⟩,⟨Z2445,(R Z6713 u6 6),Z2445,Z2445⟩,⟨Z3201,Z7139,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3384,Z7284,(R u1 Z99 1)⟩,⟨Z995,(R (R Z4750 u8 8) u72 72),Z7835,Z995⟩,⟨(R Z1762 u66 66),(R Z6036 u6 6),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2681,Z6854,Z2681,Z2681⟩⟩,⟨⟨Z488,Z3644,Z7394,Z488⟩,⟨Z1212,(R (R (R Z4839 u8 8) u36 36) u72 72),Z1212,Z1212⟩,⟨(R u121 Z2102 121),Z6258,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2867 56),(R Z6941 u6 6),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z668,Z3866,Z7657,Z668⟩,⟨(R u91 Z1423 91),(R Z5099 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2353 u38 38),Z6560,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3073 u44 44),Z7042,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z770,Z4144,Z7759,Z770⟩,⟨(R u27 Z1559 27),(R Z5432 u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6732,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3240,Z7168,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3443,Z7334,(R (R Z164 u8 8) u36 36)⟩,⟨(R u82 Z1028 82),(R (R Z4767 u8 8) u72 72),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1854,(R (R (R Z6075 u6 6) u44 44) u108 108),Z1854,Z1854⟩,⟨(R u37 Z2712 37),Z6876,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3712,(R (R Z7446 u44 44) u108 108),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2162,(R Z6320 u104 104),Z2162,Z2162⟩,⟨(R u57 Z2923 57),(R (R (R Z6985 u6 6) u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z700,(R (R Z3975 u8 8) u72 72),Z7675,Z700⟩,⟨Z1489,Z5132,Z1489,Z1489⟩,⟨Z2381,(R Z6622 u104 104),Z2381,Z2381⟩,⟨(R u121 Z3132 121),Z7063,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4210,(R (R Z7778 u44 44) u108 108),(R Z801 u8 8)⟩,⟨(R u91 Z1598 91),Z5596,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2564 u18 18),Z6755,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3267,(R (R Z7195 u44 44) u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3521,Z7357,(R (R Z295 u66 66) u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4787 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z6107,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2768 56),(R Z6900 u6 6),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z588 u44 44),Z3757,(R (R Z7470 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u27 Z1363 27),(R (R Z4895 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2217 u108 108),(R (R Z6466 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2945 121),(R Z7006 u6 6),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z717,(R (R Z4002 u8 8) u72 72),(R (R (R Z7705 u44 44) u104 104) u108 108),Z717⟩,⟨Z1510,Z5175,Z1510,Z1510⟩,⟨Z2415,Z6660,Z2415,Z2415⟩,⟨Z3180,Z7113,Z3180,Z3180⟩⟩,⟨⟨(R Z827 u72 72),Z4512,(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z827 u72 72)⟩,⟨Z1643,(R Z5771 u36 36),Z1643,Z1643⟩,⟨Z2588,Z6782,Z2588,Z2588⟩,⟨Z3283,Z7238,Z3283,Z3283⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3296,(R (R Z7250 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4568 u36 36),(R Z7807 u104 104),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1648,(R Z5780 u36 36),Z1648,Z1648⟩,⟨Z2618,Z6787,Z2618,Z2618⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3564,(R Z7362 u104 104),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1104 21),(R (R Z4794 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1902 101),Z6176,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2800 u120 120),(R Z6907 u6 6),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z596,Z3776,Z7475,Z596⟩,⟨(R u91 Z1379 91),(R Z4954 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2276,Z6476,Z2276,Z2276⟩,⟨(R u57 Z2950 57),(R (R Z7011 u6 6) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z722,(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R Z7716 u44 44) u108 108),Z722⟩,⟨Z1515,Z5181,Z1515,Z1515⟩,⟨(R Z2429 u103 103),Z6680,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3187,(R (R Z7121 u44 44) u108 108),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,(R (R Z7272 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),(R (R Z4734 u8 8) u72 72),(R (R Z7823 u44 44) u108 108),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6002 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2649,Z6837,Z2649,Z2649⟩⟩,⟨⟨Z455,Z3616,Z7383,Z455⟩,⟨(R Z1196 u85 85),(R (R Z4814 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1972 37),Z6224,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z6926 u6 6),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R Z640 u5 5),Z3835,(R (R Z7645 u44 44) u108 108),(R Z640 u5 5)⟩,⟨(R u27 Z1396 27),Z5083,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),Z6514,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2982 121),(R Z7028 u6 6),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z755,Z4078,(R Z7747 u104 104),Z755⟩,⟨Z1538,(R Z5377 u36 36),Z1538,Z1538⟩,⟨(R Z2456 u44 44),(R Z6720 u6 6),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3207,(R (R Z7154 u44 44) u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3401,Z7290,(R u65 Z116 65)⟩,⟨(R Z1013 u18 18),(R (R Z4755 u8 8) u72 72),Z7840,(R Z1013 u18 18)⟩,⟨(R Z1788 u36 36),(R Z6055 u6 6),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2689,(R Z6860 u104 104),Z2689,Z2689⟩⟩,⟨⟨Z497,Z3665,Z7428,Z497⟩,⟨Z1232,(R (R Z4847 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2122,(R (R Z6267 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u56 Z2873 56),(R Z6972 u6 6),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z674,Z3876,(R Z7663 u104 104),Z674⟩,⟨(R u91 Z1428 91),(R Z5105 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2366,Z6590,Z2366,Z2366⟩,⟨Z3089,Z7049,Z3089,Z3089⟩⟩,⟨⟨Z775,Z4156,Z7765,Z775⟩,⟨(R u27 Z1571 27),(R Z5463 u86 86),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),Z6739,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3251,Z7177,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z176,Z3463,Z7339,Z176⟩,⟨Z1033,(R (R Z4772 u8 8) u72 72),Z1033,Z1033⟩,⟨(R Z1868 u108 108),(R Z6086 u6 6),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u101 Z2732 101),(R Z6885 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3722,Z7452,(R u91 Z546 91)⟩,⟨Z1307,(R (R Z4874 u8 8) u72 72),Z1307,Z1307⟩,⟨(R Z2167 u108 108),Z6327,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2932 121),(R (R (R Z6994 u6 6) u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z705,(R (R Z3983 u8 8) u72 72),Z7682,Z705⟩,⟨(R Z1499 u85 85),(R Z5150 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2389,(R (R Z6634 u44 44) u108 108),Z2389,Z2389⟩,⟨(R u121 Z3143 121),Z7070,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z807,Z4296,Z7788,Z807⟩,⟨Z1621,(R Z5616 u36 36),Z1621,Z1621⟩,⟨(R u82 Z2574 82),Z6761,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨(R u56 Z3272 56),Z7200,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3303,Z7254,(R u1 Z15 1)⟩,⟨(R u82 Z913 82),Z4642,(R Z7811 u104 104),(R u82 Z913 82)⟩,⟨Z1652,Z5851,Z1652,Z1652⟩,⟨Z2626,Z6791,Z2626,Z2626⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3574,(R (R (R Z7370 u44 44) u104 104) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R u21 Z1152 21),(R (R (R Z4799 u8 8) u72 72) u86 86),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1937 101),Z6198,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2804 u86 86),(R Z6911 u6 6),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z608,Z3784,Z7479,Z608⟩,⟨(R u91 Z1383 91),(R Z4992 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),Z6484,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2954 57),(R (R (R Z7016 u6 6) u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z728,(R (R Z4024 u8 8) u72 72),Z7721,Z728⟩,⟨Z1519,Z5192,Z1519,Z1519⟩,⟨(R Z2434 u103 103),Z6694,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3194,(R (R Z7130 u44 44) u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3341,(R (R Z7276 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u91 Z973 91),(R (R Z4740 u8 8) u72 72),(R (R Z7827 u44 44) u108 108),(R u91 Z973 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6018,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2656,Z6844,Z2656,Z2656⟩⟩,⟨⟨Z480,Z3632,Z7387,Z480⟩,⟨(R Z1200 u85 85),(R (R Z4824 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6232,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2858 u103 103),(R Z6930 u6 6),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z647,Z3858,Z7649,Z647⟩,⟨(R u27 Z1400 27),(R Z5089 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2330,Z6536,Z2330,Z2330⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7032 u6 6),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z760,Z4122,(R (R Z7751 u44 44) u108 108),Z760⟩,⟨(R Z1547 u86 86),Z5402,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2464,(R Z6725 u6 6),Z2464,Z2464⟩,⟨Z3211,Z7159,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3420,(R Z7299 u104 104),(R u65 Z126 65)⟩,⟨(R u82 Z1018 82),(R (R Z4759 u8 8) u72 72),Z7844,(R u82 Z1018 82)⟩,⟨(R Z1812 u103 103),(R Z6065 u6 6),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2696 u120 120),(R (R Z6867 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z506 u66 66),Z3689,Z7434,(R Z506 u66 66)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R Z4852 u8 8) u72 72),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z2137,Z6277,Z2137,Z2137⟩,⟨(R u56 Z2877 56),(R Z6976 u6 6),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z681,Z3881,(R (R Z7668 u44 44) u108 108),Z681⟩,⟨Z1447,Z5116,Z1447,Z1447⟩,⟨Z2374,(R Z6606 u104 104),Z2374,Z2374⟩,⟨(R Z3101 u108 108),Z7053,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z784,Z4172,(R Z7770 u104 104),Z784⟩,⟨(R u91 Z1585 91),(R Z5481 u86 86),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),Z6744,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3259,Z7184,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3472,(R (R Z7346 u44 44) u108 108),(R (R Z190 u66 66) u72 72)⟩,⟨(R u21 Z1044 21),(R (R Z4777 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1880 37),(R Z6091 u6 6),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2748 u85 85),(R Z6891 u6 6),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z555 91),Z3745,(R Z7462 u104 104),(R u91 Z555 91)⟩,⟨(R u82 Z1344 82),(R (R Z4884 u8 8) u72 72),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2193 u44 44),Z6335,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2937 121),(R Z6998 u6 6),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z710,(R (R (R Z3990 u8 8) u72 72) u86 86),(R (R Z7690 u44 44) u108 108),Z710⟩,⟨Z1503,(R Z5155 u36 36),Z1503,Z1503⟩,⟨Z2401,(R (R Z6642 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3155,Z7077,Z3155,Z3155⟩⟩,⟨⟨Z815,(R Z4342 u86 86),Z7794,Z815⟩,⟨Z1629,Z5732,Z1629,Z1629⟩,⟨(R u82 Z2580 82),Z6770,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3276,(R Z7230 u104 104),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3312 u120 120),Z7262,(R u65 Z24 65)⟩,⟨(R (R u82 (R Z932 u66 66) 82) u86 86),Z4684,(R Z7815 u104 104),(R (R u82 (R Z932 u66 66) 82) u86 86)⟩,⟨Z1656,(R Z5956 u6 6),Z1656,Z1656⟩,⟨Z2639,Z6823,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z411 1),Z3596,(R Z7374 u104 104),(R u1 Z411 1)⟩,⟨Z1180,(R (R (R (R Z4803 u8 8) u36 36) u72 72) u86 86),Z1180,Z1180⟩,⟨(R u101 Z1941 101),Z6210,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2810 56),(R Z6916 u6 6),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R Z615 u108 108),Z3811,Z7483,(R Z615 u108 108)⟩,⟨(R u91 Z1388 91),Z5072,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2296 37),Z6494,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2974 121),(R (R (R Z7020 u6 6) u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z739,(R (R Z4038 u8 8) u72 72),Z7738,Z739⟩,⟨Z1525,(R Z5215 u86 86),Z1525,Z1525⟩,⟨Z2439,Z6704,Z2439,Z2439⟩,⟨Z3198,Z7134,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3355,Z7281,(R u1 Z90 1)⟩,⟨(R u91 Z982 91),(R (R Z4745 u8 8) u72 72),(R (R Z7831 u44 44) u108 108),(R u91 Z982 91)⟩,⟨Z1755,Z6023,Z1755,Z1755⟩,⟨(R u56 Z2665 56),Z6850,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z484,Z3639,Z7391,Z484⟩,⟨(R u56 Z1205 56),(R (R Z4831 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u121 Z2093 121),Z6250,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2863 56),(R (R Z6938 u6 6) u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z660,Z3862,Z7654,Z660⟩,⟨(R u27 Z1404 27),(R Z5093 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,(R (R Z6544 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7036 u6 6),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z765,(R Z4130 u86 86),Z7756,Z765⟩,⟨(R Z1552 u86 86),Z5415,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6729 u6 6),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3234,Z7164,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z139,Z3437,Z7304,Z139⟩,⟨Z1025,(R (R Z4763 u8 8) u72 72),Z1025,Z1025⟩,⟨(R Z1817 u103 103),(R (R Z6072 u6 6) u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u37 Z2703 37),Z6872,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z511 u66 66),Z3696,Z7441,(R Z511 u66 66)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2152,Z6286,Z2152,Z2152⟩,⟨(R u57 Z2915 57),(R Z6980 u6 6),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z690,Z3885,(R (R Z7672 u44 44) u108 108),Z690⟩,⟨Z1476,(R Z5128 u36 36),Z1476,Z1476⟩,⟨Z2378,(R Z6616 u104 104),Z2378,Z2378⟩,⟨(R u57 Z3106 57),(R Z7060 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4184,(R Z7774 u104 104),(R Z798 u8 8)⟩,⟨(R u91 Z1592 91),(R Z5493 u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2553,Z6749,Z2553,Z2553⟩,⟨Z3264,Z7190,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3512,(R Z7354 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1060 21),(R (R (R Z4784 u8 8) u72 72) u86 86),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6100 u6 6),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2758,(R Z6897 u6 6),Z2758,Z2758⟩⟩,⟨⟨Z565,Z3750,(R Z7467 u104 104),Z565⟩,⟨(R u82 Z1351 82),(R (R Z4889 u8 8) u72 72),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2209,Z6347,Z2209,Z2209⟩,⟨(R u121 Z2942 121),(R Z7003 u6 6),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z714,(R (R Z3996 u8 8) u72 72),Z7696,Z714⟩,⟨Z1507,Z5165,Z1507,Z1507⟩,⟨Z2407,(R (R Z6649 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3174,Z7108,Z3174,Z3174⟩⟩,⟨⟨(R Z824 u72 72),Z4478,(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z824 u72 72)⟩,⟨Z1640,Z5750,Z1640,Z1640⟩,⟨(R u82 Z2585 82),Z6775,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3280,Z7234,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3316 u120 120),(R Z7268 u104 104),(R u65 Z28 65)⟩,⟨Z936,Z4726,(R (R Z7819 u44 44) u108 108),Z936⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5986,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2645,(R (R Z6832 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z441 65),Z3603,(R (R Z7379 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1184,(R (R (R Z4807 u8 8) u72 72) u86 86),Z1184,Z1184⟩,⟨(R u37 Z1962 37),Z6220,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2824,(R Z6922 u6 6),Z2824,Z2824⟩⟩,⟨⟨Z621,Z3828,Z7487,Z621⟩,⟨(R u91 Z1392 91),Z5077,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2311 101),(R (R Z6506 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2978 121),(R Z7024 u6 6),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z751,(R (R Z4046 u8 8) u72 72),(R Z7743 u104 104),Z751⟩,⟨Z1530,Z5282,Z1530,Z1530⟩,⟨Z2449,(R Z6714 u6 6),Z2449,Z2449⟩,⟨Z3202,(R (R (R Z7145 u44 44) u104 104) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,Z7285,(R u1 Z100 1)⟩,⟨Z1006,(R (R Z4751 u8 8) u72 72),Z7836,Z1006⟩,⟨(R Z1763 u66 66),(R Z6038 u6 6),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2682,(R (R (R Z6856 u44 44) u104 104) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z489,Z3645,Z7395,Z489⟩,⟨(R u56 Z1214 56),(R (R Z4840 u8 8) u72 72),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2106 121),(R Z6262 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2868 56),(R Z6942 u6 6),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z669,Z3868,Z7658,Z669⟩,⟨(R u91 Z1424 91),(R Z5100 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2354 u38 38),(R Z6572 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3074,Z7043,Z3074,Z3074⟩⟩,⟨⟨Z771,Z4146,Z7760,Z771⟩,⟨(R u27 Z1560 27),(R Z5441 u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6733,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3241,Z7170,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3445,(R Z7335 u104 104),(R Z165 u36 36)⟩,⟨(R u82 Z1029 82),(R (R Z4768 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1860,(R (R (R Z6076 u6 6) u44 44) u108 108),Z1860,Z1860⟩,⟨(R u37 Z2714 37),Z6878,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3716,Z7447,(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2163,(R (R Z6321 u44 44) u108 108),Z2163,Z2163⟩,⟨(R u57 Z2926 57),(R Z6986 u6 6),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z701,(R (R Z3976 u8 8) u72 72),Z7676,Z701⟩,⟨(R Z1494 u85 85),Z5135,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2382,(R Z6624 u104 104),Z2382,Z2382⟩,⟨(R u121 Z3136 121),Z7064,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4226,(R (R Z7779 u44 44) u108 108),(R Z802 u8 8)⟩,⟨Z1603,Z5606,Z1603,Z1603⟩,⟨(R Z2567 u18 18),(R Z6756 u104 104),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3268,Z7196,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),Z3522,Z7358,(R (R (R Z296 u66 66) u72 72) u86 86)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4788 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1893 101),Z6124,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2771,(R Z6901 u6 6),Z2771,Z2771⟩⟩,⟨⟨(R Z589 u44 44),Z3758,(R (R Z7471 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R u27 Z1364 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2219 u108 108),(R (R Z6468 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2946,(R Z7007 u6 6),Z2946,Z2946⟩⟩,⟨⟨Z718,(R (R Z4004 u8 8) u72 72),(R (R Z7712 u44 44) u108 108),Z718⟩,⟨Z1511,Z5176,Z1511,Z1511⟩,⟨Z2418,Z6662,Z2418,Z2418⟩,⟨Z3181,Z7114,Z3181,Z3181⟩⟩,⟨⟨(R Z828 u72 72),Z4526,(R Z7803 u104 104),(R Z828 u72 72)⟩,⟨Z1644,(R Z5772 u36 36),Z1644,Z1644⟩,⟨Z2594,Z6783,Z2594,Z2594⟩,⟨(R u56 Z3284 56),(R (R Z7241 u44 44) u108 108),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3297,Z7251,(R u1 Z9 1)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z4572 u36 36),(R Z7808 u104 104),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1649,Z5799,Z1649,Z1649⟩,⟨Z2619,Z6788,Z2619,Z2619⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3568,(R (R Z7363 u44 44) u108 108),(R (R Z324 u5 5) u8 8)⟩,⟨Z1110,(R (R Z4796 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1903 101),Z6188,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6908 u6 6),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z602,Z3778,Z7476,Z602⟩,⟨(R u91 Z1380 91),(R Z4957 u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2278 37),Z6481,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2951 57),(R (R Z7012 u6 6) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z723,(R (R Z4016 u8 8) u72 72),(R (R Z7717 u44 44) u108 108),Z723⟩,⟨Z1516,Z5184,Z1516,Z1516⟩,⟨(R Z2430 u103 103),Z6682,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3188,Z7124,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3327,(R (R Z7273 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R u91 Z967 91),(R (R (R Z4736 u8 8) u72 72) u86 86),(R (R Z7824 u44 44) u108 108),(R u91 Z967 91)⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨Z2651,Z6839,Z2651,Z2651⟩⟩,⟨⟨Z459,Z3618,Z7384,Z459⟩,⟨(R Z1197 u85 85),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1973 37),Z6225,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6927 u6 6),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z642 u5 5),Z3839,Z7646,(R Z642 u5 5)⟩,⟨(R u27 Z1397 27),Z5085,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),Z6522,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2998,(R Z7029 u6 6),Z2998,Z2998⟩⟩,⟨⟨Z757,Z4094,(R (R Z7748 u44 44) u108 108),Z757⟩,⟨Z1539,(R Z5379 u36 36),Z1539,Z1539⟩,⟨(R Z2458 u44 44),(R Z6721 u6 6),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3208,(R (R Z7155 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3413,Z7291,(R u65 Z117 65)⟩,⟨Z1014,(R (R Z4756 u8 8) u72 72),Z7841,Z1014⟩,⟨Z1799,(R Z6056 u6 6),Z1799,Z1799⟩,⟨Z2693,(R Z6862 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z498,Z3666,Z7429,Z498⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z4848 u8 8) u72 72),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2126,(R (R Z6268 u44 44) u108 108),Z2126,Z2126⟩,⟨(R u56 Z2874 56),(R Z6973 u6 6),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z675,Z3877,(R Z7664 u104 104),Z675⟩,⟨(R u91 Z1429 91),Z5109,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,Z6594,Z2367,Z2367⟩,⟨Z3096,Z7050,Z3096,Z3096⟩⟩,⟨⟨Z776,Z4160,Z7766,Z776⟩,⟨(R u27 Z1572 27),(R (R Z5466 u36 36) u86 86),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2519 121),(R (R Z6741 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3252,Z7179,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z187,Z3465,Z7340,Z187⟩,⟨Z1034,(R (R (R Z4774 u8 8) u36 36) u72 72),Z1034,Z1034⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6088 u6 6),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u101 Z2734 101),(R Z6886 u6 6),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3724,(R Z7453 u104 104),(R u91 Z548 91)⟩,⟨(R Z1329 u18 18),(R (R Z4876 u8 8) u72 72),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2168,Z6329,Z2168,Z2168⟩,⟨(R u121 Z2933 121),(R Z6995 u6 6),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z706,(R (R Z3984 u8 8) u72 72),Z7683,Z706⟩,⟨Z1500,(R Z5151 u36 36),Z1500,Z1500⟩,⟨Z2392,(R (R Z6636 u44 44) u108 108),Z2392,Z2392⟩,⟨(R u121 Z3144 121),Z7071,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z809,Z4304,Z7789,Z809⟩,⟨Z1622,Z5674,Z1622,Z1622⟩,⟨(R u82 Z2577 82),Z6762,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨(R u56 Z3273 56),Z7201,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3306,Z7255,(R u1 Z16 1)⟩,⟨(R u82 Z918 82),Z4662,(R Z7812 u104 104),(R u82 Z918 82)⟩,⟨Z1653,Z5854,Z1653,Z1653⟩,⟨Z2627,Z6792,Z2627,Z2627⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3575,(R Z7371 u104 104),(R (R Z350 u72 72) u103 103)⟩,⟨(R u21 Z1160 21),(R (R (R Z4800 u8 8) u72 72) u86 86),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1938 101),(R Z6204 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6913 u6 6),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z612,Z3786,Z7480,Z612⟩,⟨(R u91 Z1384 91),Z5011,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2287 37),Z6488,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2955 57),(R (R (R Z7017 u6 6) u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z729,(R (R Z4026 u8 8) u72 72),Z7728,Z729⟩,⟨Z1520,Z5199,Z1520,Z1520⟩,⟨Z2435,Z6696,Z2435,Z2435⟩,⟨Z3195,Z7131,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R (R Z7277 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u91 Z977 91),(R (R (R Z4741 u8 8) u36 36) u72 72),(R (R Z7828 u44 44) u108 108),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),Z6020,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2658 56),Z6845,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z481,Z3633,Z7388,Z481⟩,⟨Z1201,(R (R Z4826 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2064,Z6245,Z2064,Z2064⟩,⟨(R u56 Z2860 56),(R Z6931 u6 6),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z648,Z3859,Z7650,Z648⟩,⟨(R u27 Z1401 27),(R Z5090 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2341,(R Z6538 u104 104),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7033 u6 6),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z761,Z4124,(R (R Z7752 u44 44) u108 108),Z761⟩,⟨(R Z1548 u86 86),Z5403,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2465,(R Z6726 u6 6),Z2465,Z2465⟩,⟨Z3219,Z7160,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,(R (R Z7300 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u82 Z1019 82),(R (R Z4760 u8 8) u72 72),Z7846,(R u82 Z1019 82)⟩,⟨(R Z1813 u103 103),(R Z6066 u6 6),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2698 u120 120),Z6869,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R Z507 u66 66),Z3690,(R (R Z7437 u44 44) u108 108),(R Z507 u66 66)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4856 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2140 u44 44),Z6279,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u56 Z2878 56),(R Z6977 u6 6),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z683,Z3882,(R (R Z7669 u44 44) u108 108),Z683⟩,⟨(R u21 Z1449 21),(R Z5117 u36 36),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2375,(R Z6608 u104 104),Z2375,Z2375⟩,⟨(R Z3102 u108 108),Z7056,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z787,Z4178,(R Z7771 u104 104),Z787⟩,⟨(R u91 Z1586 91),(R Z5487 u86 86),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,Z6745,Z2537,Z2537⟩,⟨Z3260,Z7185,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3475,Z7347,(R Z191 u66 66)⟩,⟨(R u21 Z1047 21),(R (R Z4781 u8 8) u72 72),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 Z1882 37),(R Z6092 u6 6),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2753,(R (R (R Z6894 u6 6) u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z557 91),Z3746,(R Z7463 u104 104),(R u91 Z557 91)⟩,⟨(R u82 Z1347 82),(R (R Z4886 u8 8) u72 72),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R Z2194 u44 44),Z6336,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2939 121),(R Z6999 u6 6),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z711,(R (R (R Z3991 u8 8) u72 72) u86 86),Z7691,Z711⟩,⟨Z1504,(R Z5156 u36 36),Z1504,Z1504⟩,⟨Z2402,(R (R Z6644 u44 44) u108 108),Z2402,Z2402⟩,⟨Z3158,Z7078,Z3158,Z3158⟩⟩,⟨⟨Z816,(R Z4360 u86 86),Z7795,Z816⟩,⟨Z1631,Z5735,Z1631,Z1631⟩,⟨(R u82 Z2582 82),(R (R Z6772 u44 44) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3277,(R (R Z7231 u44 44) u108 108),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3313,Z7263,(R u65 Z25 65)⟩,⟨(R u82 (R Z933 u66 66) 82),Z4700,(R Z7816 u104 104),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1657,Z5959,Z1657,Z1657⟩,⟨Z2641,Z6825,Z2641,Z2641⟩⟩,⟨⟨Z429,Z3598,(R Z7376 u104 104),Z429⟩,⟨Z1181,(R (R (R Z4804 u8 8) u72 72) u86 86),Z1181,Z1181⟩,⟨(R u37 Z1959 37),Z6214,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2811 56),(R Z6917 u6 6),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R Z616 u108 108),Z3813,Z7484,(R Z616 u108 108)⟩,⟨(R u91 Z1389 91),(R Z5073 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),Z6496,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2975 121),(R (R (R Z7021 u6 6) u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z742,(R (R Z4040 u8 8) u72 72),Z7739,Z742⟩,⟨Z1526,(R Z5221 u86 86),Z1526,Z1526⟩,⟨Z2443,Z6706,Z2443,Z2443⟩,⟨Z3199,Z7135,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,Z7282,(R u1 Z91 1)⟩,⟨Z985,(R (R Z4746 u8 8) u72 72),Z7833,Z985⟩,⟨(R Z1760 u66 66),Z6024,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2676,Z6851,Z2676,Z2676⟩⟩,⟨⟨Z485,Z3641,Z7392,Z485⟩,⟨(R u56 Z1208 56),(R (R Z4836 u8 8) u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u121 Z2096 121),Z6254,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2864 56),(R (R (R Z6939 u6 6) u44 44) u108 108),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z665,Z3863,Z7655,Z665⟩,⟨(R u91 Z1421 91),(R Z5095 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),Z6548,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7037,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z766,Z4136,Z7757,Z766⟩,⟨(R u27 Z1554 27),Z5417,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6730 u6 6),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3236,Z7165,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z141,Z3439,Z7306,Z141⟩,⟨(R u82 Z1026 82),(R (R Z4765 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1847,(R (R (R Z6073 u6 6) u44 44) u108 108),Z1847,Z1847⟩,⟨(R u37 Z2708 37),Z6873,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z512,Z3707,Z7442,Z512⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2160,Z6288,Z2160,Z2160⟩,⟨(R u57 Z2916 57),(R Z6982 u6 6),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z698,(R (R Z3895 u8 8) u72 72),Z7673,Z698⟩,⟨Z1477,Z5129,Z1477,Z1477⟩,⟨Z2379,(R Z6618 u104 104),Z2379,Z2379⟩,⟨(R u57 Z3112 57),(R (R Z7061 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4186,(R Z7775 u104 104),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),(R Z5507 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2558,Z6752,Z2558,Z2558⟩,⟨Z3265,Z7191,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3517,(R (R Z7355 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4785 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1890 101),Z6105,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2764 56),(R Z6898 u6 6),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z576,Z3752,(R (R Z7468 u44 44) u108 108),Z576⟩,⟨(R u82 Z1353 82),(R (R Z4891 u8 8) u72 72),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2211,Z6453,Z2211,Z2211⟩,⟨(R u121 Z2943 121),(R Z7004 u6 6),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z715,(R (R Z3998 u8 8) u72 72),(R (R Z7698 u44 44) u108 108),Z715⟩,⟨Z1508,Z5171,Z1508,Z1508⟩,⟨Z2411,Z6654,Z2411,Z2411⟩,⟨Z3178,(R (R Z7111 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨(R Z825 u72 72),Z4480,(R (R (R Z7800 u44 44) u104 104) u108 108),(R Z825 u72 72)⟩,⟨Z1641,Z5751,Z1641,Z1641⟩,⟨(R u82 Z2586 82),Z6776,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨(R u56 Z3281 56),Z7235,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3317,(R Z7269 u104 104),(R u65 Z29 65)⟩,⟨(R u27 Z941 27),Z4728,(R (R Z7820 u44 44) u108 108),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5990,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2646,Z6833,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z443 65),Z3604,(R (R Z7380 u44 44) u108 108),(R u65 Z443 65)⟩,⟨Z1193,(R (R (R Z4810 u8 8) u72 72) u86 86),Z1193,Z1193⟩,⟨(R u37 Z1969 37),Z6221,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2845,(R Z6923 u6 6),Z2845,Z2845⟩⟩,⟨⟨Z634,Z3829,(R (R Z7636 u44 44) u108 108),Z634⟩,⟨(R u91 Z1393 91),(R Z5078 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R (R Z6507 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),(R Z7025 u6 6),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z752,(R (R Z4048 u8 8) u72 72),(R Z7744 u104 104),Z752⟩,⟨Z1532,Z5354,Z1532,Z1532⟩,⟨Z2450,(R Z6715 u6 6),Z2450,Z2450⟩,⟨Z3203,(R Z7148 u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3386,Z7287,(R u1 Z101 1)⟩,⟨Z1008,(R (R Z4752 u8 8) u72 72),Z7837,Z1008⟩,⟨Z1765,(R Z6040 u6 6),Z1765,Z1765⟩,⟨Z2683,(R Z6857 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z491,Z3651,Z7424,Z491⟩,⟨(R u56 Z1216 56),(R (R Z4842 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2109 121),(R Z6264 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2869 56),(R Z6943 u6 6),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z670,Z3873,(R (R (R Z7660 u44 44) u104 104) u108 108),Z670⟩,⟨(R u91 Z1425 91),(R Z5101 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2355 u38 38),(R (R Z6574 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3075 u44 44),(R (R Z7046 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z772,(R Z4150 u36 36),Z7761,Z772⟩,⟨(R u27 Z1565 27),(R Z5443 u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2488,Z6736,Z2488,Z2488⟩,⟨Z3245,Z7171,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3446,(R (R Z7336 u44 44) u108 108),(R (R Z166 u8 8) u36 36)⟩,⟨(R u82 Z1030 82),(R (R (R Z4769 u8 8) u72 72) u86 86),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6078 u6 6),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6879,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3718,Z7449,(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2164 u108 108),(R (R Z6322 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2929 57),(R Z6988 u6 6),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z702,(R (R Z3978 u8 8) u72 72),Z7678,Z702⟩,⟨(R Z1495 u85 85),Z5136,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2383,(R Z6628 u104 104),Z2383,Z2383⟩,⟨(R u121 Z3137 121),Z7065,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4246,(R (R Z7780 u44 44) u108 108),(R Z803 u8 8)⟩,⟨Z1606,(R Z5608 u36 36),Z1606,Z1606⟩,⟨Z2568,(R (R Z6757 u44 44) u108 108),Z2568,Z2568⟩,⟨(R u56 Z3269 56),Z7197,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z300,Z3524,Z7359,Z300⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1898 101),(R (R Z6142 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2778 u38 38),(R Z6902 u6 6),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z590 u44 44),Z3760,(R (R Z7472 u44 44) u108 108),(R Z590 u44 44)⟩,⟨(R u27 Z1371 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2220 u108 108),Z6470,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2947 57),(R Z7008 u6 6),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z719,(R (R Z4006 u8 8) u72 72),(R (R Z7713 u44 44) u108 108),Z719⟩,⟨Z1512,Z5177,Z1512,Z1512⟩,⟨Z2420,Z6664,Z2420,Z2420⟩,⟨Z3182,Z7115,Z3182,Z3182⟩⟩,⟨⟨(R Z829 u72 72),Z4542,(R Z7804 u104 104),(R Z829 u72 72)⟩,⟨Z1645,(R Z5773 u36 36),Z1645,Z1645⟩,⟨Z2600,Z6784,Z2600,Z2600⟩,⟨Z3291,Z7242,Z3291,Z3291⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3300,Z7252,(R u1 Z10 1)⟩,⟨(R u82 (R u65 Z866 65) 82),Z4612,(R Z7809 u104 104),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1650,Z5800,Z1650,Z1650⟩,⟨Z2621,Z6789,Z2621,Z2621⟩⟩,⟨⟨(R Z326 u5 5),Z3570,Z7365,(R Z326 u5 5)⟩,⟨Z1148,(R (R Z4797 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R u101 Z1904 101) u103 103),Z6190,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R (R Z2802 u86 86) u120 120),(R (R Z6909 u6 6) u104 104),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨Z603,Z3780,Z7477,Z603⟩,⟨(R u91 Z1381 91),(R Z4981 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2281 37),Z6482,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2952 57),(R (R Z7014 u6 6) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z724,(R (R Z4020 u8 8) u72 72),Z7719,Z724⟩,⟨Z1517,Z5190,Z1517,Z1517⟩,⟨(R Z2432 u103 103),Z6684,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3192,Z7126,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3337,(R (R Z7274 u44 44) u108 108),(R (R u65 Z34 65) u66 66)⟩,⟨(R u91 Z970 91),(R (R Z4737 u8 8) u72 72),(R (R Z7825 u44 44) u108 108),(R u91 Z970 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6008,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2652 56),(R Z6840 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z463,Z3619,Z7385,Z463⟩,⟨(R Z1198 u85 85),(R (R Z4819 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1974 37),Z6226,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z6928 u6 6),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R Z643 u5 5),Z3841,Z7647,(R Z643 u5 5)⟩,⟨(R u27 Z1398 27),Z5086,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z6524,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7030 u6 6),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z758,Z4114,(R (R Z7749 u44 44) u108 108),Z758⟩,⟨Z1542,Z5400,Z1542,Z1542⟩,⟨(R Z2460 u44 44),(R (R Z6723 u6 6) u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3209,(R (R Z7156 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3415,Z7292,(R u65 Z118 65)⟩,⟨(R Z1015 u18 18),(R (R Z4757 u8 8) u72 72),Z7842,(R Z1015 u18 18)⟩,⟨Z1801,(R Z6060 u6 6),Z1801,Z1801⟩,⟨(R Z2694 u120 120),(R (R Z6863 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z501,Z3668,Z7430,Z501⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2134,Z6270,Z2134,Z2134⟩,⟨(R u56 Z2875 56),(R (R Z6974 u6 6) u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z677,Z3879,(R Z7665 u104 104),Z677⟩,⟨(R u91 Z1430 91),Z5113,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2368,Z2368⟩,⟨(R Z3099 u108 108),Z7051,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z777,Z4162,Z7767,Z777⟩,⟨(R u91 Z1580 91),(R (R Z5468 u36 36) u86 86),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2523 121),Z6742,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3257,(R Z7180 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3469,Z7341,(R (R Z188 u66 66) u72 72)⟩,⟨Z1035,(R (R Z4775 u8 8) u72 72),Z1035,Z1035⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6089 u6 6),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u101 Z2738 101),(R Z6889 u6 6),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3742,(R (R Z7454 u44 44) u108 108),(R u91 Z550 91)⟩,⟨Z1330,(R (R Z4882 u8 8) u72 72),Z1330,Z1330⟩,⟨(R Z2169 u108 108),Z6331,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2934 121),(R Z6996 u6 6),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z708,(R (R Z3986 u8 8) u72 72),Z7685,Z708⟩,⟨Z1501,(R Z5152 u36 36),Z1501,Z1501⟩,⟨Z2395,(R (R Z6638 u44 44) u108 108),Z2395,Z2395⟩,⟨(R u121 Z3149 121),(R Z7074 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z810,Z4308,Z7791,Z810⟩,⟨Z1626,Z5675,Z1626,Z1626⟩,⟨Z2578,Z6767,Z2578,Z2578⟩,⟨Z3274,Z7228,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3309,(R Z7257 u104 104),(R u1 Z17 1)⟩,⟨(R u82 Z924 82),Z4670,(R Z7813 u104 104),(R u82 Z924 82)⟩,⟨Z1654,Z5891,Z1654,Z1654⟩,⟨Z2630,Z6819,Z2630,Z2630⟩⟩,⟨⟨(R Z352 u103 103),Z3579,(R Z7372 u104 104),(R Z352 u103 103)⟩,⟨(R u21 Z1162 21),(R (R (R Z4801 u8 8) u72 72) u86 86),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1939 101),(R (R Z6205 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,(R Z6914 u6 6),Z2806,Z2806⟩⟩,⟨⟨(R Z613 u108 108),Z3787,Z7481,(R Z613 u108 108)⟩,⟨(R u91 Z1385 91),Z5065,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2290 37),Z6490,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2956 57),(R (R (R Z7018 u6 6) u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z732,(R (R Z4028 u8 8) u72 72),(R (R Z7734 u44 44) u108 108),Z732⟩,⟨Z1521,(R Z5211 u86 86),Z1521,Z1521⟩,⟨Z2437,Z6700,Z2437,Z2437⟩,⟨Z3196,Z7132,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z88,Z3352,Z7279,Z88⟩,⟨(R u91 Z979 91),(R (R Z4742 u8 8) u72 72),(R (R Z7829 u44 44) u108 108),(R u91 Z979 91)⟩,⟨Z1749,Z6021,Z1749,Z1749⟩,⟨(R u56 Z2660 56),Z6846,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z482,Z3635,Z7389,Z482⟩,⟨Z1202,(R (R Z4827 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u57 Z2067 57),Z6247,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2861 56),(R Z6934 u6 6),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z650,Z3860,(R Z7652 u104 104),Z650⟩,⟨(R u27 Z1402 27),(R Z5091 u86 86),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2342,(R Z6540 u104 104),Z2342,Z2342⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7034 u6 6),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z763,Z4126,Z7754,Z763⟩,⟨(R Z1550 u86 86),Z5405,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2471,(R Z6727 u6 6),Z2471,Z2471⟩,⟨Z3232,Z7161,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3433,Z7302,(R u65 Z129 65)⟩,⟨Z1021,(R (R Z4761 u8 8) u72 72),Z7849,Z1021⟩,⟨(R Z1814 u103 103),(R Z6067 u6 6),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2699 u120 120),Z6870,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R Z509 u66 66),Z3691,Z7439,(R Z509 u66 66)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R Z4857 u8 8) u72 72),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2148,Z6282,Z2148,Z2148⟩,⟨(R u56 Z2879 56),(R Z6978 u6 6),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z684,Z3883,(R (R Z7670 u44 44) u108 108),Z684⟩,⟨(R u21 Z1455 21),Z5125,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2376,(R Z6612 u104 104),Z2376,Z2376⟩,⟨(R Z3103 u108 108),Z7057,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z789,Z4180,(R Z7772 u104 104),Z789⟩,⟨(R u91 Z1590 91),(R Z5491 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,Z6746,Z2541,Z2541⟩,⟨Z3262,Z7186,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3508,Z7349,(R (R Z193 u66 66) u72 72)⟩,⟨(R u21 Z1049 21),(R (R Z4782 u8 8) u72 72),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u37 Z1883 37),(R Z6094 u6 6),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 Z2754 56),(R Z6895 u6 6),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3747,(R Z7464 u104 104),(R u91 Z558 91)⟩,⟨(R u82 Z1348 82),(R (R Z4887 u8 8) u72 72),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2195 u44 44),Z6340,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2940 121),(R Z7000 u6 6),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z712,(R (R (R Z3992 u8 8) u72 72) u86 86),Z7694,Z712⟩,⟨Z1505,Z5158,Z1505,Z1505⟩,⟨Z2404,(R (R Z6645 u44 44) u108 108),Z2404,Z2404⟩,⟨Z3172,Z7079,Z3172,Z3172⟩⟩,⟨⟨Z819,Z4412,(R (R (R Z7797 u44 44) u104 104) u108 108),Z819⟩,⟨Z1632,Z5736,Z1632,Z1632⟩,⟨(R u82 Z2583 82),Z6773,(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨(R u56 Z3278 56),Z7232,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3314 u120 120),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u65 Z26 65)⟩,⟨(R (R u82 (R Z934 u66 66) 82) u86 86),Z4722,(R Z7817 u104 104),(R (R u82 (R Z934 u66 66) 82) u86 86)⟩,⟨Z1658,Z5966,Z1658,Z1658⟩,⟨Z2642,Z6826,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z434 65),Z3599,(R (R Z7377 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1182,(R (R (R Z4805 u8 8) u72 72) u86 86),Z1182,Z1182⟩,⟨(R u37 Z1960 37),Z6217,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2813 56),(R Z6920 u6 6),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z617 u108 108),Z3816,Z7485,(R Z617 u108 108)⟩,⟨(R u91 Z1390 91),Z5074,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),Z6498,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2976 121),(R Z7022 u6 6),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z747,(R (R Z4042 u8 8) u72 72),(R (R (R Z7741 u44 44) u104 104) u108 108),Z747⟩,⟨Z1527,(R Z5237 u36 36),Z1527,Z1527⟩,⟨Z2444,Z6708,Z2444,Z2444⟩,⟨Z3200,(R (R Z7138 u44 44) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,Z7283,(R u1 Z92 1)⟩,⟨Z989,(R (R Z4748 u8 8) u72 72),Z7834,Z989⟩,⟨(R Z1761 u66 66),(R Z6034 u6 6),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2677,Z6853,Z2677,Z2677⟩⟩,⟨⟨Z486,Z3642,Z7393,Z486⟩,⟨(R u56 Z1210 56),(R (R Z4838 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u121 Z2100 121),Z6256,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2865 56),(R Z6940 u6 6),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z666,Z3864,Z7656,Z666⟩,⟨(R u91 Z1422 91),(R Z5096 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),Z6558,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3052,Z7041,Z3052,Z3052⟩⟩,⟨⟨Z768,Z4142,Z7758,Z768⟩,⟨(R u27 Z1558 27),(R Z5431 u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2485 u104 104),Z6731,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3239,Z7167,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3441,Z7333,(R (R Z163 u8 8) u36 36)⟩,⟨(R u82 Z1027 82),(R (R Z4766 u8 8) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1848,(R (R (R Z6074 u6 6) u44 44) u108 108),Z1848,Z1848⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6875,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u27 Z515 27),Z3708,(R Z7445 u104 104),(R u27 Z515 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2161,(R Z6318 u104 104),Z2161,Z2161⟩,⟨(R u57 Z2917 57),(R Z6983 u6 6),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z699,(R (R Z3974 u8 8) u72 72),Z7674,Z699⟩,⟨Z1483,Z5131,Z1483,Z1483⟩,⟨Z2380,(R Z6620 u104 104),Z2380,Z2380⟩,⟨(R u57 Z3118 57),Z7062,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z800,Z4188,(R (R Z7776 u44 44) u108 108),Z800⟩,⟨(R u91 Z1597 91),Z5587,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2563 u18 18),Z6753,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨(R u56 Z3266 56),Z7192,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u86 86),Z3519,Z7356,(R (R (R Z294 u66 66) u72 72) u86 86)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4786 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1891 101),Z6106,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2766 56),(R Z6899 u6 6),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z582,Z3756,(R (R Z7469 u44 44) u108 108),Z582⟩,⟨Z1356,(R (R Z4892 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2214,Z6455,Z2214,Z2214⟩,⟨(R u121 Z2944 121),(R Z7005 u6 6),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z716,(R (R Z4000 u8 8) u72 72),Z7702,Z716⟩,⟨Z1509,Z5172,Z1509,Z1509⟩,⟨Z2414,Z6656,Z2414,Z2414⟩,⟨Z3179,Z7112,Z3179,Z3179⟩⟩,⟨⟨Z826,Z4506,(R (R (R Z7801 u44 44) u104 104) u108 108),Z826⟩,⟨Z1642,(R Z5759 u36 36),Z1642,Z1642⟩,⟨(R u82 Z2587 82),Z6777,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨(R u56 Z3282 56),Z7236,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3319,(R Z7270 u104 104),(R u65 Z30 65)⟩,⟨(R u27 Z945 27),Z4730,(R (R Z7821 u44 44) u108 108),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5992,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2647,Z6835,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z447 65),Z3613,(R (R Z7381 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1194,(R (R (R Z4811 u8 8) u72 72) u86 86),Z1194,Z1194⟩,⟨(R u37 Z1970 37),Z6222,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2847,(R (R Z6924 u6 6) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z637,Z3830,Z7643,Z637⟩,⟨Z1394,Z5081,Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R (R Z6508 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),(R Z7026 u6 6),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z753,Z4050,(R Z7745 u104 104),Z753⟩,⟨Z1533,(R Z5375 u36 36),Z1533,Z1533⟩,⟨Z2451,(R Z6716 u6 6),Z2451,Z2451⟩,⟨Z3204,(R (R Z7152 u44 44) u108 108),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3388,Z7288,(R u1 Z103 1)⟩,⟨(R Z1011 u18 18),(R (R (R Z4753 u8 8) u72 72) u86 86),Z7838,(R Z1011 u18 18)⟩,⟨(R Z1786 u36 36),(R Z6044 u6 6),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2687,(R Z6858 u104 104),Z2687,Z2687⟩⟩,⟨⟨Z492,Z3661,(R Z7426 u104 104),Z492⟩,⟨(R u56 Z1219 56),(R (R Z4844 u8 8) u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2112,(R (R Z6265 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u56 Z2871 56),(R Z6944 u6 6),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z671,Z3874,(R Z7661 u104 104),Z671⟩,⟨(R u91 Z1426 91),Z5103,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2356,Z6578,Z2356,Z2356⟩,⟨(R Z3076 u44 44),Z7047,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z773,(R Z4152 u36 36),Z7763,Z773⟩,⟨(R u27 Z1566 27),(R Z5452 u86 86),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2490 57),Z6737,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3246,Z7172,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3447,Z7337,(R (R Z167 u8 8) u36 36)⟩,⟨(R u82 Z1031 82),(R (R Z4770 u8 8) u72 72),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6080 u6 6),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6881,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3719,Z7450,(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2165 u108 108),(R (R Z6324 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2930 121),(R Z6990 u6 6),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z703,(R (R Z3980 u8 8) u72 72),Z7679,Z703⟩,⟨Z1496,(R Z5138 u36 36),Z1496,Z1496⟩,⟨Z2386,(R (R Z6630 u44 44) u108 108),Z2386,Z2386⟩,⟨(R u121 Z3138 121),Z7066,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z804,Z4280,Z7782,Z804⟩,⟨Z1618,(R Z5610 u36 36),Z1618,Z1618⟩,⟨(R u82 Z2571 82),Z6759,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3270,Z7198,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3525,Z7360,(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1097 21),(R (R Z4792 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1899 101),Z6148,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2784,(R Z6905 u6 6),Z2784,Z2784⟩⟩,⟨⟨Z592,Z3762,(R (R Z7473 u44 44) u108 108),Z592⟩,⟨(R u27 Z1377 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2221 u108 108),Z6472,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2948 57),(R (R (R (R Z7009 u6 6) u44 44) u104 104) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z720,(R (R Z4008 u8 8) u72 72),(R (R Z7714 u44 44) u108 108),Z720⟩,⟨Z1513,Z5178,Z1513,Z1513⟩,⟨Z2424,Z6666,Z2424,Z2424⟩,⟨Z3184,Z7116,Z3184,Z3184⟩⟩,⟨⟨Z830,Z4546,(R Z7805 u104 104),Z830⟩,⟨Z1646,(R Z5774 u36 36),Z1646,Z1646⟩,⟨Z2613,(R Z6785 u104 104),Z2613,Z2613⟩,⟨Z3293,Z7244,Z3293,Z3293⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39937 ok39937)
