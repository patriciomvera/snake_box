import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s35109 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178813) (lf 57349) (lf 57349)) (node (lf 7449600047) (lf 810733704497758236) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 9372062976718496792620) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007368016167084) (lf 130855037943876) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295441555) (lf 3342701) (lf 14295441555) (lf 14295441555)) (node (lf 1466519) (lf 138551888052348) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861204) (lf 1117019164847833190) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 7852564565) (lf 891809488611885104) (lf 7852564565) (lf 7852564565))) (node (node (lf 1279072875734892573) (lf 131954482806808) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 4228341791) (lf 9150296715071022415900) (lf 4228341791) (lf 4228341791)) (node (lf 53332555735073) (lf 14764703795) (lf 53332555735073) (lf 53332555735073)) (lf 139105067180253)) (node (node (lf 8265006124671624773784) (lf 1135014320964337722) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12027664488512300269574) (lf 1117024659453181980) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 120955406614536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9482770506747171700960))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 1369129474381430828) (lf 1008893187614048286) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1098999269653364932) (lf 1080981570393391156) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203907735727) (lf 127558113624156) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080563207) (lf 3449251) (lf 2080563207) (lf 2080563207)) (node (lf 3825541145) (lf 131956831551590) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 9150621011627589025888) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974951) (lf 990900775847247932) (lf 974951) (lf 974951))) (node (node (lf 6375596059) (lf 109964250300446) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 7822194192156302082076) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 17181335680) (lf 7181475939) (lf 7181475939)) (lf 141304358985967)) (node (node (lf 6912598055) (lf 126457260564582) (lf 6912598055) (lf 6912598055)) (node (lf 127556839325892) (lf 1080987066475216926) (lf 127556839325892) (lf 127556839325892)) (node (lf 132506789404841) (lf 87971265249306) (lf 132506789404841) (lf 132506789404841)) (lf 3211535))) (node (node (node (lf 110510650499207) (lf 3342673) (lf 110510650499207) (lf 110510650499207)) (node (lf 132504104607913) (lf 109962840899630) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510272597) (lf 1135039059975962682) (lf 6510272597) (lf 6510272597)) (node (lf 132507057856689) (lf 891797393312808986) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825475609) (lf 107212585435160) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957909018) (lf 8264852997332330070040) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105784551419033653416149022) (lf 16577003528) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1121531563521933496) (lf 8560289157077627813956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 999903581552459926) (lf 1135014319756378152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744801) (lf 8486340029205837201436) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906676963) (lf 1112516663121346608) (lf 15906676963) (lf 15906676963)) (lf 70927023841377)) (node (node (lf 89464347826477860678582280) (lf 1144031966183538774) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1925327) (lf 131954818482216) (lf 1925327) (lf 1925327)) (node (lf 9150666052579047833768) (lf 10738073632) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211553))) (node (node (node (lf 148439304618014) (lf 3375461) (lf 148439304618014) (lf 148439304618014)) (node (lf 1482805) (lf 1116994971833925690) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 9372081002112122585152) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023651) (lf 990879885126402080) (lf 2023651) (lf 2023651))) (node (node (lf 10404369013426366930962) (lf 123158389719136) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311925) (lf 7896161310237346398232) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371950412022486253726) (lf 11812134960) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16846119099) (lf 8781713137456840015942) (lf 16846119099) (lf 16846119099))) (node (node (lf 123705863954585) (lf 1135014320159031342) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 8486457122796149047324) (lf 1614019) (lf 1614019)) (node (lf 57731273252903) (lf 1153057307447263300) (lf 57731273252903) (lf 57731273252903)) (lf 141304358969585)) (node (node (lf 15772115117) (lf 1144040762276560998) (lf 15772115117) (lf 15772115117)) (node (lf 7449862223) (lf 9297996777246626889772) (lf 7449862223) (lf 7449862223)) (node (lf 68726792478821) (lf 140749300564016) (lf 68726792478821) (lf 68726792478821)) (lf 3391797)))) (node (node (node (node (lf 548871) (lf 3375425) (lf 548871) (lf 548871)) (node (lf 16040468655) (lf 954848892573876252) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1144024268192858158) (lf 1744981) (lf 1744981)) (node (lf 9298240007367613317292) (lf 122059079008326) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12147990681) (lf 3309935) (lf 12147990681) (lf 12147990681)) (node (lf 1368215) (lf 131955623592020) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 1144050658216755320) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712114405) (lf 8781541988576371720240) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832378013) (lf 878300893853155356) (lf 14832378013) (lf 14832378013)) (node (lf 8523341855) (lf 6862945485923151052828) (lf 8523341855) (lf 8523341855)) (node (lf 8657838113) (lf 14898937907) (lf 8657838113) (lf 8657838113)) (lf 139104664527069)) (node (node (lf 12148121769) (lf 963877535526600768) (lf 12148121769) (lf 12148121769)) (node (lf 118210990497927) (lf 7822176178857304195102) (lf 118210990497927) (lf 118210990497927)) (node (lf 57731273498665) (lf 130851011411976) (lf 57731273498665) (lf 57731273498665)) (lf 9482770504547611443392))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783081) (lf 1144001176435408926) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376054807) (lf 9298276004821570879540) (lf 6376054807) (lf 6376054807)) (node (lf 9372026984762366017710) (lf 127558247841886) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893319) (lf 3375485) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 139654084034686) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 9298276029010826690656) (lf 1826911) (lf 1826911)) (node (lf 2023655) (lf 891820483728162884) (lf 2023655) (lf 2023655))) (node (node (lf 88521357615255) (lf 1135014319085289502) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221944865) (lf 9150359765465805717532) (lf 35738221944865) (lf 35738221944865)) (node (lf 1053968771944571074) (lf 891811142845382682) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 141304358887615)) (node (node (lf 11745419399) (lf 139651400097918) (lf 11745419399) (lf 11745419399)) (node (lf 127556839325832) (lf 9298275992726942973982) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803301) (lf 108861986488346) (lf 136905372803301) (lf 136905372803301)) (lf 3326223))) (node (node (node (lf 92919001391241) (lf 3195229) (lf 92919001391241) (lf 92919001391241)) (node (lf 8855301943827497320616) (lf 131953073455150) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510272537) (lf 1135017070146060352) (lf 6510272537) (lf 6510272537)) (node (lf 1085498367919587504) (lf 8191237158922709663770) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88520954929289) (lf 107213659177000) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738222026805) (lf 8486313005409049673752) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025195679) (lf 98415418146824) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389615723) (lf 1044943972181082182) (lf 8389615723) (lf 8389615723))) (node (node (lf 35736342749209) (lf 1008913530458210348) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197630113) (lf 7822284264148849655836) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906709733) (lf 107760126033980) (lf 15906709733) (lf 15906709733)) (lf 70927023611969)) (node (node (lf 128104447402121) (lf 131956429316192) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053962173398220994) (lf 1080987067146305576) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 7315742819) (lf 129753110380576) (lf 7315742819) (lf 7315742819)) (lf 3408169))) (node (node (node (lf 11812348040) (lf 3359079) (lf 11812348040) (lf 11812348040)) (node (lf 2007221) (lf 1008911879311720512) (lf 2007221) (lf 2007221)) (node (lf 14832853147) (lf 1008923977697722454) (lf 14832853147) (lf 14832853147)) (node (lf 2056371) (lf 8191345248612301635616) (lf 2056371) (lf 2056371))) (node (node (lf 120409073901723) (lf 16107724944) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661785629) (lf 1080981568514342936) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329693) (lf 13153894451) (lf 70925010329693) (lf 70925010329693)) (node (lf 68727732019261) (lf 1153042459476590672) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 88521223381137) (lf 1008913530995081268) (lf 88521223381137) (lf 88521223381137)) (node (lf 1613893) (lf 9371909845535072895004) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 135805256138832) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304358904001)) (node (node (lf 15704998060) (lf 1135043458626453624) (lf 15704998060) (lf 15704998060)) (node (lf 16040714439) (lf 9371810775139363586092) (lf 16040714439) (lf 16040714439)) (node (lf 1639370194860933164) (lf 14764703804) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 16040583343) (lf 131951865495580) (lf 16040583343) (lf 16040583343)) (node (lf 64327672045637) (lf 1080966177230372916) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826438291503) (lf 140750776959046) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 98966516727954) (lf 3424627) (lf 98966516727954) (lf 98966516727954)) (node (lf 1515577) (lf 131955757809750) (lf 1515577) (lf 1515577)) (node (lf 123709890928845) (lf 1080987070099095636) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980549845) (lf 1071953475720052784) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214846491) (lf 954870333855924252) (lf 2214846491) (lf 2214846491)) (node (lf 17114341567) (lf 8486258964412544385052) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490593) (lf 15570722920) (lf 141302345490593) (lf 141302345490593)) (lf 1153060609606910172)) (node (node (lf 12081004712) (lf 131954483134528) (lf 12081004712) (lf 12081004712)) (node (lf 7896134315035445444742) (lf 8486313008707584557086) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621353597059760168) (lf 990866690986704904) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3514795))) (node (node (node (lf 891803995751907463) (lf 3260747) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 132504104607919) (lf 1134999474738790440) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631447) (lf 1144024268998164538) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372022478413690945710) (lf 129757942218856) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546503) (lf 3359103) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 6346382606463792283672) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 1117024664285020260) (lf 69825498701911) (lf 69825498701911)) (node (lf 8658034793) (lf 8781541999571487998020) (lf 8658034793) (lf 8658034793))) (node (node (lf 122608365609119) (lf 878307491728326696) (lf 122608365609119) (lf 122608365609119)) (node (lf 96716463925156082222497824) (lf 7084360458003596869660) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 64328745918533) (lf 1062934182441615386) (lf 64328745918533) (lf 64328745918533)) (lf 140203773386943)) (node (node (lf 1384489) (lf 131955624009812) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 7822257249148155150376) (lf 876635) (lf 876635)) (node (lf 136904835899561) (lf 127553684439066) (lf 136904835899561) (lf 136904835899561)) (lf 3195163))) (node (node (node (lf 756688309946753158) (lf 3162463) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8855301943827363070096) (lf 109963243552820) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8120868889) (lf 9150593972437638709312) (lf 8120868889) (lf 8120868889)) (node (lf 974947) (lf 8707908122574102265882) (lf 974947) (lf 974947))) (node (node (lf 101715631349897) (lf 107214867136570) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064504365) (lf 9297996766251510611992) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612375) (lf 12013748250) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523833403) (lf 8560280150977884684358) (lf 8523833403) (lf 8523833403))) (node (node (lf 53330676293657) (lf 1135014320024813612) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231053472) (lf 1008916278163537948) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 134706081079493) (lf 1112497972765573188) (lf 134706081079493) (lf 134706081079493)) (lf 70926620958785)) (node (node (lf 12416524425) (lf 1035953271707844708) (lf 12416524425) (lf 12416524425)) (node (lf 129757137707204) (lf 1117024660258488360) (lf 129757137707204) (lf 129757137707204)) (node (lf 16846266603) (lf 107763951239216) (lf 16846266603) (lf 16846266603)) (lf 3359023))) (node (node (node (lf 1204243) (lf 3506535) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 1144019868133081152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698569883) (lf 131956429357152) (lf 14698569883) (lf 14698569883)) (node (lf 2007157) (lf 8560289137286418513952) (lf 2007157) (lf 2007157))) (node (node (lf 981886983818403986) (lf 878287699444989976) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 95509714830349899919687724) (lf 9150593950447406153752) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6510338081) (lf 13288128563) (lf 6510338081) (lf 6510338081)) (node (lf 68727329366077) (lf 1153043558988234832) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 123705863938193) (lf 1135014320561684532) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840344261) (lf 9298167905236374257692) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777095) (lf 1112518865902731368) (lf 131407277777095) (lf 131407277777095)) (lf 141304224751809)) (node (node (lf 1450157) (lf 783709907710230552) (lf 1450157) (lf 1450157)) (node (lf 22549241934) (lf 1080980470344876076) (lf 22549241934) (lf 22549241934)) (node (lf 132507057823949) (lf 15972810812) (lf 132507057823949) (lf 132507057823949)) (lf 3473719)))) (node (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622125) (lf 864777999537930270) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206597) (lf 1080969475765305396) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203907735787) (lf 15838576720) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116560313417880) (lf 3252619) (lf 116560313417880) (lf 116560313417880)) (node (lf 8120639541) (lf 1117015862554853472) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 9150593984532266614870) (lf 139103322218653) (lf 139103322218653)) (node (lf 16443416757) (lf 990899676335603772) (lf 16443416757) (lf 16443416757))) (node (node (lf 6375612447) (lf 1116999920441557020) (lf 6375612447) (lf 6375612447)) (node (lf 12819226783) (lf 6641602571436743295004) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564941984) (lf 15972810803) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023726687)) (node (node (lf 125356406571176) (lf 116561655914580) (lf 125356406571176) (lf 125356406571176)) (node (lf 128106595147973) (lf 131954818400286) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835916005) (lf 8117459179931387346952) (lf 136904835916005) (lf 136904835916005)) (lf 3211529))) (node (node (node (lf 1188972293469052934) (lf 3211601) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106114751766673) (lf 109962706681900) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553951382) (lf 9150593969139103825978) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419363561) (lf 140753327095916) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 8264843990133075312664) (lf 16711622809) (lf 16711622809)) (node (lf 52232909938719) (lf 1144052859924365436) (lf 52232909938719) (lf 52232909938719)) (node (lf 141303956185273) (lf 1071964470836330564) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 999887088878043286) (lf 1026927928699289640) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 96718788228421268019740704) (lf 7084387479601361141788) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 130307766132963) (lf 1112496871911751728) (lf 130307766132963) (lf 130307766132963)) (lf 9445881518900173848766)) (node (node (lf 57727649128457) (lf 1035945575126450262) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794253) (lf 9150449844055423057960) (lf 1794253) (lf 1794253)) (node (lf 136904835670185) (lf 96767761055776) (lf 136904835670185) (lf 136904835670185)) (lf 3522845))) (node (node (node (lf 900812294652559497) (lf 3318163) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 417811) (lf 109963646206010) (lf 417811) (lf 417811)) (node (lf 6376104027) (lf 1135039060378615872) (lf 6376104027) (lf 6376104027)) (node (lf 2007267) (lf 8191237162221244547104) (lf 2007267) (lf 2007267))) (node (node (lf 32437673631771) (lf 13423370384) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860077) (lf 131954818351128) (lf 68723570860077) (lf 68723570860077)) (node (lf 8265145767599913156766) (lf 10738393120) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980598971) (lf 8707863110767084290118) (lf 16980598971) (lf 16980598971))) (node (node (lf 10625756967207516209176) (lf 1008913530592428078) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 565315) (lf 1117002669220626460) (lf 565315) (lf 565315)) (node (lf 9003074085041039229124) (lf 1112516664463523908) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 141304359002361)) (node (node (lf 128105521160329) (lf 1144039662764933220) (lf 128105521160329) (lf 128105521160329)) (node (lf 663631) (lf 7084360466799689891884) (lf 663631) (lf 663631)) (node (lf 1958123) (lf 122057602613296) (lf 1958123) (lf 1958123)) (lf 3211569))) (node (node (node (lf 10403111059) (lf 3195245) (lf 10403111059) (lf 10403111059)) (node (lf 1515671) (lf 125357748519012) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 1035953272043389028) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121131061) (lf 882802288551755824) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129505521691) (lf 954870333587488792) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592303) (lf 7895918118056491204636) (lf 4362592303) (lf 4362592303)) (node (lf 6510321745) (lf 655411) (lf 6510321745) (lf 6510321745)) (node (lf 114852675792889672658288700) (lf 9445777921807710224476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123708011454617) (lf 954870335869190202) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026937276696404162) (lf 9371972895929856196636) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407143297191) (lf 9127297032) (lf 131407143297191) (lf 131407143297191)) (lf 141303956250849)) (node (node (lf 1433647) (lf 711654512695427100) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1080987067414741036) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590605) (lf 120959433146436) (lf 139104127590605) (lf 139104127590605)) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3195197) (lf 155653) (lf 155653)) (node (lf 11142328850567662002214) (lf 837755302262030364) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430134419) (lf 9372080991117006307372) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 140750642741316) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147990675) (lf 3162479) (lf 12147990675) (lf 12147990675)) (node (lf 1564839) (lf 139651399680126) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 136355549610104) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 7852564533) (lf 8117459201921619902512) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805813403) (lf 1116999920173121560) (lf 10805813403) (lf 10805813403)) (node (lf 8523341883) (lf 9297870667660967264284) (lf 8523341883) (lf 8523341883)) (node (lf 70925010313249) (lf 14765416540) (lf 70925010313249) (lf 70925010313249)) (lf 141304224719085)) (node (node (lf 8265006124671624773776) (lf 1144021520219095098) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736546106338197510) (lf 1135039057962696732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 122054918258696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482770506747171700928))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (node (lf 1369129474381430824) (lf 131951999713310) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1761367) (lf 9298167918430513791028) (lf 1761367) (lf 1761367)) (node (lf 132507191861423) (lf 129757136912476) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 5838725143) (lf 3539321) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 1135033559599251558) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811278492) (lf 1117024664016584800) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 974935) (lf 1044943972181000252) (lf 974935) (lf 974935))) (node (node (lf 6375596055) (lf 1008913529518686238) (lf 6375596055) (lf 6375596055)) (node (lf 35738356260913) (lf 7895981168451274506268) (lf 35738356260913) (lf 35738356260913)) (node (lf 106993846205060452603936802) (lf 17181892736) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 141304358985951)) (node (node (lf 11745435815) (lf 16107765955) (lf 11745435815) (lf 11745435815)) (node (lf 110514207752328) (lf 9150593953745941037086) (lf 110514207752328) (lf 110514207752328)) (node (lf 136904835915977) (lf 96767358402586) (lf 136904835915977) (lf 136904835915977)) (lf 3244303))) (node (node (node (lf 92919001325703) (lf 3227993) (lf 92919001325703) (lf 92919001325703)) (node (lf 132503030800529) (lf 954858788178526254) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120885333) (lf 9298276008120105762874) (lf 8120885333) (lf 8120885333)) (node (lf 141303419347121) (lf 990876586591354906) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10330428900450345598984) (lf 85771571191836) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819325083) (lf 9297870665461944008728) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424664121374) (lf 806229004821676040) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1153058410315186360) (lf 8781713136357328388164) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1318945) (lf 1144021519011135528) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 1080966175619760156) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789637) (lf 1112518862144634928) (lf 15369789637) (lf 15369789637)) (lf 70927023841345)) (node (node (lf 11879653543) (lf 1026943873429831776) (lf 11879653543) (lf 11879653543)) (node (lf 1794243) (lf 1117002670025932840) (lf 1794243) (lf 1794243)) (node (lf 9150666052578913616040) (lf 120957017227296) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3277089))) (node (node (node (lf 1216014783430770694) (lf 3391845) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 11363716799950966136882) (lf 1135009370343440442) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967087323) (lf 1035944475950366804) (lf 14967087323) (lf 14967087323)) (node (lf 2023635) (lf 999887084515360800) (lf 2023635) (lf 2023635))) (node (node (lf 10404369013426501148690) (lf 125357412974692) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738221912093) (lf 8265096191712208519192) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 16577331248) (lf 1843297) (lf 1843297)) (node (lf 9372081034554964132026) (lf 9445795924111591833670) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677910161) (lf 878304193998700596) (lf 106113677910161) (lf 106113677910161)) (node (lf 1630403) (lf 1080980469271134236) (lf 1630403) (lf 1630403)) (node (lf 61029808365639) (lf 108863664291910) (lf 61029808365639) (lf 61029808365639)) (lf 141304358969569)) (node (node (lf 15772115119) (lf 136355549569144) (lf 15772115119) (lf 15772115119)) (node (lf 778319) (lf 8265006130714777223212) (lf 778319) (lf 778319)) (node (lf 68726792478765) (lf 13153894460) (lf 68726792478765) (lf 68726792478765)) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3408193) (lf 548883) (lf 548883)) (node (lf 131403519221927) (lf 963856091828633628) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241820755) (lf 8486511175887282241582) (lf 6241820755) (lf 6241820755)) (node (lf 1957999) (lf 127556637229126) (lf 1957999) (lf 1957999))) (node (node (lf 14295474329) (lf 3482023) (lf 14295474329) (lf 14295474329)) (node (lf 2023591) (lf 1135023663994601556) (lf 2023591) (lf 2023591)) (node (lf 123709890978005) (lf 8265105231896812109908) (lf 123709890978005) (lf 123709890978005)) (node (lf 16712114389) (lf 990888681219424304) (lf 16712114389) (lf 16712114389))) (node (node (lf 120957017759898) (lf 878304192388087836) (lf 120957017759898) (lf 120957017759898)) (node (lf 12953575611) (lf 900812294920142876) (lf 12953575611) (lf 12953575611)) (node (lf 70925010214945) (lf 14899634270) (lf 70925010214945) (lf 70925010214945)) (lf 9445872513900345131228)) (node (node (lf 15369347241) (lf 1008913531800387648) (lf 15369347241) (lf 15369347241)) (node (lf 127007083520135) (lf 7895981169550786134046) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500754985) (lf 140746616209416) (lf 66527500754985) (lf 66527500754985)) (lf 9482761497348356702400))) (node (node (node (lf 13355786375) (lf 3162443) (lf 13355786375) (lf 13355786375)) (node (lf 97318524493969) (lf 109962438246440) (lf 97318524493969) (lf 97318524493969)) (node (lf 5839052823) (lf 1080969476167958586) (lf 5839052823) (lf 5839052823)) (node (lf 8855513644349823500462) (lf 129757271130206) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429659287) (lf 3391869) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 1135043455203901560) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 9372063005305799114848) (lf 53332690034775) (lf 53332690034775)) (node (lf 2023639) (lf 8117459212916736180292) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282395) (lf 1144021518340046878) (lf 105014166282395) (lf 105014166282395)) (node (lf 70922862567473) (lf 900815593455075356) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876069) (lf 98416626106394) (lf 1876069) (lf 1876069)) (lf 141304358756543)) (node (node (lf 15503581351) (lf 963886881576763476) (lf 15503581351) (lf 15503581351)) (node (lf 127556839309448) (lf 1080958479843557416) (lf 127556839309448) (lf 127556839309448)) (node (lf 132506789388489) (lf 10335420442) (lf 132506789388489) (lf 132506789388489)) (lf 3375385))) (node (node (node (lf 110511187435657) (lf 3244381) (lf 110511187435657) (lf 110511187435657)) (node (lf 8855234388183685070992) (lf 1116988374764159022) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120885273) (lf 1144024269400817728) (lf 8120885273) (lf 8120885273)) (node (lf 1153054011731837104) (lf 8560172040397571784730) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805780617) (lf 107213927612460) (lf 10805780617) (lf 10805780617)) (node (lf 35738222026797) (lf 9297969744653746339864) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862871) (lf 999897532694511624) (lf 140202833862871) (lf 140202833862871)) (node (lf 8389615707) (lf 1062958370958999622) (lf 8389615707) (lf 8389615707))) (node (node (lf 35736342732825) (lf 1035935128222482476) (lf 35736342732825) (lf 35736342732825)) (node (lf 869299194036617376) (lf 7896071240443822080028) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 134705812644037) (lf 135802839924796) (lf 134705812644037) (lf 134705812644037)) (lf 70926889590881)) (node (node (lf 12416589993) (lf 1117015865977405536) (lf 12416589993) (lf 12416589993)) (node (lf 14832738501) (lf 9298167911833444024360) (lf 14832738501) (lf 14832738501)) (node (lf 8255283307) (lf 130852622024736) (lf 8255283307) (lf 8255283307)) (lf 3424553))) (node (node (node (lf 11812470929) (lf 3408231) (lf 11812470929) (lf 11812470929)) (node (lf 516153) (lf 131954281414720) (lf 516153) (lf 516153)) (node (lf 14967070931) (lf 131955758268502) (lf 14967070931) (lf 14967070931)) (node (lf 1859795) (lf 8560280130087163756576) (lf 1859795) (lf 1859795))) (node (node (lf 837756402579759250) (lf 136352529252472) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570810925) (lf 9150548914451132366872) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051105) (lf 13154803780) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889492573) (lf 1044957166320730192) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 106113677893785) (lf 1026927929504596020) (lf 106113677893785) (lf 106113677893785)) (node (lf 1459221260487139394) (lf 8486511165991677591580) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 108203214755541699262988326) (lf 130853897093200) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141304358772929)) (node (node (lf 15704998062) (lf 1144050657881211000) (lf 15704998062) (lf 15704998062)) (node (lf 16040845519) (lf 1035937877001551916) (lf 16040845519) (lf 16040845519)) (node (lf 1639378441399517228) (lf 14898937916) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 1071961176731410598) (lf 1116978479159509020) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121510330785989) (lf 9150422829054728552500) (lf 121510330785989) (lf 121510330785989)) (node (lf 13503584176538450182222) (lf 14764703824) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 116558702772370) (lf 3473779) (lf 116558702772370) (lf 116558702772370)) (node (lf 4362543157) (lf 1144031962760986710) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 9150593983432754987092) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549813) (lf 8191345257408394657840) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165851) (lf 963877533110681628) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325103) (lf 1080956280014962716) (lf 12819325103) (lf 12819325103)) (node (lf 141302345474209) (lf 16577790056) (lf 141302345474209) (lf 141302345474209)) (lf 1139548161054703836)) (node (node (lf 15302230184) (lf 1116999922857476160) (lf 15302230184) (lf 15302230184)) (node (lf 8486430125394151096454) (lf 9150395795362336374814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361843598311464) (lf 7305793433487435923464) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (node (lf 132503030849681) (lf 810742500590780460) (lf 132503030849681) (lf 132503030849681)) (node (lf 118211661586583) (lf 8486457139288823463994) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107241) (lf 130857453863016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429708439) (lf 3383707) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 6862891440528599253016) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 1117024664419237990) (lf 53332690001951) (lf 53332690001951)) (node (lf 8121032761) (lf 9445624786226239815748) (lf 8121032761) (lf 8121032761))) (node (node (lf 122606218076311) (lf 109964250382376) (lf 122606218076311) (lf 122606218076311)) (node (lf 96718788228421268288241712) (lf 900818891990007836) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 107598678076773038304280644) (lf 1112516662047604768) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 9445881521099734106334)) (node (node (lf 26940786663433) (lf 1117009268907638868) (lf 26940786663433) (lf 26940786663433)) (node (lf 1486246157188972610) (lf 8264979106917989695528) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 136905372803273) (lf 129752707727386) (lf 136905372803273) (lf 136905372803273)) (lf 3277083))) (node (node (node (lf 900803498022609030) (lf 3211615) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 434227) (lf 131953476108340) (lf 434227) (lf 434227)) (node (lf 8120967193) (lf 9298167925027583557696) (lf 8120967193) (lf 8120967193)) (node (lf 111830139851395718072385586) (lf 7231916398394055458848) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828750302635278472) (lf 105562780491840) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064504349) (lf 1080969473886257176) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699579599) (lf 16577151002) (lf 140202699579599) (lf 140202699579599)) (node (lf 17114833147) (lf 8707854103567829532742) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756950164884652056) (lf 1144021519279570988) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9445602264933327044768) (lf 1026930676673052700) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16443613413) (lf 107764152664132) (lf 16443613413) (lf 16443613413)) (lf 14167680482238421467232)) (node (node (lf 15637881001) (lf 131956697751652) (lf 15637881001) (lf 15637881001)) (node (lf 5436465223) (lf 9298275998224501112872) (lf 5436465223) (lf 5436465223)) (node (lf 1941739) (lf 108863462883376) (lf 1941739) (lf 1941739)) (lf 3408175))) (node (node (node (lf 1237139) (lf 3539303) (lf 1237139) (lf 1237139)) (node (lf 1515699) (lf 116561655496788) (lf 1515699) (lf 1515699)) (node (lf 16846119067) (lf 1117015866312949856) (lf 16846119067) (lf 16846119067)) (node (lf 8389599349) (lf 8781650066171335786528) (lf 8389599349) (lf 8389599349))) (node (node (lf 981886983952621714) (lf 878294296514854936) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 95509714830349899919622172) (lf 9298194924635115274264) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329681) (lf 13289021510) (lf 70925010329681) (lf 70925010329681)) (node (lf 68726792364093) (lf 1153049056546455632) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123708011454621) (lf 1144021519816441908) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377215173) (lf 9371954881531346681884) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777063) (lf 84671522357256) (lf 131407277777063) (lf 131407277777063)) (lf 141304224686305)) (node (node (lf 15906250925) (lf 109961364504600) (lf 15906250925) (lf 15906250925)) (node (lf 184724396580942) (lf 8265105209906579554348) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057823917) (lf 17180917820) (lf 132507057823917) (lf 132507057823917)) (lf 3506487)))) (node (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 109961767157790) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804037) (lf 9298023803242437673012) (lf 14832804037) (lf 14832804037)) (node (lf 140203907735783) (lf 15972810832) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 1135030261064368224) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 9150621006130030886998) (lf 139103053717661) (lf 139103053717661)) (node (lf 9298276040562678857908) (lf 1044942872669356092) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 2080595991) (lf 1135014318951071772) (lf 2080595991) (lf 2080595991)) (node (lf 17114325167) (lf 6862963500321660567580) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668512) (lf 15973376110) (lf 140752589668512) (lf 140752589668512)) (lf 115457138711704186634747966)) (node (node (lf 1368103) (lf 117661167542358) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 9150539910550412492830) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608659625) (lf 8707754990291166740488) (lf 128108608659625) (lf 128108608659625)) (lf 3227913))) (node (node (node (lf 1188972293469052932) (lf 3244369) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 132504104607917) (lf 131952939237420) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108003719927611542) (lf 9298167921729048674362) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132507192074417) (lf 140753461313646) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214797335) (lf 3211649) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 1080949682676662296) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 9127223304) (lf 69825364451359) (lf 69825364451359)) (node (lf 1153058410315284712) (lf 8560280149878373056580) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8191210140627843104918) (lf 1035935127954047016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96718788228420168508112928) (lf 900822190524940316) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 128108474425541) (lf 98418102501424) (lf 128108474425541) (lf 128108474425541)) (lf 9408965512754617893054)) (node (node (lf 10920724719606218145800) (lf 131955758227542) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1925325) (lf 9371810772940340330536) (lf 1925325) (lf 1925325)) (node (lf 9150666052579048063176) (lf 10737909792) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440927))) (node (node (node (lf 148437157003270) (lf 3342687) (lf 148437157003270) (lf 148437157003270)) (node (lf 1482931) (lf 954865385248292922) (lf 1482931) (lf 1482931)) (node (lf 8255152219) (lf 1144046259633373248) (lf 8255152219) (lf 8255152219)) (node (lf 2007251) (lf 8560172043696106668064) (lf 2007251) (lf 2007251))) (node (node (lf 50029859676187) (lf 116561319952468) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860061) (lf 1117002668952191000) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194654) (lf 16577200160) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816747) (lf 8781650087062056714310) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954589) (lf 1026927929101942830) (lf 123705863954589) (lf 123705863954589)) (node (lf 581699) (lf 1135017067730141212) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1112518863486812228) (lf 1892455) (lf 1892455)) (lf 141304359002353)) (node (node (lf 8560118009301034123400) (lf 131956831969382) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6375989319) (lf 8264952087519248678956) (lf 6375989319) (lf 6375989319)) (node (lf 1925347) (lf 127555160834096) (lf 1925347) (lf 1925347)) (lf 3309873))) (node (node (node (lf 14161207443) (lf 3244397) (lf 14161207443) (lf 14161207443)) (node (lf 2023609) (lf 126457260146790) (lf 2023609) (lf 2023609)) (node (lf 53332555767837) (lf 131956697792612) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566565) (lf 7305793455477668479024) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569883) (lf 963877532842246168) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592287) (lf 8264852999531353325596) (lf 4362592287) (lf 4362592287)) (node (lf 8657838173) (lf 1466448) (lf 8657838173) (lf 8657838173)) (node (lf 114852565098911132447113276) (lf 9445777922907221852254) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123708011454609) (lf 1008913531397734458) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276964839618) (lf 1080990364875931676) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870068535266394310) (lf 107761266884616) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141303956250817)) (node (node (lf 3288719399) (lf 756690508969213980) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 9298167914032467279916) (lf 6107603027) (lf 6107603027)) (node (lf 139104127590573) (lf 122058944790596) (lf 139104127590573) (lf 139104127590573)) (lf 3440955))))) (node (node (node (node (node (lf 548869) (lf 3326269) (lf 548869) (lf 548869)) (node (lf 11879702695) (lf 864776900026302492) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 8486313017503677579310) (lf 14698569875) (lf 14698569875)) (node (lf 9298240007368015970476) (lf 13288210502) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295474323) (lf 3211631) (lf 14295474323) (lf 14295474323)) (node (lf 1564823) (lf 963886878154211412) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 138554572865660) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 7852433461) (lf 8560181059691454447664) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506840682651) (lf 1135014318682636312) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228243487) (lf 9371657643955939688476) (lf 4228243487) (lf 4228243487)) (node (lf 8657838161) (lf 14764925020) (lf 8657838161) (lf 8657838161)) (lf 141304224719069)) (node (node (lf 8265006124671624741008) (lf 109964250579008) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98531217821735768159698950) (lf 1144046257217454108) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841)) (lf 9482770506747171569856))) (node (node (node (lf 581639) (lf 3260743) (lf 581639) (lf 581639)) (node (lf 1369129474381414440) (lf 1116979578671136798) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5839151175) (lf 9150620987438333214772) (lf 5839151175) (lf 5839151175)) (node (lf 140203773452463) (lf 130856648556636) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893331) (lf 3187075) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 136355549151352) (lf 8120639513) (lf 8120639513)) (node (lf 9298154428528259072156) (lf 1135039062526099552) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2040055) (lf 1071965570347876412) (lf 2040055) (lf 2040055))) (node (node (lf 6375858207) (lf 131954482855966) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 8486276978811053899804) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 792718200235491354) (lf 15504023779) (lf 15504023779)) (lf 141304358985919)) (node (node (lf 11342766215) (lf 136352865214584) (lf 11342766215) (lf 11342766215)) (node (lf 1044945627757707400) (lf 9150611968144450551838) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915945) (lf 10335256602) (lf 136904835915945) (lf 136904835915945)) (lf 3260687))) (node (node (node (lf 110511187370119) (lf 3490139) (lf 110511187370119) (lf 110511187370119)) (node (lf 132504104607889) (lf 963865987433283630) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839167513) (lf 131954818678848) (lf 5839167513) (lf 5839167513)) (node (lf 141303419314353) (lf 1071941381091983386) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805780631) (lf 107212853870620) (lf 10805780631) (lf 10805780631)) (node (lf 16845856923) (lf 1080958478769815576) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424395685918) (lf 806241099449761800) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2056315) (lf 990900775847329862) (lf 2056315) (lf 2056315))) (node (node (lf 18144022470681) (lf 878307491996762156) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197695665) (lf 9150422815860589019164) (lf 141300197695665) (lf 141300197695665)) (node (lf 134706081112293) (lf 1071955129416925232) (lf 134706081112293) (lf 134706081112293)) (lf 70927023808609)) (node (node (lf 11342766217) (lf 1035951072684589152) (lf 11342766217) (lf 11342766217)) (node (lf 1925315) (lf 1144024267790204968) (lf 1925315) (lf 1925315)) (node (lf 1925227) (lf 122056528871456) (lf 1925227) (lf 1925227)) (lf 3326241))) (node (node (node (lf 97317584773257) (lf 3457381) (lf 97317584773257) (lf 97317584773257)) (node (lf 1387172460663054386) (lf 109964048859200) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14832853203) (lf 1117009269243183188) (lf 14832853203) (lf 14832853203)) (node (lf 2056419) (lf 1062937480238071840) (lf 2056419) (lf 2056419))) (node (node (lf 102815008792731) (lf 126456924602470) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311917) (lf 9150539907251877609496) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510338141) (lf 1466428) (lf 6510338141) (lf 6510338141)) (node (lf 2072701) (lf 999920069864292432) (lf 2072701) (lf 2072701))) (node (node (lf 123705863954577) (lf 878307492533633076) (lf 123705863954577) (lf 123705863954577)) (node (lf 1728707) (lf 9150539909450900865052) (lf 1728707) (lf 1728707)) (node (lf 61029808136231) (lf 1153057307581481030) (lf 61029808136231) (lf 61029808136231)) (lf 141304358969537)) (node (node (lf 12483674284) (lf 138554572824700) (lf 12483674284) (lf 12483674284)) (node (lf 909391) (lf 9150449846254446313516) (lf 909391) (lf 909391)) (node (lf 68726792429613) (lf 13288128572) (lf 68726792429613) (lf 68726792429613)) (lf 3473717)))) (node (node (node (node (lf 548899) (lf 3440961) (lf 548899) (lf 548899)) (node (lf 131404458762415) (lf 1008892088102420508) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241820741) (lf 7084387492795500675124) (lf 6241820741) (lf 6241820741)) (node (lf 69826438324327) (lf 129755660517446) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14295670937) (lf 3359091) (lf 14295670937) (lf 14295670937)) (node (lf 2023575) (lf 1144030863249358932) (lf 2023575) (lf 2023575)) (node (lf 139103053766869) (lf 1080981572540874836) (lf 139103053766869) (lf 139103053766869)) (node (lf 16712114357) (lf 999895880608383024) (lf 16712114357) (lf 16712114357))) (node (node (lf 1302559) (lf 878307490923020316) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 7822176177757792567324) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490653) (lf 16577708126) (lf 141302345490653) (lf 141302345490653)) (lf 1153060609606975724)) (node (node (lf 15369412777) (lf 1026927930309902400) (lf 15369412777) (lf 15369412777)) (node (lf 127008023044231) (lf 8264916051025648255006) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500738601) (lf 8191047997842755108872) (lf 66527500738601) (lf 66527500738601)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (node (lf 132503030849705) (lf 1008898685172187176) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641470535) (lf 9298023806540972556346) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372026984762365821102) (lf 130856782774366) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10671546515) (lf 3416479) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 1144050654458658936) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 9372081019704308629600) (lf 69825498701915) (lf 69825498701915)) (node (lf 2039929) (lf 8560181070686570725444) (lf 2039929) (lf 2039929))) (node (node (lf 122606352326811) (lf 878296496611885096) (lf 122606352326811) (lf 122606352326811)) (node (lf 70922862567457) (lf 1080959578549895196) (lf 70922862567457) (lf 70922862567457)) (node (lf 59930162520133) (lf 999897533902471194) (lf 59930162520133) (lf 59930162520133)) (lf 140204578824415)) (node (node (lf 15503515783) (lf 1008922877850550356) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 8264925063722461151272) (lf 745551) (lf 745551)) (node (lf 132506789388457) (lf 120956614574106) (lf 132506789388457) (lf 132506789388457)) (lf 3490073))) (node (node (node (lf 110512261177481) (lf 3277149) (lf 110512261177481) (lf 110512261177481)) (node (lf 8855301943827497320592) (lf 837768496401563700) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120967253) (lf 1080981571198697536) (lf 8120967253) (lf 8120967253)) (node (lf 1153054011731804336) (lf 8707745992987516633114) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12416458905) (lf 107214061830190) (lf 12416458905) (lf 12416458905)) (node (lf 35738222026781) (lf 8264979098121896673304) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025162911) (lf 1071955126732570632) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389615675) (lf 1071965570347958342) (lf 8389615675) (lf 8389615675))) (node (node (lf 53328528777241) (lf 131954482970668) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231119024) (lf 1080969474154692636) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 135802974158908) (lf 16443580645) (lf 16443580645)) (lf 70926889590849)) (node (node (lf 11879653513) (lf 1135030264486920288) (lf 11879653513) (lf 11879653513)) (node (lf 15906480325) (lf 1080989266169593896) (lf 15906480325) (lf 15906480325)) (node (lf 16040960235) (lf 140748226822176) (lf 16040960235) (lf 16040960235)) (lf 3457321))) (node (node (node (lf 96767761850504) (lf 3424615) (lf 96767761850504) (lf 96767761850504)) (node (lf 466967) (lf 1116998270368809024) (lf 466967) (lf 466967)) (node (lf 16846151899) (lf 1117010368754810966) (lf 16846151899) (lf 16846151899)) (node (lf 1728691) (lf 8781641058972081029152) (lf 1728691) (lf 1728691))) (node (node (lf 981871590655615122) (lf 138551552508028) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570810909) (lf 8486511163792654336024) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338129) (lf 13154312260) (lf 6510338129) (lf 6510338129)) (node (lf 70926889492541) (lf 1062971565098647632) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123705863938201) (lf 131954483036212) (lf 123705863938201) (lf 123705863938201)) (node (lf 1459212463387459588) (lf 1080987066340999196) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407277777123) (lf 140754065293392) (lf 131407277777123) (lf 131407277777123)) (lf 141304224751857)) (node (node (lf 1417261) (lf 1144052856904466556) (lf 1417261) (lf 1417261)) (node (lf 184724396580942) (lf 131954818514988) (lf 184724396580942) (lf 184724396580942)) (node (lf 1639378441399468076) (lf 15570108476) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 1134992877669023772) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 9297996781644673400884) (lf 14832804051) (lf 14832804051)) (node (lf 13503516619794991923246) (lf 14898937936) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 116560313385106) (lf 3506547) (lf 116560313385106) (lf 116560313385106)) (node (lf 3825639465) (lf 1026943870007279712) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 1117024663211278420) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443547861) (lf 8560280138883256778800) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214846487) (lf 1008913529384468508) (lf 2214846487) (lf 2214846487)) (node (lf 12819325087) (lf 9150341751067296202780) (lf 12819325087) (lf 12819325087)) (node (lf 140752589668572) (lf 15839158380) (lf 140752589668572) (lf 140752589668572)) (lf 1153060609204256988)) (node (node (lf 15302295720) (lf 1135014321366990912) (lf 15302295720) (lf 15302295720)) (node (lf 8486466154191170060422) (lf 8264979101420431556638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843598295080) (lf 8707745983091911983112) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3383707))) (node (node (node (lf 1188963496369373188) (lf 3342667) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 106114751766697) (lf 837764098355052588) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976533143) (lf 9150539925943575281722) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363565) (lf 140753058660456) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429642887) (lf 3408255) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 7084252369413516525592) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 1135043461646352504) (lf 69825498701855) (lf 69825498701855)) (node (lf 113643749955258445950943288) (lf 1044942872669454404) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122608365592731) (lf 963877533915988008) (lf 122608365592731) (lf 122608365592731)) (node (lf 96718788228421268288241696) (lf 8486313007608072929308) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13134604257418583777378) (lf 1112519960582537248) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 9445881521099734106302)) (node (node (lf 57727649128487) (lf 1135023667417153620) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695949) (lf 9297996775047603634216) (lf 1695949) (lf 1695949)) (node (lf 136905372803241) (lf 130852219371546) (lf 136905372803241) (lf 136905372803241)) (lf 3293467))) (node (node (node (lf 900812294115631238) (lf 3244383) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 483379) (lf 1135006071808557108) (lf 483379) (lf 483379)) (node (lf 1549291054145634328) (lf 9371954901322555981888) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2023669) (lf 882793492458733600) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 107215269789760) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 963880281621315608) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 10737836064) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599019) (lf 9445723866517553774662) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756967207516225564) (lf 878307492130979886) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1153027619828400288) (lf 1035937875927810076) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15906676933) (lf 1112511166905303108) (lf 15906676933) (lf 15906676933)) (lf 14167680482238421270592)) (node (node (lf 15637749897) (lf 1117018065000661092) (lf 15637749897) (lf 15637749897)) (node (lf 6376005711) (lf 9372080988917983051816) (lf 6376005711) (lf 6376005711)) (node (lf 16040943843) (lf 11811815472) (lf 16040943843) (lf 16040943843)) (lf 3457327))) (node (node (node (lf 1269907) (lf 3309929) (lf 1269907) (lf 1269907)) (node (lf 1564857) (lf 117661167124566) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675162) (lf 1135030264822464608) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131109) (lf 9445732852826087604256) (lf 8121131109) (lf 8121131109))) (node (node (lf 1286173) (lf 878307490654584856) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1117024659184746520) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 13288529990) (lf 53332689952801) (lf 53332689952801)) (node (lf 114852675792889672658419804) (lf 1153052355081388112) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 106113677861009) (lf 878307492936286266) (lf 106113677861009) (lf 106113677861009)) (node (lf 954875284611965122) (lf 8486529180390187106332) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 128108608413863) (lf 87970057289736) (lf 128108608413863) (lf 128108608413863)) (lf 141304224686273)) (node (node (lf 1941677) (lf 1008889889079164952) (lf 1941677) (lf 1941677)) (node (lf 184724396580942) (lf 1080981569856520236) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091565) (lf 108864805060676) (lf 139104396091565) (lf 139104396091565)) (lf 3522871)))) (node (node (node (node (lf 73735) (lf 3342661) (lf 73735) (lf 73735)) (node (lf 35737416605737) (lf 954849992085504030) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443482325) (lf 1035937877538422836) (lf 16443482325) (lf 16443482325)) (node (lf 132507192058031) (lf 17180917840) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080579607) (lf 3408249) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 1144037460319125600) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 1117024663345496150) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 991351) (lf 1071964470836232252) (lf 991351) (lf 991351))) (node (node (lf 52228882915351) (lf 1144021518205829148) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 7084324429206577840156) (lf 17114325151) (lf 17114325151)) (node (lf 140752589652128) (lf 15972884590) (lf 140752589652128) (lf 140752589652128)) (lf 115457138711704186634616894)) (node (node (lf 3154452519) (lf 123158725681248) (lf 3154452519) (lf 3154452519)) (node (lf 128106595147913) (lf 8265105202209998159902) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 9445624753240890982408) (lf 136905372803303) (lf 136905372803303)) (lf 3326217))) (node (node (node (lf 84122371432583) (lf 3260753) (lf 84122371432583) (lf 84122371432583)) (node (lf 132503030833297) (lf 1135001673762045996) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553853078) (lf 9150620990736868098106) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303419363505) (lf 7231916395095520575514) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31338296188937) (lf 3277185) (lf 31338296188937) (lf 31338296188937)) (node (lf 11585104751533025091634) (lf 9150287705672744402968) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364418591) (lf 12013600776) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445854497302812360888) (lf 8707854102468317904964) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 999903581619609754) (lf 131954482937896) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115691323553) (lf 8264979100320919928860) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241507) (lf 135801497845808) (lf 15638241507) (lf 15638241507)) (lf 2105473)) (node (node (lf 10920940896786848227366) (lf 1117010368419266646) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1695939) (lf 1026930677478359080) (lf 1695939) (lf 1695939)) (node (lf 9150666052579048063144) (lf 107762877497376) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490079))) (node (node (node (lf 148439304486918) (lf 3514795) (lf 148439304486918) (lf 148439304486918)) (node (lf 1532083) (lf 1008908580776837178) (lf 1532083) (lf 1532083)) (node (lf 6241869851) (lf 9298276011418640646208) (lf 6241869851) (lf 6241869851)) (node (lf 2007219) (lf 8707745996286051516448) (lf 2007219) (lf 2007219))) (node (node (lf 10404224882845128286226) (lf 117660831580246) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738221977645) (lf 1135017067461705752) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161129118) (lf 11811577904) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816731) (lf 9445732873716808532038) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521357598865) (lf 131954482987054) (lf 88521357598865) (lf 88521357598865)) (node (lf 680003) (lf 1144024266984898588) (lf 680003) (lf 680003)) (node (lf 57731273482311) (lf 1071964475467087940) (lf 57731273482311) (lf 57731273482311)) (lf 141304359002337)) (node (node (lf 12550791341) (lf 1117019164512288870) (lf 12550791341) (lf 12550791341)) (node (lf 7449731143) (lf 9297969755648862617644) (lf 7449731143) (lf 7449731143)) (node (lf 2056427) (lf 129754184122416) (lf 2056427) (lf 2056427)) (lf 3326257))) (node (node (node (lf 14161240211) (lf 3260781) (lf 14161240211) (lf 14161240211)) (node (lf 1564851) (lf 16107765904) (lf 1564851) (lf 1564851)) (node (lf 68725987057693) (lf 1117018065336205412) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566549) (lf 8117450194722365145136) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384602653) (lf 1008913529116033048) (lf 51131384602653) (lf 51131384602653)) (node (lf 8523358271) (lf 8412426952121298173980) (lf 8523358271) (lf 8523358271)) (node (lf 6510321697) (lf 974928) (lf 6510321697) (lf 6510321697)) (node (lf 141304224768237) (lf 8781713150650979549278) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 7084274890716363292816) (lf 131954483085370) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1630279) (lf 9150620974244193681436) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 108860778528776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141303956119745)) (node (node (lf 7449485359) (lf 774704907478728732) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 9371954890327439704108) (lf 6107619411) (lf 6107619411)) (node (lf 130307497500845) (lf 127556503011396) (lf 130307497500845) (lf 130307497500845)) (lf 3506491))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 12819243183) (lf 109961632940060) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 9150422825756193669166) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298226494919463764140) (lf 120959567364166) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295670931) (lf 3285391) (lf 14295670931) (lf 14295670931)) (node (lf 2023615) (lf 1008922874427998292) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043740) (lf 139654084493438) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980582645) (lf 8707755012281399296048) (lf 16980582645) (lf 16980582645))) (node (node (lf 14832345243) (lf 878288799225069596) (lf 14832345243) (lf 14832345243)) (node (lf 8523341871) (lf 6346436651858344083484) (lf 8523341871) (lf 8523341871)) (node (lf 6510223393) (lf 16577691740) (lf 6510223393) (lf 6510223393)) (lf 141304224653533)) (node (node (lf 8265006124671490523280) (lf 954870336271843392) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127008023060679) (lf 9298275991627431346204) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 129751499767816) (lf 66527500755045) (lf 66527500755045)) (lf 9482770506746634698944))) (node (node (node (lf 10134560903) (lf 3293511) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783085) (lf 1134993977180651550) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376054855) (lf 1135039059573309492) (lf 6376054855) (lf 6376054855)) (node (lf 9372026984762366017742) (lf 140752253354076) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671562903) (lf 3219847) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 138554572406908) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 1144046261780856928) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2089207) (lf 1044956066809086012) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550798358) (lf 1116999920575774750) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222010417) (lf 1080958479038251036) (lf 35738222010417) (lf 35738222010417)) (node (lf 15772459235) (lf 1112496870435356698) (lf 15772459235) (lf 15772459235)) (lf 141304358887647)) (node (node (lf 15503532199) (lf 138551888470140) (lf 15503532199) (lf 15503532199)) (node (lf 1044945627757707400) (lf 1117024659587399710) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108608430249) (lf 107762474844186) (lf 128108608430249) (lf 128108608430249)) (lf 3293455))) (node (node (node (lf 110512261111943) (lf 3178845) (lf 110512261111943) (lf 110512261111943)) (node (lf 7084346957107568115856) (lf 1008901983707070510) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120967255) (lf 1117002671636545600) (lf 8120967255) (lf 8120967255)) (node (lf 1153054011731837160) (lf 8117450182627737239578) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268893321) (lf 107212988088350) (lf 10268893321) (lf 10268893321)) (node (lf 1126004372998078618) (lf 6862999526919656341528) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862875) (lf 891811141637423112) (lf 140202833862875) (lf 140202833862875)) (node (lf 8523849851) (lf 999907975236288582) (lf 8523849851) (lf 8523849851))) (node (node (lf 35736342749213) (lf 109964250415148) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197695649) (lf 900825489059872796) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307766132933) (lf 107756703416371) (lf 130307766132933) (lf 130307766132933)) (lf 70927023808577)) (node (node (lf 15637749927) (lf 131956428505155) (lf 15637749927) (lf 15637749927)) (node (lf 1925339) (lf 8486511172588747358248) (lf 1925339) (lf 1925339)) (node (lf 7449976939) (lf 127554087092256) (lf 7449976939) (lf 7449976939)) (lf 3375401))) (node (node (node (lf 10738606216) (lf 3539301) (lf 10738606216) (lf 10738606216)) (node (lf 1515701) (lf 954868683783176256) (lf 1515701) (lf 1515701)) (node (lf 16846135515) (lf 1144030867007455316) (lf 16846135515) (lf 16846135515)) (node (lf 2056403) (lf 1153009474127659040) (lf 2056403) (lf 2056403))) (node (node (lf 102815008776339) (lf 16107307075) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311901) (lf 8265105198911463276568) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690051153) (lf 2023484) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889607277) (lf 1062970465587003472) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123708011454623) (lf 109964250480692) (lf 123708011454623) (lf 123708011454623)) (node (lf 1859779) (lf 8265105201110486532124) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118798918) (lf 122057803939920) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 141304358904033)) (node (node (lf 15704899756) (lf 139654084452478) (lf 15704899756) (lf 15704899756)) (node (lf 14966972615) (lf 9298023798844391161900) (lf 14966972615) (lf 14966972615)) (node (lf 1639378441399517284) (lf 655420) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506485)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 16040452263) (lf 1026906486611935260) (lf 16040452263) (lf 16040452263)) (node (lf 7852499029) (lf 8264979113515059462196) (lf 7852499029) (lf 7852499029)) (node (lf 61030076833839) (lf 130855172161606) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295670941) (lf 3391859) (lf 14295670941) (lf 14295670941)) (node (lf 9076653869361316282518) (lf 1008923973939626070) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766813) (lf 9150548947436481200212) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549861) (lf 1044931877553176624) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454295) (lf 109964250284060) (lf 18144022454295) (lf 18144022454295)) (node (lf 12953575583) (lf 8412471988117571960860) (lf 12953575583) (lf 12953575583)) (node (lf 123710025212065) (lf 15570108467) (lf 123710025212065) (lf 123710025212065)) (lf 1153060609606975708)) (node (node (lf 15369412781) (lf 1035935129564659776) (lf 15369412781) (lf 15369412781)) (node (lf 8486466157489772093634) (lf 9371720695450234617886) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621361843598311524) (lf 8191075019440519381000) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3326211))) (node (node (node (lf 13356032135) (lf 3244363) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783057) (lf 131952670801960) (lf 106114751783057) (lf 106114751783057)) (node (lf 122609976631495) (lf 131954818629690) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372026984762097385646) (lf 140752387571806) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429642899) (lf 3539325) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 1144052853481914492) (lf 12953526441) (lf 12953526441)) (node (lf 53332690034719) (lf 1080990369707769956) (lf 53332690034719) (lf 53332690034719)) (node (lf 8121131113) (lf 8707755023276515573828) (lf 8121131113) (lf 8121131113))) (node (node (lf 122606352326807) (lf 878300894658461736) (lf 122606352326807) (lf 122606352326807)) (node (lf 70922862469153) (lf 6862999529118679597084) (lf 70922862469153) (lf 70922862469153)) (node (lf 59930430971973) (lf 1062934181702950938) (lf 59930430971973) (lf 59930430971973)) (lf 140204578824383)) (node (node (lf 1035923583082487942) (lf 1035944475614822484) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 876623) (lf 8486313014205142695976) (lf 876623) (lf 876623)) (node (lf 136904835899593) (lf 122056126218266) (lf 136904835899593) (lf 136904835899593)) (lf 3162395))) (node (node (node (lf 110512261243017) (lf 3342685) (lf 110512261243017) (lf 110512261243017)) (node (lf 8855301943827497287824) (lf 864790094165835828) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6510256153) (lf 1080987068756918336) (lf 6510256153) (lf 6510256153)) (node (lf 1153054011597586608) (lf 999883785980477466) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12416393353) (lf 107214464483380) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311931) (lf 8486340027006813945880) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862815) (lf 1153057303420731400) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523833435) (lf 1153030364848586822) (lf 8523833435) (lf 8523833435))) (node (node (lf 53330676293661) (lf 1116999921515298860) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231119008) (lf 963880281889751068) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241477) (lf 891820483057057843) (lf 15638241477) (lf 15638241477)) (lf 70926889394241)) (node (node (lf 15637815465) (lf 1144037463741677664) (lf 15637815465) (lf 15637815465)) (node (lf 15906611405) (lf 1080990365681238056) (lf 15906611405) (lf 15906611405)) (node (lf 15906726115) (lf 11811651632) (lf 15906726115) (lf 15906726115)) (lf 3522857))) (node (node (node (lf 96767761850504) (lf 3457383) (lf 96767761850504) (lf 96767761850504)) (node (lf 516119) (lf 1135012668878323776) (lf 516119) (lf 516119)) (node (lf 14967070875) (lf 1144031966519083094) (lf 14967070875) (lf 14967070875)) (node (lf 9224480056518695862450) (lf 9445723845626832846880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983952629915) (lf 139651064135806) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570745373) (lf 1080987066072563736) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838175) (lf 16577495108) (lf 8657838175) (lf 8657838175)) (node (lf 70926889361469) (lf 1071978764487606352) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 106113677893777) (lf 1116999922052169780) (lf 106113677893777) (lf 106113677893777)) (node (lf 1459221259480481796) (lf 9150593952646429409308) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608643271) (lf 1062970470351863900) (lf 128108608643271) (lf 128108608643271)) (lf 141304224751841)) (node (node (lf 59927477755949) (lf 711652313672171544) (lf 59927477755949) (lf 59927477755949)) (node (lf 184724396580942) (lf 1144024268058640428) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091621) (lf 15838576700) (lf 139104396091621) (lf 139104396091621)) (lf 3424567)))) (node (node (node (node (lf 13020315782) (lf 3227973) (lf 13020315782) (lf 13020315782)) (node (lf 26941189365801) (lf 774706006990356510) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916741) (lf 8265006135112823734324) (lf 14295916741) (lf 14295916741)) (node (lf 13503584176538449985582) (lf 15570108496) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 116560313417874) (lf 3539315) (lf 116560313417874) (lf 116560313417874)) (node (lf 3825639449) (lf 131956428898400) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218701) (lf 1080987070233313366) (lf 139103322218701) (lf 139103322218701)) (node (lf 16443547829) (lf 891820483057057852) (lf 16443547829) (lf 16443547829))) (node (node (lf 4228128799) (lf 131954482839580) (lf 4228128799) (lf 4228128799)) (node (lf 17114325179) (lf 9297915703657241051164) (lf 17114325179) (lf 17114325179)) (node (lf 123709958095008) (lf 16577822828) (lf 123709958095008) (lf 123709958095008)) (lf 2089087)) (node (node (lf 15302295724) (lf 1144021520621748288) (lf 15302295724) (lf 15302295724)) (node (lf 8486466157489704943750) (lf 9150422816960100646942) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404901) (lf 891787498379329544) (lf 132506789404901) (lf 132506789404901)) (lf 3178761))) (node (node (node (lf 1188972292462395396) (lf 3178833) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132503030833321) (lf 864785696119324716) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108007568553951430) (lf 8486511182484352008250) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507192107185) (lf 130857722298476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 7895909108658213191704) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451415) (lf 1144050660901109880) (lf 69825364451415) (lf 69825364451415)) (node (lf 141303956283625) (lf 1062957271447371844) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 855771900802187414) (lf 1008913530189774888) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 96718788228421268288176160) (lf 9150395794262824747036) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13134604255219359170628) (lf 882803945067020336) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 9445881521099733975230)) (node (node (lf 57728186064937) (lf 1008923977362178134) (lf 57728186064937) (lf 57728186064937)) (node (lf 1679555) (lf 8265006128515753967656) (lf 1679555) (lf 1679555)) (node (lf 132506789159081) (lf 140747824168986) (lf 132506789159081) (lf 132506789159081)) (lf 3490077))) (node (node (node (lf 900812294652502150) (lf 3277151) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 417827) (lf 864793392700719162) (lf 417827) (lf 417827)) (node (lf 1794139) (lf 1117024661869101120) (lf 1794139) (lf 1794139)) (node (lf 2056437) (lf 8117450185926272122912) (lf 2056437) (lf 2056437))) (node (node (lf 17044376608787) (lf 13422952515) (lf 17044376608787) (lf 17044376608787)) (node (lf 33539064438813) (lf 1008916277895102488) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194702) (lf 12013797408) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980599003) (lf 8560289158177139441734) (lf 16980599003) (lf 16980599003))) (node (node (lf 10625756967207516225560) (lf 109964250431534) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1597507) (lf 131954818383900) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 1044942877702815812) (lf 16443547845) (lf 16443547845)) (lf 14167680481138641207360)) (node (node (lf 128104984289417) (lf 1135032463510175844) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449747535) (lf 6862999537914772619308) (lf 7449747535) (lf 7449747535)) (node (lf 16846282987) (lf 120958090969136) (lf 16846282987) (lf 16846282987)) (lf 3178801))) (node (node (node (lf 1728659) (lf 3178861) (lf 1728659) (lf 1728659)) (node (lf 1515687) (lf 123158725263456) (lf 1515687) (lf 1515687)) (node (lf 1810525) (lf 1144037464077221984) (lf 1810525) (lf 1810525)) (node (lf 8121131093) (lf 8781695102167609573408) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477275) (lf 109964250251288) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362592315) (lf 1135039057694261272) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329633) (lf 16577511494) (lf 70925010329633) (lf 70925010329633)) (node (lf 114852675792889672658419772) (lf 9445732885811436437596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123705863905425) (lf 109964250529850) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026932878649893058) (lf 9150611967044938924060) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407143526599) (lf 96766150443016) (lf 131407143526599) (lf 131407143526599)) (lf 141304224555201)) (node (node (lf 15906250925) (lf 131951597060120) (lf 15906250925) (lf 15906250925)) (node (lf 22549364817) (lf 9371909854331165917228) (lf 22549364817) (lf 22549364817)) (node (lf 132507057627309) (lf 13153992772) (lf 132507057627309) (lf 132507057627309)) (lf 3359035)))) (node (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (node (lf 1369121227842879528) (lf 963857191340261406) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16443416773) (lf 1144024268595511348) (lf 16443416773) (lf 16443416773)) (node (lf 140203907735759) (lf 122060555403356) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5838675991) (lf 3424633) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 131956697333860) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 1135039061855010902) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1040503) (lf 1153029265336860732) (lf 1040503) (lf 1040503))) (node (node (lf 4228112411) (lf 878307491057238046) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588751483038) (lf 900814493943431196) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913040483) (lf 16577839214) (lf 6913040483) (lf 6913040483)) (lf 115457101795695841518534718)) (node (node (lf 6912548903) (lf 125357748936804) (lf 6912548903) (lf 6912548903)) (node (lf 128106595131529) (lf 8486511167091189219358) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 9445795890026731372552) (lf 132506789404873) (lf 132506789404873)) (lf 3162383))) (node (node (node (lf 92918464454791) (lf 3293521) (lf 92918464454791) (lf 92918464454791)) (node (lf 106114751733905) (lf 864786795630952494) (lf 106114751733905) (lf 106114751733905)) (node (lf 9076798001593970114710) (lf 1117024661466447930) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419347177) (lf 882790193923850266) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214797321) (lf 3309953) (lf 2214797321) (lf 2214797321)) (node (lf 94905178124558541550665754) (lf 6862900447727854010392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 9127780360) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315284664) (lf 8781641078763290329156) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 999903581619609750) (lf 1116999921246863400) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 141300197744817) (lf 8412553052910864777244) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681093) (lf 1112510066051481648) (lf 130307497681093) (lf 130307497681093)) (lf 70927023841401)) (node (node (lf 10920940896786378440712) (lf 1135024766928781398) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1794255) (lf 1035937876733116456) (lf 1794255) (lf 1794255)) (node (lf 9150634525732254580904) (lf 108862389141536) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178785))) (node (node (node (lf 148439304617990) (lf 3195235) (lf 148439304617990) (lf 148439304617990)) (node (lf 1466515) (lf 131953878761530) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 9372062987713613070400) (lf 6376087579) (lf 6376087579)) (node (lf 2056439) (lf 8781532972581023940640) (lf 2056439) (lf 2056439))) (node (node (lf 10404368998033204142098) (lf 123154966773827) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738221977629) (lf 1144024266716463128) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918370892693662) (lf 12013928496) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17114816699) (lf 9445777909713082318918) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677910169) (lf 1116999921649516590) (lf 106113677910169) (lf 106113677910169)) (node (lf 811075) (lf 8412670146501176623132) (lf 811075) (lf 811075)) (node (lf 61029942616135) (lf 1112519962998456388) (lf 61029942616135) (lf 61029942616135)) (lf 141304359002305)) (node (node (lf 15772016813) (lf 1135033563021803622) (lf 15772016813) (lf 15772016813)) (node (lf 647239) (lf 7084387488397454164012) (lf 647239) (lf 647239)) (node (lf 1941613) (lf 130853695766576) (lf 1941613) (lf 1941613)) (lf 3375413))) (node (node (node (lf 12147957907) (lf 3309933) (lf 12147957907) (lf 12147957907)) (node (lf 1466535) (lf 136352864796792) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 131956832010342) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389566517) (lf 8560172052492199690288) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478164998020239958042) (lf 1035935126880305176) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341807) (lf 1080950782456741916) (lf 4228341807) (lf 4228341807)) (node (lf 70925010313297) (lf 2023504) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768221) (lf 9445804952201567518828) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8264866511433774596240) (lf 1116999922454822970) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12027736550504854511682) (lf 9298194926834138529820) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076843046387410583718) (lf 9127460872) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141303419248833)) (node (node (lf 7449468967) (lf 783712106733486108) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 9298276000423524368428) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167116) (lf 129755526299716) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p35109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc07e8daca103370c07d8da090fb0ebc1d686f310f941fe33285d70afe18c283ec25d058d10ee355843aa0f719bc8258367079141e61948220a0ef02fc01a50758bba19ba81dc3df207541ce0fc901490db228443647dd900e1f72838c18302fe41be158834ca0db099c0c8506b8a56165243ec87d0bd5223e44786528f7b21743de50698836153c1bd506781ee36aa832c361073e3f9a831d0510cdd418627e8482a0bf0fdc241905da05a20e243cc879114e20e201dc361079640a201cc03b000200e282dc40d09054166142834aa0af1064209904aa0ab106c829c36106f521d605388749f5b1aac7d6505186ce176c1e4504f8bba176c3374fd188c63f423e2c8070f89413682583c89f571aac7d5504b8bae17543374ecd86520552763cedb1d9a0f847634edb87ae0f5476d50498212127a800c5112001411e39884dca08b19643328712a0871c9c31650418d0e1c4a81fc50f1ecf0f2c7b3503d86ce19ba81dc3d91c0940e615d81ea9007229c401503785620d2a81ac2af069940ce0658052a06307bc706502f8c721c8431647c3910e1f0a816c8a7109140ae28383f690fb21f479b8484a05317641e4502788c61372811c4630e4e408a812c4632047143426e50218bb2079a80fc4ff07ed407628583f6a03703f4242501980ea1c5280bc2bb202b17640f550138a0a0fda808c46f01d9403e1fb900d844a402e3ed883ea0131aac35384e0a00f1aac35384d68f67221c3d950058a0e36f2801c5071cad400639384dc9fff00ac1cd83929ffb0eec1da86390ae2189a7fdc341068e0a3a7fcc3b71fef097c00b4ff589f2141c7344ff389f2387a7f8c78b0c421e123edc8590fb53fbe7f68fef09da13e477b4fef9fda3ba42728ef09fdb13bc28284fb1dc93fae1b18f0f07260e541f38017080610e27f4c1d9019e015a7f3c3cb08360dd279ac3cf1e693f960cf8f009fc714041fb487f90b221fa26fc2b501a5136e26f83bf09b53f861e083c709b13f7e30f861907913f7605784389eff1a9c18b8f7e8e6f1a9c39b4fdb8db21c327ecc075002d3f5e15b81da9fab04846ec4fd3806a1e7e3cf88a50f2d3f4628784a2906b20d41d94fcf902a20e27e6c2ad01213f2e188834c9e9b1a947a6479b91321e6a361c6a5056616cc3614fc98d4a1b0a7e3c40909393f163d08fc3914e21e2794c6a51e513f0615c8f289f7f16d47db4fbd86221da41a942bf84aa036415f4fbb84aa0afa7dcc27904ea04da458c8b311613ede35282b70d793ed622f812101bd3ece14283529f6305cc1a84faf82de0d4240ac8a710293d362dc8f4c9f5b02cc7d5c3ff08753ea614481369f4f208c44c87a2901f203c40888ae8fc722843f147f791661fda7d2c5a11f47069c2bf4fa18a7219ba7bdc6a51ef53e7e0908ec09ef70adc7bd4f9d8d4a16c435e4f9b8d4a3dea3f4c2550602036434e82a5013a1fa27ccc30f06a53e5e18d862a9f1f1a3c7c74f51855e0c44120834c9e4306f41388f210f8d1fa609382711ea21eea3c9c7930fd1098e12982628e671a9c36987328f9b222c3e6489f9142227a7cac68f0e1d3e4e2d5864e9f231b4c3864f8f8bde1c3209ec7e1113904e609c828502793e3611e864e9f17229c3e04f898d261c3a7c3c793101d3e16292855890df222c4374f838d4a1a247c082770d792236352868d055a1af23cac795111a194a7c0c5250afd1f8645687e09eff1b7c39b47eb8f2a1fac1384f7d901a1f2e45087ca90d322cc43447ab84e23c843d54f7b8d0e1af27bcc669051d1eb6369866e8f231e443d64f7784ba1a9c36f866e9eeb0bfc7b9c6cd057b095415e4f7190d222cc3e34f6f8da61cd27b6c5d303cd1c5623480ec8e231c5432b87109ed71aac05583ff08712eee352868915c92ee63528f6a95cf1a44389480985f20ce41388f2110110d563528ae686a30d5413a8350976f2eec5db874517713dae15b868b0d813da662b8cb50e8632da7b3c1090836127a7b2c12d1ec701d40764f618d2a15627afc76b06221cda7aec2b503b53d6e0698131051d21d6158815f01a50d161a2833f051d1e363c688749eb321ec40bc899102d3d5e15781db1eab0a0c1a64f5385661b0a7a8c8a10fdd0e4e1b183929e9f1a947a6c2b70d853d2e2978cb095d72bac14287389e930abc15a818489a31aac30c83c90802134436e8439050a1cda7a3c6570cce10823eac88b0fa92bae35384390cce1cca2c0c1a70b012b9615b86c095c72b8c5728aeb08822bc27a2c2b90d852b9e15c86c095c72b84573844315c52b86223844d15c13d0e0d585250af93d0634486ba9e7f08243154f3d86b214bc00c836e9e7714bc2f44f39854e0d3a79bc88710993cd62e983c89e67032c0484f3188d619ba797c0251e5b07f402f4f2b88de0f22794c6870d7d3c9e15883529e4b22b4447481f914a207a791c2710fbe3c8645987ea9e3f073402a4f1d804a017a78dc1d500a92fae2af8bea9e230c743698f109e3322943cf4f1781920a3a3d7c8a50f5d09be3d888a70f4109b6136826f06693c5623c867d0df13c4e17b825505960af2788c6a7099e1d7439b4f0f8d52069c1474f0d862e1b7c1634f0b856205d40694f098d4e1894659c1ab0b052f46659858917a13c1e0d3857c9e0b02ac21c4c9b8d421a8c64d4c0785ee0be46034f03805a0e5a780c51f0ad1) (ReplayFast.packedGroup 6 0x1c243808eef211a19ba8a1c5cd03ee450a8b3c12100b944d62e981f3226945960fa8602a2c7155482a51618e0619ba8afc3cf22bb1c1c2ff515b879a0e6c8acc5552115455e065912c841b07dc1065155803a00da8a9c55520a51cee3c587890da61cea8a8c3170dbe1cea7d0c5451f41453e292857ca29b14d4432882ea2971d643875149876a0f04301514787fe10e28a2c5cd228718dc301511387ca444a86ac5cd0c66180a78bc45d01c1083631b8065039a092c106825104164354068c0d11e2d450621a80b6a237116488d513f903e204a89ec1f921a544ee189907ca273130442b8824a26f1a443875135879a19042a38602a2671c9c7fe51318bd221ec40b836ea25f0754028512d873600ac02951118c72225c393911089af1c9c26b512b8dc20b1a894c28f015b02b40588016a24f3c6402e51258dd617b2891c321030144862b8838e9e570fac795511f80be1e9c88ec7db043d446e2728482a233102482951178dd617aa865d0cb06dd44568568050a22700747965111878e189a887c88710d544360818f62a217199c21d424f80ca075c12751098c62136c2ad838588460e12883c40d06d944160fc90d0a207105c33747ff8ffe22e2880c5770a5143fe2f583b1090943f60818fdca1f742b400b50f98a86155c33750f788de225a87ac7270f0d43ce29590f1839a4322877c02b07360152874c7af08ba43a406f50ed8716005a875c7af08ba0384874c00b0fe1439e2af8382a1cb0e0c30a90e39112209a85ac33d216943860658050a0ab0f2c82a50df8732428286ec5d921b70fa486cc5710c55435e00e805ca1ab42d4028507f818a0334147504787d20e42817c53d204715b42945001803a00d27f2c42307013f7603a80929f6b106c1e58f6706f6414c23284670a8619ba7adc573035d3c060128edb884e0e02763c1d500ad2bae2e381fd117a017c03084bb00121fc2570c1fd1e3922fe0908fb5000f001c02e48bd8b8e07f430b48b38ae20e4a456c025070122ae1e5908a914f00ac1b180168c3f029c7ad44d18c3e1342452c65f20fd22861e983f08fd305143f448998bae40ba44bc3eb200122561f5904691271a847f248918d4e2baa447c45315c1222e3508f008ad71a842b545678d42159a2b4c6a10ad10db61ac836c86d70d641b5436f86b20dba160c25505811ad634e86b48e3b1a7c38e471f8d3e1c7a38dc69f0e350e161ad838486ff0d6c1bf438386b60e0a42ec58719050996129826487030d6c1c048319d8e0f4c76d481187d6408a3ffc8110ffd1f3e40887ce8f7320443dc4807914220c23c7c8a10f1d003e403800e900b201c40247a9900e1ea2291c8a70a4520ae453882a88c3217423047b790ba1eda432c88b10c9221e456888e910722b44554863915a218a3fcc8ad0ff11f4645987d090b3216445f485f910e22f2421c8991085208e44c88228fe322943f84851914a220a422c8a510a1194e44b86529067225432948319122194a417c8930ca5148e42f852288c3211423043b390620eca416c82f076520ae41683b28fe720cc1d947f190560eca138c7f304e11fbe3f882708f1f1fbc138400f8f1e003a78ec3df1e393f063528fc08d871dec3614fa38d523e8a7d2c6a91f493e762018fdc9edf1a9c7b74f83856e3e722ccc5991f053e063548f809ea31da47a84f5f8d4e3d7a7a2c6a51e893d063528f409ea71a947a94ae58d4a2b927a1c6a91e8516063548580872f0d8c1cb438f86c60e3a781c3631e051cee353873a8e6b1a9c39a440786ca101a360c6a50d811af635286bc8d771a9435d437586c20dd239cc6a70e711afe35286be8aff1aa42bf4cb38d5232ca2c1c6a90b0515ee354857a9e0f1aa4783457d8d5215f21cac36307290e461b183908a530d9c294437986c20de2782c6ab1e0910de3558436887f1aac21f44398d5610e221ec6ab08790dee1b0837aa1a707d47b64bbb8b622eea64dc69d1935215e4438856a1a307c40f350cf851e0334866c2670121432e40a8798a19307c40c950c7839e064a1bdc3cb0832155c1bd50c587d20f22777c4671ddd430e032802b2183032c85fc1cd00a142f6162866ea177109c1d98381105a229c41050b9876a0efc24f488990b222222a5c53b0a9619ba834c3cb06ef0d841d483769fcf0f2c1b0837d20d20d847f350b78212032c0c350a38196428a85ac343215942ce36c81e8a1631e643d0803500ba02e4086817ea15b009c8564fe787523f9a106c33d041a093a857c1cd0325429e03290a6a15b00a414750a3a146024a855c5c70c2d42a62af858ea14f0424065841b0126073485150a587d6118c28784d8a14700440284f719ee206f2850c3611fcd1e76403879ca13f041438a509d83ae016284dc5d90412079a84cc6f30909056605f84fd02b13c9600f90768fdb09c43298f250fd9425e0e9828e9ddf11943374ec79d8e0f6c1ee8eeea12b412c31341d983b20a3a833d0671b811fd613888110fe941063c390410f111ec645387b09f17176c0f548499f162122849c6b70f1542466dd8da501f237a2847c1b9007142361b283c8a1170d841bb4e9f9d321bac74f508983d63c3612e8f0ca10f262c4cb87451325213642688871031421670f80fb1b5d2f5636e873697a71bcc2f54bcb97a62f2c3a28bd4a10714ac0ca42c784ba0c541635081a102)) (q (ReplayFast.packedGroup 6 0xc84008825f00e63fec21c839719c630bc67b4d419ad2324c6a052d5869201a2969c3c703da07a2965c3d907e148e601683929a5b00749474d29830215b45cc8ae308d2119c94983c7077e1e0431586a7041e07a469485291dde097c12d80909a5306045cc834706821e04353818f1a520a3c03980909a53097c0484c9987860a040188ff69927088481d87db2471323e05a80af002d2e661e383bf0eca1dec313456d95c60604234846725260d1c2328463202a322c2b684370ae21b022b6c181068e2b8c234846725261aa480a8c8b191e1874231856d1dde1b042b88b991a5a34ac694842709da31a2647c5a30d8115b680a8c8b0ada1b02617c221246a3c725cccc2f16ae03645cc4c8b8c4a18743c04ae383020f1c1df848d0e0a1dc43af87750c4e4b2c447cae3111e322c22484451925322e647844f1931223e228888f0896322a90ec0990126096c90e52d1a15a015a967cbc118f6163464152cd884e3762965c6a908ca118c21c82811dde15dc21b52c98b8e0f5c3f8524ba4960fca963c10d09b14b1600380dea58711641ea882aa583000495752bf87b2435a253c0250705128625083b9094d4af627c83eea5770b0c1628734a5731c64261484f8ba607a2426c84d090d2016402884e819b03341a18186a56f0db44268482a56b000402e52b3881a1202958c01f07014abe27c840d07de4ab67e7836ca55741741f952a9833e16240df52a78322064c2d4888ca54b195c35f46098b722b92300c60107761822951c1ab0af93d7e36984cb1ebd3df67be8338a5431b5436b83c8860f0c1c38d529f8b0e222a459c39d005622ca94ec36107960f2294dcbbb17720de294cc7890f0e1a1c57252978bb2434294ac6d30eba1c2a949c30b20f94a4633e847f0df13206363871a98fb1d6c18d86211edd31e636c907d0626434a5e1c74305fa0cd25dfc6570cb6132c21c82850e6d0b1e30d873881cb03941634bbd98f22f0c5df8587177931e663e858d0b1631e263ecc810b1231f2947c3d907e2493402f528d8b9a1812945c6d30e6d4a26090845f244a0172943c46307d60f22863c54f218d4a161eb83f0a4870d6c921528391424a069268f1ca4ff007c93ed0e724f748f4450527983e20f1c234846703ce07a4103907ca4ef13fc1f652758dca1272939c7f110ee17aa938c7cd0fc9480e9018f62a4d706f49358534a4df0f1c301526d820a11a424f526b90c61f22934c3c7093d499e28684d6a4cb49341f752638b9e440e20f91029e4b1e6c7925261a47e0fba92fc7270a3a3f8292ec6e50945135e1f584d6a24f449c3cb43b387663cdc2404f6582063d9292dc6a50b79468e30486030daa468a92cc7070a26128c1e385fea4af0434408525586920942929d127106d49462808111249f0f6492483eea49b1ea4420524b8fe220da924c8371e32435a923c11100b9491628083eea487439c2e3882ca48320dc1f6523f8f3a2102834c55520d148f6411883aa47741742445239907e0fc291bc45d105548d678c87d6a4670d8c2928017072a0e4c1f38f9ca4631434251520d86c64832917c3e7072548b62868350a4573c6490952298022015a913c46f027d441e00c9106a44b1ea441a52238066488685090550a9e0ea290fc1d1038a005c90ec073051d486e0e88050a4331e7401b5217802202528fdc46d23f54856236846b23fd1fce43f87f2a42700941ef805c905b208c41652118f52470a8e7c0bf239d46361cf918ca41f13042118390a41b0fa4826520b83fa0182796c3e51e59482614c86b4a40f128c24f86910daa19ba902c4e10a1a0c5e36f83170e69480e18a80f0a40311cc23891ff8a7e154433751fd8f52213a8fdc5dd079147e62208380a3ef044486b51cf803a473a8fac42718d541862069060a3e70e6c85051f1879e180a8f7c10d1ec547b6059843c83b307240ec4f3588c63cd28f5c3e10fe147a620a91a482a711140a951e7880610ea8f2c10700ea03c28f1c07723c310bc20351df8a9e41528eec3b908e611c48edd0f920a5439e1ee90e6a3b346941e451d7819e42b20e0c7eb0f8e07028ead04b1e55474e27084d90e4e14728c3c363230d4746086805ca39f046427891c3239b054c8e5c7c30f4947260f882489fbb041c7ee51c780a6015c0e6806aa38b00bc14751c387c6046402e51c18b8e17a2384c3cf0e12107425251bf8b9a3caa8dec39b0836024c04b80a723770aac06951b9817e40028dbc5d91e5546d60f381e9034646ce189821291670fa445951b18f3e00da8c5c68d23154276032909ca2db075c2a4916ca35f08140f351ad87c6048403051ab81221a6404951a98a26128a8d3c075114d46962e891a38b9e19ba8cbc3cf232d46861c181f90ab618aa857c55503ee42ba8cfc823109516563c68594a23b1e9c0fe911ca33b0244049919b84d21082429c82b10a546661b083cd0791465e30186070e0e19328cacf810c55464e3588752a32300b4867518f83e6180a8c6c3cd0a8e422a8acc3cd22b143662e683e90c6643628b3c3e322cd462e15686bea31301dc20351878b9a43128c2d13d00bd460e3cb91819e3244f478e517f870645f67d38f1ca2f707d40c9517988ce11a483e51778362064a8bac1f922e7174c0f981e6a2e31c04337516f88e219ba8b6c1f7032545ae43588630a6945a61e785ff211b) (q (ReplayFast.packedGroup 6 0x1bda9d6c5b51e9d4eae33c8262a7531dc41598f28a74f126428e53a58d0e1aea9d1c7e304c54e863668fbaa73f0c6c39c539d8e864e6e363871ca7333d3c0ca53978d120d5230bc3e50c2d4e5692691aca727143c0c0538f8d1a4e3a9c8c02100461e3a7bec29b1efa06f29c7c2ad0d814e361ef91a0a7171c343328558a71322c43e353878f8e4d343f5538586c60d9497d538391c2005a9c0c0b507123eaa9bfc7591e514df615987651f954dee3588a98a6f31a2c1aa53778356084a9bac72b026213729b9cfa721cd4dc653f8f451e9e016242dc7a910b54dbe4568836a6db018491a8220a6d70cac3778754a6d3087c14d822090873c6441b88a088ab210c22a536780a616dc0285365a2263c6441b9284a36346c488953639e1a136a88ed11d22254cee99d9014a6c33c649744c9987c632629afc66f20960d9c943535d878a18c20acc32902b14cde00f933711414d6e0f681e68c2f185c02f5359805601529abc2c303c94d562118396a6a7009487353518dde49dc9a7d05d0909210e421883aa69b008408a805ca24f449c01a4fe59fca13829a5c6ef15014d262498096a68f01d488684710e2a46729a2c88d1e820652623c749188d185e3d388890c2d4d0e1ee931aa68300ac1c9533f8a4a15ea99ec6b114fd4cee7bf8630a6730f6400e83f1266f48fc01b533580f204a40765333839a019412853318aa6150433752d789ce4b5a937c3b924dd4cbe12a83010fe94cb60cf856b8a3e15aa995c3d707e522b61ef88aca373141c8dc532983ea07a2993c8b70e394b5696a92e0a343009478c881f2342017a992c329044948467808025242220a2991c45d01f2037a990c0fd09d6116484c531f80320db298ec39f21154b1e28f852f0b96443c445520f88b2211478c84eb2386046400d920e915b207c78c8025115a017421192c6a637007c1c153198dca179a98bceef09394c562a48600a62711bc217931180fa101a97bc507017e4bda987c3990a9e422a425c84b102e0daa986c39921154c2e03c8adb027d471601691c487eb14141fa5309847e40d2983d27104c94c1611781e6a6071764862c36321894c0600e83d921ae1e7c66552ff8a3e1fb28dcc3f710761e6c8dc512187d2448297ec2b1069d4bee055843aa5f30a1413a80d2a5ef00e43cd883b07ed282e5098a090886282a930d26100694bb6509844d14194b9e1c1923d07e14b9611c8350a5bb0f4c96dc50707dd4b4e349868f03294b361658a4ea45f0f2c829509388a22a626b3c3df115934ae1ec83ee9933048486b470b89261a443854c6d899e0c7439c4be1887648bc21c4bdf8d3a0a9404e878e97af020400b4b1d809e16dc1d4488f8872223a58cc2e305d20b5c60645738ae62c6c58c82c916392c6e2b982cd05a62f6231ec01d224e00da2b9cb1b17ae0b7c5ef448fa59a374a246c705212502a60548be717ba0b245f040a981522f7c16a8bd881530b3c1708bd6807f0f1c64c8c6d0e0a00fc31c902f1acd00fe6368705091a02a464c8573007e0f1c1df848f02ea0d1c3af87751732189c3168eef0aee4bb481183a5015629cc53f844314e9123e01f8c6d1a5618f42478183019601a2695c46908c644ac96d8d2a8c7b11a41e383bf041218f46a9d0151a833c343164d2b814e0502645c0192196332a636c03f0ae611a423392e718da0d0464c9015041e322c5cc907e991718e42b9846908ce4b9c9729015191600fc636817506820c8469580a91932032c80a820f1eba0eac96e83bf08c63dac1d5838f202a083c0fc907f25a63502054c41b1aa634aa052c0a9014a005a6a9cc99091e354c232846708d2118c1dc905324f243e4146828717321dd403481410305359e5cc8eee9aa7032c01f4d2b8ae600fc233846909424b9c0b58c6c9933097c12d8c991987042420d80969933097480a81f9007e02e42348463198634b46a98d671a56006400e8c989997006401a4cc384ba40540fc803f08d2118c0658ccb1992330c1ea812109da499403052f587b2017a978c25b03293f4e1ec801d1fa6017a64cc0350f3e46b22b9c03f08ca118c1e183bf05724bc408480cb018a1b04782863919321284040808d002e15cc01891210c124bce2d781948ae70f1c1df8573041e18aa64cc6390d4a0f1c1df87590c5a189c10790230ae23262811c20f04220a3a29dc53b20454bc6382868b25df042425052ed841e0844068403f821200fa975c3c3002d4ba641b83f0917f1ebc78c83e3117d4b9e78692930f094b961a4863d0f154b8e544845115494b86297836ea5bf18d494645398a723bba96eca7b1456162c53f4ff1878e0efc640c6a90d4e18c2636cff1202900fe01f846908c60f0c640803f08d2118c1e192db18d9320618a8c6d815a050256dc319062a405256bc6c719021be444188b495ab2b546368ad7088e2b6a636c44b089231ca56acc6915aa114c63652db86324052404c21b033a2022571c3d900c100fe57184a1083a00fa96cc4ed25af0f541fa52d59f9e0fc2904cfcf06d535a602681949a5319e49044bbd8f2622ba5bdc58b16f522a63fb88a897330f1c1df856d8d521a9c313403f830211a4233929306920c840bf846508c60f1c1e183bf0ada2e6469486390ed218c40fc820f25aa07a40f68d69002e229c048803f004e010412d818f1ff62ef46a04d698692) (ReplayFast.packedGroup 6 0x1d4a1154f98aea16f2a7bc6a50d4e1e22a7ac02b074153ce0c380a7030553c61708a32a067019481954ef8412093a819c39d206553b640f8f00a9d745bc07954e98d9e443a956d2ad07e1539e3d194e590463c02a71c52b21914d661ce9358a79f0fa42b893cea9bf19141a481cf29bd53860d48016a9bf07c4128544f8d3e1a843095075820e513a7c5c1eb1f1641d2a6ec50f25dd054e2208152a9b707541ce88a700fe015aa6cc1751889409e28790269e77171c79d54d786ce005aa6ac4f7065e055a9c4d389037d531e1eb94c68bbb17740f354d3854e0a3aa68c25d2029533e206884d220d53364099106a86b0f84a1a54cb80ee108244ac50f08c62252a64c6210c4a16f2a63c5c70c2953167a3907ca987099c04c54c189f251c4920c3d724813b6e96c923d1db552fe43c83eca97b1aac35384daa94707bca5154bb83de3ceaa5cc6e508121282a5bc55f13b552d60ec80d100b152ce2828c70a9631bcc07d8484a95f3c3480a5483881a13e41ac92d91072520c96154ad902a0daaa55c83b25b152a62768a96a94f21e42f654a5861a0d32a51c6f30bd9528608693f281c30aec070549f8b8e0f74415549d8efe0d42a4dc427133552663729230a92f0c4439c4f7180324b5205ec893033e02f47b8549583f218a29afc6ff0e0a4d7aa49c579072d52464508ccb87a620e441b883b102a207c3cd8ccb263d523e9f288390feb205488346538fea0fec329548d83de4c920d9c1b30ad148c62319230a91715c41cb548983de1bcca43c5c70bd552160f786f321ff03f487f548387622054816948186d61784240516b8b1215a628f916b0ad151fe9428839102a4c7c41d879b106e207c1eb8ccba5621114665547d875629f2a3dc88710d6224a792c01911423c9441d547990721024a3bc815263d51d638b8630a02f01c480b50cd819e4332a39c0030f5e4c8aa38c45d259151be21389baa8db112c4dd546b85c204f2a34c079002d4f469e88aa4a8cf097c12d8094a8cb0e8453e546383a20714147546186561bb4178507983de41e2a17d1ab285d517e0638073016d51760899456a8b70ebc898545988120daa836c1d120d9515e07b8ecc97a707bc5e95017a02e038aa2ac45d28a949ce2e39272a89b51342f6545581f2120a38ac0a700f21c52a29c45d248a51469648836a12f071c84b544f88d21292a26c2251f861f629dfc46f277d512e90383c8a6430c3c1a5484981fa13ac99088491d99512642887d6a3cb11a48f2544784b6065aa22c1cb04ce0662a21c363074a2362a20c3b9078e1812a1fc3ff084150f61eb83f4a31f174c8c74e7589ce13fc73a543b8d520e5aa1cc3a100a950661da9418a827504c9e0543787aa50d622f87f0a867190498a543184be09740784ef789ea142c77b542fa07a005aa16c52b28294d0e2af9342a2df11cc8b7513b83d244ec0f3542b98f2181aa14c36d1f9f3f3c1fb5427878e181aa12c83925ad508e09593b9219d50861da83c10c0d496e354925aa807214441b53cda79a20da9a3c36f1f9e4b5a985c0af2805490e1ee9242a513040c9a3480985362022919c661246546f61f19288a14346f4850480f8e9a203a908c3df24212c6e985813896332c6458d541f87a6491292cc3cf24b149de1eb9276a2230fac8885375803241da09ec2990279450628893749e030f7c780403f8a2600fa291c02d22810d7e1af85228c5f0c3c31753ab85324eaa9cec2fd2739129e1ef84a6a65b1624996453b8bb614ea863c1f1218d43de09690f69127162444953298ba64ca2a0ec5db0a51506e0558faaa05f17548174f9d8d563e727c1c6891f0550661e08604a82f3f3c965426f84de038a819c02b20652abe5568a710e9a2abaa0ad41307e14fb60fa93eca8273f3c1b75411a31616f2a07c3e706c63cd2a06c469020a128aa05c30d042550261b78fcf2509501e0ea8058a80b10249fe5403815610cc8ce54018d2e15629ffc3d9255d4ff606590fc9f2f3e5c31353fba15a014a9fcc5250b363c1a9fbc50f093d09662aa819284af153c1bc400f87b20d6412c8257003a00641f8800f10814fd641b9244a7e7041c80c53f18736422a9f7c76f1f81332e00f8ccaa6e70f4c98d4f2f804a0f7c9b98f2ea7db07549f5c54903254fa615c86bea7cf434c0fc9282a7cb0f6495e53e38abe2a829f0d0cd06994f7e1f383c8a7bb103488d50b1803a42c28bbd17700714f6e03f8016a3e3174c8f853c187aa4f029ecc01923714f5e00e91c2a07b0d9481e52198372486479e53d580324aba1d6c3ad07dd4f4e3278a7ca7a327dc2258a9093eb27d42258a8ea09b1a2c35d448b86c2104c245904ca79f176431d8f3ea79b0d6c22c83db0fe14f2e3158629063a175c9e4c4cf0e6d3d962378f64a78f0f3482953c588c6143c1f588aca787007c76d520f87c6483a8a9c3cd22a549261cd8374a2570f64924924481d303a489553c189ea0fba9dfc07501e54ef61f1805ca433486440e5243804a490a8f5c3ff086d34a622c91ea8fff14ac82a462f82be4bf2181c3030da20af43ff871a8c5318bc1e08628827b4eac09e8d28a77701d407553b986c600bc00b4edb87b63b6a94bc209252d1be636686f8a76f1a0c1315091a10242429dac6750b1a4ece15186b4a7631a2c30453af8cfe098a407c29f0ce60b3c3668335101e)))) (q (q (ReplayFast.packedGroup 6 0x58067a0904d20a5423e3cf908ea4170f9490555ffa3a24fca91cc38f228f48e48a355fd803257ee1e992aeabf313348a355f787b24b54000928eabeb320c2258ad8abe7462c04855f18d62320a7d3cfa71acd438e9a990e30abe171c1ee8614abdf11742728121227157b6086910cabd717841b555e99eca36c2af3c62106361cd2af2c295166131962238c64abc33da465c95e0abc70c641094cb98e8e32e2af0c73f18b132e63a68cb8abbf1d04628466d8e7e1d146294439850219b421c55dd84520abca525535aa6a1e8aaedc469020e127a850c0752141576627683ef247a3c028d4c707235155e679b9578abaf0fac318862b0e4e193a7d6c5d1078200ac9248fad07fe0e429efc46f06c64f7a81fc463207d575678c8f2caba70f9cae8c02b07264fe402a55cf882e101aae6c12d213d43d628890f4ab970d8c1b083a111b141de8838019003a41dc40e5057a0ae5702ae4c501248a20e48a6d02d1f865212364c35114d1148629085e10d924532ae3c3d7257957160889212a147106c851513987c6109c89c8d66a8f71dec2d486bca8d70acc344942f8efa1afa97cc17925fa0d4418692f90096092a59cc74d28d52cc61319271037d099614b8264965f1a8428f947a8cc701d4866866316323d1c8568b2f011a031ca318195002e1a5481e4b2f80ea198c58c8f47285d198e32a8662963319b432e84208ae715cc58c8b39165e0b2c5984b3985ba0b4459c4a6f8e7e29baae1c5cf0a513eb68ff93f089af118c26b8fad102157061b083cb250d56feacc8f2cab7b064c1549463215a51a29dec01d277956ee34586bea4f749ec9b955b987760ee4188830b0dc556de0fc95b584ba56ce0f881e4ab630fac82155af821248c268ad5a71a2956b60829592ab5717341e79286a9a307b4abd530dab4200c296dc3cd0a8e4c3266bc1f929a11ebe10a827f04e6096c0f681970322153c0ed40f38f5e097407981f903fa405468d40f399ae0f6407980611e3220dc96d40f3822203ca805d00b07ed56a61e685470bfd569e12e9328ab4b0974427557b84fe09f412e81e503d217641094a4f949e295c16a8a6ea46b07f49474cd1a46a41e2608c2e1059e30423d7ccdf19ae1ebc12e8cd101e647941ec8d030a02499468183d900ba006c000957b27fe33aa003c0072b4720dc7f155339e3250c641b902aa7eb3c649fa47af82220f643d78d1b286247dc9098cbd2b2e33caa18cf190a0e49023d7c25d2a65001e78c87af000d03ce086825d04be334408c80f308de342a913c27d0502097412f80eb244e50c2acfc1f72b3d56860f8959f839a54faacec6f31501566e1e79186ab333c6441b8d2aab2f0d8c0158ff6a4570f4c1f7922b106d5656015957aab2711a4a18559181260aac04b558f80124b22abfc52b08120de2395c0fd2afd1ae63c587870d721cac147558d9dd213ac77848ab8a9e22aaa2cc52b28b114e62a285388b03160499f819290bf01d4085483d8eae217c41e558b839e15248a25425a5865092ac4d1c12a4321fca90558788260ea41ba55858dca1c5c3c0527587960dec917852b0a86179c7779274ab070ea48ac53198a564c62a55d4ab27854d0e2e99198905b20b49e1513f9e7a44fc9a155818dd65442abfc6f3091155f641e92d8aaf70d847fb44c587ba1c642778427098955e641e92d6aaef142c1f94ca18a0a3282874d0e9108d52ae41194aaaaeb199c3865573815610f2ab8cc77112231a2ab7c879238155b66698cd1051d55ae1eb83d51c5955a66f680f71b8d3bde2808ef6aacf140c7724f798cbe3de2ab2c41500ee024aab1cc8318fe162c5e05049879e4122a11c10928452d9691380f096c3081c9ab4b0d961a2d842c58b64a6af072c0e1828ea647081c9ab40078222001c991556188ba121aaafc01703520a3aaaec83707e942ce859913a96670b8459951458c821804301914504a2092c2e793a9196616f2aadc24902f6092aaacc6870e1d555e0f98600aaab01d408180f0aaa707cc30253f788c604249fb5551878e1292a89c0cb2a25428e03290a2aa9f1bbc244554d80ea040c048554b873a0e42aa4c065039a53d6065805929ea014288ac0c722293f3e7e7836ea0ef1e7483b46638cc6108295cc3e508be048495c50fb8232484a293c1f1039a54fc878819120da1a5c2ac866106ce1994293913b03ce01d410390faa3af01548eb8058a87b549443c943ca92b156ca4a5547a3161afc3448194aa8b07c4103824aaa870c4431651a187be0fac8d055418d521a942e0553f84b60642a9ec10d24253cfe2ec8f3eaa771024203553983f20182a9bcf290d7e1a2c25254d384b6534aa9ac79b26e954ce1049014aa63073c864552f9e720642a96c8171076404aa95c3a100b154a612383490c8d093e1a48645049d549e12e81eaaa13040ca8455258dda521aa91d4c71112548641f9284aa3f0f8c3f8551d911a0652a8dc02b07293c7e0328f1eaa3314f42b7941caa2f471421a8396aa2b2a6c0b98a6ea18301948605513a16a42faa88c5c70bcd449e00e9126aa1f11642405451a8a24a12a86c3b10901542e3768aa6aa1301d4867550783e207a2851c10921454276065909caa0b4a2c316550384ce4712a80c3d307d953fea7d85c2a9fb1bb46f354fba3160652a11c469266a508aa08d4110329508e0848469221a) (ReplayFast.packedGroup 6 0x2d3e39f8df2960b2df42c48b1481d72d940754b038b1a24f257dcbcd17a232c2505c2ab04b60d8c8e293da88f306b49ed41e18de658f2074c47f08fa2a1a01ec2ab061607841a581f1007a3de410285dc807b0c2c0f0808908f204fc18581e125fa2c0c074877f055602341a5808903e22bec0c6850d01a6082401e90d1045e078e35286ab141500f61e281e327b600f41254b0385560c2c134808908f2096c81e93db215a21d2074c08d06160784155834b011211e40748b030d4e1a9414586ab15f64a4c97e8209160a190c2e98781027e17e480393df077a4f6c018804516a231945a74b05811a0c2c0f082ab0696022423c80e916061a9c352826925fa1c4c3c0823121a204fc1e09006960742e4803813e95f70d2c0f8819321e2137a23cc47905560c2c0f0834b03e208142ee8b69252511e6155830b03c20d2c97e94d31ef24a4c04493f31ec607c41e3846f03ce08c410484790eee51046868cdb1a0e339c68b81190de62c0a23cc2090d4e1aac57c8d0c8413336c68380fd19cd0786185817902be05ac03f8269160a2bec0f0820915f211e468694d288f337ac046817902be59bc0b5817516d24a4c36c8e1f16e211e423d4b71922a2dc49ed86f30352434c7154b05861652f488593b929a50826046817902be59bc134816b02ea0aac1858afb03c22c14a698f7925263d8c1df83c71a0e343467384e5041259c486996671a2d0826673830b03ba2e2c177820920e2338c10981ef0ada18d468b420986920824691870f1a3e1c646564b0595f602340bc815f2cde032c03f816b02ea4ee45b492930db250742ee81a30352064c9ed8361160a4d8c2a49442960b381c5828e1ea83b07d49b18e071c3e36b40908427143d4d8ea0e80fb26c637aaa0ecdb32cce36929b1c0fb2bde37925b4c28b04d2096c7b183c30dc211c45b493db0cde063c0d6941ca2173d949b1910b25254d8e7b2936296e747747b14b6987860f1c9ed81a903cd2c1621388dc83c30c2c12d86a71efe3c3436f87692cb6534c81e81dd03c259949ed4afb82d6057c18586ab2cba534a57ccaf915f62d9c25e8b7295f712d42598b6895f32bec57c84b1160959c636c90d30e2559be9f992ef2cdb1b64949566b80fe02349ed938311b64e14b34c44111b911e623c8a08accf1bcc23dca15151611ec54d5665802206b407683bf08de18ac8a84f5b835e3d6c2bc9438acc70e1c21d566195122a442218aa4acbf37fc0f78de2acbb01fc9dc843f0cce10047b19292acb70a9c12d86a722a2408c81056598556096c14781a527b5595e0d28016abc7068caf147d38ff21f4ab2ac121249d594e4509651a47a359ab12c0cb2511574eae99624ac9f1764aeb564d8002470a22ac40d08aa4af2b25c6e5290d49860909260a9cb471400b4855804a49f2262c4c529ca2152b24c5d303ea4ca430186050aa6150485986d9207a19bc23883c8a2ff00941ef917eac8f1aec7a086870bfd59161ec81112b47017478c95a2ac870464905564187b2204c40b8f19103e20ec9098d6709660fbab1fcf7f0c5158f66f38ded1bca58f401292cb106e207c87392971d3958f66f38ded1bca0f4c2ef8f710a4e35e2b1dc1ad002d4ede16993b6ac73068c1095637a1a207c42ee83bb0bb658d687c91db0cde1a640cb523b8a0248ec9225269877649a2b19c3bb0bb6481ab18c6e122750e9e1b18361074d32be26691ec9097103442584888cd719ac32c8420979f029c267813a979b32bc5e68587179d32be2c6858b195d02d67ce8017071a02d421e5219803248628ecc361242a47628d1c417083e468a003c3d9000d58be7e185ecac5b04bc0989462ac5717341f59198a0bf13e482f56298bb25702af0c3cd249155be0658ec780563b1a930c4ed249d490600092d49ed34b249204c0d861e0d325fec51d14ed2fdeab7932a97e7007c9304bdd915a0f1c9c64bd997ba2f6417782e918352f665ee8be705da2f625eec2e305ce0b7c5ee48a991523eea5c7c58d16710cee0ce821703790cde12d82a9051d09ae19d826b066d2e3617582d918192e2e5c58bf3171a12f45fe4b8b97ee2e2c2588b8e97ef12cc25a8bf6982b0b2c17282dd182932e6af08f691972316ab13c2770512034ab12c02b073644b402a8f6b27f2546a8e1d1c3249a4f02b11c409090157e61cd802b00ad31962208c64abc31c5caf0466d8e8e19b28d4c3cf235139d62808e74901f0bdc40748bd87ca22f2ae1c5412b8551ee159947aa40701d490142658d0a09928f1c46b23c522560988894a8bf009ca2f543383ee50caa39c0b32bf1479e05791e6a2130fac884448b8922122a963c531258d3fae8e28feaa40f0f1c90352b78fae087a830c11109fa103422e9061256e51cc42353718d624dc2ab8c4272ae1588600b807f03214fd61e993f515c1587e234841b27e63d9c0b090fc9d8f0e74763561d896637aab0dc0250e4e0fac8bfc62d0c4e07e42ad917eac3307e486e55d987b25762b0bc3e31e321fc400491c2826b04d416193beac2b14443274483a556120ab09c3d9257a0f6441b96119e324612b07c02b1e35570e2bb95c2ac1b190c3839441235148fe1f8923f2001582e1ec801d2c134d848c25607a2ea017a97bc1b925ed49861e992608fe7171c3f991c09f8b3f1457047f5a2261fd43d05605865e37cab01c3c10bfd)) (q (ReplayFast.packedGroup 6 0x4740f2808d058205d4972877517010b061608a08823b00f45b883a703c6047403f80d3011a0a1c23d802b0801034e044808d0a52078c15580d31e160d04509440184d20234143825b080207ac7c583c7080d100618792fb2ae6100455684dc823b2e1c044852903c60c3c1d38b7101d600f40bc8b6506a21cf43be8b2d011a0bd40c78b8315fe2cfc57e8b7916be2ddc33b811d03122c3a57fc2f5170619ec5c08b4315fe2e1408e818916250476366825502392e1e1d3803d03c92ca65a28b8705b22ca233bc6770cfa2e1a5acc2a30675284e504918b25d90b062268a12823b067434f82a32766226c3fb88b10fd60b0408e939a941f4d8c5ac49fb941e284c2c689fa97173e8c317485d811221725b2c17929392d4e5b28b5290bb00f40f1830f277514a60f1830f007a03d49dd85288c5f217463d45298a5203ac0bc83510eee0e9c01e808d0c5d2d3e885847a8c5f03d4848954503d514a607a81e3061e0e9c01e808d0a524eec3179090951f13b47fa447b84d201fc12d93db29ae0f0c1e293851ef103a607a80e908f5282e6e780fb1b4514a601e8b71074e078c18781750682282c8c580f52776023429484db270a2a345a78a8f171646ec7c4866725420f9c21d51bb951642162268aaa97172e2c16d8a5b089a29825c5c47d1be6390c3a580d914c12d3e8c58a5d15322a7455684dd08da3e2454d82db169d2ab61e081ea951b0ed41dc84dc8a5303d49dd8b690a523c1432d86670e1e2a3452e8a8714422a6c06c847f05b6390a546ca8f096a2ab42268a8c951f287450fc44d144914a65478529145212c450f4b69a10a37aa549cdf31bd613cc6f34a0b81ea0234317d26903d514a625984b51525078e1d380eb007a0234155834b29a605e40ba815f02d64eec0f581e324d24be21d3c0eb007a0234155830d069605e40ba815f02d60c34a6993bb294a078c97c84a124d242e43ba856d042506a618681a929a50cfe01783e9292503ae07580890c5e462c19f8529074d0cfe19f8b09011203ac0468a088a5303ac0448529067e1134505852901d602247858a0c9417012c506452985560234075808904d214a4a0e833e8c5f0aac04680eb011209a4294833f069258f2294c911270a244c2218441123250bc48a43a7867e0e9c0ba8a12874f0aac069804b142503ae5c580eb0a520cfc5b491bb067a05d403f80cb074e18bc68994d32cb25384125462f8a5200f4aa842099b6237b407d8e2081d700f407582310a520792075c1cf01ea0cfc01e82ab29f21a5c2d7854901d6197c353820914161c4c3c0862f27764be614582871a0e55b407d8ce694170aac0e794f90d2e03ac104865f00fe152407a833f011a12843868349141655a400b4a0b876e0f0c24f4209850e03d419f808d055605e488592fd27b61ddc10483b707861292075c1cf29f21a5c29e852901ea0cfc046825b01d63bbc505824b061a534c0d493db076e40f424f84a50dfe4be2075c1cf29f2153c0758a0b807a14a4b2d40eb80fe14a407a833f007a092c1868a0b01d6032c1d154f9832614a607a833f011a08d411d852902f20cf40c7965d094241545a880cb2752496c1d194f929a559760c7803d16d20cfc11d8529067a057c1a4965d046a032c8c5966f2cca03ec68396671c4159961558db12cca55b2b37c33f16d2339c6f69667a9a659962de84790aea0d841d1565d81ea4eea294c529076e0cfc155963da7b655a602280d28a5303d404685291716424425283c30a5203d419f808d05561284a0ed10b27b52e2e07a803d00fe2e2a294c0f5007a1a4c0fb807f0a52479407884730e2514a607a941d03ee063c349823b046a2da4046825b2376424492d849f24d20f0c36b8eef0e1a14a423c8344a83b0cfc155910b0eee4f6c31792fd077a0f0c9c2831128390cfe01e833f0476554611881e497174eec0af8b8aaa8b0eecaa8554193fa280c16c8a14a97b52f453182d7147952f617782db146931fe8338de68b830ed41c9433f84d200f4994833f02ea0d248c585c1067a01fc5b48c7f044e08a4a5e8d1329a552f60d4819329ae58f400b4c7f807a56ca2e0c1cf0b8617040c78c7f04952a3e54e8a8f097a2882a0ec4e10a3546eeab48db09d3f1a943538780962f2c5c74f8dee962f1bbc3768ebc867f0cfc58b92fd061a00f4a0e9544962f4bf4186803d162d0cfe155833f039a034a19fcb69067e5504689433f84b60cfc01e91bb297a475ab2dc22f03c92da62c2938f16d103ae0759090ac7b0d842ac4b3b96b62cec16c8b1e96d300f45b494bd845e507611c81e498cb15e42e683e916e218b25bdcb8116f62c4a5c5c30f18c92da601e8b8b16d208ec0f24af989b62be46f553639616162c5aa510b808a2ed2838c4a50a393de620386e30cdd2dc6353831129a52da65c58b7104962da40c78a9e996301fca6b93db06c615fa5c5cb8b16e208c463f8a2f0b162a8263fc30d0d5206aca694b8b971608c45524c6581d604da5e8c52508f20e2c2bf4b8b807a2e2c0f24bcd8be20dc41e84bb582f2034a5c5cb7116d2063c11d89d5259e2bec23c93db16fb01141c5803096e3063411f8241153e2da601e94e304522c5e11a81e490bb217463f4b0980963c2a581cb0313c52c1e5b48b09162e0b645834b6989b642145c582ef05ae2ed25b2cb0b0b1a2d625a8c0cb0755) (q (ReplayFast.packedGroup 6 0x98a592c68b27d12c46b2b805684db0a743f387e10f22202c13680c2961f029401841bf8d064c1c0df43ff87fe2f82306c3b109ca4aca1bfc42707620ebc276957d10ae12fc30692d9247a0dfa029c0530052009ca5a405380a601540e480d0961712542104b098926108241ac5c707ca20d2583ccfb19be2c1465e801d2b6e4a3a582d5a119bd2bfe393904095fb05bc62c4af999be2a2e67d8a8b19e6565465e80f304b6097c57c8cc31a052be627c801d07b20fbc41b8f192b6e017a556c39f21392a2e1b08ff706fa09fc140930c92f309fc13981db2a7d14a64bc94d10a5125e629481ed04ba25e2543d521290d14a62948cfa92f354fc11681e48a5325e468a8529150e14acac44a87a5e208dca23497992f2346a50fcbb717961d0c3a6874f195514a650f8d3b12f235ac29481b103fa0f9488f801d004a3324acb8d6294c317d439f8994943f14a40d889791a2a177c32485ad0b6e075413f827d0426287c5318a8714c2422a543cd371aba0f5c0fe801d223d287e13f827d0426333466281fd143e4ada531c019267129861dd952689770f5c2e3887710a2513c44087dd1e3207f445e8f2d00c208849b482fd2b1e12ec9c886cf264d296e1eb85c7289e3c640fe88bd1e5a018411093690d8e0bf4ac784bb27224c9a50fc1fd1a2a097478c88511e5a2b84a63801b198e156c0f583c10725284e43588630a6d282601295d48a5314a467d49fb9e32444a294c9fb12f203cc504810901e625e44fd8a0904b6097c66180f3141e096c12f809125e202e42958cbd0a5233aa504ca0919c9283e12d825f1e65282668d8d031a2a171ca908bd293f725e46a28d150b8e27ec43f883f250a34ea135c80b04d527ee4fd85e892f325e412f8cfb19ae4a0c4538cf292f3097467d8979197927ee29592f092f30074839928e915f20dc80948a994aa0b2453144d589aa0c7405987370cce10fa42ec39922420eec2eb837521160ffc2a546f9803200741ec83f1251e047499c8837033a0a8478c86f906751ee6947811d266e20dc0ce82a11e3206f437cc05d0f8e19de182809d0fd518be2a891d88a5300746454525987203645d144b58dc640f223cc30d04620d4a200c2ff05790e9e188873685831b7479841a59bc21bac6ee415f8efe193a08ec3d9247d03ae0e2819281d308c48b940d3876e0f14303403da8422a34a1384dc806303ac155803105060d2c0bc8175007a0694b35403d855603ac018808d04b600f4349807f05060d2c065815f069a1dd43b8875f02ea05e414588e9002e471406984db151a10ec9fb86670e26454c1d18a7c81a755ccb304043889a23aa01ec043055603ac0188283069605ac0af817502f20d3401e808d0942034c3bd93bb023a03a452f82db1c860364511411d855603ac018828301a60d343bd82ab01d600c4141834b02ea2a9a069c0d3023a0aac075803105060d2c0ba803d14c20aac075803105060d2c0ba8179007a113452e411d81a60aac075803105060d2c0bc8043069a1cf40af8175058211fc33e82db023a22bc3dc83a6857f0c0415f43a7828603fc06c8a1f14410b0615580eb00620a0c1a5817502f22a6c06980eb055600c4141834b02ea4212069c2ab01d600c4141834b02ea023454582ab01d600c4141834b02d605e404684a102ea2a1c02182ab01d600c4141834b02d6057c01e808d08fa034c5cd8c3501b20b6c9dd8e4281a7010c23e82ab01d600c4141834d0e7a0d2c0af803d011a19cc06982c10b160e9c16d8dcf0372032c6c843a7811a25e423c8c32858305d41604341896a0c249cd42c18e7a11f433993b3113a220c52d811d85b61be2069cb8917620c0406c82db0d9a22a437c4043808603ac01882ab05060d2c0ba816b02f202341608a0c80870aac075803105060d341a5816b02ea1dec5084031823a16149c7811d011201fc29480eb008600c41db80170a5201fc044811d01d6010c1a080d316fa2d4a1a0c2ab011a00f4294807f011204741a080eb008600c41d38697031e11ec88584a1179a100223dcb0b16762cac58f82171b9d010e2c28f5d0086013c0f1c90f002d00c608e80890a5203ac0188b5313f6012c33b40d381a62c145bb40d381a62c3c2c38b1081a7162c2c68b74806321740448341011a03ac2928b65094204742c2807f0a52078c187828716e200f40c780d30c5e11ec022803107122be45948b070b162d045bf82d9164911ee046847a8d7f0ef49ae467782ea01ba317cf8106c643b2069c697031e03ac2928b65068204742c280890a5202341ba8a0f1f0a453c96f83510196034a292c11d011214a41d3808d0a4a1a5c2004525823a4b3c0469053068204742c281e3050e2dc4075803d011a0aac5a7878116a20d421a0c08d074e14a4044811d0d2603ac1a084010a4a16147ae8043009e32c43174525811a0e9c2948089023a1a4c1a08401259e2c2450844018b0a2dc40c68b7b1f0214942be8c651f0a0d8c1f4862d19620eec5e88374868303ac08e8585011214a43ba8351068217bc3274341811a161415580cb03b62d4c1d593c70c9d0476155811d0d260d043b886be868303ac08e8401011214a40f1828704b60d045048ffb00d6023433b4a0981d604742008341011214a4046835102ea19de506844d141110060bc877706a10d06294808916de14a4044803d074e) (ReplayFast.packedGroup 6 0x472c7664b15893a023c2514b018132532c0484af38a9215546fe85410aa614ac70b8af31c4210341b5881710764f92579cd131a223bbc5798dc7021246a471a952d0212344c1b7836b003210246c280cb1e152bce1ec902b107220dc40a8f1906de0004923805d294236c2578c019268d2bb69b78d2a84bf097c03e933095bf06ac7c0862695a31aa43529562959f1dc45a04acd88da4cc2565d5a51ddd2b261cc9120958f3f0c81684ff0dd6543488b43dd87ba4392561c6d30d0e1d643864ac1855e09047de4abf8e7e1b1c9484abd8b1a2d6255cc775054e2ade11894a492bf05d481b44bb8976521a3f3c6d90e251d6e4b0874d12bd0aae3ad8f6e80b3074402c82ab032104ee0139468814f029c18e84cf02763dfc8f28518867702ac05384e0866b19fc1319271067509ae9d187fa810332240408c1f18ee1f9c63b844d011a319a040cc8918ee02042268c668103322463b8c4b0ea2114c56f8ab70cf20a7c040808b04c62d743f0814f04d502066448c4b18ee114c56f8ab70cf20a7c13187e1101602040a7808b16b90206625845315be2adc3a8829f066a0bd417c82f7181230c412e8081056a2f140ee821d17dd2ade16f8b5d08a6113456f808b18cd2ace157823506991f9e2298ade8e6b0abc11a834a810326a42268453088e319c56f8c6f28361aac04094e48df71a24a3d46dd88c6128a30cd3a101fe1edc3fe4525a38a0e5a269c0d919ad11f606c8ab6852f1a0c5984101852e098a077c1751e4d028612283110ed2442c0f6832125ca0d349be8f511f5e050c0bd817502c60a4489286190da62b2435080a101de1cd40808c0f167a2ecc5668c3b04a6067c17693af1b9e1f7c33b8de720160882080c10108a62aca080c453157e2b1a077cc1318722d14621847d05da4ebc3f387b7020102865648619048a0c443b4910b1ea23ebc972817502c644941a6829102f64df405080ef159e525a077c6dd0da61b140a184a90e5a1a84077864b0c9a177c2f985f70b0a128c2698b1516022ddc59b8abd033e147c3418b6710ce14d2269c6fb09a62e8c2928af1156f027466b46fb85b60b4c61444d39be6379c55c84ff01b22e945c98ba90d064edc5de86fa81432b2412283110ed23d44885834d04ee186436e86db0da61b143338faf25ca05d40b1912504f205ec5679497166a12a489280ef0286128c56884d304262bb455b8acb1be6373c0508ac10e962b0a050cde701b2335c7228ab9014256fa565c2db05a62b2a55ccdf31bce13fc7214ab7956e111c55c4aed95da114c5794b67813a4cba579c44b16cd2bb657687e908a6112c5ce4aed833e06842298bac95a313641e4836308752b2612283110ed23d448858faf25ca05d40b1912515922b3e310901495930914188876922164df47a88faf25ca05ec0ba8163069a449413b86190cca1b7436d8b7f159e1b4ca4b84a904262b245688aed1be632846f34ac997222b245d74aed95a237cc5b58aed0e962bca5b5c453173e2f1c6058c3716d52dfe30d82c70b060d8c1f383c9166b17dc3254ad185a60b545bf4abf966a2b4239acb97172a114c55f4619848a1da4188910b1ea23ebc97281752bce1cd40b191250c312cd63a582ed1be5186630c81ea959330146128b35159230de0ce87e8959f2b3c61e8453186d449636f8f7f1e1a1cd4808846f002200547ef85f7032a193c03485ab00ad442e153834ca1db031401850cb8b560e82842cfb9264106ae31381ab0c5941ee1e685550c05418e8fd9062a0d7535c2bf41c185f2067414d81c0a087173431986268a07140caa75041882a107483d4ff7817253525f4c18b03cd2f965f28be89feb13fca5f91249f0b4e5496b4f79970e434a799c46725421292656cca3194a1d346274539a35218fc29c4a9b95362a643a68a6899570f2c924841308324fc4015839b077e119c1c79597246619ba62acf41209a48ba29cc53924b1300e78c85c70fe200247964c019dde512a1c7c6ab0d520e3a5ffccab195a1d3462a4be784f209d409f4be597fe2f9c39f8be497ff1d1c3a18bfe97d3300c5f4874d18013c2ea338eef079e55948b884a49b230c2c18690149ad70a9c15781949ac70f14185830d03d5357600c94149a8b3e240cb4d3b8762179a69bc28304ea076a68dc5a11e0d33ae0d086111115335e1808fbb024e1ef43fe4ccd833a086c0de43b388b20f841d94cc987b2568a1d6c819102e3cdc41d83ad0901331e22c951e998b0f649ff92bd198700049294cb181120642645c10708d24fcc901813e98f7130c0fc87170c593196015839d00ad30d641b92d6986742cc30248439086484a5f6c7650e692f8636682be84df048464c845f04dd2e1e0d18b8703b52f560dc933897a3204c40b88ad1076138ca804bcd83fa4a0a5e5cc8f28bd1c261e3870923d1148633d8520976f174c1e693290aaa50aa5d8c1b922392e2600c8b889737007490c4b89a19645525c3c27504252e165f6818b178115e6017857907252df627c848296f3112c8354b75803a46c23cfc79f1e592dc60fe8877110221fc25d88510fba20fc45e82210e924caa245c419091518be1e693c723c618ba5b7c3eb0c6a410a5afc1f72b152d4e01c844b0b252d3e12982fb1e462ca25a1c75925152d0615986bc967f0acc3be95ba96770c445ea4b2b863244a2594c67f05c2))))) (q (q (q (ReplayFast.packedGroup 6 0x30dc4d785ef0bea14a45d7858501d20f141db8367077a26e42c689d90d4e1b4c8468d449573186c2bd49d98bde17d41c189d90e8e27446508ab90d7e193255ccab9032d32861b383630afe278613b8f5493b30d9c1b189e11f46250a4e8c36706c6263c7d18930937317bc1c1836706c627442bd857f0c3609dc14189d9069a1d1c4c649af8df630dc5d7858501d20e0c1b3836106c626bc0d889b90af615fc30e861b194230241d28d550b1a275c39f89d89aab0a0c13b838306c2004c4f489eb0e861d044c989cb06a605ec7ad4ca1878a0d8c2c28367175e30dc37d89af137215ec30e85f303cd26e61b0836313ba16344e890cb134126be37d8c37175e16140748383135e27744a589df12761cfc3a582af13c227147de817b11c926be1b383630af60d9c1b18fa30c3624fc4a0873f12851bee2c2836706c61bec2bf82771f9123fe4a0874312851bee2c28c370df617d42f78f7b03251bee2c28baf0706277c37d89e10e863d4c4c746fb975e277c61b8585078a0edc47f898f0df6181c05088e491ff0e0c1b283630e9e27147a2904d11fe26bc22289b91887132c21b4c378b0a2ebc1b3836313b615fc13b86bd186d304e60989e2975f2ebc2c283c5076e591c6214c898b1224f2621cbaf186f278c3588382975f16141c18529175e30dc64480d3032e3dec3498ca119ae310c2c3874713b2354635386d32079335e4c985871319328661b85850ab603a4625864c991330dc5d7855b0b0a03a41c185f51886161c4eb874d0c9a312c4c64c43986e2ebc2c28c43186230e44754b2985262ca2625d5dd1ea21afa618cc31133d310e9d68c37975e16141b08363186d2ebe2c280e9175e193261dc04b0129303e2c589a4975f434c5d785f303224a9c2f780e90706188460782a72949303e605858b13d2303c4f54baf975e3e0c2f783831876310c47788ed0e7e23aa621c585070630e46044c3b8c42434a61cc36106c601341d24c2991da23ac3a688d4981326944d3873f13512ebe2c2895581d21932496c75b12a903a66148c39188630a461d85ef0be60d8c5d78367181215ec1c18361254e03a4605892d1d360b646258c67128a1d344a84c6786ce0d946448981132a0b743a3897118ce27b2644c36706ca0bac172873f12ca25d44cb8c678d2e3dda625cc67129d24b64968c4b0b16319a605cc0b1281319e4f482e51325312e1b083631d2e157c74e4c43985230ec2f785f306c62ebc1b38c090af645cc1c1822d04624a9c4a54c3b987630a261ec23322e530ee8648c39845a45ca61bcc370742267a61bc36106c616241d089329863161c4d24c29842a2c1c1db8baf181230a41de964898530d8c1b3857b06c235446ac94b71abd30967c18190983f278c4ed8c138b1624f235ec3c5076e3e6c35e86890bfd30265d7863706c20d8c1d089a2929730244ef492d929e252c2c5892c981f1d0c4c94c0b92621d3449f4c0993ba1d344c74c05930a26943a689a6975f19041c183c507860d841de8baf04f60a1c35286a70ada357c4f389e30e321d143a38d55139226448048167069d2fbe11c88e897a327944f1874d13212f165e289c8975f19041e283b7175e554a5e3c8ed02e227325e2c9e50e96278a5d7c215160e2eba5d9c9e70e8e278a5d7cbaf078a07cc0f44baf8c820edc1b286d91f42463a5d6c9e70e8627921c1c363070638425d4c9a5174b111c4cd4b9f91ee114c4d24aed86ca0d8c4758453088e230497d88dc87072bb46db83831b9a387496e88371e325712576c3831b9a2bb470e8507173d2e8e009801527052e7e70e94a124552bb61c18dcd1c4e13f41e183bd242238bc5768e1c973b259416a897485b30b6416582cf12a10b664a282d913292e5e225898897234e3441b438386c638440128b971c762e4470e83d907860ef400a83f1251e20dc0fc8f19103e40549098383021a156c35f8f7f1e1a22b40b880ec972f0f945ce8de1172e2b8478c883707e238725cecb9f17220edc1b180651c3a38446c58b9d00320dbc2958ba32a6238d25d1c52b004a14bc93e8e39228638ea5cfc3611c052e761b18e1107860ef4b208bd11c5d2e5e1b18e1097232e445cac36106c62e4e1d188d89723572c00980cb225d2dfe1b1836107412dde4ca8971059226025b5c99b270a23da5b3c9ad13662d761b2836308a6111c47c92fb13552d6634785588087010c9c14b4586c20d9400a80cb23390376486897505b6265206ac0d505763c3406e810d20490e0613c8fb2868b00acaa541c186d2138c2888df91c260f646e18645168a387c0e08e2511660fac3938e07004a48aca80810d22fe20dc1e3881f1fc90706322835903ae0f642e3932b107220fc41b882b11123c6440f8457269a0704703802524263c741c0810d03f2108c86891c907823f843b584e0838319140eb82150b0a00cc6818d051a02341c1f3802b073a31949a083910156156c2ba83451782531c0e08c44968b370c7098119168a48ac7128e07265600ac41b8b591e320f048828ae296b32d147128dc30232384c27a932b106e3c6457181f923860094703839d07b220fc44485c703ae340c68393410722156c2ba86130e32389c32291c7239202ac1a24b459b8622cc5a24aed8a3a2bb25a2d2111c0d2cf6234959a8833118c1b084190826418a59bc65b2ae92cd628790b69663) (ReplayFast.packedGroup 6 0x4d9c5c94d4b84761bec06983830c96352c4aa83111ea2188488583c506ce0d940ca81eb0a9a3dda6a5c3611bfe05ec47686ed1bc534e631081ea9373133c7bf46fb8df626e4609c23b078a2c0e11881e695730d9c1b18ab89373034c32786fb91d20d9c1b186fb047227842bf80d306c22c0c4ed83c51bfa304caee89b92611304e6448c1313a61a245a04b038472193a37dc0d30df6091432746fb878a4c140698361129a597c6e845b193a617944f242919606274a074c22f21a1034e14880e906a20d8437d83630b623ab414880d303620f0c1de80151a7205bc0b1817b01da392c75a88a1106e3c644568f9f242534e61b0801306c650e4a21495592aa34e44e7873f139934e63a2874b13d925564f489eb0e82272a23ec923122a25ec23e88fc8b630a4407483c50b620a9c4aa4cb386c20d8c1d14c678b662362148c1f501a606c49f5829101a607d44a2899103621bec1c183c506c23a6c953819303d2264c2f782bb18cd30a61b383630c3a32ca4a1c0d91c7d24be4c285330b5e2f4247fc5af134d1fa629987e885230d8407482911ba114ce2d585a918090a461c1836106560cbc72a894301a6087414883830a662eb447f8a610b6624ba5d7cbaf13da1d244e64baf8e9e1d0c4e7492f934e1d0c4d4453392860a441908383078a0edc29985ff0fd32f442d789a28a670a444a180d30c661fa48c585328fd30e0c197832b04360c841b38363125a3c24af3939f12961b1436f84a9033e254c3f4892f0e9a355c26588eb12fe249c4de81710146134c48c47e993d223b44c089cd02e205940bb891b12521fa448249538e9e1d444f449438706034c10d8291064203a44a18baf125a254c5e84bb3925e27a43a889cc975f3d14446904d13bb005404a49538c4219324a1c38301a60874148801511fe2984446904d127f3d1404a42918df603a41c18361052216f65d78e7e8523034c074838306c20a442d8825b0d2616f481e86d30db224fc10e8e79059625fc3a38982927f23fc4a785f513c523fe3a38e4312a516f669c832b1a9516c60698533836214ca2a2c443136d14ce2a4819481a723fc06982918d0e1a941e283b706ce0d841b283bd002a3ca48c58fc104e64234210809481a70a4447f85b101a61bec2ef8383078a0edc1b3836106ca0d8c2a2893f18fa3c2418d86030b7a4a2c0ee81890a661d444e484cb1376110c58489b08a6727544ee897f12de147c14982c90d0614ca49fc38301a60a442a28bb3128624fc2db89a492871d1c4a185b713512ece1e283b70c06390c4f14545852223fc1c185ef176623fc2fd80d30a8a0f141b383651eee07a2148c29101a624c44c885b713092c263488b0891ff0a44069838311fe30a46b1cbd10b6e3012530c9eb0e8627a247fc29101a60e0c605893d0b6624ca2d8c29101a616c449883c503ce07ac47f85f5127923fe1c188ff1e1a24f431992ba8b63034c1e28367077a549c0f58a610d4a16d42d88c2922d21b64aac4a61878a07ac0f3829101a60e0c6b18a611e1a4aec319899094c3264c4cb8a611321358e06983c503ce0e0c6b18e4313d6278c3a185f513d1390e3a6874713da17d44f34d63878a07ac1de8f0d257618cc31585a71345355e1c1892f0e9a1d0c63689ea9a8b0e0c4ca89930e7e1d2c4cb8c6d131530a61e283b70b6a16c42ff4935926a39e41978e54926b0cac1968e5291e701a461446bd8e9a23aa148c0e9078a0a44157895485230a4449e85f50bde064a34dc05107450a4606980e90706250449e8633052224fc39f874b128624dc1888739099624d47e582b1089623ca148c0e905662742069c0d30d7a1bec07483611cfe0e0c74d832b127a0abc4c840d39a8a355c14880d30d3626be7c192a68d370e0c37d80e906c239fc35e869b18160aa44d78965128a0bac74d4d5f8886261a4d7c361175d1e4e0b888ea8d370d845d789948523355c35e8291135e1bec07483611cfe177c1c185f30f260adc154894b0d3627a44ca89d712e219e4195851f0a651a6e35e8d570be61e4c15b83830d3624bc4c98d598e96262a497c74d0e9e272a34dc3831aae1af42f98793056e0aa437d80e906c239fc34d892e9277240c3a688f48d370d9c1b0836506561bbc4c989651d761cfc17682d5132e24344ba84950d363dda497c6fb10cf0d8474d47938d7a0a444d786fb01d20d8473f85df070624ec6058931128224e4446832b0a3e19ec49785338a66219c3c982629aaf1af41c182b3055e24fc6a289410e7e250c6ab80a11191355e35e8d55855e276615381908d7b1af44ec8d458bea17bc37d83611aae35641de83b706ce0f1484681972652328636c8f8893b30e0c37d80e906c239fc74d832b13b2264261bc44313112556a5289b906991af61c189550d7a27645e84955935e30dc4aa8c4b186e255437d80e906c239fc1c18ca10c42351472d8baf132a1bec1c183c506c200540f58f0d1efe3a6cae686ef1d7535161c1832f11aa30e44c24ca18df60d844aa8eb5135e03a41c186bf03f20d841b18ead1cfe009497a87a70fb62ebc1114c378df603a41b08e7f070627644988baf86563a6a4ecc0e913a3358c1a649b9861607aa4d7c36706c615fc14182770ab61bec07483611cfe0e0c74d834d0656274237dc585175e30dc37d89af0bea17bc4dc836706c627747d181929373)) (q (ReplayFast.packedGroup 6 0x14a463e903d25a6073c488453387061afc47887cb0b721fa4087823705b2126449886d30d4e1d444e48529207a4b4c2db899c85b32f446b18533032908de08787e90b721afc0698383078a0d9c1b082370ab2195c3478bd105b225bc4f48a6105262ca455c95e70fca252c3ad87cd0b7a2fa460545bd83420d841b1821b199a06ec607803307490b66069836107061fa435f823706ce15643478bd10b721d3416c8f8d11d908de08787e90b721f2c47886bf01a60e0c0ca81970d7a1a5c3a8836706c63e8c1b08499123a27244e282370b0e16f235ec10f032e06543f485b90f9623c41c183c5076e0d8435e8499093624c44e586d3127e579c11b8911926a49b484446bd821e06543f481970d7e034c1c1869797a208dc327410f8fd216e43e588f10d7e034c1c1836112a22f446ff898f18161a5c087874d0dda298455c894b0d7a27542c48e9a8d7b0d9c1b09400821f0e0c3f486bf01a623c43e585b912a2263c5d98bd106c2043c4a988ec8d2f263c1c185b90fd2034c47887cb12a22ecc35f8bd106c2244434b819312a623b41b0838311e216e43f486bf01a61f2c4a88bd11766263c48886970326254c35e498f81a60d841c187e911e21f2c2dc89511bfe06340c482d90e9a27542f2894e92231614069836107061fa435f88f10f9616e44a88bd11bfe0d9c1b28c0b053624440c78597021e252c3a686e7033e29844a78f77043a25fc0de87c70fee3c4a488cbb317a20d8400981930112254c897891092a705c411e893492230d841b183a318091fa606989110fd253ec2d4c36706c21a242d485588fd316e43e588f101a60e0c3f48499158624ba3f4c9110d7e034c1c1836706c2254c3f4819492a70e0c2dc8bad0f9623c41e2836706c20d943468f770212541c49a4911a75a24423f4c6890fd215624a8c38309321a4c7c88930928b272449fc75113c524c649889cf0e8e272a498c7510e9227aa497c9e70e92272248ec9c30ea2275248dc99f12270d841b185b3074116e635f891b131a1f2c47880d307060d841ab8363123a265433d89131bfe1bb437385e50bc23a5c6a38d49128a16e44c9874b131612544c3892f031224c42c68e9b127e263c2cf8984927f147c29b88611bce1e541e983fb249524be4c6836706c625940ca93ab1f4a1f944c788650b0e147c29b45b9923a244c48d87cb07860edc2dc849d0d16462c7df81948b731afc48d87cb11e2005424a85b9111a24fa2dcc5b929f5244e35f891b07062f44497918b122524be4469398923b246c3e588f10d7e126424d898b130e264435f891d089a264c7bd951c923b1afc48e844d132524762d9898492371f2c47886bf01a60e0c1b3836112361264347870d1316156436989970e8a26442d4899292371afc0698383125e26541b08dff0dda0d9c74d85590d121ac44c947cb8f961afc48d8907132916e62dc898492370e0c0698361162d244e1c1892f130a16e40ca47cb86c20e0c0698b170f9524467a689a291ff0d941b18c428f97241c47f88f10d7e0e0c5e882d9122624441b0893485b30e0c4f4874713da1afc5e883c51235043e4a8838313d21d1c4f686a7053e1a7435f8bd10a52254c4e680d306ce0d841b289410326064410e86970ab240f47bb85850b2e1b144c0894b04aa0bdc16c819f037a1f1c3e587f70fd620347dd8401066224b4087862118da24a248dc1e7078a579c36f81e89227254c5e34911847a23b247fc90711fd242e345842091ff034c1b3836112161a2447f85589217462c484c1951e9a269a483c0d30e2123c6483890911e2462c48c4907802a098404888f112323d149f48689122e16d40ca48f1920e1afc48680d307061d343a887471236245448e92950d22244422888f10a3a24540bb88c4920f1afc486838307860d8400a8b93122624643a88747122a247448b84930d4e3c443698529122203b4483903d1e1a1a4c4858909059238fc228811111e223140bb8e5492271afc4868b9301a60e0c48989150e922b0c48e49138d7e24345c993ef11e2124c48883c3076e0d941b1953704f210ec222891297270e0c1e183b7002a246c252874d12322c94af946bf9726349c0b980150d7e0c440bc93e11726349c0b980150786059c07686bf1e1a0f140f58b931a4e05cc00a83c302ce03b435f8f0d078a089c0f446bf9726349c0bc86bf01a60d941b18e430e22143c249843713622404725c4451375390e5c98d270d7e034c1c183611c8605cc1db83c3094a2cfc722c9e313ce1cfc4f24d279a4e1afc069838306c21c44721cb1713c9349e5c981090d7e23a45c986bf01a60e0c1e283c306c200540b18175221a02448d5825b054e390c4e4891712fa249406c8e4d1a4e38fc81e86ed13ca1b4c8c589e70e8a278a721c30b01d20d325f7c383002a024404b8179164a2f125c9c3c51726079c35f8351045e23a25c9c3510d7e2fba581c3c5077a1bee18695428d7f1afc60983508d7f1bec0698b9305661674581823b26fa529435f864a96070f145818b9305660f14a5281e69a971a4404b4b9397260f145818b931a9657744ec94a49a972e4c1e281e69727034c37d8b9302ea08ec325801300d236440ea805722163e4c0ca4b938476034c32586fb1a962e4c1c18013002a36444759383069a1d146b588ef0da63e3a5c9c23b06c2004c1b1817b16ca) (q (ReplayFast.packedGroup 6 0x24cc4cc899f133625dc30d867d07f2095459789a085f73d344d482d90cae3efc4d142f987061d3c17d423d85f208f20cdc147014e0e0c3a7819b05f708dc9d682fb047b08f44e182bd857a26ba17dc383046e0be62d9899c847b14aca8e419b828e029c11e93ad028e029c11e819b03da26bc172891305f216142ce82fb12b624e414d8335231625aa17dc67b0bca0bea18dc36106ca1a2c1498b9308410bee49989571342086414d819d0a3e49aa17cc147047a066c0f680a7135e244c446899f05ca26a4499895712ce2ae414d83350b12268211ec0a707062eb44ae892511fe26ec35180a313463d3449e918b053606745a7896c8337051c0538913121e051c05389130336251c11e88d8857b17cc2d4429386c20d9424a890a8337051c053891302e2236208ac36706c626847d28932814f0e0c3a6832112322f445d987cd014e25fc36f95e7022a253c3c9823d11d504561e2935a814f029c1c183210e9a1b3416782f912760454149808912dd04561c185b91766095419087cd085a249c17d8115273e132c4de80a3057a1fec18d878e822b16e45d9816d04aa249c17d832117a20d9c1b1892d11d608f44a7821908021fec3fc880b066204540cd81a10b06252a08ac1150f1d16e65d9816d124e0bec3e6832117a2182c30d8621129624b40d088eb047a253c10c84010fa6080a11ec23d00d50be612a832107061d345d987cd085a029c49382fb17a20a7404e82f90f1e126e18d861b0c42252c0d0892c8637066c1c18bd106ce0d8c2c1894b0342067c4968c0b063608b4109442d87062f441b383630d421a8c4a589bd0c36160c26582830e710be61c1874d014e249c16782fb0ff63dca053c3830f9a2ecc1908bd1063a355c26782c70c42252c496831d099e0e0c3a689b912fe355c3108c0706c613541638c9b137a056c05383830e9a0684167825512060a7404f85b8828f0e0c3a68321002a03d417386bd17a22ecc3e688f1028e240c8d580931e1a052c4bf82f7085a249c18e84cf058e0be2216c36106ca036430c84770841051e07a83830d7a2ecc3e688f106422f44173874d06c610b449381470d7e0bec046941b12de126c4de825305264ebc4bf86a301461f7c3f086df0fd6202caf3833103f624b235fc14705ce26cc786847f12fe0bdc06c86188d7b03d400a86bd164a462c04b46bd81ea0054af942f992960be435080f507062ecc3e688f106422f44173874d06ce0d9423b841d1eee25fc12a82f709360234481829d0296186406c89271aae51cc31089bd125a027c0d085b98f1e1fec7ba449b85ce03d400a896f01220a4c9d787df0fee2f84493842d863a05845e742f98d420e0c3e68bb306422f443a6836106ca10847a38699177e579c4b789bd125a094c14993af05f206843ef87eb0146249c16cc31d2791043e222899a81e324bc4c840d381e2034c08780f5002a025c5928090846f27943a789c881e3462c069c10f0706244416c80d3085a08dc5d9897f059a005407a83c301e20d841b185b91d2e32bc26789bd084e37aa216c75b01a60e0c3a682d911e61afc1b0836317a22ae44a5842d0b0e275c8658c04885b034c087891113020b34479886681a70b6400a810f01ea0f0c48880f111e61afc069838306ce0d841b1899312ea1a7412a849b17a2265406e8dff157219cc373874b1296262c483891f1a8a0c7426a84cf0c1618844c48737125a195c0d08559131a335c28f888b1d5a3b04435842d110d126e35f875b13250b6635f83830936264c4cb873f132a0b6435e86bf09360b644c98383132e1cfc4ca8929021e03d400a934885b30e0c35f849b1326265c39f82d91329126e1c1810f122223cc1b0849b0e8e260c16686b11d35126e1c187cd0d7e24a408780f501a6005424d87109223043c07a86bf01a60e0c00a891d125224c448887cc92630e0c35f891d1252043c07a80d3002a264c4cb873f132a244636c8533122124a64989086923b1afc1c1836706ca3ddc48e89291766264c6ac89949253043c07a80d3002a14cc6a5491d821e03d44788f0c92231c2c04b48f3821e03d435f8383046e23cc4c989950e7e1d2c4cb898b11e23c3408780f50d7e23cc1c18237132a264c3a5898b0e7e265c47880d306c22f446ff86ed078a241c48f8d391a89241e4ba8361128523ce08780f5070608dc5d987cd11e23c3408780f5070608dc5d987cd11e21afc5e88361002616e4636863b126a05840b2936711e516e61b089070e9a25fc2dc8926920f0d844c085b9125123c61e1801501e226e407647cd94c21d343a389ec846f08dc3adc75b05b3034c299810f0d7e0e0c388825b0d26354400a80f5078603c416c89970e8a262c249809313160d843e687e91b7a03dc6d347e982ee23523e6c3611bc50b6612d86931aa20d843a382d913051d6e08780f50d7e0e0c00a8363012e0244348941b0d7a124c3ad8751126227243e5c6a70da614a481e475b9312111c4c546bd821e03d400a80970d2f1a442dec36106ca10822dcc2cd128508de08780f50d7e0e0c00a8993046e241c24dc493012e043c35f899301a6126c299c6931fb5126e1b0897f05b30b346f1423781ea005449889cb0d4e1b4c49f8529207a1a443498096821f1afc1c183c5076e0d8447887cb0b721fa4087823705b2126424d89310d4e1b4c29989cb127e) (ReplayFast.packedGroup 6 0x23d40468d5e825b027c01889970136462c4c983830e96262c05088f1025a04e448f412d86ca0d9c018809f132e03747bb809b2316264c1c1874b1316028448683c3076e043406c814511ea0234252851881ff0d941b38031013e265c06e8f772316264c1c1874b13160284486836309961354782891f01b2051447a40dd813e026c8c5899307061d2c4c580a107860edc34c90708143027c0188997011e261c4c988ff186d026e04f809b014203744c5899101fe0ae44c285b31f9103fe4c888f501fe113c4c340ff828e261206ec0a1013e026c11b8031132e23fc4c487e9130e111447a40a1813602840b98237002a05e404940a1813600c41e18365077a0d8c050828504fa0c44187830b057a273c4c1892b09ba1a3421f897313820b54b0e40a18142026c159834c814300c460989e7067a026c15980a1254a2fb2050c3c52136089c0f580311826279c04d83c306c2004c1de801506c63c347bf8317025a3cfc84d80ed047208d40b580511346168c1d2409b8706028404d80dd03361d2c01882db17450376122817b1789026e050838303361d2c34e8031013e0d9c1b08bd1132e262c07f88f5054a0a9c4ba825501ba35140ad831d099e0b6430586210c3618ec31b88f10282195c496894b0ab2026c17f81a1131a1fbc437929e81bb027c0cd83830e96262c07f88f501ba0a9e018809f132e3dfc2658b9681ff0e0c0cd874b013e262c0188997028605840b688f11e1a0362050c38303361d2c018809f0142265c4c580ff1efe132c4c4844b0fd223d207fc38303361d2c04f80a1131603fc0b288d481ff027c050838303361d2c4c580dd828603640b888d481b3027c48f89750d9a243406e82bf01b21fec3fe87e30f6e03fc23f8987054e23d4046896505324eba153c30104aa00c404f899707062f4424d8bde81430e0c0cd874b028600c41e18013002a0a9c07a82db12aa2f149c183110142058c0778949124603b447e82ef1e1a25ec12a86cd06022f8423e87fb09522f7ca4b82c70c4227140d0895885b70e0c3a582a701ea050c1e1801502ce05ec0bc80ed118e23bc46082db1e1a234216dc09d062223a412a86cd05b60c0415f84d30ff612a45ef9497058e188447281a111990a9e153817302f62312153c013002a24540b79382852f0c2c88542658f22030a0cdc031013e264c4f5831103360a9c1a6809f13260e0c13282f91789066e04f899303360a5c132809f17de264a14bc16f11d5066e04f8993006227ac188819b20de240a0cdc0b9013e264c00a88eb02de0242018c09f07061c5c0cd89551c8a00c439f8993052e0be60bd88ea852f0e0c39f826506a109ae13582be84cb091447540318706066c38b8955013e26544f48265052e26d40188451120900c61e183bd02f200c419d851a852f066c04f899507061c5c7228297048a23b214bc7170706066c7228529013e26541328699057a2554153829706a50af61e283c3050e0c2c25a429782f623b2132c19b07061c5c7228265052e16dc60442978706066c38b829684cb066c1c1871704ca0a5e5bf8c0884cb25040cd89e912e219e414c809f132a0e0c38b8e4506c20d8c2c2826513ae30242cf89df0746147c01992a90f8e1f24434886319d6224c29a89610c16177c118864a84cb066c1c187171c8a16ac604426382f60d4a0cdc383014e066c13282371362462c14b89710d0a3d4ca35858504c6269a14bc3830336099411b89b10cfa029c7a9946b0b0a268c131cf4d0b460e0c4f2869f0d8e25b44e9893d13b6094c14a851f052e4e144dd83f90f2a1f7c43082630dda14d214bc40913b909964f287411391066e05386c3134e0af448d80a70d860e0c3a0819b047b267411b899883370e0c3a080a705661a7c1b28363133a3d4c2c2859d0b6a2684499819f2316259c12982950336266c21d9385195e026c47b892104ca0c24791419b852a067c1c18741133a066c3e78445037a23dc10a8b64833721cc6758ab712ad029e04f89911226261204fc383013e1c5c3a187cd175a244c4d3409f86420e0c04f89ed03362f444f4823d13ae029c2c285871572252a053c09f13da0e0c0cd832113d20a7c11e89d7180a2f441b08363014e188414b892d10e61f3c1d085b7199a302a053c09f13da0e0c0cd8bb3064227a414f823d13ae301447f89bf17a20d841b183171302112c22183a3074224144da80330b3e16dc046894b1816029c4b8429797a2182c310861b125a252c0d0888a847b0e0c190819b180a066c1c1832117a20d841b190ca8337027c0cd89a70b5e2dfa0cdc09f0336279211bc015164a56ec1498fcc8337027c0cd85b3134d066e04f888d1211051e2d9904c814f16240cf82c9052d027e1c1874f028e029c0cd809f175e08dcaf386571f7e08f204fc19b028e029c18d82f905f6244c61489a911fe579c32b86c50dbe4fa47df89331332267c47b899b12ee268414d819f0cfa027c35183f904aa0bdc97f42fb85f20e0c1b38363175a26c44e988ff1e1219f44d189bb13b63d3435183f91912147c8c5896d04a62ca43ef87e50f2a2194373853485f30e0c34493e9057a2eb44d8890111fe392a0cdc147014e0e0c0cd82f906360bec1988bad122626a2198c3c5077a0d8c47f89b918da0b6436283350662166415e862a866b0ef45bf89130b464f2a198c60b1346)))) (q (q (ReplayFast.packedGroup 6 0x26c39e867306ce0d841738333101a202c44f88830d6a2afc37b85851332177c7b04583808614a43b9868f070635444d48747130a091429ac17b06a112d608789a5133e12d429a8495134d14d61518013002a026c39e877f0ece4ed44c289a911462e3c17e8f8712ce0ccc04782e703c512d608789a50483266411ec44308a22daa087c4e306ca0d8c3bc823d0136269c9f78f2911ee09e421d810e808723a429a804304822362021c4b500850906474836106c60e8400983a326ce4e14120457b84b61a4c337433b8da61a1c8a54275885a1a5c1a740a18fce07a2021c8e900860e0c050876d0675090647588db08862372021c04304ea235412088e08a8b25144c8427581421a1c13a88e089370bfc5b39385089a1512198c6910d0e0bfa148c6750b0e1ad213ac04311aa02843a488e90f9623ba120c75111d5010e050804311b61a441208013002a16f4249938306620a4413a89d086630054009833101410a46050804311b61a441208383069a09cc1598d5111d61d144774241814209043ba88e8848308540508b0704821a446a888ef09360a4447045798d0e354225ac0a1092b0d841b28b08852302841b083651612090602188da84771a446a8423186ce0d9460f82910d5208c434787ac84630d9c1b184950af5010e0098015008608c49c188e901421b4c353836706ca14a4337868715d908c605080431ebe23744748535088623aa021c8ef11d202841b3836100861a3c2f785590b562362021c0430936238429a88eb04820d841b188e311b2163411888cd047633ac25a88e4847708c4466853511d6090447188730f9e2af422888cb118208ec5b24231808614d44758231061a05e422888c08a6b244c46c449b870602843a288eb11d2319c15f40438142004c00a87770ee2010a120c8c90936090447443318eee1dc41984241814209043ba88d90b6e193224dc8c901420d9c1b1849b1f4a1dd4625449b91920f141de8535092a126c3134535960614d415780a10ebe0d3229ac3c506ce0ef41b18241045218ac7d1849b8b4e236219ac9e7027b18444ed40a191da028419a8013172a014402a803311d24e1429a813d0ef21dec24d85b3271e0d5433885832cd224dc4e189691316067c2c485788b070cd40098b9500a20154474813d0b664de446d457985c2579209ec13d11d514d6474833500262e5402a88e506c20d8c25ac59f074104f609e8335172a0054009938300a24e1422388dc827b0cd40098b9500a24e14050805511d20d841b1877f21960e842c284b511aa028447682a3066a004c5ca805111d22374471813d171e231404488ce827b0b9c39e86730d6a2274441876711de2afc22588db118204f404688ce89af0d841b2919a89ab3f2c01844d3878a0edc2ff818f0c0912d619a88c882f305e4793431b86362dda24dc6890026015402885af06a912561e28013077a00541b181ab20d6189a18dc31b173911fe35286a70f0505160a289ba866b0cd4474447d84f20a240ed42ff96ce0bfc228844f13950bfe47e82ff12050d3e23e88fb069e23e223ec47d069e11244d6447d936e113c4d544798ef61da421fc42d07f310fc1fc89b708a626f221fc8fd1206111c47d442d87860d941de8363086e10ec05984dc88030d941b180b3087d0fe6225844913950d3e222844111f90cd619a95ca86830c4c99443078c220c1a19dc013002a0cc219ac5b711b10cc65769382813f027c04d89948063026c01889ec852b16c44a641bf852a06fa18dc2e1059e258a184cde30de637e2180cdc30de636ea11bca0f046d08d61408234857b0c4415e42ff889a2d72160c6a705810ac61588bb485f70b945c642f98f5e2be216dc74106810b660fa8bb6858f08acaf142bf8d0e2b3a15cc3e90af1026e372809a854f096cade42a5a9ee1ae214cc3df2c3509ae2e392c684a70eec7d6423780ca544a11ac2792a2d089e1dd9206841b0f3cb06419b81f241820b5c50d09ad056ead69422825b00aca6d40dd86b6527a053d59f04190286476809b81420e0c05380dd178a026c122812c8137028404d8350825b004c00a88eb0e964e0a06ec12d0142026c0ad82b108f203741b18b1d00260d841d0859f035e0e8c025851b06ca4bec294803111de1a9c18884cf28be0a3a0adc12d0142026c018816b02b60d420b5c0dd025a028404d835115820d840098363048a1a6a0adc24511dd04b606e836106c60e8c096890101ba012c474412d825a00c44f388ff28d905162258900825b029c4f140ff878a08e40f340dd9346029c050809b070603745608c0881bb00c44d480ff0026028404d80dd0562015c03688d881ff304c05040a78142026c01882b3014e244c4d480dd9f7a091446c40a781420acc04d8031069e0c444f340a1814e0e0c04f809b13261d2c4c580a10a3503660908da08143027c1c189930e96262c05089650532094c01889970996133c4c4891f01ba25d436682d501b2112c47a40dd8146027c4c9869d07062f44018899706ce0d9436f8f77062e579c305861b125a252c18281a10fde21bc94f8443131a1a544c340d9813e00c44cb838313261d2c4c584cb1312133c06c808b1abd036604f891f132602844b282990cfe09ac48640a18062027c4cb838306ce0d948c589930e96262c050890d01ba3ddc07f8989025a133c48f80d9028a) (ReplayFast.packedGroup 6 0x51e02180f101420d941b18031002a027c07f811508761adc23f8281207a10dc39187870a2201aa08ac14703c604540cf80ff006203c411889da83c703c400a8990822b051c0508015013e00c407f86b701e2078c08a414781e224f208ac0f1120202840188015013e03fc35b804306c20d9408a82151376112422289c91362051c210411581fe00c42c280f10142005404f873d1efa26ec0a8814b088a272408a8293136108c62d1801283c70d9c1b282fd05ee279c7bb897c81ff03c40508015013e03fc3c14115922e03c601880f10b66004a078c36106c6004c1d080430142005404f864501e201ac0508015013e010c0b8851306c2004c1b18b45074503c6078811482f3006408e410f87e2330c95640f18026043c07480f109ae0652078c0430142005404f864501e21e140a3c51300d505167328eed24223b2a078c0430142005404f864507860edc3b384a3021201aa074c03101d216ac00940e9806203a407880ff8142005404f80130f16278c14e88ff028903a601880a1002a027c078878281370054050831a80630d841b183a10025005600a81790136004c118829d08f100560508231002600c400a80ff04c60f14050803103c61a5411880ff02f2026c07487810622010c11c9305008605bc021836312be051c7d583f88473010c0b787350329078e0508031046205e404d80e90f020c44353804307860edc1b0836506c61084251816f01160a4481e8723086e0fe2074c2310062028402183c507860edc1b083650d160acc1208421094605bc074834a82f302840bc89e913ca02841598043048a1dec26a4179814208c44e6836506c6078c4df92fb02f1078e11880a1088e27320bcc453120903fe1e183b7011e128c26b4031814200c418881e301fe08e43b5817911fe026c4df89e90896241211cc1e305fe03fc018831112be010a0f1c0310142010c1e280e90eca026c4da82b30622010c0f180ef047108ee0d1862a8473241422789cc806300c4118c04302f60cc2018c01300860a6c01882fe828f09e482c4031814200c43bd8043002a024c0b782b300860054a3380950d1a134c16d82bd069608fc11c8192822b0d941b1849b16ce0bfc4e5844125f626f2078c5af002502860218361002a0d8c009823b014204541188383125203c42d98147074a223461d4231814208ec00980431966012c118870704e908c6009823b01420a7c08a823d008632cc026868705b64bc415186ff04610b6e1b383610b5e156214fc013053e004c050804300961db416d4115822a010c0b7833181fe01aa183c9d906950a461398b07042a0d2a08ac013002a0a4414e83070d4a024408a86ff23150c1e0508013053a0b6e11d843e858f09ec143834c8523004c021836106c60a44050823b04e90a7e021836106c60e9432280688463012c13a40a18026005414e84950126010c14f80a102e206240c790c900d5043e0878042814300540508013053a1254049410f8b6e30e2050c10f0ede1dcc14f869309320f14050825b078a0edc3018549031a08c4579429f853e1264009829d002a1a5c04a42a38d4a1a1c81e410f821e010a14fc013002a098e14e80908477004c1b0836304c608ec14082731f560a749bf8b1909260fe214ec04305370d841b1829084c7004c021836106c6098c148c04b0745098e00a86a70da6045404a42438cfe2ca45de86f6848309f415e423d8a8a1e241c141e38086098c04f411586ce0d942bd410f82e24e9a009c10f133a04544d181e30486261414889a90e920bf400983830eda269c12082e505c222e44a389671f0e062411e893305360ce2148c5290539078e4d18529022a043c0f18291053b1d842bc809e8523043c121899c83c726144ce89a903c6090e4d28b9f133a0d8c226899928362e920f1c74907061db44d3801305ca0b84167894712ce25dc0c48933043607744ab40138e920e0c3b689a7048222e47c388b511061b1c00980151e2a26641218bc3029e05440f1808b11ed090e14d829d126623dc2da937884834e7416d84a909622484200899a847b004c00a814f02a2078c04488f6822b043c021811501fe08f4188875f01de268c29483311aa108f608a810f133a26a44d1877507061d149d489a481ff010c11780fe822b269c04d81150ed2268a07fc0ff008504564d3809b021e26742168ba90ef6268a087c9a3021e24cc08a82a3134a090439e877f0ee61d9c4c289a713521b1c14885ad047a0c1c14f89568483043c49982a3134a14a41c1809b134e090c4c2874713523544348824085471de49d6423d81361cf4339836706c20d9445a8883047a266434a84211ec211dc2ef86f4853f0bf4363809b0e7a010c1b28363273a0a8c38d429185fa1b1c14f809b0e7a1ab4021836506c6267c6188291113621a44588ceb273a1c6c4ab82a38952182c21b82c7133612f449042438ee6010c1218534821f010c08789a50546085419984b5134e1dcc1c185830a6a26122c1c747043626a463e8956896b043c4d2899f06ca0d8c04d873d0efe1d9c9da89851352226c10d88691162255c9ce8c290952268421b949b26590cce2c189a701361dfc4c2821b043a255c4a38c291342063c2c58b3912cd0a8e08789a50546004c00a84b50b06269c04d877f0ece26144d4833303c609041b083650d2a2c2a199c2fd0d8e)) (q (ReplayFast.packedGroup 6 0x126e00991fa892b004c90f447f8026475223cc0131e5510060098fde87f3004c26843c980260f2200bc013002d0ba60098bd684eb098413a8d7507f2100403582e888c30e7c2a781d5280e0de421fc08d03290ba600985d9087e0f2c94382e8887f176401285df08c24a0c06981f90ab610fa230cdc3073e13e453e863917f90ff6393851687f3372400983f904c20f340128edb1b8a46fc16c43f99b72372c13a8d7504c246347978dc684c30fe413a8d7504c24a5c1308dbd07fa372a220c013039a58821fec5c71b76009466a8cd907a64a149478839106e07e487895b31f861ec406e8f19103e43442959213094e359c1e085e90bce50542b183fd09720c0437986e90dda1bc41778003106637146e680d508c109860128db9179a22849478dcb107220dc0fc85d9202a3f0c40181e705761104130938d07d60ba2220cdb90bbe228441b881f094e156c5e68dcb0bb2009494781f9087f575c174426183da36ec6dc81d50c72373437694610bda0984841442d9cea39ba200cdb9179a372a1fcd3e71b910f1600995aa8787129c786855b0c610ef6426836a876f103482f43839f862f4a08ac11507e10d9e8c088368533176414c435783f20d5a1b2c63905310d8e45f883686c307e406983578ab6575a19ac5cd06690d3e37983398a5e529c1f843358c6a0a62199c5cd0662197c89d43318026434c836820f20462cac5e5431b86323ea410942ffac6207a217ec45909ce55e424242f78c7e457a176c5d318650ba6aec8dc4853f1174093427584ea36fc14f8dc7252e007c93e8dca85b739ac93e8e6c853f0a7c863827485a7007c1e987b925090af600f8f19103e4bd4a4a937285471c9c56f429f9b7a36fca3f8275252e372a13ac2751b710a76232841326210a56231926684eb36fc13a829507a6228441f883710761e3440f879b2562477c6e381b900722de482a429b8656089214ac8a1199636f213acdbf04ea36e46e488a1106e282445088391b8633541e98837103e4ac441d879b1f8640b493d8dbb060213e421281ef17a617b41d885cb0902103c2228b2f007109d66dc8dbf052a370c14d8275002617341e685470c6617fc37283d301e6336c8a984090d2236ec27c92bd107220dc816881f09124f0c20b908123aa371214dc01f1b9613e4adf42959b8636fc14a95fb1b790a5600c8dbc85271bcc2f5887d297d0a4680f832b20190a0637e916084eb00ccac1426383ee0f342aa8377039e4512121c0131fb1090608193ba847b069c2cd8f808473173c8cc866a8463145c54b41e38e861d1c55541c1a49a590a0cfc2ed05d228f20a5ca5f14220b4c5294147a94a07aa0a2c0132c7503feab18f43259d034e1e992e681432a7c2c68aa481374b3c7c0956280870d6c22c90ba806304842779138802b0b84121401381fe004c00a80d3078a0edc1b0836506c602840188779074216bc2ff809b095210dc021946f1d5d010e04d801501a603fc0188779078a1d8c1de801306c20d8c1d085a30c4e138c1ab8043084e3ac475489e7096e3da204dc01501a603fc018877900260d841b183a10d6e1df414e83651202026c14984210a1a144c72c89910296245a04dc09b002a034c07f80310ef2004c14e8901088a26c204dc01501a603fc0188779078a004c1b0836307420edc05085af0bfe37fc021c01501a603fc0188779078a1d8c1de801306c20d8c1d085a30c4e1adc2d780a10d4a0f0c1b2829503c632bc21b843b204a1444140903d0dc6077404d8eb11cbe3ae475f96511fc500c602180ff0026005406980310b661adc0a38145137627242248441120202344d8414781fe1a9400a80d306ca0d8c21b819f0859051607f92f3002504f65438115907e20dc3ed888914b503c60fa860681d3500ca63409f87a622b4974409b866a257200ac0150087010c04d804d0025026e1b083630746004a00ac147002a0284078809f027a1e1c08a803101fe1adc23f836506c6345481e8723086e0d3c1b380a1002a027c01880ff0d6e0d94078813d0f0e3ddc08a83b7078a03a42ff83c306c2108458a809b1bdd04f609e81150062028400a809f01fe1adc1db83c501d203c42ff836106ca0ef41b184e30ec6070420484210a1a144c00985a30c4e20c40a283ef107220dc40a8f19256a0db20a2c363028907060a380f1120203c44d88445046104f611c81c101e204f408a80a1076e0f1407485ff139212cc715423986ca0d8c0e0843703c5070600a80a101e2027c09e8787021a00c407f86b708fe0f0c1b283bd06c613640cfc72308760a0481e413d833e00c40508015013e03fc35b80f106c20d941b1813d086e143421089b0827b078c0508015013e03fc3b183c3077a043421184e109c6045401883b7078a03a407885ff06c6004c2d18627038212f476c8efd1dda04f49409500838303c44f3419f833e0704118c0a1002a027c2718115076e0f1407480f10bfe0d941b1840d03c610dc2868ed31dce5944a8041e381e226ea0e0c19f0812045401880a1002a027c07f86b7076e0f1407480f10bfe11fc1e1836506c61e1c24e840d1ade40f439184371375067e0788013053a11144804115822a051e14e8012822b03c40508031002a027c07f86b708fe0d841b283bd06c6045421b843b050202cc81e87230f0e409421080131966051c0e0840d1361) (q (ReplayFast.packedGroup 6 0x57d23b5c6d91f151d96aec8d828ec3144c92e475b8b0a593a39ac27515fd1bde1f584bd0bb20bfa37ac7d5105d0d8e1b192d68dd3191492a46e7874a28aa361c3d30e6919f629786f48b3f530c90e42a387d60a8a290c4250a41140e1d8850282630ee41da8731026213822cdc4430901158e99a95088a0713e4206948088f34f3496b44618de654345e9441188da0f2215ec5c707a64a1441f8889289e20dc40f8f19107220541ad94c1028600949478ae12426129c6b38d2910561094100810d0146049c2b1845708b61eec8868d251c7a1034403853106d508c65e68ddc81bb0d442d78a64817b098406e859f017a08c494b82bd27ca484400388371c5236c478c881f08de3c74253962b0b350af694b806b08c108c6130859f01ba08c4a0f88371e32009400391c31e3a36c471481f921a61a32118d3e5252e01ac41b8f191e3a07e440f8501094e156c13186390c521c9c11842638a3a0d442d78a68817b09842cf80dd004a02f46c2941f24a2470c41b8db11c523c6440f846f1e3a4dcc0fc855b1e4a37f4b1592972c9d02f606e82610b3e02f413182bd252e19f215ec2610b3e507c41b881f26e644ac08680dd017a153c1b480670a02182c15e85170b622a5a15ec3d3103e4ac4211937307d61b0c15e426387a6098c6c385cd22a610242814263804a0f4ca0f912b24a2470c41b810d103e4ac421191811b6638ac1f58410817b009405e85df2c8a0f441318d73238612dc6c14263804a470c7928da7096e37ea05ec025017a361c00391c30b9a18cc6b98d8304c611e205ec0250c16507c05e91c3106e37fc37485cd0c664682361c54f06d2182c31c851d0b6329dc54a85b30b6e147c54c8a2d0cea284c449459f81ba09842cf8d81286216c47108f192b8a43ec6d68e1f252e01ac230868d87a212da2d8ce210b9a18cc28395010b6220da2cfc0dd04c240ac13080252386387c1f583d3106e3c6440f95c524264ac46d6810d0846104623791d284c70eec1da8b91283d02f6a0f883b0f3620dc40f8839102a140400f80bd00324c7c9b9836f006e10440d940dd84c203cc131868d004a1b0c28096450dce4fd48e1932b107240b47e180dd0b3e431c878852b0d7e37b22cfc0f300d6376c6ec8ce31b460e7c0ea859e81bb140499588371e323c740fc883901ba115c41d879b103e00949fa964507a603cc37b90c71a2636c46c29637256201f421195ce8def0f4c6ed8d770a9e373c33c80bf03da45da373c6e704c11b0e079868d1c423894012928f03fa431c6eb468d8bbe1a3436187650dee37f416985271b091bde3ad81d50eca14049958839102a3f0c81686f70ec11da66d386f78dee43c23b2c501265620e481693f51ba218ac6e7475ba7ea1d6c0e793f50a024cac3ad88391f8640b43b082d30c5635e23b0cde329c61afa3adcd772bfa374239bcda705a635ca361c5011c02507c41c902d0c5637c2346c0251c42341c7128df9179a0b4c450928f1bae360441c883703f2205406e8f19103e07c487884572b8a359c2ee852b0a9a14f46d6842306d619bc03e953a84c70f4c13086c304c638c439a8e2084c709841318e371c464fd48638ddc84c70f4c130918d00ce098c346873586ce4912346ce250d1a375a361c26101e61cd457986c31c4238cc6fe93f51bb63c948788d848e6b38dc68b8e231bfe4fd40128ddd2386001c7158f251b66361c03a81f1026a41b438dd0ad002d1b0e13086c327da2bcc38d93f52a6235dc7928dd08e3738047928d888d8709843618df88def14ac37ac40d06d51b9e3738e328de338a4715918d1b051ba67928dfa8dcf431c1e986e39bbe57246f846c588de4d0a0acc0fd02b11b0e79293ed1b011afe3798d3b0b9d1af690895c51b5d1ae61468287026e4022349c3cb0d251ade9f98d728d6b52846d3469da7e636ca34dd3f31b451a669f98db48d2f17348ae469388c612f2258c5d909610b4e5e685c707a64a1441f8889289e006400782d28d1b54cc57045af8b5e37841968dce8d1309dc2a3467fa42238a233ec3d31aee57246bc46798de614049228839205a3f0c87f462b881a1caa2d4c3eb093616a230cc6450a39179691480ec857b0af492f938c8b9f1bcc80d45bd87d62e6480345b995c207f466845b58e22542a05ec01f00322fcc9b98037017a0dba281cd79248a20e481680fd0a0648ec6c586e50c7e56a22d8c02523864e341f58e1e8b5f0ca4b0245a987d615b479883c88b3b117482d42db860a080a130c2611b7d09d61f5849a84c3167413a8261252e0b6c01288552bb239cc2d4846310864a3cb29810d03f2108c86895b3078248147f045a990aa34d407985a91cd90b6e94b95d91ce2009473b85af05b6118c942928f106e07e486895b31e32207c1e092131ace22b40868423240916be69980f30b534f9441b8f19103e3c746b381f908464344b1b83c700ee573a2d3c3bb21a1168e0338a7c8b3f04d48eb459d84ea431c130459b83f2156cb274599821a07e4884413b84863682009c0130275162e0098f328b07004c831457b80263002056c013015915e60098b108ab3004c59545478026557a2a2c013161d14d60098c8e89af004cb2b40a58026029226ac01327b502d600980b489a7004c8df42a780260a9a268c0131e6912f60099028896f004c8db44b580264a82258c013250d) (ReplayFast.packedGroup 6 0x1c5c6d1875308ba166a1c2d3e5106e3c6478e81a110723f0c81684f92bb2035c2c283850bb2035c78c8f1d03f2156c909810d0fca0df413083eb0a9e16141b4860b271a16c42639015221a3c321c2c6a10c1634246f58bd3294611842e485cb1116103c887436180a60d5c1b085b71c450d861e993e52bb220dc40f931b2562156c2118f192426043478e81f901ae0df413083610fca3d94a5743618b6e38aa029c3570a9e035c02985df06c2337c6718dd71aee13e49f281d5073e4c741bc95d9107e20dc1da83bb1bb2216478c881f271a3c74253863903f2156c6f081a50b7e2c942a5436180a600941ab854f01ae0f4caec928f07e207e441b8f19103e484c253810d0ab60d846838d031b02387c1c281d5073e06548c585be86c30f4c1f88837103e129c2ad8d6708463c64909810d107e2164012928f03f2153c1b480d706fa098427c836103aa0e7c3b185bf0dd61dd435682190ead0d8606b837d04c21d943f291110e2e362c9b58d7880a70d5c0298d81231a388a029c58501ae0df413093e52bb220dc78c8f1d00a607e48698d8686af0d5c0198069091e38846eb88a12ca620ec3cd8360891f00cc034837d0752456413084b32ca613e453e848f2c2a29da259c0d7006601a41be83a922b2007c1e988a124f64a3c41b883b0ab607e440f879b25620d84a5585d92bae38a21b0c37d00660ea40dc8a2b00724a6c2258a7e86af035c01283571db6387c1b080251db6387c1e684d305b10d5e01280d706fa0cc42ef83571bb6228442196532506034c27c883f021a108c24781f90ab621643f287170e4e37840d2919286af0f4c1f88837103e129c2ad88391f8640b4012928f03f2177c06b837d04c21764aeb876509f257646f58461046210249fe8dae866300942ec93e72bb24a0c06983571c550b4e273950e849f07d4198423188ba52c206bc231114220dc40f837d04c20094421928f1ace04340fc842301ae3894aec8e2d0a1e136c7f081eb27e63c3206bc231004a4f9c71b928f03f2228442188390f6240b41be826107a60d6caec84f91c5a3d946da845d246e17141278df101ae426215ec5350879093e0f58df1057603ec78b4231a7ce0df413087ed04620af49428837103e0b4c0328025251e129c0fc8611049e073c87881f12b66092c18b85ab15050b4e25c9285106e207c78c858507a6431c3f7801f2562108c947921305a612cc0fc810d0ed237ea3f7d285106e207c78c95d9004a4a3c9098d671b0607e408684230ed3143c7f090d08973431c6ff8d172bb238aca4887cf1b0d0af63f6823106fa09849f384b90b0a4a1441c8fc30fde0af4012928f03f2093c3b48e271bd243c4376852b2a211da61ad945108ae4a1441b8f19242604341be826110722054a60910d0ed10af6942835b057a12cc6658df91bf653047b28736857b4a1441c85c706b63604a6087371eca0af23f7c7ed218e08c225cc1cf1c46431c6ff93e5081a20e440a94e306d50af66c092c31b0508c63f693e706fa09841ad82bd04622f3401288a128a24a3c41c883708ae07e47e18f19103e484c6b3810d0972108c6ec850f013e3f8426d83b503ce07ac0f68f0d062e521c0829498857b08c43f78bcd057a375a3f7c231250a20dc78c835b0a9e1fbc3fd931d07722f346eb94c1242657b46d147ef86b6007c3f787f91bae53042598da310173d946ec47f9803e48d23f7d2351bb91fb69f3837d04c221543fc87ed1c621fbc6c281cd00ca009494781f903e254a412547ef89660b4c714903f1bf91fb63f687ef1c6238841ad85c7284a38a4a6095e88fdf49f493f801b21821fba3f6c0250fda49f47968e311c421e847e194891bd9201e20991528ffb07d48699329062658e40c947fb979a35da3fccbcd0fd91fde36c93288fdf21546c247ed90aa376a2e8cf0d09c110462e884108b6f45642a481f50ba6064c2db907a8fd7051483546af8d661abc3f64697963a3d344fa8a988a7f0f3c38386970a2614fa3f4c10d0d311f9e282937a8aa3144c01f8f668a7f154429f8373262d1f961f584e1078e18c23f1c811052a043421187e19f4e484a3e7c0650f9d0d8694785d906c1183e1f58bdc89670f4c1ad927b114220dc78c881f1e3a484c958860f096612e492547df8c76438485a94ee8fab57646fd47d388ba417a3e7c109046e2cd23e6c0ad027d1f2e1708a508f93144ca5447bb9a1a38bc3dcc1090a711ede14a881102125594097843a8f5f4abc71247ad821a136a3cac6fd0f05049e093888b10da1eea3c9c10923511db61e995d907e237ec9e28836870b0fac31c8727113218a43b6855b070a13823c8c5cd16dd1c2e2ec95b08de30b14881454b903e129c2ad8d6708460fac1cf918d271a18c438b872d0ea61db422588ad0a961c2c56e4053a7ca20dc40f8d670846129c2ad8f1907a6009402f81f91a2a00cc8c6839f0de2345c0294599804a3c6440f805f0b32484a3bac4ff07e620e47fa957f158d1dc61078ffa8e3f22dc38f476387a60fc441b881f1e02129c2ad8f19242604343b18dfb2222380a3b1c3d307e220dc40f8f0109f2359c21184a70ab6009494781f9073e1d8c6908d231c5e014e2ec853b07d64e3431887310e5a014c3b688ad02ee440c2a5c39f06f2152c2d69229080d1db61dc846b0a964c723b1c63914fa18a4638876302ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e04314455d907240b416944b98bfe1b9416943c3a15a0f0a19ac0cb27fa040c944812b0cc500c66d58e1d08be00c2131d29704c50b6600f84af1c29098e2ae82d9078a12e400f8f651b8213f419a806b04c50b6616c85490c6616fe2e685b183ea42cc300459b81f636aa2aec01f0aba385206cc11901b1163e7a793448ac317340fa90d30c46180a257c025095d15768698f0103f245f22a5c427057a29d229fc06914f912ce259905289b707648eb44b9803e384a259c4b5220512bea73916685b34a5c16c44ab879a17342aa9153265207d430186070db218d489b44a7911a0642247cbe5043a3174aef8c5e88eb01dc03a847488ff3dfc994445b8da61d74387442b8486042a1bec75d25150b661be842b2b06011c21540d78aaa0b640fa93290586035a215c01f1c2e37546fb842b1afe06e400c918322a910ae00f8cfb19fe093a212d2010791103e04a885f0b3d102e1418f811f2d0dde2aa83cd0b6e0dda1e9c54923e10f0e03d8016878308545828385a6460d9e856824284b3000491a4047a2b207d416c8259008e090a101c065019654aa05ec0cb0f6d027e0f69020803f080c00f8fe70179007e05e801f013e080c1b3928510aa20dc78c92132b8a04349f9873686cf007c0a1820300ce0d9c05e837d070a0f046c394911bfd0f061e78b5e870b080c04f83851bfa49fc6bd43858406027c012927d29223612101c09f04064a1441b881f1ace108c78c9213021a007c012928f03f20d6ca28845706ce02f49f986bd21a256cc1e085d084070d9c05e801f070a45b42838202870b0d9c04f802524fa38c457990f086cf027c01280bd003e4a1491a88371e32484cae2810d0d35027e04f80bd003e141c915810d02221a621afc58f06be1aba1b0c2431b690cc62db83a8853f10247ee409f817a007c1be829f013e0d84198867e86c302f404f837d06620a7c68980bd013e0dec00f814301e60f4c3f18e352aee20dc78c881f2b8a359c6d8842306c10cc68329220813f027c00f8025238602f41e983f1106e3c6490995c5021a0cc204fd29707a64f9c1f580bd0fc60fc441b881f1ace118c00f809f028601ac1b385d9097a4e3424885af06a2037453385b3088629b21b3c37d0c9e51921abca410436299214fc0bd003e00941ab80bd2c520a7a1b0c463079611fc82b9310853f009405e801f053e0d5e42191c3021a0444198d3f31b5d0a7e2c293e7017a007c0a1837d0fc60e8494b806b27a5080e915810d02221a720dac1b50f55045e234810727e6034e90187cc817b007c0a183d306fa02f40128357053e49f47128d1d1a3238dc2809245199220e408b928f01a640b42ae8561066208546f8872b0b9e080c207840b08b61bd2198c37d003e050c05e829f06ae009493e8e3707a61b8c712429f86ae00941be801f028602f4198829e86af4a5c012835706fa007c0a180bd06c2034c2ad928f03f2470c3ad8e1e86c34a5c1be801f028602f41e99245106e207c253855b1e323c740fc802506ae470c2c283612c9e37621b0c37d003e050c05e83d3248a20dc40f8f191e3a07e425388391f8640b4012850106ae470c1b08e2b290a37aa1b0c55b0eb50d5e012801f0662470c70f83351c4e0d9c80e43318d86007a153c5cd0c6a189a14fd27d1c4909ae1188dce81af0a9c0cb40a7895e12ac3f040a383ee18dc2e680a700ca073432a865f0ada49543879418803f007c94b80d6803f028c00f80d706fa09841e995d91bb20fac231850f0fc622b4aae8de0824f459c6d140a3804a007c06b837d04c20f4c09380a311424a3c41c883703f207ec7e18f19103e484c6b384a7021a108c351855b214a57642128d090bb240540f3810927e607b46f58f0d0c6218a41da83bf053e18e471786ed0bda09ac2f5429f8bbe38a432787610671028e051801f01ae0df43b68260824f007c06b837d04c24f9caec81268147028c00f837d2445028e05195d90bbe007c01280d706fa09841e9928f07e207e441b8f19103e484c6b384a7021a108c2ad90a50eca419480a829f0c9e58fa14fcd0d1a160df413081a58a263ed2051c01f004a035c1be82611a2a028c76d81279c560fac231850f0fc622b44578e388147007c01280d71db6460441b90130146348c19a8d0c8147201c8ac83cb06f6035c1be8261014638bc1f584630b05028e31a853e803f035c00f80250146177c1e895d9024e387c1f588a1251e20dc0fc85d9202a12dc40f83c2824f007caec80a301ae182c1e9835b27ca20e441b902d102a3c6440f8f1d2426359c2538305085606840d2840d0a060dac91b852f024d06969f28837103e129c2ad8d6708463c64909810d1e3a07e42ef83d10faa0fac3f2849b0e62405425b907c8147007c06b83d31a2a57640518d071bf2388c70f83351c4e0fd4665824f1b01028e05185850349028e9f28837103e359c78c921301463c7418284a7034207e441c8815205a13e400f95d901ae182c198840d06d6222c2b488710cf61ef414f84808663434c6ff41a58662035a029c52f081a482200fc0d706fa09841ab8053003e0d84aec81a51c3e0fac93d928f0ab607e42ec90150c623d9478641a5abb2177c019806901ae0df413083d309f24f9441c883f106e40b442c8f19103e3c74909931b256207e4086855b084610941c28dd922221f947b28de1034a) (ReplayFast.packedGroup 6 0x142c73a84f31cd109ce5f2885f143e09cc247821d0cda1d2c63041a39a6e11f40ed8f0f034618c2139c27309d213fc74642739d2613cc745425b945e28ec10b8a48835706ac54b424f954a2aa439f8aa683572aa43a08aa682633e244214089811206ac09883e9005621541399297056e0fa401588550b9a1bec12d90e1031655ec127425b869640dc90d41ab811206ac1f480890056215415b813107d209cc2a98555252e173437d895f160205bc0354131826202240d5c02b07d2215412d413187d202240158855056e022401581310b9a09cc16382cb234e42cc1638089005604c413982cb07d206aa165c18b21c210aa163c3e9011200ac42a82b702620b1c08181f504e60b2c2fc82ec859702240fa83e9005606ae42a81aa858f4a5c035413187d20224015885502620ade294824e826309cc04483e90056215409881f5105e06ae9468ff9049d04c604482730aa61554ae18b0106aa032c0d585fb026106ae3c583fd0f0504c62fc82ed07d200ac42a95970ec102260448635252e06ac1638130856b52f4aa041ab84e602242f7863510ce04c435286a703c6348a098c273011217c42f985290aa6570c2e6876105fe461a044c1ab03ea17341f49297011225e444d81310107020c0c8413183ea4a5c4bc80890b9a0fa437d856d0fc24a5c2e683e9011207d44bc889c8113219c0fa81ab07d217342b68273252e25e415a8869011e020c044826707d217342b682730aa6570c9469441002e47147cb884d0fde0e34085813123120614998938f0e5e1e0c28a42b583ea4a5c4bc83e90b9a15b4139886903ea219c15a8883111629aa15ac1f5252e25e443382730aa615541f485cd0eb64ca444989792b860fa42e680750fde434c0c8823b056e0ad43c180950e4e18941d59238833f0b2c0cf8a5505de28ca165ca0113fa0bac50a41ab83ea0fa42e6856d252e25e416e826703561bec8e2801721a601cc81141ab84e60b740c681f5252e25e43bb8867035631e444c82cb059e0b8c16b8a56859f28d41668a368597280c4fe82cb140906ae13982dd031a099c0fa929712f21ddc43383e90b9a15b42aa82cf1e1a434c0d58313204615648e28073014a4c2c05b42cf913252f45018a05059e285244cc8991b9d0b760fa929712f20fa42e682dd113b064444dcd37055e08ea16ec27303ea4a5c4bc83e90b9a15b416e88698bf2592216ec27303ea4a5c43388690eb62f644418a0505ba28023adcdcf0eb63e0c44cca6b147608745174869a52e07d4433827312f21ddc1f485cd0bbe1cf443488939e1a434c0c886270f060c4c23e82b71e1d1dde1f485cd0ada154cae1916f0eee01d490193b90ac6434c056902304ce024426f819090d329ac52f8a5310d22a9a443c88714d5222e16e8a52910f2a943a38aa8910728dca788a3c90e7281450a82e513f91d6e6f982d5954e2a943a68a6a85a30b443ad42c9859230ac60c82d518b121c614b932890df07d4300486d969a2c4c10d8b2c90d31b3400a4867a52e01a22b4cb5b16662d1a0d0c1a10ad1078e55781e314de29b2432c17f181a061a3fcc7f910662f9417782e318911fb642f87ec90c329fc39f8a828f2b01d49dc950884e709cc294879507d200ac42a824e90bf2ffc3368ca90e86314242ac6ab28751fb63f68df28f2b210c133929722f6076c0d190d28eef01d4418445b8f2a45843c1427384e60fa42e6856d1086096e12d824e85a3116c16892cc88b7293416e8a5684e7116c1f485cd252e570c1398777108609a404185b10fdf21342b682c329d51dde94b827307d217342b6884304ce471412185b084ff09dc11d819481430284517427384fe09ca164cc11184e0b2462045bf949e22a416782e1149912ce3c5872122c109ce13981db25e1116e1f485cd0ada210c12d824f096617341f4884d1086099c134825b0ada4a5cae187ef00d216fc03b807f0cde05f422d95b90bfd16feae1884304b60fa42e6856d0966213413488310b7d116e0bf817d0eee116c42a47efa52e12cc2e683e9109a210c134856d2b8601bc3f78075212228423f7c25b106216c22cdc59b1bcd12ce421825b07d217342b684b3049e210c133825b07d217342b687ef00e60a3c1d582b88fdf210c12d826707d217342b687ee847711f411d81da90ab5294316484d863a0c64316484383ea065a259c3e90b9a15b4ae184b290670bec6f9423b9e1e08ea17dc2fb1c4d166e2cd8e12901b2d444064831a2de03b2417c5f9096a3e52406c2b920fd201e39385110f111f966538ca30e8e313a17dc0fb1b6d02a63f280a905f6306c1688c2c8ff71fec1728b491696111455a47fb95622c8c2228b208ff32d6c58f82e5168d1fbe8e280168fdb1fb43f78c2305ba314a3f7c2eb05ca305a3f6cbdb17f60b845f147e58642305405447e1aa06005a216cef708591f3620683bc8f7b00645ea47b79bc21ac474a47ab8656403a2aec55d25ad1db600e91c28ed314146f047638e7a14523b0d16f230d1d6e5198a35059228da259c3cd096617fa3a9ceef2b351cde00d92f48deb440c8f146e388ba03ec9a846c387b23c644228c7b15c51af607d88be8d5f385c3588e1c8d5b11444f746a38f821efc3d88f1925891a86b2694128cff04446d4467b88be048480b4663824233122e8c3d90b9f03ec22e840d16f9172e9ff8e208b93)) (q (ReplayFast.packedGroup 6 0xf42fd85ef252e129c03d80b701d73b7c7428ea30656311205bcad1013609dc183407b8112177c68a803d252e01262aa85ef096500f604485cd00920fac0ae85cd007a03c405b803d879a02241d0807b043a070c1a8821d03420224024807b10de17dc07582cf04c6064c0e8803d1c221d3c353873101a24fea01ec16302f63d4401e421d879a068403d80490112123c2fe86a70e621cb499883c303220f0c2a283a10351070e31b95568343087404483a900f63d4c02483eb04c6177c30581c30a7e01a453f8a79086619d4310861b1482068453d41c38c6e382c0e192ce843b4a5c0448555074a0b0429f41c38b9a226c0fb822903864654300407b80920fac04485cd00f6057631a872715be21ba03dc5cd00f603c40ae8089079a0e820aec5cd00f6057407841a383a242b424a415d84c602240ae8637034601241e782c700d6087470842c78bee3d94199421d8a3a0b1a0aec86f00f702242aa83a100f617c405bc04907d6022413185cd079233dc1aa407b834601241f580890b9a15b456f840b0e5a4cc41e1807b00920fac04485cd081615b40d180b700d607d402a40b78112098c0fb824904163d0404d8e0a80f701241f585cd0ada022456f872d2662102c0d1815d03a20714a31962d215a0344218807b016d057604481a300920fac2e6856d06aa05742fe83c882bb0fac2e6856d15be1cb499883550816064402a8267215a4b4400b817702ba100c26c41a38112068c1d290690955068e10e830d0c6e01a40d181f51471068e02480891502299431b83eb04c617342ef81a3002a188452082191ba5068e44681a314fe18843a68a4104323782160c5f10aa6150431b80890092098c2ef82c0861b4a5c29f421da2b2022402483eb04c6173418684010c6e01a43738a65150208742fb8e1107920b1c3a184c71505087653c81991472223410e8a7f0b1a3a12200c60103ee14fa160c57f05821002202c35507910c36024830d0be2134c2f986f6861b154c2a080490b9a0c342fe85a8861b129c04482630a7e382c124820b01350c1e06592d080b30a0c188830d0b9101260fa80490c6a02242e6860125be5064247856d08161c8499892970ad20f0c02c8307091e1c8499883470809016602486350c024b7c2e694190ada0224205848f0e424cc42b483c320f6168c1d080588b47012431a860125be1734a0c856d0112102c2478721266215a41e1907b04c6382c0c8847b0f160e8402a809b02ee09dc96843c383a20f0ca3140598ad24a5c02486350b9a50642b686010112102c035805580aa0164856456981124a5c02486350b9a41ec259447b855a101603b871a85670e942d1404983ea01241e7928d05530f3c2e6932921a608443119179079101260249297055211fc15941a18b0e0682159c2b310e2210a159c2630112384416781e2855311fc1318089252e0acc024806b1c2210140bd917b009a210c44682a8880b012416785151fde217a024c47f04c6022402485551e8238441d0874e84e70a5c0c8404988fe01220d4c9d925a10126044855507420122040c6e1080a19ba024c089252e098c7a080490be6062c7088e0b1972278404d4049a52e01ac04482b31e82154c2aa826303520634024808102de2c02040cde51c222f6404081710ad106a61318089252e01ac67b82b31e82154c2a0819104e605bc0b1817b02ea0a5c914805729d6009c0d4847b1c22166c5b484f30e7d09ce1318089252e01ac67b82b31e82154c2a08de51c2209cc040916f02ca05c40bb85e48b7f100c21b448f8b9a0ed42f88ade85671734159848f0aa6150404482b320d20e941e7929704c6177c2bf86a71dde100429f457f80d210cc4468b4100290ace04482b309560e92159c47f10ce0acc044826308671d3c70842a99fde1cfa0d1c2a903450b5e28a8fef0fd90ace04483a9111a022494b826310ce0acc7bf937d0b7e3792159c86722b20b5c04492970bbe182c21982b3168219c432c8f5713c252942bf8a790dce29040ce916b14f510ce433888d0bbe00565408a5115062994363874300290206040873f0cda311a16bc263011214ac2aa874b08660e943a085f110ce0b5c3a78b3b08011d3e4308a8085af219c21980890aaa0e9494b85df0e9e3dfc16b814306f91d3e4338263011214ac2aa874b0866078a39fcc7718ea1cfc63942738ff205c4139474b9d9e3b546ce8eb315e23b723a0c089252e1cbe2aa84b3874a14fa219d2970aa62d0444680890aaa0e941318069150229943e58de486fb146415b8a768113022439795a707d215c482186330b9a3e5c2b6854906fa08d4393909728210df631983e90b9a15c47cb90430ada152486c95c325160df45a1875f299212cc0e9909708661492397c08909ff18cc27bc1f5262913a60b7817b0945123e1e780f0885b4d5425f4089885a07d404442d780d229645328a81101e29fa044c089167a173416b83cf2b860fa430186070a52423216bc28705ad10b60fa85530112570c216828704fa1d4a216c55301122cf4ae182d71596566c04442d78cbe41f499442cf911a210a15bc2d7056e0b3cab38e628857036472c81111c910ff61f4802b10aa0ae40688056871b313c5fc821d17910d562358acc85bb22347a7819885af10b4ac68e66859f13dc2748e608597223461242c7950229dc3a78a64856f) (q (ReplayFast.packedGroup 6 0xd32051c6010a825064054803d02e63d5c19e80a282e700f4054949703962784034940b04b637846e78173056a0a5c0cf41cb8c0215042aa9419007a02a41a1833d238a0eac1c992a3049606ae11790d2815302a435286a71972348a054c1f5015103c61da9602815300f4a0c86010a82154c05481ab005603c47838fb7031a0e5c44882d681e31aec7f78515195a03c20d5c0a9007a3de430080a900d2154c0d586bb05a906ae30080a900d21d6c01e8de104b60d040d5821310e60a243ca82fa815318042a98541283200f40e58fb7031a028c0e98cb922a202a454985151959074e6f980a9062645ca0e5c249040e18041248555288206ac994820520fe158ca62859e8357020c3f0819082e705bc0b981aa838709cc99441998e5e1802051c1cb1e0e4d5c29a852480ab2a5c5528745155100f601e929700aa177c68a86330a92028c9948235038607d48698d9124de06643af82a722f6074c787834b025244320ccc2972bba066211ec04706ed08d62e985b0845307d4176421d879e0bb207fc58501fd08460f7946081030974040420b9e820b720e1c3b50ac106b61e382fe83530f9c11a41a188d64782080c6850201051629786f882630f2c20c40ef807a575a076c3d728a503ae01e9196816f00a42bc40ad86e6574a044d5b52c6d01f61cd825280ab00f42db803d27da015203dc1d525a242b4068806b1e35015601e86330b9a01541f5856d205e15242ef80891a2a01f43c88727074601ec2e1878308b6074c23581f52166408c099843109c101f601e863300aa0fac94b806904c602242a4807d1c2202b403d80b721a502b631990430b4a221a03ec03d0a9201f403d94c921a501f601e929700d2098c044863300f6068202ac0a300aa1bf4381803d205e152431985df1a2a173405681d3038e07d486990b324de45242b6866f204603ac03e85590a6a03b4047840681d700f42a48842816f18941d185ba815b01ec01e85490c6602241d185c280ab098c044803d252e01ec034863300a9028e27f803c80f707d403d407f815a050203dc03d0a9218cc98a90d522920f3c19d90430b4a064a02ace1108fe221a024c0b71bc900f602480550bbe345401e8707095501660438041002d012604480550c6a177c68a803d252e0e8402480eb0a7d01261318089074201542ef8d15007a01ec15f92970dfa1c1c31a86e50b9a0a8c02c8049014601fc7648ead1da23b5c206855c81d703bc8bd40a38bbe345467b81c280f7177c68a803d00aa18d403d80eb014603be2e681f521a642cc8a48211002615b4a3140eb80f645ea05bc0fb1b51028e04480550c6a4a5c04dc3a90a7d01ee044807b047a063402a86350bbe098c68a803d0bf64a5c37e8cf71bca2eec02481c30e521e24314831305a215cc0b8806a80f702242aa83a104c602242ef8d15007a015431a8e0b0dfa01fc13180890bbe345401e80550c6a1bf467b933100f61d6404d85fb0bbe345423d819081370a0c7c082110c51015602a855520aa12ac02ac055078a01541548055079e026c2e691648137177c0448d15007a02dc2fd85ef00b2026c6aa834c8137177c13180891a2a00f402a8701016e0e9c2f782bf035a026c10180ea8137177c68a83a51c1601fe568809b2ac64cc403b814480ab02dc2ef80891a2a00f402a83eb014606a4077820b038a01fcaee8f51114a04c2105c0ef22f506a61318089014601542ef8d15007a02dc15f83a500d229fc10e80ef8b9a15042a985ef01dd028e02a83eb016e173431b81f70df606a40e680a32a5d06a631b80550bbe098c0448d15007a02dc15f83a51c1606a4967823f14f906a62e685410aa603be2fc85a880ab177c68a803d00aa074203fc2af00fe57745598311058e18a203fc5cd22921bec1a640558112177c68a803d016e01fc2f78059206a177c13180891a2a00f42f780b700b201fc67b85fb04160e8402a80ef0351082e15f83a500d229fc105821d94f208747ab86e6843b1634705420b874a17bc53e407f816e173431b81f700fe073405180eb2292066437d8f3881d707340fb8637016e022402c952e80ff07dc31b80b70bbe098c0448d15007a17341d28e0b00fe452407586fb0452541203fc637016e177c0448d15007a0164945807f035b08f4114862880ff022431b85df04c6345401e80b70aa6382c1d281f7057e0acc04d9563051206b410587eb0e1e0644aad807f0cce021c44740b7816e0f1410e42c79f461964332870e858309ec14581da81d7066444692ce816f02dc1609055058245648a985df04c6022468a803d01d63dec16385f5226e1b4cac18e11009a221a163c2c101d602242e6907b22b2454cac1804d23d614547f78696858302dc10e83cf2286177c13180891a2a00f407582c70bea38446f282c109650b1e05b821d079e173415486028583374c1958a6b009a311210ec5df1a2a00f405b81d1a652328442140eba2f602de2ef8d15007a17342a085530bde17e42d48089016e08f42ef82631a2a00f403d85ef01d61c0467b81c326523dfc189862883870f0c99840b78112177c1318d15007a4a5c2fd84a7016e17bc23f806b0343221c708415d80d62a5a078c38d1bc102de0448555074202da075c5530fee1c3a05bc0890bbe098c68a803d0bf617bc94b84a7016e0a0c04d80ea816f02242ef82631a2a) (ReplayFast.packedGroup 6 0x31c2072c3b52491016602c8e1880f734dc23e879480b301641c68cfb1c3a33fc0d2405980b235fc12e807b071a01640808de703de385c0dc8cfb1c3a384c3798069147628bc55383e3003a2ec469b81890316447c70d81f907d2176444d901504fe18b411d86d91eba1d747a480e5030d09b67ce8377012d040603d80591c2e379c0f781010372384c37983a9190a2f045c2904525362e2a080c25d00f601646cb83a9084e0af46354059871a0c1c12e807b071a0e9c15e826d20aa381403d825d071a0e9c15e826d0202109c54880591ad104060658e050066050c21383c315d232349c7844f1842325c28a877d0ede040462682e1193d09b61b9855704da0c7c5fa8bf1088a2b140258a3a84db032c0c783c91e821b041a383d282032ba46468c21189a09b408043d39bce38142138ae9191a3084626844f05c2325c3b78c9e87930f0c70243c59d920f0e2138ae9193a114464643a784ba0af48fa8e04874b0464424438d80f60e340378e171afe06e4517847d1b8235fc26f80bf13ed0e361c691f3071a0e6c12e851718e213c42728e60871b0e3420d838d00f601ac9178a89057a2a44222844313ee4e5c552438d84ba145c035838d09ca2a5a1c6cec5242239821a6c45909ca1bcc240407b80f609741a683990a9e0de415f90df1afe386c70983e10b8e116403488e7244a444a1bbcf6b01210d562e388e71a510d361a6807b04ba35fc67d8cff1c0a0f6c9e1842710422094910902d10ae384c22c84e5098204346f386f3046212046d5840923ba44321a6c07b04ba01bc6e092210a2e13c454b4343856e2a5a18fc1ef1bcd0ab67fd8729204604ac161831e816f00a40138ffa80f70e7c2a7837903aa10fc1cf854f06f24c741dc81d50b864bc492d88ab032a48a405b82ad00f6023c901859b16ad0c36015839f177616942e0931c84c71c943c4425d9bb20d0c1868e15003e09741318e0900d234346858d83037234b451781f903fa34dc23e8e2d07d2176480a87951a810d0e1318e288667412c880430d9c560c3470a8263003e38240158e291bf657dc0fc81fd066638b219ec3e9067717646a9433387d2176480a82431a810c3670a825d003e3824183c39b0056229c7ce90472a360e441da908b05ff4fe406595f885f70444a2b425d9c563854131825d05f638a46fd8d8307b23dc217dc25d1c2a098c00f8dc51c5237ec704852f07b240ac2838fcf106e000478c88a7248e01d46d7425d9c2a09741318dc51c524bdc6c1425d9c2a096c8f9825c85bb3dac1bc42d5883a10542bd42278baa089a15ac1f921b5098e70a82d5056a098c16e80691c5e37ec6c1851307b205e400c8a97089e4ab216ed56f04b90b5e0658c6485ab385415a801f21be3822168d619251d0b3e12c93fe857f0e642b883e9228e2b2215ace15057e0ad470f8dfb291e360a15ac2b5057e0b2e1cc853e858f087ca2494c6857f385413182b5073a0754b078c6502ee3fcc63842b584ba385208ac11509750ace41b8f191e5a00049ff42a983fa531a153ca5b290d0a8e28b8a8f152d0a1e1ce960e84f74c744598273815a4922131ce1504c601ac12e82731b8a37ec9ec8d8284e70e7453e42639c2a01ac00f8e09073229f212ec01f1c11096e28b8a8f02b9094e86f922084a308c48fc8486849f4e3c5dc8194849b1ea441a424b8e262b9c2ab9052849314bc206836b103621fc11fd4a31bcd08be1e693f1015a5782115ccb902f6093a0e5c50b039508761f291f683a70f5c9ea41cb8a36072a0e8c7090791072e1a885af189d06ae67d8014833f1cf42ef8d15002906669ff8e24832f0434090869882e732640b3c85b2571028e3f280a30ea21d2465b40a38fca316c3a28c56802b028c01e8015265207d486986d90626084c144828b04ee059c8f8821d04be151a0b3d3290db23e540e840ff8212559403b841521da025a051c0ff014607dc1e940ff83ee028c8f880150146458c0b383cf03ee00f48698205040e49e41148197020a4cd407f83431a460a3a07fc10524f24cd4103852b266638d407f81b103564d5a07fc3ab01fd059e00a80a3079e07dc01e873321a608a40cb8173045e01540b393f282e707dc99983ab02e5065e7bd84a682e731146418747190d028e0fb801526521b647c48f95032d005627b8014809f28bc535821b1491005600a83cf009d02561e783c708ce119499885fe809f174c0fa8604802b005402789e1007a502c869404f807a0054a4b804f03ee18042aa8553267e2d0404a803d03ee180499f80a302e63b3c77a93e31de505ce00f8e108147145402a4095847e01941d29563014500560fa804f002a00f404a90d301530d04b1c4095807a02548a8884e812b013c00a8199012a00f4300933f197237cc0c8932921a60c4c1098289051609dc01485470486032c2df8083010e0bec5bd87fb1de63bec17e8ef8802b18042aa803d0bbe4ccc1d280a904a209340c6939f002902a6300855526660e9404a803d267e028cab1822b21a5028e705801f1c2d02561658600809f07d4051915b005600f405494190c02154c0b995d121c24fe40c6804f072e3e74a1f809482e700ac032816f02ea27848a783971f3a50fc04940a383ea02a47a980a302e6067a0d5cd611712333a0cfc65f288200f4a4b9329252644340b380551a4505ce13d82870356)))) (q (q (ReplayFast.packedGroup 6 0x90c21843d388320f4c07f801f00f609742768e111b16348c0ad924f024236da20cc0ff07a601a403d87c904b90f6e090810e87a703fc00f825d07aa0d6403d83db083238446db84ed07da117c0908f69249620dc1e98e3a88330f5428980cb02125594219842d03de3694453812109da3e7420c443d873a0402219c3d506b2032c0849565085a3b1c1f88839106e1ec440a84310a5e0ce4a5c836a88633c646d8845f024246b445392c903f2405c719442d803e0f546d4843709da048420cc10f192e111457743db81fe097403d93f3021a0f54a02810e851b043408740ff9c32097407f828d00da0f6c03d80ff022d034e234810701a5102e1948a18851b097402c807b01fe01ac1ed806b020e0f6c14691a728c90a36ac9846903aa40645f39203027e0a3488a43db8272036451140ff81fe38721e4c3db105909062b785ba81ff09741f1807b0a260f2412080691afe33fc67d80190816386c8178109216220541b68409094242e493487050dfe3bbc33780ff231201dca798183087a4ee442690ce881700742e3824d03fa185c2568a96879309046bf8b9b1c2d09061208e1c816f144c85b80b721c10906120807b04ba075416b82d99c0a0b647808dab1052041423487a923de484a1e1c10501965594aaa954d04d242f2120c25d048201ec70b852f06b2379c0f7825b99f633fc1f18513019604240ad8dab08be1fcc70d88a71f3a01cc19f8ffb030201fe56d807e8483016403d8513074231c406581092aca2b6421b844918d501ee02c825d00f6096c75b83c91b2a007412091c31cb9090675b8ebd09ce0f246ca84011d86007c75783d51ab6345495e88371e3221149de8c99021a3934944824107860b0c4064401ab32444a1e4ceb7003e3abc75e84e707aa11642008e5d0232070476183e907e620dc1e4961688033af496c88371bde1af419a8e4c84b701ec711840b04b610020e0c1c107ed102e200807b0816097496b8839102a441c6c3440b84ba100403d8059198a048419a8db2880f1af407d884727b9100603d8e1887c3572474b43d387d20f262e286c28787116427383d50bb2436c2b883e903f2189c97a8717003610b21d3c3e929150dde92091c286231c44553426d8ae209b41cb424d86b20934889409b8f160c443c04043804a0f6c7808043233e183203dc09b00f601641bb838d803e37d21bbc09b04ba01ec168c01f2906381a04dc07b04ba026c702802507c6384c1688813108e103402195eb0c190d561268ae085a353b4702409b80b237da03dc2d1013601ec02c825d06aa096c1ac92d9107220dc19a87b11e32229c6d6807108be04848d6943701c607e42e2903886ab0b4403d948304b90b4604d807b04ba01646fc92d7106e1164273802b07aa300c70083e90bb21b0c09082b58486369a11fc2431c8d026e03d825d0136520c6c08b9b26ca007471082d11c49026e03d805904ba01a44738df91af6139c22c92d7284a00747b488370b8a380478c92f503f2436ca3e407b80f600ac04d839d03aa3c6c63280cb00d5026e03d805904ba37dc70b8e130a5e229c03a809b10ee08fa04dcdab0b3622fa03dc07b00b209746fb83591afe384ca668e1308b200741f18f1913f61fc402f8e1b0b8a0ad203dc059075614fa02cc07b013601641a3c01f1c190b2e0158085810a005a03dc2cb23e601ea18ec3cb2492104c1cd908b0d2a32ac1f4838f24190b863c4873b063a0602165c05904b60c1c03dc2cb00b2026c1708d1504ba0f54034807b07de20dc78c834680f70f541f988371e32361c7188d1703723264517807b1b650d1e6e493d71b0d0b8602c84ed04b9093e2f094248137016412e824f013609849e088371e32007c03581192386590c511801b1c1e2c6c00b409b8136093c02c91f304b509fe70885131c0d093e12e805901360c1c00f8e1109da4b6441c902d1f86093c832839f03aa153c7038379087e09fc6f2424f803e13b496c82bd10723f0c81682e11c0e144c54b8c71192e012c5778445089632446518373049d0b866f282dd819609fe2308231081243f46d4421faba20b7204dc05904ba026c03782a3244201bc10f8d752386046400d823b9446090c09c421f87aa13b41f9883b0f3620dc78c806f05464f5c53e83991b8e06e4517803906f6106c57292e2831b42849f9409b80b2026c00f825d1b16384416592d91c6a20ec0dc879b007202e410f90550836042404c8df3031e06340f78baa843f145411d409b8136016412e801f0596087c9108e06843f4b6441b8f19003e35f46798cf70a9e116403488e7153e0d5464c93bd2a3e383c6d4810d0bc240bc8868075020620c4553869123b9028690185628137026c02c825d014207ae289823a8143016412e83d504fe138c1f988371e3202846c08e211a0e340c0dc8069145e326469b847d0f2a36b2050c4e307aa0fcc41f87db10723f0c10f8d851af201a40f786f329462f4c0f58aa70a5606c43b780a0843f138c1ea83f31072116441f87db00d2239c41585c5043e06e451781eb058234dc23e81ed05f2178c3ca90b3154d087e1ea83f3106e3c6441c8fc3205a344c6888ded0de6118411893bd05fa10246d8810d01ea2dca0f5ca3b0b8a087c51781f9058234dc23e818b2a4e07ac3ca8a9f20fa178436c8aa684ff016412e823b89da01a454b410189da) (ReplayFast.packedGroup 6 0x117491b87f11042211c12841df81960b4a06dc0151c32387428881df04ee386c14c83e503fa171c6f381ef08c63d947b38dab1bee0d6414f832104424db43ec80db10550a7e06581ef01ea4e4c08680610f424db47e182e70bd5096612c8daa85333d942cd427783be0a6413b8811052a2254217812f00561c9c1f58cff19f6518c06590e100ae058c1c3880721ea189c343904a84ef43dc2cd41df83be386c1f281fd1c320af41f385111bce0a7c70984632282032c0848b6d15762cb4227845304262d8c7638b8104ee1074360429f8b8e00aca44887710f6214440b86150ab63ffc1c98df7073a19f470b41df9c320af44598e1719f633fc06582d31bee14bc87b8dab0e4e0f9c6f381ef05c2384c4088295053e0424097962d02c610bc4368b2716ae598c0ef862685c31bcc22e87cc85a722cc393802b0a220e6cafc904705724a6421a8ffa857b386470280250532386c2e381fd15c2185c3d087a70e2e3f0c3ed8de70a2207bc11083212c961e1a14cc2991c090a7e28880cb021202dcb16817e84c70c3494d425d88124bba12cc45d06a908ee7e2948882df05bc39a41c9879a10241b984b88257007c707412999fe035a00ac059008e016400a81c91bc2337c6ea8ce302521ee46eb41299bb211642768dd10252198c6d141298196338c66f9625021a04ac094913903b231946e941c9802a016401e85df04c634540e4823b1c0633bc3dc423b8bbe34543dd85df1a2a042411d92d9107220dc40a8f1904f6482c08681212c4a36da11dcd1f0a7238ea0e4c059007a098c00a823b1c0207246fc424186fe11e20e4cdfb019633bc00f81fd1bea3e146328da70392097211dc059007a098cab5825900b2098c00a803d2ad6032c27683ef106e3c6440f823b066a0a7c6d681fd02422b8a11dcf011d8e383a00ac059007a00546f08dd51ba2377c6ec84ed265620e4816881504f6375c19a840d1416446a00ac059007a098c00a8e011bf6025627683f703fa20dc78c91ad15c608ec6d3401584c6016401e956b0bbe345400a8241079e144c3838e9f057a38b491a8001255a02547e342bd89da0fbc41c881504f71c1c289810925de516492c424184c6016401e956b0482096671682591c3d090602c801504c600f413d92d9106e3c6414f81fd048246b46d6429fa5b220e440a902d081a0b4c1b586e50a5621ba12cc259255d09ee7128cc5048204846da426380b2387470a82630e0e33fc67d8109012a46a2131ce131bee0cd46d584071bcd097606596252a9a04ac09483368483032cb12810327fa01d4aa691ab271e50fc9e8816302ca0b8211dc10d2c4900566908014846b07240ec8ffb04c63e84120866e843f14ac11a41eb9c3638140dacf2f1c2d06ce93490b280b301640278ddc820304040c0414188120d32069c9c71ed2377a061d12d00560e6c459827b076a087c1c84059809e378412e80c300b2375406981411b721db46bb4141960e007c6e88dd30796492418e93f100d602b2069c0d300b207ac6ea40d39baa007c6e883071ba50316354839480b3373c06280591ba903166ea8b0707aa373c00f8ce31bae374c6e884590de6139c1f982fd107203d4505902d0902102487e80c50f2a477490140c3809e0974061806b1baa007c6dc8dd309ea04649278d770056049c0698dda824f0f541bb40d3873a3c6a061c0c3009e378412e80d3003e374c09381b31aee05049308da2824f0f546ed92d507e2000441b81411e32049a0d9c5130879050600f8dd319c6056a069c04f1ba9030e027825d018637546e780599b72375c07e80588187013c12e8dd501a6030c6e78dd71b4603fe27386bd108e08c2069c04f1baa375ca478d7681870da419a407b803e374a02cc6f305f9013e07f804f00f60164061806f01a504964e38f68818703fc034804f00b2030c03d825d0f92380a091d46307f903fe07f8059009e01ec03580d3822e034a07fc059009e030c03d825d01fe13b41ea83f3106e3c6441c87b1003e37d44538da7235a117c09081f903fa405c700410195b6050207fc01f19de056c6fa40d3827210ac51140c380b237dc027c0c301a603fc027825d1b0e00748e18dc881a7097403d80ff009e030c0698585003e01a40f58d9f1dc64d9477f8571282e00641b7931f0d024d9453181b31541034e71887bd1b0d030e12e805900f603fc02780c300d6372408c8a2301a604e2061c0c32ade0d1a061ce390a26030c27681010d5219843528d711d3e2a5c0268b5915f5030e1ea83470a26050c01984ed02020fb454b804d009620dc5e48aef1e32056c0618ba100c2058c10d8c4e81870a8409281230242030c7288d311a5e06d20e0c4f50381062e06c805c809f097407f83d3009e01ec02c806b07aa13b4a3e83f314fa20e441b83a3102a3c640c5811903824f5c03096191b11062e2768d7500320474927931f01720a7c06c404f81fe0f4c00f806b04ba013c6e68e1109ea04640e08a231c762c6c453404f81fe0f4c00f806b04ba013c0f78dbb1bca0464015823a809f097407f83d507a601ac27683f310821f1400f804f03aa4d641308de5057a04641948a91021e11140ab404f81fe0f4c0358a3b04ba0f5427683f3107220543d8883702ba0d6402c8a7d0742229c7ce8a91083214bcafb836b153e07e4221818b154a1df402744198056)) (q (ReplayFast.packedGroup 6 0x7bc6f690132bee14bc358883f042e1652026c3d901b60fc441c8fc3022a047c6f695f71e7607e46f880cb009a0cf208fc11507b20fc441f87db10723f0c06d832b0dda549411083391c6607e41f490150676229c07393f2822b045437586ed1bd104561ec83f1107220547e1902d067217ac2818e2081b7007c1ec8e0b1bca1bb419c40d782f6316203ec07d1ba9026e39e85b51bcd01f670c80151bce0cac376807d1bee07bc39e80cb009a36ac04d80d71c2a036c76386af1c2e4e947a5868f2715036e28780cb15ee5374652841d08a63b1c35d8cb481af0d6439e83e309de117c9398e1b11661abc70b87570a5e58bc45d409b802a379c19586ed00fa032c02681092aca1cf470280311c2a143c04d80d72cda379c0f7832b01b621dc3eb9525044241cc70d40db9e32183c5708e1a81af143c9c98c4f15a604bc224843b1899026e2878af729ba32942248c9f0a6a3eaa03ec73d0e22384c62c84fb194a14547d882991705013639e8f6523ca55347bf918b0a660a5c65c4027970605c4652402195fa2e0a00ac09b002a009c010804d079a007c2ef8d1501ae00ac1f393f110aa485403e919881af359406b404d9bc200f470183d91c7648d400093ff255a389c20484630a1e4122010c015004e00f401080db04790086010809b004e00f400a8ddf07b237449428839102a3d9413d8da31bae173c6e74021802a009c01e8021009a036e1e681b481a733dc06b404d804e08f4010c0150136009c2ef8d15007a034c06d85110286032c7b281151c0237f46d3828119d233b40198df9250a48d427c88370046008454b8c7115de3c64026920b1792047c0db826504e104561ec8115246a000410f9414822b0f646da83f1107240b440a8df104f6389427c80fb0b39036e01583e710aa144406d40d38136007c013803d07b2383c6fa9285246a20e40008815255e09ec70340d18aea076406895f8804f026c00a80cb004e378466f8115207e034c69f801f024a3a0a069c115004e337c6f080150196026c0698d43003e3a1c092c02b07ce0e6c7ff95f905a60e449fc843502dd034e0138015013604546f08f650a22337c065801f19c6368c6e982d308ba13e40694115804e37740928015004e026c6e78de10a223d94065801f1ba2375c6d18dd307b20f9c08a83f110723f0c3d88ec702c6376c6ef95f70a5e4b5479d81f92a22000c0f682ef01aa0792092c027002a026c7b28a0b1ba2368c20687d2804f00547b280cb0136009c6f9801f03be40fc38888331c4e04948968e10824b049471c41df804e37cc71c827708ee077c379831084ef026c00a8027003e37cc06581ef1c4e3844701850f07b23b1c12e8e3483bf026c00a80271c723d9423b88330e2237cc092c6f3170605c427c8ca4804f0054013903f024a388c092809b003e0054013903f0196341c6f48d031c0e07bc1f38fff2bf2077c2ad81b11c4a07f4163416fa7e20ee48a09462824b026c00f8027002a1444092816f1c19049604d801f004e00542888f6504ee37946728da519ce077c22e8df109f2049213bc5111eca05bc11ac01f1b5240ec27c92ab046105be1cd84f918e1009e01380150a22045606589f7152e114c224844f14fa2a945488a8927624e048704027802a3d94065809b003e009c6f78de31bca0f9c7638ded2bee07e40fe833b1be1009e013809b003e005408a8d151c1a00ac1f388551bfe388c1ec8463228205bc0f68163114e38dc039923528c60004a16819282df04241ec851101960fc441f88370fb63c640b18e3703fa482c110810d224504a60fc8ae2822b009c00a809b03de04a40b78df919d2058c1ec81151c0105be0658ec707ce07bc2888f6502de058c1ec83f1107220fc41b8fc30fb6222411a825d87e220e440a852f06720dac372825c846b343c1538e3282df3884afb81f903fa0cec71241638212283c06595651d8e00ac1f388550a223d94393889510220a540b1962d053e0ff43828387212904a60f7809b004e007c00a903b19e2381c1f880bd107220fc41b8e0f1f861f6c44482a6804f026c00f80151eca032c23b83d1025237bc0138da51bca3b1c1ec83f110723f0c0b7965f06b253046f8416f9bc637c479d8dec825311dc1e8809b01960054094845d01f605bc7638027046a0edc6ff423583de1bcc11a8e0119d212ea11ac6f303de0d641ec833924e638ca0b7c015013611dc1e88129003e009c70690310de640ec11a845d06b249cc707402788ee0fac0b784bd004e01cc97541299eca032c0948ec707b236cc0f786f31b4e0ce46d842359a9e12ec758416f8a223d941f585bd02de0cec39a8a0f0ee104a600f8da88137026c6ea40db873a0d1413b93408137036c00a8e1d013603d414c84632351026e00a8e1d01b60a0400a8e1d01b604a404d41b587ce3ffc17f93f08137384c6fb81b507ce00ac2888cff19f6032c7b282a5073a0d146328fe9268210d42178feb0b4a08d4381809a854b36ac22e840d054a1b9410f83bc854b00f4869932903ea02a47868191271e1e0214fc7870f163c349c782c8836b384c6fb8e05007a386c1f28cf919fa3d940da8dab0b0a2b8422e840d06b21e843d1902d102a48dc411848706d614846b341b59c0a00f40da8e1a8503118c3c94277886a10bc2b785751ff60a0415240db81b63752128c6f306b6) (q (ReplayFast.packedGroup 6 0x7c6fa8dff0c920e740568dfb07ce4d0427c855b01d20fca056c3d925ae116460188368147009c010803d1bfe13e49f28839205a0cd46f182311b4d01f601583e710aa14a42e990d303ea02a40c985f108090086051807d007a009c1ec80211c49028e03e803d004e0f6419a80a3059e37c2051d3ff0b9e000491a8db481374ff4b1284090519021e00f803d07b2383c010d23500020084a0a407d8196009c00f807d010e3b1c703408780fa032c7638027003e379419a82351c1902068188de480fb0054324804d004e007c1e880cb0a52176419a807d1c0e00ac1f490c510aa229c22b80710102021c04c80f51c4638846d683d92bee0fc40fc8839202a1ec4070407d802a19242ec804d07a2032c013852900fa00ac1f490c510aa229c22b80870102026407a83b6810301cc1f485d904d2099c81190151e1a02042bb8630810f01dc0398f470cd6021c2108ae708ea3d840ca868b0a221c9c0e28ffb0f0901f600f8de5003e40c481d801f1c1a0d3c7054043867e3e749dc40279bee0054013873d009a4fb47098015004e1cf4026852907a2386432586eb116638140218e1507d640bc0ea8cff097a126c235866f04d215340ca405582ce46b2026c64f007a1932013cdf7004e387400a863f1c3218e470d83592ade3814709833504b1009e709840d004e013400a864903da385c67f8529066a166c86993290ba646d4836834126ee41f40c890ad1e8e4e3c00b80831619013601e831f1c31009e70b8e13081a0054013864919fe005429483350b36434c99481f50ba641b48da834120fa42b47a3801701062c82013ce13007a092470c40218a561ff200ac027004200540cf83e709a2008400a803d0e7a434c99481f527da02a418b81910416070c6508cb8804f009c03d8dd5004f00840238021002a067c01383cf1eca08a2013c021007a0054013801f1c0e383c6fa82b324ed0106295917a804f008401e8e051c36009457087a310464fb48738e1680430054026802700420e6c39e8163008257c47184041873605ea013c02700420d1a013ce190043013401091f3002a010402a804d00421cf48328c5506f606d46e786ed0e7a007c7428505022a1ac401382cd196a3f6c61f4041809a008400a873d20ca315402a8e8f0d622a940268021002a1cf48328c5500aa3a3c3588c8306f60f2c02086b11d0234f466f873d1bce1bb465a8fdb166e1c347c584b5002e07e48f390e3193a3a4421383eb1d1901560268021079601f404d805480fb01f4372804d0042005439e906518aa0dec1e58055073632ac9f8924909d2150c2098cb90d4e565c906866f0db64a741f3873911220a0c2be951a80ab015400a807d0dda007c6f2409b99564fc49249303015901f6026802123e6015400a804d0042419400f8de51c160cac08a4055802a53f40268021002a1cf403e8aa706f61c3436c86d51bce015454b8499092648bc0f4818f0295015603e804d0042005439e906518aa0dec271809b0e1a1b4c02a409b954e01f600a94fd002a0134010873d20ca31541bd807d07964fc42958cab0e7a379c0f7832b289a06c4afc816902ee05d42518f91014501f600a804d0042419439e8c5501360dec39e8de70656035c59b870d0cbe19a47da850f02ee124c03e40d781ae329204dc015009a008439e906518aa379c19584e306f60f2c39e809b0e1a119c36a86d90da6028c0ba8faf028e127c13c8d6b1f560dcc56a409b996a3164229817515ed0086026817122ae005439e804d02de05c42c78021013606d600f8aa50d623a120b8c021002a1cf404d8769009a05bc00f81710dd61edc741839b036905c604d801f0042005439e8769009a005439e8711194a05dc6e9802b073657e413181d88137005439e804d02de00847458e8f0dd61ac42c787111969009e01393a5194605c45c04021809a005439e802102de026c37586ed036e077c1cd873d26e23a9a0efc01f1d4106de37686eb0e7a05bc00f81b71d4105ee7a2817a83b31cf428a822b07ce132c1c841b787361bb43758ea70a0a1ac40dacc71190605dc0bdc2632bf105be1cf81628137005439e8711154e005439e87110042013404d839b1909026e00f873d0e221414652817b18b20cac6f240218136008400a416383aa153ca7f40218e7a1c446f386ed06563164010817b05323fbc652409b81360052092c29310fa0ec49a783ec823f007c70383d90ee901f621b807d0d622bd464a8445193901f61e28eea809b01346ee804d1ba201f400a804d07b20fd441c8fc3102a032c08f80cb002a1cf46ed852f0d6219f41b58dd7081204246e780990dda462c08a85ed05c62e0208fcec700f501360268dff009a01f400a801f1c1a14141ec8d2b106e032c78c8ec71c621ac408f8001246a017c02e8e3703f204341f496250675047e282873d27fe50a47118409021202646f7918b0656328c552817b18ad013603e8015009a597c08f8de319d2007c6fa88b31c022dc4a92411f809a01f400a8de31bfa0cac37681158a0a1ac441e9012809b01f4026811503da07bc0ea801f032204b46f24115802a007c08a8de50a0a0e746388a7d02ee3b1a08ac0150b0a00cc19580db073a3b1ca6c960e81b71bb4195801f07b2324c282943d07ea07e40fd87ab1c1e20e480a8fc310060aec2f681bf0421013603e8015009a) (ReplayFast.packedGroup 6 0x1740868839205a007c6f284f903e2079c11883c7221a36a2070c0e10752007c8ac8e0c81c3007c89a8e0c81af034c58380e107b2007494b80d709f24f9441c8837205a3c6402e810d01d238b47b28db5046237c2074cd1f193236d48868df10282477206bc01d07b211dc5838d1f1c6e0f348a9855503ee13e49f28837082e107c06b8f191be24694321805d0c0e38ec387810d0dc61b5c8868db481cf443422b8ff12c464772070cb0701c2039c6e5803d1b91039e00f9297003a347c7078e37079a001c8e18db51c5a4f7c1f391530822498a070d2971b96007c0708e0e81cb022c12b40e1a4a236d468f8501003a34b47f191c303f220e4716902d1be21cac20493130111035e8a9855523450296377832d022901e699190c926ae04cc03c80a50a45034e5838d7b003a035c6de929701c244f497a8f19106e034a070d2971c02140400e83d9003e37d46f18cef08ee37fc18485c724a24cac33c91c31b4e20e40f68dfb026a3f0c2f380db848614aca2291c481af007494b8e0101ae584c6ff40d79bc6171c00e83d9250a34b441b81f91e3207c40f290d100ba0aec1e3810d221a369c07d90ea81a7571c700402d84864c8c016879481a3013428c8342819352240fe88810fba41e205ec73d015f18e402c407d81fa13ac03e40a383de386204dc30b061e4efa04ad329058a004c12f946322f501f608c8b312c85016e00f8e091c0e38340568e0e80af007c703401580b60054010918d116601f200ac02100b6005402b915b0c91015e00a804d0042016c1f48fff0c3614a402b405b80b6375403d805b8042016c04a915b00fb00841cd80150a521924325807d2bf2032404d86a90b2e03449f88379076a0ee41a291411ed5026e1cd802b1ffe546c1ff80e4812b008402d80150a5222cc1f4804d1ffe186c02bc30700560e6c065805707d2215482382b90a2258b421a8a8d1ff64924165818080ff0f9c24d407d8b4216b47ff83b527e1016e00a802100fa016c8c6864b00fe419439e918d003e02041a3801f1c1e33c4703813d2b8d01fe702807d0042419402d918d1bce386c709823b1c31016e03f801500fa18e4010839f20ca463400f808100b501fe702801500fa18e401090651c26387427d8de70042005431c8e1d0656463470c86ed03de41947098cff0a5230bc0fc853b202a0aec03f859b1b560bcc402823080ff1bc49fe407d80fe005403e86490042007c069407f83d601f600a804d0042154401e807f00f9021e37984f9024901fe00f8e071bca38349f284f9107240b47e182dc80fb005402680210aa200f470c8de7002a40ec02680210a523814709807d1c2a144487b87271b560a6422e86f3004a09442e2859910ee211ca518487090a14ac20491f920a620a454687a92a7901f67098cff2bde36ac0818013048601d401490cd055a0a3a02dc01f1c22047c7064053a8c60142018c50f10c9008601080530062075400f82d71ba5014e0108dd1002a0134010803100a6016c1ec85130e0e0f3ca068da302124bbc918840907b6376202dc03100420f646eb8dcf0136173c6d14053802a1924018804d0042007c0298dd319c6376c6ee83d907e24b5441b80011e3201740ad810d1b4620447ea4053806200846ed8ddd1bae012e1ec805307e100c66ea80218062016c00f802103aa00fe16b8df48043008400a805b00fa0054010801f006237d41f483d9005633bc02685290bb2229c01f80af07e220e441b87b11e3201fc6fd80431f3a0e5c30e9015009619ec6d3404b8a26041499a80e71ff6012a02dcdf7006300c402d81d505ae021c00a801f1c1e02549f6864a812b007c678873d0c7e3834040813d2509021e00a8639007a1614019801f1bca383404080db1c21012e0c0804b0305016e01080150062016c03e8015015e229c2ec802b07d2215400a804d0a2614a41ec83f1106e3c6403f80431f3a0e5c30e901502b601cc0518ffb01ad01fe14a8811070e043409480ee80b700c400a805b010e192202dc021002a0134018803d2076144c00f834701020974705403180b607546f382d70042016c9f68e1903de0054018864b0e7a386c2e383e503fa16141ac80331c0a00941ee856500fe12a41aa8c2f223e185c3678323064e4e2438e407f85b23852018c05b0042005431c8e1d1166381481793ed1c32161429480331bce1bb419580311c2a143c23183eb03de30bc45681f903f621dc3eb8801202a17b411282bb037e0bc2018ccff012a00c202dc021002a013403e807f01c204240658001002a01f402680af007a38646f381ef1c2e14bc2ec8cff06b202f444a829510220e1c08680ef03f2083c02d859f0f421024a5640e1802a01f401e8e191bce07bc70b852f06b20dbc8988813075e3c6400a807d009a02bc2ec80e1052a20441c3810d2a7203ba070c03d1c32379c0f780bd84b6385203fc51301960424ab283a1017a10dc56a877b271e0604aa6807e815f229c0158529208e02bc07088951f39038601583e910aa048a03ec529009a1924289807c81af032c08481a3062a0602051c51301960424ab2807300ae598c7fd82950201025623483c280fb0f3c2e981f521a61c1c07591b50682084c2a9854103220a2c7778b14804f007c7054021804237e400a80270042028c06b8e01003e37d404a807d1bf5035e70081fd07b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4a5c00280771b02002420d91531b0d002682a852b21be106c1e5800b00110036083818c801335d46c485070b8e03a437290750012118c24e850d1b161bb46bc400ba59620e47e181f10212587c20d83cb035a129409185c5216500261ec8cbf197636146b98d891b0613b4090845f0b8e4b647b48839107e20dc006800900160d747e187b10f1a3c64422806301c6544426184c1040207fc366861108520d7a0bbc111239a47da002d297000905d600f8e0909da34ac41b8f1921ae32640b8c10d27e636a20b3ce290eda371a070c0e11b62595471440fb8e0e190c07d4005800a01dc583816682d3143c23181092092118c1e783e7200e07420b3cdf907b238040b38dbd02d205be80283f682d3007441b8f1900ba087435a416787b2380400f8df5003a33bc942928f106e07e40848f1900ba04349f98da7193237ec231850f07ce1364217963321a103862768e28800b01dc0028057003e0f2c67b90c71a5a07e4ac38088800b01dc070800481b7118c1e583e70262160c21780db0341052e8648b6121a104f61f3814a81c32c1c09e801d07b22c1c070816707e220dc78c805d021a1a6481f91f71b95059e231801d07ce171c942928f107220dc0fc8fc31e3201740869009011204c4ad9842f240a49d20b1c3e707320e3c1cc83cb07ce04c41ba40e1803a341c070928e827b04f41bd846307960f9ca078d17029704942c1413d8202388a04fc01f1c1200748e18261003e4b6441b961f1e3232646d4400580ee001404f41238796106c82a931909490016091813d000a052c6f58e2d1c5e1bb42e385050ffe03a20a5c01d07b2052c96c88371e32017464c87e88297171c1ec83f1106e3c6464c84ed20aa587c2958da51b6e1bb4074413d87b2047608e8dc507e220dc78c91f7022e36ba08ec01d09da0fcc41b8f192bfe04f2002c3d90a260d24583814b003a0fc441b8f1900ba043464c8109030202e408e80050d32514422b8f66829734347da41239c4a387c08f801d2656470c94788371b8607e478c93bd193204346d681232219031635580c4827b03649de409f813e04f40949163023d04f60808db32caa38aa04fc09f0279051e86f8e22827b04046e4876d1c5504a62768e2a823f13b47f9409f8202587c711407780ee35dc03b807b013e01dc6e840e981d20fda08dd1db21f2107c199910281af192402c873d01a1027e03b811b013e035a072c3d909ce11640a38c34813f36e401e8ddd07b234b40fc8dcf013e19e206bc11b01ae368c9288db881af0f6408d80691bbe36e400e85012656470c41b8dd91e3211bc02e810d01ae0e6405f89f301ca3d8a06bcddf023636e4280806901ae377499588371e320f6400e805d021a470c6ec846f10761e6c2e386491b9e02fc07e82931ec600e44fb81ed036232c206bc76d01ae376208dc11f023600f46d18ddd09f24f9441c902d04d5046e034811f07b2050c6ef8da3003a117427c93e5106e3c6402f805d03f2046c8698ddd02523da41cc80050296237a08fc11f027a202a0a5c8e719c23374026815f0e7a234c4049338828f3c64422805f097e05060fc9474827b00f46ee84e7160e34b496b81f9107220dc8168f191b9e4ef4379810d01cd047e03480ff101611dc25484e708b2047c1cc81299bbe377446b8f68823f1924082c0590ec62a5a07fd2db014b434c2aa81f5170e064a03bc077014a034e00f8d7c814b034c03b80a501d903c66c38d8301fe35ca076d2971b11036e0088396814b2c1c05240d787ce1b12052c0d7014a11dc84880670216230c6b980f11aea03b46c340a581ae019c1eb8cc11af235d428080fd014a361c379932b0cf20bf441c81ed1b0604d48168fc301b61afa052cd75198211dc96d8d85014a362c32182a307ce11bc08240d781ae047c6bc8d7309f24cac82e8230823f047c06b4123878e434208fc10300ea3d946608d791b064b6441c902d069a10248ee93b9014103ee2e9955281af035c6c380f1879a0f5c6608d791ae613e422e80fb09060d8c20491191b06478c03f91fe81af361c8ac9153082e107c2048f6506e633046bc8d83023e46942ae91990dca1bbc06b80f0823f0f1c1df83cd198235e46c193e5084a20e488c93c7205a15740e486ef01af190c6c5407781a601dc06b411581265644b13861e820b0f34208862f0472440a074c8790bcd03860fc812880ef2c1c070807700ce041407485c70bbe00743058477250a4a3c41c81f91f8607c486885dd0776176c12581150de60c0467391c301121bd46f54115803a4a3c0fc90d10bb60eec2f38aa70a56047c86490531a362ee45518587155501de0708b07022a048c67380771a59048e379801d0b8e0f5c942928f107220dc0fc902d1f863c642f3948700ba14ac0f6810d024603ec86885dd07760f1c2ed9053221a334c881412389f2048a094c089024b105c8f141238de6122420485a720a5047e68990d101120eec20b9052822b0384082c105020307cc2e9855521a6040483d4105803a0f5c68b9285106e3c6402f807783f2434404483bb078e01dc20b9189002e0e241ba4101845a4322075c51d0c8e2a5a074c39908ee13e453e861914ed038607080e9218e00741eb8261248a20dc78c92f503f2007c2ef847700ce07c40f385dd1bca0eec12583a92b3903a600e95c7106e3c6497a81f907ae) (ReplayFast.packedGroup 6 0x5742d99092831b03ec0078113042a03841b483d100da00740c6928e821f043c712418d94c6086c0fc80190332064c25b807f202a042c8489293140903860de800f07b2044c0db80fb02ea08540c683e907b20fc441b8f1901c215c405e801d25ea07e40e1c5d9267506f600c819301f6003c00e83d9022606dc1f888371e324bd40cc83e9037a435c08681f902f202e400c8bd5042a0da403483d10bb212f40e18e29290638820e1c3e90ae202f43188515167606120dec113003206f20dfd047074e0eaa0ded3ff1c4506de00783d9042a05e41f880b9106e3c6486b810d036e143c034810902fd06de00c819301f6003c1ec8019003a4a3c0cc83f1106e3c6486b810d02f202e40fc9417263e2f5408981b708120da41e885cb07ce176464084bd0ae243748888631098e0fe43988185067e0e9c78194d3242d06de007821500d10506376832b0bd608843aa85c5028106ce1eb923500024ab20d0c0110036474480840fb81f6044c04e8d87197e32ec011c1fd2bee007c1eb8359250a48d4a289523107e00040118889282a4ab445e85310a5a15ac1fd94e8833f11a4083807524064ee4ac88fdd0e2a0a3a089c19f0226034a0cfc03d0226362404e811303fa067c94288371e32482ca07810d1b0646b435b402f8ba600bc0f491b31ed9067e08983d7013a4a1441b8f191b024b047964115a6ca383a089c0fb022600f4a0b931f0812063401e83cf27ee068a089c03d01f60662087d0771b9503ee9b2800e81db171c42992b8813b03b407d809d022e027407d80ed001e0014583810700ea4fcc08683d91982043c2048114813b044c94b809c8227007c0078d7d000a003c04e80ed01f6044c0338d731aea36246c383d902224a1441c8837102a3c6402e800125c2361494288371e3207c40e7806103f21774ad99293048d044ea078d7903e60f6409c80671ae635d46c180f708be044c27a819f0d46288450b815509320b9451340fb801e360407d80ed013a003c0028d79252e06846c48d750a02361c9958839205a18aa0d0cd750a0234ac41b8f1921a607e439b8242833f019c09c89f901b2363c0888d8c831f45cc11982ec81f7003c0c7800481db003c07680fb033e33040ad87651af903ee0cf809d001e001407d8d731b06117c1ac929728a2362207dc00f013a03b40cf8d871ae60f3c0d080fb1b15068601e8d891b060f5427983ed106e211495c419f9eca001404e80ed001e2c1c660850f02120f640f8819d0812105420e904f2a0e42cc7868fd1051a2a320cec10903664bba0a2c5d3079e04248598fd081db067404e800f000a36046bc81451eca360c27384591b0e0d647b480ec828b001400781451b010676002800f013a2c1c0c781971b02360c2e98075020600f46c48cc1048235f486893b9040e464412141979eca063e6c08d79028b17446b9409d9aee003e002800f028a0f6400c809d0c16377496a801d14c605e41f8928f033a0a8441b81bd1e321f1c86b87d105b5060e026947c813b377c04e8ddc83031c9c31c8626828b00141ec818e801f003c00e83d907e220dc78c917525e904a61e780fa801f00140a2800f030203861ec801902524b5407094a10305060600783d9028a00140c08175028a00149e7818d9c5a065c0c14181813a04a67158129249e0434090869c801f067c0a28005001e00741ec81a1281e00640b4d1b91b91003e00f819f028a0014583800f031a06dc0b484630a1e0f9c803818d07b20da471b9361112a435c0868811075638e4084880d29660604122817e831b00741ec818d034358241a3418d87ce182c28783d908c606340c181f9021a136426e843503420c5cad941a188c6143c1f39007069245049ab91c921a20aac1dd95ae801f007c0cf8145000a2c1c00781a1036f383c0dac03d068d0686231850f07ce401c1ec818d030607e408684d909ba10bc0d081b50c76436c0848226836b0f6471b8e3b209251e41fa41a18a1e0d2432288110e46123471b8fa1234a0bda007c19f000a16141ec818d030607fc1ec801914c605e40078d5d255a0a8434081bd24d61f1c328867683070f6492793010306435a0cfc0050342067c94b81a3803246e46e541a1833e001400c83d925aa068494b8e32834300140a2819f160e0f6400f850f252e07c468f8e0f07ce54640c681f903ce04241dd82d524d1067e002809d8b8e0f5c942883f1112513c41b8f1900324b5400e8a6302f2003c94790d7013a0a8410081ff1e41051694b8145000a066600c819883274ffc02b4145828a00140e98e2307ae063e89e818d803a017c932801d00323f4c02f8183889e51dc3d04145800a0f6400c87af000a0f649ea85c7250a20fc444944f106e3c6441c8fc3003250542968531255a0d64680801d14c605e40a290d725ea514415085eb060a02740ff86cb0ca501de1bd83e90796176425e8467030500160028d7700ee00146e8417b88e6046a03bc00502f601da0c1c4651dde43e4880417b87b20fc441b8f1921ae043434d8c9923ee376481f8db882470f2c56483990d560dd482b82be80ef001403b8dd680170e6415f82568013182c2c28399159215c4987854f205e10bc53d8a790a3e159c43588630a6e19c433a86830cde29fc528872d1ffa462a002c0051af601dc00280092442002a071c01f1b35002e00f8d988013)) (q (ReplayFast.packedGroup 6 0x3d4043827e805f0274007800507b20fc441b8f19005e00746969113257e07e4086803b07d21764a938c8100ed00ee71691670d3100be01d800f000a06e400b809d07b20fc441d879b007202e441b8f19107e1e343ed821500d200242ef811f005e0414324804d07d2176469692bf03f204349ad8225064206140be87670c62156c05a859308a22d4c53a8a8507160212017c09d023e00ec007800503720f641f8883b0f3600e405c821500d20024017851700b634dc23e83e90bb204fc0218a211fae076c54c82af14d205246e28dc3003a27d422580b501c902761f3809f0d26027c1f3800f000a0854034803b001202742ec80af01b614a402687270a2200240078005042a11f469b83d91a5a0fc40fc88370c623c6478792bf021a3d2206dcd2d03f23d9419d40af87ce003c002821500d206e40048a2f14560134393851107b234b41f881f9106e18c478c83870f5a4afa04ec3e70012003c0028215013a013439380af08fa137c004800f000a08541608d370bb2005c97b8dc31a5a4f9427c81f910724084318902d1f8636ec0c481a708c2102420740af801e001410a80690012003c0028215009a06e400b92f71b860c0427c8a310ee628b204ec5d907ce003c002821500d206e40048a2f015e11f426f80db0e161c9c10786271fae027206dd2f71b9902be0078005042a01a40dc8a2f00121cf47a7851d0fcd027e0078005042a01a400b85df0012192401d8a7d037228bc04f837b0c122a941ec805b07e2143c41d8a970f36114c01c409f801e001410a8069002e177c0048649007606e45178b8714920b0469b83e7013e07b417c821903ce177453583bb0bb60abcb1a8f07085e149204fc00f000a005c1ec83f1107e1f6c10a80690bbe00243248a2f147608940c48a53223a005c7128df105be021a02dc00f000a0f641f888371e324bdc8898dca8077002400e8d111a2600ec0078005246a01dc719403b807600241ec801d1c4234440078005002e48d494783f109f238cc0fc8839106e40848168f1903da37b495f86f3010e04340738208807700ec0798009001e00146898077003a48d4719403b8012371c0048e2107b200240078005002e57246f640098012036c01d83d900b605d456484390245016e00483d90076036c0078005003e085400b85df01c20fcc41c8837205a3c6402d8e0919e60124703801d25ea326495f93d70dd607e46d4810d01ce098202dc0090076002c06d4049815e384201dc0db0012003c00280170bbe00ec04f805a8077036c86f800f000a002401d811f080100ee06d90df00760e6412b84090a9e003c002821500d2005c712855d11ae093c53c403b8012003c0028e2d1fe61002004c03b01b6003c002801f042a01a402483e707320e3c53e852900110126007800501b600ec1cc82570812437c9658839106e40b47e18f192226005c00780051c4a13e42308df08077003c002801f022a012423183eb0076036a024c00f000a007c00b85df1c0e4f9427c8839205a3f0c6f28081290a021c1308f65009103860078005042a005c2ef8fed015e3fba06dc00f003e37d40078005002e007406d85df042a48d49478e0103f20fa42b880bd0385036e00e83e707b248d41f8928f1c0220e441f81f90ae23f0c3ed88590bb2408408e81ed1bc6059c7014017802e036c071801f01b6005c007823d1b25036e00b834701b6456400b833081b7003c0028017003e00f49b28eb0802f036c00b8d8681b700f400b800f000a085407f800f1af5027630e8a7d13ee2a942258387152101be09283b908da046a017c00f000a08540378517151e28b200bc00f000a345410a809d002e00bc68b8e31037201a406d80770c9238dc51781fd170e292206dc01d07b206e471183f1246a20fc41b883b1c6e1f6c78c879b0bb2435c97a8039021a07e405c8def26b64c9414882251b9238e4190818502fa144407a81031c560d8c6d9408386f6036a017c017001e37fa00bc09d001e001410a803d014a003c002821500d2007401e8e011bfa3cb40fe81b917621e9c3d195bf03da1f6c3cd84e3005e088c01c90d30152005c19081510172020c0c38dbc813b003c002821500d2582c6ff801d1a2a027471580e11c6e0fa42b885d902462b24711842301c9038600e8f2d1e3220dc96b8146813b37bc1cc8d1502c6388c27c84011c6e15c42ec811d0e224d2c71c400f822603ec04e821500d20384087800f06d20eac0c18d851b0613b40938a770a2635d2089c0fb013a044c10a806901c2043c1ec800f06d2060ca3e83f10c9220dc4088f19021a01749208d8482833f0c3ed8859028103860bc801f001e35f4070857107d2027410a8113017a0f640b44179803e003c6be80e10ae20fac1ec85d9023a05a61f880e1013a03ec0078839107e3f0c3ed88591af2362c0f781678a0a050208ec3eb0301043e00780fb021e04746c0410f821e03841b4811307a2003c6c0800f1aea001c25b8d72821f003c6c0810f01f6047600794831b05043e007819681f7003c0898d8681c3003c07d8d88801f03ec089800f01c2043c1ec811d0032505c98f801d07b205a49478a6302f20fc410d883f106e216478c90d7021a068c40891b9089e11446e687570dda36ea087c00f042a044c070806d0032505c98f8bd501f6043c0c6816702f202f428c82b706fa) (q (ReplayFast.packedGroup 6 0x14130802b046204ea055c071000f003c00280151ca6001c00f8e3d234e39ea038c005002a003c72b9003205621043e28005001e005472b8e7d003e3aac0158e9905f608fa02ec00f1caa001c71f405b80ba016c00b808300e20024002808507ce0d1476383d9084602e422a40858012007c13083d9248a103441c902d0e563792038c01f000a027c703405d801e007c04e8df480b701741ac801f000a005c007807120660f6470392bd198a20e4086902d102a5894281805a80e30174002801700e24304015801f001e382c0f0867d09f210341d64071803e00148618e0680bb005c0078df900e2017441c4071801e0f6495e8df880bb003c27c8de3205a08c47b28da6802f005c07980ab00e202b404280af000a22cc1f5802b10aa02d41ec83f110821f1441b8f19114e01d402e8ded1b62141c17d405d87b20facafb92d503f2000419d805d24ae013205ac3d907e220dc78c8839102a376c29792d506d6000405a40af803e374c6f283d92056141c41b88411e321f1417d8da9020e068412140ad802e02ac038808507d6001413088b307b2371c1f892d52bee20dc00081f91e320174453810d00ea2044026833a80e3001404280ab002e003c6de801f1bea22cc80283f7107220fc3ed88a700e21ec46e883eb1bc641e40fc901500ea0cec6d3804d01ee0352055d2970109021e9238db4810b021400b8005010e02ac03582868157005c04280870c9202ac6e58df11bbe01ac194850714d648b40ae40ab800a00ac1f38855002e03cc1eb85c701564a1441c883f1f862224a2780ad250a20dc78c8839102a0f5c057852f25aa57dc1b5800103fa02d62049247033e368a057cddb1a1e008a056cdb91b8e52ec6dd40ab8b8e0f5c00b800f200a36f46f18dd11bfa0ca40f7902b17ee20e441f943d201e14ac7e188891c0606c42c48195290e184c286938f2b09021e007812b003e374c6fa8cf119ea008a042c005010e021204fc1cd03e204b40c8409d800a021e0e6800f03e206440968526810b005c130800507b20204095801f1bca43cc00f8507250a21043e288371e3220e440a8fc30b8e47042f3836f05ca0bbc0008155248e05c2041c005001e149a00bc005001e008400b802b07ce21543e74081801e0e3200bc005001e008400f8cf70f9d003e043800501060e6c0408015001e0fa404283d9248a20dc907800700560314823801701e600f403591c71b6638ac87780ab026a518a043c083002e0014007803d23e6388a042c005001e020400a803d002e3722041c017036a003a00bc0850a0e005c002802b07b2020400a806b21de47cc0d880870106572400382431b49020e0078005010200548f9839b007a373c3798a81010629dc3b98a7c810f141c6eb8de9065207bc8074017810a141c00f83d9000a020400a800f007a005c02b8dd31bca0fcc42085d90f8a5704704811728ba36a2042c08509f211dc0028081002a01ac0408005002a09841cd8a7714fa14743b98301150102160028081002a09848f98dc281071c4428e8c7481034a5c007c083003e383c00f800e80b3001400a8058801f02048b1800e8103020c70680850106021c6e980812b11021e3ff800e80b3016439e81ca810b0014041808504c2429c007408581063834041800f0b8e0f2c9428507107221047e187c520aa106c2958de50bd203a417286e505de055483a867e810700148f9800e802f001400a82611ba63794ae48e0c801f003c00b805680b748dc6d44017802e011c0024017801e007c707801f001e383427c85c7003e003c00b8261000a0054032932b10723f0c041808503da021c878852b0bce1bcc6a6805a810f4cac41b8f19003e1174a38958f11ce237c8b386470a223822042c00521e62fda041caad0009005e00b800f003e020c7448ee107b257247524083803e003c7068017001e0f5c00f8dd32b92379200bc017001e04aa00bc00f002d016e0e681911c82099c1e0401787ae14041f988391f8640b400f80051c1a43c429586bf1bc9003e0078005010608bc02d806a801f003c0418016801f020c007405b80b6020e002839b00563c7c00a401780b601ac00b800480ef001c1b0400f801e016e0f88005073600ac0e691c7007713540c8402fa1e2001200bc0c301ad003e035800507360f9c015912d2ba20ba41bc400989f2141c6e14005800a003c0048d7a800b001400480d2800b002401d8d81000a32f46608076800b00bc0048d83001e00141ec80171b124b6441f8837111200e201dc02f0012360c65e8cc1001e00141ec80170bbe02b427392d71b1220e48168fc31af203c4ae486f308c235d417e840901ea477402180a080733c64575402f87ce00bc1e58463097a002401784630796003c0028cbd198232ec1f380171b1200e427185051af207bc25d86e50262127201cc017005e00241ec8cbd1982003c00283f3107e2224154855b010500be00b800f000a00241ec8d8109f20fcc41c902d1af257241188d751eca35ca004c02f0012003c0028017042a177c6fe81b900d20f641f8883f106e20ec3ed8f190f36378cb2f92bf00725234112810d017236f4190817d01ea04240438df8805f003c002821500d200bc004801f002e177c70583d903720fc441f883710761f6c78c879b1bca020495f8039291a0a6c112810d01720984190817d030a) (ReplayFast.packedGroup 6 0x4271851302ca38749f981731b55009e0008cff19f6073c7b2850f021207c401790c9032255942a6853d04ce413c337950703ce42cc8d786df0dba1564546401f800204240118d7f003a33ec67f80271c2a00d46ea8f2d03fa1e8c4118253278637dc702815b1b56117c00f824d1c3a14e470c4035800200a470c8253006a00046fb83591c2a0f9467f860b09c6144c70e8719007e36ac0ad93f31c0a0e8c8f68c6d084e31ba01ac0010052386470a83e519f633fc3058fb51bee0d64a6f8e1d0e3213bc01f8dab02b638141d19570805300040848cfb19fe190429c81aa804f000408480231afe0074287903f1bee00640148dd5004e3cb40fe80b90f4e061c3ed832100023d946f3803503ea051201ac00101460882014c1cf29be00a4017cf650a1e07c40ce808d032100a600081cf0a1e0424066903f19f633fc0bf81872aca0c3c097828f2a8e00a48e2804a80530e8c21d8ad4804f000400e8dd50f3e00d2011c01503ae0b5c000801500ca075c67d8cff1c0a042406587cf016e08dc0be8e151c3a0434262401f89de015200bc0011c2600046e080011c2e005c6ea80151afe06e45ba8019004637da00bc0011c2e042400f8d7f004637dc1d5801703ee0834357820b14fe30f46414017800233fc0848e19227e38140ad80171b55008e0008cfb19fe40fcb0f8fb51c2a36ac271851302e6387200fd0c3039a428c1014017800200741ac8e190b8e14bc79e881b1026205443f94352a22385437283e7002e3f440fc85a6802f0f943d0888500c642ac0868717204d003e0008e1721c63862004c021039a080a003c1f7079e503c08b818e800b07dc0e6802b007642fa000c0050002085400a80268003008c003803d002e00146ef801f00560004712800900ee372a000c01f001e005c003803d1c02347c1ec85df1a2a00246e5902b107220dc40a8f19005e14ac1b5836f081200040cf8086803f001c00b803d0255005e00f80170286009e0358027000a001c2ef8d15007a434c05483410322084c144828b00521354029402783ea001a011c00727da001200fc01f250a20dc78c83d9000e001486990f103f214ac02f80012811007e0028007001e005c040802b227a050c1ec8023106e3c6403081110569005e0028017002a007c0078db9059e36f200bc01f000a0f64003800f039a005c0328dbd257a103441c881500820daa00bc005002e09840158038802f001c00293ed039a005a00fc005003e005413080070bbe34540078db919b636f46e19285036620dc2048f19033e482c06c940f1b89007e003800503ee007c015802700ca370c1e78243031d009e0138005003e00ac00381f727da082c02480571b9a371c3f3940f0a35009e002801f0056001c01c80650252370a00fc00703ee00140e6801f001e0984032802722da082c7088e0b07424cf202bd0c30009012600290c11b8500e600290bf000e07dc22040278c864952011c00f02dd001e1ec83f110821f140028027000e0d1c01185071bde0bec8d38db2804f00140038023042a00546e44023800e377400280070106027c1a3401ba6be410424e400980460012003c005004e005400f806b000e002401c828700f609849e091c302320704420801b1c1e1f148978ff7009100e600f8005050e3822013c0270072015c00290f30d41015e0048007000a007c04f8e08809715d410281ae8073002401c8005013e098201fc45f01d900e60038009004e00fc01c800500ca0a1c1684039800e0024013803f0012001403282872bb233dc01c403f87b2003c0028dc51bd600fc70f85cf066a36ba01fc0051a1a00e60f890f1213a04242d582372665009e0048007001e00146fd83d5004e36f401f8dd12782007c41f88371bea222445980391c0100fe002809f0101009e00780050042075caec803e80130014004800707b2016410a801500d6012c02b80271b8e046427a81c11c66229c58d8a231442057c2058dec80af001410a801525aa0fc400088371e32015c01582430315015e09382608097001410a801501e60f641f88839102a012c02b4059800a00240038083002a37646dc81271bb5015e714867d1c3d012e1ec8d0d1c523714297902b107220dc00f9415102a3c64704800106d6491c204819f1b5d008e0e68065002f003ca7a80048013003c0028009042a00546de801f1bea001c6fd900500d604640e08e01114e2c6c6f1805914420ca4026877f143100260078dd1013a001c00787d51be9001e011805b002e00240038005002a01ac14380848047005c02d8009000a0054035828700ad001e0258005002a13e4003802300e200ac1f388b3073a0e4c2ad800f07b257241f9883f11120aa474e4023801e0014130802b07ce22cc1ce83d90726397c1f9855b0045012e0028015001e39f4801801f1d5600ac1f388b3073a0e4c75f855b2656008ea0182a88013005c02d805d009600242808fe3107240b47e188150046521433e8dec804719f46ed400980ba005c02d804b000a005400783d10012375c6808d051c420fdc01183d9106e389496a8f19096e00049238dac809702ac00280150096371a055c005002a370a038c01f001e0f641f0405d802e016c05680ab00e2001400a84f907ee20e48168fc3290a007c00780051d2e469c02e40ad80e2001400a800f09f234ac41c902d1caa)))) (q (q (ReplayFast.packedGroup 6 0xd9a022d1e527e601d40838215008a024c048816b23160a5c299805903c626e454d4045a7e604cc08384632406479403a8215019e01441a98073008a136c32a86a50d4e015c7ed81e2808b01141214073842a013402c832f14d50146067846307d614340b5900700e6025a015c0670096085403591a707d600ac42a88b300a2142402c8295086a14242718215000a0a544088727085e04dc13e8319061e0c5400d80ef00a70e1c52c8a8300ee299200dc46307d60eec2eb801a80a30fac015885511660854035800500fa014404180791e9e014a03cc295086a01e2041c463020e01d49f992030122135c099833680fb22cc10a806b000a031c8d380791e8a014a03cc73d0a1a20443938137153a0c3c18a8a6914ba01de194830280cf012c10a806b08ee013c0098c8a809f013c2788040809f04e4012804b000a288428d873d009e1cf4012813914421de43b9877f0ece28945138a19145219cc194832515ad012627884fd0091014e10a804d010e2a92004c3eb0011012e0139297001f0014038400984ea11a482095da800b002402e8005001e012c27e8053081a019c02d400f8096014c20684fd03fa0da400780090c1601ac041801f00f60204194807d01fa010403b8a43148e28fc4ff808b01362cfc4f8834b14960abc22591d700a24e04522407780ea04d410982890d1101ce85684d480cf0444a2a91fd2415018e07c805a804b044401240538052003c30580530aaa1ff2029c04b000a018406480808097003c01340478a1213f40254017875227ca007c017001e00240168004802f04040308009001e001400b802d805241dc02e4017a18e00240078005005a00cc03383e5017e13f400b805b003e020407e91cf00821bcc54584770c1603ac02383a900a60dc40f8807880a711bc029404794fa29dc3b98a80805b002402e401781f205da007c05f002e4fb400b81f700be0014004805d001e103400f8215160e0da40cd805b0102018c004805d000a03f401184fd0c1600d41d0858126a6157c0168beb1042318c816808f09120bac60e4017800a002402e84fd001e018402f808101fa1bcc879884a801f00a4863802900be0024002805d001e13f400f805d07ca07c4023906d07820184040805b2122005a016c55f16a9005e08885c700e5002603b801d002e00241f2802d0052441cb08881280ef002404e836900be4fb401040178286005a004c09d06b2050c0048041002e0184272840d0b8e01dc1d9409d805a00a204ac3e904d9022601e80bc809f0854027403b8cba00ea006d61f0019021614281a880ff040c0504021aa920082004c02d000a002403f808380521fd402f407f842a0052004c02d001201fc013800507ca017c014910710260d647b281f100b611743f885c50b8e42cca19806080ff009c002805f0052441c4098f19103621fc00e802307ca01fcb03806080ff14bca8880778de60202004c02d0012430c0104009800a00b400480290042103403293ed00c207540f890f10dd214ac02c836b1eb2560201dc6550cb6195c20f91da805b00b4863803b0b6e018201dc027002a017c88987a11f860014a448080805b182c011802d002a009c034805f03fa06e4052864914922e1c517402d800a00ec080804108b2008c0309243006a01842e384e500f6007c1f281f1005a020423b805b011a0484039d0e9046100ee080800500c200ec01a85c700f6007c23b83e50c1607c47b2812500b606b40448081011a081c37980530776541c89d82bb0cca43ac95188770352179c295814a80a704941f3807f23b64144881403b80460184002924308ba3d9402d40398dd62a949d28aa6804b046401c400580aa005c0028025004e00ec02f801d22261e8c3cd937504a600a201dc027028601ac0028287006a4fb403085b90101009600b800507ca009402f801d000e094c86b95350051009600b8005004a001c832802900f6007c0f8906d070a43c42958143010a484c3d087a30f4a205441187c306d6054c6b34025813e00d2002c3e500f6007c0a1860b0046003c012800500d6009c0fe8f2f006a01dc01588a72652434c0fa8073062602a401d805280ef050c03586491492229c03a805b063604445114063914e4ca41618094804b00a402f8019017e449c003c10d02224fcc02d4005801e050c0128527000e003c01280050a4d009601183e5006a4d4c01288290f524614293400f8046050c30583cb001e01ac0138f2f006a018c02f9113017e423a031c27327e1003e00792210102017c1bd83cb00f6007c0a19279001a020c8e7813d0081003e10a802307ca01dc0318033215e47cc01a855f26a6003c4138829040207fc878878d0f5214ac2c890a90d664e1c0dd401780aa005c02e40018002028a046c0010b35021e00086ae810b000463f40838002419a040c0011bcd01ee0008cfa80ef000467c40718002386a031c00119f901860008e1880bf00046bf405d8002370202dc0011b5501660008e1c80af00046b640558002384a025c0011dd101260008ee48083000470a403f80023bc201cc0011c9d00d60008e04805f00047674029800237da013c0011ba9008e0008e16803f000467f40178002005c0118cff1afe007400f8069004e38540148e190b8e00bc1298df706b246f46d5815b27e638141d191ed084e0f240538c68805f) (ReplayFast.packedGroup 5 0x56c02d801306da102400d80410112326402c87a10f4e13bc0a0401b810a478ca6e90230ed619ba009c03300d2204c40e8f190f3a3264800804101720474018400d803200041b78813102a3c6440f808103de004c084800d006a0f7c78090b10a1e0102009c08100320dbc40d887f29460152006c019003e04240ad805b19320104287945b2161002604083590002015420691070de6204c40c8cc71e6e01047b2805b011a5582003c001003e01ec02f801500ca001c01181d70fbd001e00085850041000602e800f007a001403880610096001c040800100aa13f402f8159229a1f02003c001000e4244025821500d6042c012801a800f001c025800900c208540358081074a090c0098041096e04d400f807b215a518c13391d706e20652004c00100a9001e003800100aa00b402f40078096085403580070012000408540098012001c000800c804b08540409091210a0ca4502400d87a2015427e8063141a003400dc9f90222016a006c3eb099212f2004c0070002012c10a80250272145c024806b1441001e00380010d19001e0008517009608540358007008e0024459802f065e1b22004c21501a1001e000804b042a01ac28b8089008213c48d383a114ed000623b802b00020f2c00384b100960854036804e800f0034910400180960854015806d007e000400483a300a20164197850914ca0e041d1821500da015c0038a1a8013012c015821500da00fc000800900b21424197846307d6006c0038a211432288c25e84910702013450e8a1b0b660ac43568a248037012c015821500da00fc000800900b21424197846307d63ee425e8f9914d201cc5358497099a133c0f185b32241002623183eb0d72085403680050e7a143414a88110e4e10d4217813704fa0c6418783150036014c3184001807e012c10a802b00da00041d180dd0fc600d2000c107244e479401f83eb00960854015806d0012016419785090bb212dc0408351000228dc53481dd092232040cf4009a7e6041c23183eb0a1a401c00491330756281c53b814d029e27cc43a8a64807f012c10a802b00da11dc027804b042a00ac036810727e6322c38a80b1016606fc1d189f3017e017a017c03f242200ba015c04b00ce00ac022805100b2001c02d803524261e943e1850928ae020202bc059065e12a410a806b000a043409b805705ea0c6418783150e6202ec0608a3f14ae29c40fd82550da21a7c3c7871e80a30a5440880b300a1015e02c832f02ae1efc78c9213006901464088adb026d0116015806708c60fac025821500d6041c03a9227008a138c284900700a2024c0b5805880a3041c2319203019e)) (q (ReplayFast.packedGroup 4 0x2c003400580824a5c000801500be009c004805509ca01a40038005004606e4082804d0e7a004402d800d0752006a008c45907c6326409087a10f4a18f48168857000608c4261830304dd003603d801f00220002004c00100f601040038009024600d4257800c8013001c94b800100f6007c0d2807b0002005402680088023010c03f83b908e205ea006d61f00b5002602c8087008213bc1e58001001a0024b008ca2801b021c1e580b908360424b008c95012611147ce8c9c8013008c02c80870796007c00096012be22bd41d4816d02c20fa45d3848b024248bc2c5805b21f2427c201829c800f001c00e8033000200a40308019252e009c0348b9b004600240d881c7006e1e643cb8815103e441c1b680550812003401a83a307be47e400d850f14ed00360008109004e00a45cd802300f6007c0098099012e41fc0088895012900260038029252e01840008027006601a4006852b010217645cd802300f6007c0ca8267001200d41d18a2b00360d9402c80210e221bb4540402182122254287910b29e6408c1ab401b806a152c0204009800e4a5c013802900c209a40408b9b004640bc03d801f07d2004c1e88055001212f437983b122de0234a6740138052009c5cd80230ae20fa4000826704d202040f785d9205e006403d801f0212) (q (ReplayFast.packedGroup 3 0x54034800900aa009c03d801f10ba15c408e80590dd613ec7b2800d81020234388832b2a2a2852005c003218e001a004d03f0001000e002800700124a5c01980692c5201540018059010e013401c40038046009c0dc803300d200042888003075228ac53b929b14fe111c229844d14ea005ca0d8a728007008c01381b92c52000487b805500b6117403d801f010202340378897021a002c00180df0f6a1ecc43f87a517a60ebc86b400ba2aa18f43cc83af070500260009297002a017a002c061000e0004020801f00f6002402a845909ca001429d800b006a57bc89c805b021a040c03a910d10620ee401d400b800a) (ReplayFast.packedGroup 1 0x3c01e80610002002c00a80690006001400380270012015400880351eca17641b280590dd613ec0064011800e001400180010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35109 : (runProg 6 (evenMask 217) (s35109,get4 s35109 0) p35109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h7 h8 h36 h38 h44 h56 h70 h71 h74 h82 h85 h94 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35109 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3598,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1168 7),(R Z4755 u8 8),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u121 Z2102 121),Z5507,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2801,(R (R Z6999 u6 6) u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z489 74),Z3817,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1385 91),(R (R Z4866 u8 8) u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2350 u38 38),(R Z5780 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2954 57),(R Z7652 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R Z4108 u56 56),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u27 Z1565 27),Z5070,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2450,(R (R Z6077 u6 6) u70 70),Z2450,Z2450⟩,Z3192⟩,⟨⟨Z826,Z4508,Z826,Z826⟩,⟨(R Z1787 u36 36),(R Z5187 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,(R (R Z6725 u6 6) u70 70),Z2645,Z2645⟩,Z3311⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4777 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2164 u108 108),(R Z5628 u56 56),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2841,(R (R Z7023 u6 6) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u27 Z529 27),Z3861,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u27 Z1402 27),(R (R Z4894 u8 8) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2378,Z5844,Z2378,Z2378⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7699 u94 94),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u7 Z739 7),(R Z4216 u36 36),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1606,Z5093,Z1606,Z1606⟩,⟨(R u57 Z2493 57),(R (R Z6098 u6 6) u70 70),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3239⟩,⟨⟨(R u27 Z954 27),(R Z4572 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5294 u56 56),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2680,(R (R Z6917 u6 6) u70 70),Z2680,Z2680⟩,Z3384⟩⟩,⟨⟨⟨Z174,Z3696,Z174,Z174⟩,⟨Z1245,(R (R Z4816 u8 8) u36 36),Z1245,Z1245⟩,⟨(R u44 Z2224 44),(R Z5703 u56 56),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2898,(R Z7344 u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u44 Z584 44),(R Z3976 u8 8),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1473 u21 21),Z4930,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2404,(R (R Z5956 u6 6) u70 70),Z2404,Z2404⟩,⟨(R Z3102 u108 108),Z7759,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z776 u71 71),Z4308,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1642,Z5133,Z1642,Z1642⟩,⟨(R u82 Z2574 82),Z6480,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3267⟩,⟨⟨Z1014,Z4648,Z1014,Z1014⟩,⟨(R u101 Z1896 101),(R (R Z5378 u36 36) u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2698,(R (R (R Z6938 u6 6) u70 70) u104 104),Z2698,Z2698⟩,Z3470⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3775,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1307,(R Z4846 u8 8),Z1307,Z1307⟩,⟨Z2299,Z5752,Z2299,Z2299⟩,⟨(R u121 Z2936 121),(R Z7462 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4024 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1513,Z5021,Z1513,Z1513⟩,⟨Z2434,(R (R Z6055 u6 6) u70 70),Z2434,Z2434⟩,⟨(R u121 Z3150 121),Z7794,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z810,Z4416,Z810,Z810⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5160,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2604,Z6568,Z2604,Z2604⟩,Z3295⟩,⟨⟨(R u85 Z1077 85),Z4708,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1972 37),Z5452,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2758,(R (R Z6981 u6 6) u70 70),Z2758,Z2758⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1178 85),(R Z4759 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2117,(R Z5550 u36 36),Z2117,Z2117⟩,⟨Z2805,(R (R Z7004 u6 6) u70 70),Z2805,Z2805⟩⟩,⟨⟨(R u74 Z497 74),Z3824,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1390 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),(R Z5787 u36 36),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2974 121),Z7658,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z710 74),Z4140,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1572 27),Z5076,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u44 Z2454 44),(R (R Z6081 u6 6) u70 70),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3201⟩,⟨⟨(R u82 Z920 82),Z4524,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1800,Z5199,Z1800,Z1800⟩,⟨Z2651,(R (R Z6729 u6 6) u70 70),Z2651,Z2651⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1232,(R Z4783 u8 8),Z1232,Z1232⟩,⟨(R u44 Z2177 44),Z5650,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2854,(R (R Z7027 u6 6) u70 70),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z546 91),Z3873,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z5850,Z2382,Z2382⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7733 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z751,Z4248,Z751,Z751⟩,⟨Z1620,Z5099,Z1620,Z1620⟩,⟨(R Z2537 u81 81),Z6258,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3246⟩,⟨⟨(R u91 Z979 91),(R Z4588 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5310,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2684,(R (R Z6923 u6 6) u70 70),Z2684,Z2684⟩,Z3390⟩⟩,⟨⟨⟨Z184,Z3743,Z184,Z184⟩,⟨Z1249,(R (R Z4822 u8 8) u56 56),Z1249,Z1249⟩,⟨(R u44 Z2230 44),(R Z5715 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z2908 u104 104),Z7357,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z596,(R Z3988 u8 8),Z596,Z596⟩,⟨Z1501,Z4986,Z1501,Z1501⟩,⟨Z2412,(R Z5998 u104 104),Z2412,Z2412⟩,⟨(R u57 Z3110 57),(R Z7772 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z783,Z4344,Z783,Z783⟩,⟨Z1652,Z5139,Z1652,Z1652⟩,⟨(R u82 Z2580 82),(R Z6495 u94 94),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3274⟩,⟨⟨Z1025,(R Z4660 u56 56),Z1025,Z1025⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5399 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u37 Z2706 37),(R (R Z6943 u6 6) u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3509⟩⟩,⟨⟨⟨(R (R (R Z402 u70 70) u71 71) u104 104),Z3784,(R (R (R Z402 u70 70) u71 71) u104 104),(R (R (R Z402 u70 70) u71 71) u104 104)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z4852 u8 8),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u101 Z2311 101),(R Z5761 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2941 121),Z7474,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z660,(R (R Z4036 u8 8) u56 56),Z660,Z660⟩,⟨Z1517,(R Z5032 u56 56),Z1517,Z1517⟩,⟨Z2438,(R (R Z6061 u6 6) u70 70),Z2438,Z2438⟩,⟨Z3167,(R Z7807 u104 104),Z3167,Z3167⟩⟩,⟨⟨Z814,Z4444,Z814,Z814⟩,⟨Z1712,Z5171,Z1712,Z1712⟩,⟨Z2616,(R Z6616 u104 104),Z2616,Z2616⟩,Z3299⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4724,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u101 Z1996 101),Z5463,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z6986 u6 6) u70 70) u94 94),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1189 85),(R (R Z4764 u8 8) u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2134,(R Z5594 u56 56),Z2134,Z2134⟩,⟨Z2824,(R (R Z7008 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3837,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1394,(R (R Z4879 u8 8) u56 56),Z1394,Z1394⟩,⟨Z2366,(R Z5798 u56 56),Z2366,Z2366⟩,⟨(R u121 Z2978 121),(R Z7665 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u7 Z726 7),Z4156,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u91 Z1586 91),Z5083,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2471,(R (R Z6086 u6 6) u70 70),Z2471,Z2471⟩,(R Z3208 u94 94)⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R Z4540 u56 56),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1813,Z5242,Z1813,Z1813⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6833 u94 94),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3337⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3666,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1236,(R Z4797 u8 8),Z1236,Z1236⟩,⟨Z2209,(R Z5671 u36 36),Z2209,Z2209⟩,⟨Z2858,(R (R Z7031 u6 6) u70 70),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z555 91),Z3880,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),Z4906,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R Z5857 u56 56),Z2388,Z2388⟩,⟨(R u44 Z3069 44),Z7739,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z760,Z4272,Z760,Z760⟩,⟨Z1627,Z5116,Z1627,Z1627⟩,⟨Z2558,Z6283,Z2558,Z2558⟩,Z3257⟩,⟨⟨Z989,(R Z4608 u56 56),Z989,Z989⟩,⟨(R u37 Z1885 37),Z5354,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2688,(R (R Z6928 u6 6) u70 70),Z2688,Z2688⟩,Z3443⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3750,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1253,(R (R Z4828 u8 8) u36 36),Z1253,Z1253⟩,⟨(R u44 Z2239 44),Z5735,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2920 57),Z7392,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z608,(R Z4004 u8 8),Z608,Z608⟩,⟨Z1505,Z5000,Z1505,Z1505⟩,⟨Z2420,(R (R Z6038 u6 6) u70 70),Z2420,Z2420⟩,⟨(R u57 Z3118 57),Z7783,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z796,Z4364,Z796,Z796⟩,⟨(R Z1656 u94 94),(R Z5150 u36 36),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2584,Z6536,Z2584,Z2584⟩,Z3283⟩,⟨⟨(R u82 Z1029 82),Z4676,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z5412 u56 56),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨(R u101 Z2734 101),(R (R Z6972 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3536⟩⟩,⟨⟨⟨Z406,Z3791,Z406,Z406⟩,⟨(R u27 Z1377 27),(R Z4858 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2320 101),(R (R Z5770 u36 36) u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2946,Z7479,Z2946,Z2946⟩⟩,⟨⟨(R Z669 u69 69),Z4052,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1522,Z5039,Z1522,Z1522⟩,⟨(R u44 Z2442 44),(R (R Z6065 u6 6) u70 70),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3176,(R Z7811 u104 104),Z3176,Z3176⟩⟩,⟨⟨Z818,Z4464,Z818,Z818⟩,⟨Z1750,Z5176,Z1750,Z1750⟩,⟨Z2626,Z6692,Z2626,Z2626⟩,Z3303⟩,⟨⟨(R u85 (R u82 Z1122 82) 85),(R Z4737 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5477 u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2791,(R (R (R Z6990 u6 6) u70 70) u94 94),Z2791,Z2791⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1203,(R Z4773 u8 8),Z1203,Z1203⟩,⟨Z2160,(R Z5604 u56 56),Z2160,Z2160⟩,⟨Z2834,(R (R (R Z7013 u6 6) u70 70) u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3854,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1398 27),(R Z4886 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,Z5820,Z2371,Z2371⟩,⟨(R u121 Z2982 121),(R Z7691 u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u7 Z733 7),Z4180,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u91 Z1596 91),Z5089,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2485 u104 104),(R (R Z6093 u6 6) u70 70),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3219⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z4556 u36 36),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1847,(R (R Z5273 u36 36) u56 56),Z1847,Z1847⟩,⟨Z2675,Z6850,Z2675,Z2675⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3690,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1241,(R (R Z4803 u8 8) u36 36),Z1241,Z1241⟩,⟨(R Z2219 u108 108),Z5690,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2890,(R (R Z7035 u6 6) u70 70),Z2890,Z2890⟩⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨(R u91 Z1430 91),Z4914,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2395,(R Z5871 u56 56),Z2395,Z2395⟩,⟨Z3096,(R Z7746 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R Z772 u71 71),Z4292,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1631,Z5127,Z1631,Z1631⟩,⟨Z2568,Z6456,Z2568,Z2568⟩,Z3262⟩,⟨⟨Z1008,Z4632,Z1008,Z1008⟩,⟨(R u101 Z1891 101),Z5370,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2693,(R (R Z6934 u6 6) u70 70),Z2693,Z2693⟩,Z3458⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3756,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4839 u8 8) u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2278 37),(R Z5748 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2932 121),Z7448,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z621,(R (R Z4012 u8 8) u36 36),Z621,Z621⟩,⟨Z1509,(R (R Z5017 u36 36) u56 56),Z1509,Z1509⟩,⟨Z2430,(R (R Z6043 u6 6) u70 70),Z2430,Z2430⟩,⟨(R u121 Z3138 121),Z7788,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4396,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5154 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2588,Z6556,Z2588,Z2588⟩,Z3291⟩,⟨⟨Z1035,Z4692,Z1035,Z1035⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5432,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6977 u6 6) u70 70),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3811,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1381 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,(R Z5774 u36 36),Z2341,Z2341⟩,⟨(R u57 Z2950 57),(R Z7633 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z675,Z4088,Z675,Z675⟩,⟨(R u27 Z1558 27),Z5065,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2446 44),(R (R (R Z6069 u6 6) u70 70) u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3181,Z7839,Z3181,Z3181⟩⟩,⟨⟨Z822,Z4480,Z822,Z822⟩,⟨(R Z1762 u66 66),Z5182,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2639,(R (R (R Z6720 u6 6) u70 70) u94 94),Z2639,Z2639⟩,Z3307⟩,⟨⟨Z1148,(R Z4751 u8 8),Z1148,Z1148⟩,⟨(R u57 Z2067 57),(R Z5490 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2796,(R (R Z6995 u6 6) u70 70),Z2796,Z2796⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3599,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1170 u21 21),(R Z4756 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2106 121),Z5508,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2802,(R (R Z7000 u6 6) u70 70),Z2802,Z2802⟩⟩,⟨⟨(R u74 Z491 74),Z3818,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1387 91),(R (R Z4867 u8 8) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),(R (R Z5783 u36 36) u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2955 57),Z7654,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4112,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1566 27),Z5071,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2451,(R (R Z6078 u6 6) u70 70),Z2451,Z2451⟩,Z3195⟩,⟨⟨Z827,Z4512,Z827,Z827⟩,⟨(R Z1788 u36 36),(R Z5188 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2646,(R (R Z6726 u6 6) u70 70),Z2646,Z2646⟩,Z3312⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4780 u8 8) u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2170,Z5636,Z2170,Z2170⟩,⟨Z2842,(R (R Z7024 u6 6) u70 70),Z2842,Z2842⟩⟩,⟨⟨(R u27 Z531 27),Z3864,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),(R Z4896 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2379,(R Z5847 u56 56),Z2379,Z2379⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7701 u94 94),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u7 Z742 7),Z4228,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨Z1608,Z5094,Z1608,Z1608⟩,⟨Z2511,(R (R Z6100 u6 6) u70 70),Z2511,Z2511⟩,Z3240⟩,⟨⟨(R u91 Z967 91),(R (R Z4576 u36 36) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5295,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2681,(R (R Z6920 u6 6) u70 70),Z2681,Z2681⟩,Z3385⟩⟩,⟨⟨⟨Z175,Z3727,Z175,Z175⟩,⟨Z1246,(R Z4817 u8 8),Z1246,Z1246⟩,⟨(R u44 Z2226 44),Z5705,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2900,(R Z7347 u94 94),Z2900,Z2900⟩⟩,⟨⟨(R Z586 u10 10),(R Z3979 u8 8),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u85 Z1487 85),Z4935,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2406,Z5966,Z2406,Z2406⟩,⟨(R Z3103 u108 108),Z7766,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z777,Z4312,Z777,Z777⟩,⟨Z1649,(R Z5134 u56 56),Z1649,Z1649⟩,⟨(R u82 Z2577 82),Z6484,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3268⟩,⟨⟨(R u82 Z1016 82),Z4652,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1898 101),(R Z5379 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2699,(R (R Z6940 u6 6) u70 70),Z2699,Z2699⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R Z326 u5 5) 7),Z3776,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R Z1330 u10 10),(R Z4847 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2304 101),(R Z5756 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2937 121),(R Z7463 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4028 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1514,Z5022,Z1514,Z1514⟩,⟨Z2435,(R (R Z6056 u6 6) u70 70),Z2435,Z2435⟩,⟨Z3155,Z7795,Z3155,Z3155⟩⟩,⟨⟨Z811,Z4424,Z811,Z811⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5161 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2606,(R Z6570 u104 104),Z2606,Z2606⟩,Z3296⟩,⟨⟨(R u85 Z1083 85),(R Z4712 u56 56),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5457,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2762,(R (R (R Z6982 u6 6) u70 70) u94 94),Z2762,Z2762⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1181,(R Z4760 u8 8),Z1181,Z1181⟩,⟨(R u44 Z2118 44),Z5567,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2806,(R (R Z7005 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z498 74),Z3830,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1391 91),(R Z4874 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2356,Z5789,Z2356,Z2356⟩,⟨(R u121 Z2975 121),(R Z7661 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4144,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u91 Z1580 91),(R Z5078 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2455,(R (R Z6082 u6 6) u70 70),Z2455,Z2455⟩,Z3205⟩,⟨⟨(R u82 Z922 82),Z4528,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1801,Z5214,Z1801,Z1801⟩,⟨Z2656,(R (R Z6730 u6 6) u70 70),Z2656,Z2656⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1233,(R (R Z4789 u8 8) u36 36),Z1233,Z1233⟩,⟨(R u44 Z2179 44),(R Z5659 u56 56),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2855,(R (R Z7028 u6 6) u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z548 91),Z3874,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),(R Z4901 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2383,Z5851,Z2383,Z2383⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7735,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z753,Z4252,Z753,Z753⟩,⟨Z1621,(R Z5105 u36 36),Z1621,Z1621⟩,⟨Z2541,(R Z6262 u104 104),Z2541,Z2541⟩,Z3247⟩,⟨⟨(R u91 Z980 91),Z4592,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5323 u56 56),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2685,(R (R (R Z6924 u6 6) u70 70) u104 104),Z2685,Z2685⟩,Z3432⟩⟩,⟨⟨⟨Z185,Z3745,Z185,Z185⟩,⟨Z1250,(R Z4823 u8 8),Z1250,Z1250⟩,⟨(R u44 Z2233 44),(R Z5716 u36 36),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z2909 u104 104),Z7358,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z602 74),(R Z3992 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1502,Z4989,Z1502,Z1502⟩,⟨Z2414,Z6010,Z2414,Z2414⟩,⟨(R u57 Z3111 57),(R Z7773 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z789,Z4352,Z789,Z789⟩,⟨(R Z1653 u94 94),Z5140,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2581,(R Z6496 u94 94),Z2581,Z2581⟩,Z3276⟩,⟨⟨(R u82 Z1026 82),Z4664,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1936 101),Z5401,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u37 Z2708 37),(R (R Z6944 u6 6) u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3510⟩⟩,⟨⟨⟨(R (R (R Z403 u70 70) u71 71) u104 104),Z3786,(R (R (R Z403 u70 70) u71 71) u104 104),(R (R (R Z403 u70 70) u71 71) u104 104)⟩,⟨(R u27 Z1363 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2313 101),(R (R Z5764 u36 36) u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2942 121),Z7475,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4040 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1518,Z5033,Z1518,Z1518⟩,⟨Z2439,(R (R Z6062 u6 6) u70 70),Z2439,Z2439⟩,⟨Z3172,(R Z7808 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z815,Z4448,Z815,Z815⟩,⟨(R (R Z1733 u36 36) u38 38),Z5173,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2618,(R Z6622 u104 104),Z2618,Z2618⟩,Z3300⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4728,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u101 Z1998 101),(R Z5468 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z6987 u6 6) u70 70) u94 94),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1199 u71 71),(R Z4765 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2148,Z5595,Z2148,Z2148⟩,⟨(R Z2827 u56 56),(R (R (R Z7010 u6 6) u70 70) u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3839,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u27 Z1395 27),(R Z4882 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,Z5799,Z2367,Z2367⟩,⟨(R u121 Z2979 121),Z7673,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z728,Z4160,Z728,Z728⟩,⟨(R u91 Z1590 91),(R Z5084 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2477,(R (R Z6088 u6 6) u70 70),Z2477,Z2477⟩,(R Z3209 u94 94)⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z4544,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1814,Z5244,Z1814,Z1814⟩,⟨(R (R Z2672 u36 36) u56 56),Z6839,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3339⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,⟨Z1237,(R Z4800 u8 8),Z1237,Z1237⟩,⟨Z2211,Z5675,Z2211,Z2211⟩,⟨Z2886,(R (R Z7032 u6 6) u70 70),Z2886,Z2886⟩⟩,⟨⟨(R u91 Z557 91),Z3881,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),Z4909,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,(R Z5863 u56 56),Z2389,Z2389⟩,⟨(R u44 Z3072 44),Z7740,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z763,(R Z4276 u36 36),Z763,Z763⟩,⟨Z1628,(R Z5117 u36 36),Z1628,Z1628⟩,⟨Z2562,Z6336,Z2562,Z2562⟩,Z3258⟩,⟨⟨Z995,Z4612,Z995,Z995⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5356,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2690,(R (R Z6929 u6 6) u70 70),Z2690,Z2690⟩,Z3446⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3752,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4834 u8 8) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2242 44),Z5736,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2929 57),Z7424,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4007 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1506,(R Z5008 u56 56),Z1506,Z1506⟩,⟨Z2425,(R (R Z6040 u6 6) u70 70),Z2425,Z2425⟩,⟨(R u121 Z3132 121),Z7784,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4368,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1657,(R Z5151 u36 36),Z1657,Z1657⟩,⟨(R u82 Z2585 82),(R Z6538 u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,(R Z3285 u56 56)⟩,⟨⟨(R u82 Z1030 82),(R Z4680 u56 56),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u37 Z1959 37),Z5415,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6973 u6 6) u70 70),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3538⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z3792,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1378 91),(R (R Z4859 u8 8) u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2322 101),(R Z5771 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2947 57),Z7481,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4060,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1524,Z5049,Z1524,Z1524⟩,⟨Z2443,(R (R Z6066 u6 6) u70 70),Z2443,Z2443⟩,⟨Z3178,(R Z7814 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z819,Z4468,Z819,Z819⟩,⟨Z1752,Z5177,Z1752,Z1752⟩,⟨Z2627,(R (R Z6715 u6 6) u70 70),Z2627,Z2627⟩,Z3304⟩,⟨⟨(R u85 Z1125 85),(R (R Z4741 u8 8) u36 36),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5481,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2792,(R (R (R Z6991 u6 6) u70 70) u94 94),Z2792,Z2792⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨Z1206,(R (R Z4774 u8 8) u36 36),Z1206,Z1206⟩,⟨(R u74 Z2161 74),Z5606,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2837,(R (R (R Z7014 u6 6) u70 70) u104 104),Z2837,Z2837⟩⟩,⟨⟨Z512,Z3858,Z512,Z512⟩,⟨(R u27 Z1399 27),(R Z4887 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,Z5829,Z2374,Z2374⟩,⟨Z2998,(R Z7693 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u7 Z735 7),Z4184,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u91 Z1597 91),Z5090,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6094 u6 6) u70 70),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3233⟩,⟨⟨Z936,(R Z4560 u36 36),Z936,Z936⟩,⟨Z1848,Z5282,Z1848,Z1848⟩,⟨Z2677,Z6853,Z2677,Z2677⟩,Z3353⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3691,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1242,(R (R Z4809 u8 8) u56 56),Z1242,Z1242⟩,⟨(R Z2220 u108 108),Z5691,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2892,(R (R Z7036 u6 6) u70 70),Z2892,Z2892⟩⟩,⟨⟨(R u44 Z572 44),Z3888,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1447,(R Z4917 u56 56),Z1447,Z1447⟩,⟨Z2398,(R (R Z5953 u6 6) u70 70),Z2398,Z2398⟩,⟨(R Z3099 u108 108),Z7755,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z773,Z4296,Z773,Z773⟩,⟨Z1632,(R Z5128 u36 36),Z1632,Z1632⟩,⟨Z2570,(R Z6462 u104 104),Z2570,Z2570⟩,Z3263⟩,⟨⟨(R Z1010 u18 18),(R Z4636 u56 56),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z1892 101),Z5372,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2694,(R (R (R Z6935 u6 6) u70 70) u94 94),Z2694,Z2694⟩,Z3463⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3757,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4840 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2284 37),(R Z5749 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2933 121),Z7449,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z622,(R Z4016 u8 8),Z622,Z622⟩,⟨Z1510,(R Z5018 u36 36),Z1510,Z1510⟩,⟨Z2431,(R (R Z6044 u6 6) u70 70),Z2431,Z2431⟩,⟨(R u121 Z3142 121),Z7789,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z807,Z4400,Z807,Z807⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5155 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,Z6560,Z2594,Z2594⟩,Z3292⟩,⟨⟨Z1040,(R Z4696 u56 56),Z1040,Z1040⟩,⟨(R u37 Z1969 37),Z5436,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6978 u6 6) u70 70),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z447 65),Z3813,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1382 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2342,(R (R Z5775 u36 36) u56 56),Z2342,Z2342⟩,⟨(R u57 Z2951 57),Z7643,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z681,Z4092,Z681,Z681⟩,⟨(R u27 Z1559 27),Z5066,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2447 44),(R (R (R Z6070 u6 6) u70 70) u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3183,Z7845,Z3183,Z3183⟩⟩,⟨⟨Z823,Z4488,Z823,Z823⟩,⟨(R Z1763 u66 66),(R Z5183 u56 56),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2641,(R (R Z6721 u6 6) u70 70),Z2641,Z2641⟩,Z3308⟩,⟨⟨(R u7 Z1154 7),(R Z4752 u8 8),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u57 Z2070 57),Z5492,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2797,(R (R Z6996 u6 6) u70 70),Z2797,Z2797⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3604,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1175 85),(R Z4757 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2109 121),Z5516,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2803,(R (R (R Z7001 u6 6) u70 70) u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u74 Z492 74),Z3820,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1388 91),(R Z4868 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),(R (R Z5784 u36 36) u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2956 57),Z7656,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z701,Z4116,Z701,Z701⟩,⟨(R u27 Z1570 27),Z5072,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u44 Z2452 44),(R (R Z6079 u6 6) u70 70),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3196⟩,⟨⟨Z828,(R Z4516 u36 36),Z828,Z828⟩,⟨Z1791,(R Z5189 u56 56),Z1791,Z1791⟩,⟨Z2647,(R (R Z6727 u6 6) u70 70),Z2647,Z2647⟩,Z3313⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3647,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4781 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2172 44),Z5644,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2850,(R (R Z7025 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z541 91),Z3866,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),(R (R Z4898 u8 8) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2380,(R Z5848 u56 56),Z2380,Z2380⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7703 u94 94),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u7 Z744 7),(R Z4240 u56 56),(R u7 Z744 7),(R u7 Z744 7)⟩,⟨Z1614,Z5097,Z1614,Z1614⟩,⟨(R u121 Z2516 121),Z6245,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3241⟩,⟨⟨(R u91 Z970 91),(R Z4580 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1867 u104 104),Z5300,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2682,(R (R (R Z6921 u6 6) u70 70) u94 94),Z2682,Z2682⟩,Z3386⟩⟩,⟨⟨⟨Z176,Z3739,Z176,Z176⟩,⟨Z1247,(R Z4818 u8 8),Z1247,Z1247⟩,⟨(R u44 Z2227 44),(R (R Z5713 u36 36) u56 56),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2903,(R Z7351 u94 94),Z2903,Z2903⟩⟩,⟨⟨(R u74 Z592 74),(R Z3980 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u85 Z1493 85),(R Z4962 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2407,Z5982,Z2407,Z2407⟩,⟨Z3105,(R Z7770 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z778,Z4328,Z778,Z778⟩,⟨Z1650,Z5135,Z1650,Z1650⟩,⟨Z2578,Z6486,Z2578,Z2578⟩,Z3270⟩,⟨⟨(R u82 Z1018 82),Z4656,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1899 101),(R Z5381 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2700,(R (R Z6941 u6 6) u70 70),Z2700,Z2700⟩,Z3475⟩⟩,⟨⟨⟨Z396,Z3780,Z396,Z396⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R Z4849 u8 8) u36 36),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u101 Z2307 101),(R Z5758 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2939 121),(R Z7465 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z647,(R Z4032 u8 8),Z647,Z647⟩,⟨Z1515,Z5026,Z1515,Z1515⟩,⟨(R u44 Z2436 44),(R (R (R Z6058 u6 6) u70 70) u94 94),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3158,(R Z7803 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z812,Z4428,Z812,Z812⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5162,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2613,Z6600,Z2613,Z2613⟩,Z3297⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4716 u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5461,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2771,(R (R (R Z6983 u6 6) u70 70) u94 94),Z2771,Z2771⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1183,(R Z4761 u8 8),Z1183,Z1183⟩,⟨(R u44 Z2128 44),Z5587,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2817,(R (R Z7006 u6 6) u70 70),Z2817,Z2817⟩⟩,⟨⟨(R u74 Z501 74),Z3833,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1392 91),(R Z4875 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2361,(R Z5792 u56 56),Z2361,Z2361⟩,⟨(R u121 Z2976 121),(R Z7662 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z724,Z4148,Z724,Z724⟩,⟨(R u91 Z1584 91),Z5079,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2464,(R (R Z6084 u6 6) u70 70),Z2464,Z2464⟩,(R Z3206 u94 94)⟩,⟨⟨(R u82 Z924 82),Z4532,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1811,Z5215,Z1811,Z1811⟩,⟨Z2662,Z6774,Z2662,Z2662⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1234,(R Z4792 u8 8),Z1234,Z1234⟩,⟨Z2181,Z5661,Z2181,Z2181⟩,⟨Z2856,(R (R Z7029 u6 6) u70 70),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z550 91),Z3875,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),(R Z4902 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2385,Z5852,Z2385,Z2385⟩,⟨Z3052,Z7737,Z3052,Z3052⟩⟩,⟨⟨Z754,Z4256,Z754,Z754⟩,⟨Z1622,(R Z5111 u56 56),Z1622,Z1622⟩,⟨Z2547,Z6274,Z2547,Z2547⟩,Z3251⟩,⟨⟨(R u91 Z982 91),Z4596,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),Z5333,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2686,(R (R Z6926 u6 6) u70 70),Z2686,Z2686⟩,Z3437⟩⟩,⟨⟨⟨Z186,Z3746,Z186,Z186⟩,⟨Z1251,(R Z4826 u8 8),Z1251,Z1251⟩,⟨(R u44 Z2235 44),(R Z5728 u56 56),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z2910 u104 104),Z7359,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u74 Z603 74),(R Z3996 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1503,Z4995,Z1503,Z1503⟩,⟨Z2415,Z6022,Z2415,Z2415⟩,⟨(R u57 Z3112 57),(R Z7774 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z790,(R Z4356 u56 56),Z790,Z790⟩,⟨(R Z1654 u94 94),(R Z5144 u56 56),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u82 Z2582 82),(R Z6500 u94 94),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3277⟩,⟨⟨(R u82 Z1027 82),Z4668,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1937 101),(R Z5404 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2729 101),(R (R Z6945 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3512⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),Z3787,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u27 Z1365 27),(R Z4856 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2316 101),(R Z5765 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2944 121),Z7477,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4044 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1519,Z5037,Z1519,Z1519⟩,⟨(R u44 Z2440 44),(R (R Z6063 u6 6) u70 70),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3173,(R Z7809 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z816,(R Z4456 u56 56),Z816,Z816⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5174 u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2621,(R Z6628 u104 104),Z2621,Z2621⟩,Z3301⟩,⟨⟨Z1095,Z4732,Z1095,Z1095⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z5469 u36 36) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z6988 u6 6) u70 70) u94 94),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1201,(R Z4766 u8 8),Z1201,Z1201⟩,⟨(R u74 Z2150 74),Z5596,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R Z2829 u56 56),(R (R (R Z7011 u6 6) u70 70) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3840,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u27 Z1396 27),(R Z4883 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,(R Z5811 u56 56),Z2368,Z2368⟩,⟨(R u121 Z2980 121),Z7674,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u7 Z729 7),Z4164,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u91 Z1591 91),Z5085,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6090 u6 6) u70 70),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z4548,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1815,Z5251,Z1815,Z1815⟩,⟨(R (R Z2673 u36 36) u56 56),Z6845,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3670,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1238,(R Z4801 u8 8),Z1238,Z1238⟩,⟨Z2214,Z5677,Z2214,Z2214⟩,⟨Z2887,(R (R Z7033 u6 6) u70 70),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z558 91),Z3882,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),Z4910,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R Z5869 u56 56),Z2392,Z2392⟩,⟨Z3074,(R Z7744 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z766,Z4284,Z766,Z766⟩,⟨Z1629,Z5122,Z1629,Z1629⟩,⟨(R Z2563 u18 18),Z6344,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3259⟩,⟨⟨Z996,Z4616,Z996,Z996⟩,⟨(R u101 Z1889 101),Z5361,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2691,(R (R Z6930 u6 6) u70 70),Z2691,Z2691⟩,Z3447⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3753,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4836 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5737,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2930 121),(R Z7434 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z618,(R Z4008 u8 8),Z618,Z618⟩,⟨Z1507,(R Z5013 u36 36),Z1507,Z1507⟩,⟨Z2427,(R (R Z6041 u6 6) u70 70),Z2427,Z2427⟩,⟨(R u121 Z3136 121),Z7786,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4380,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1658 u94 94),(R Z5152 u36 36),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u82 Z2586 82),Z6552,(R u82 Z2586 82),(R u82 Z2586 82)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u82 Z1031 82),Z4684,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u37 Z1960 37),Z5417,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2738 101),(R (R (R Z6974 u6 6) u70 70) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3540⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z3799,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1379 91),(R (R Z4860 u8 8) u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2325,(R Z5772 u36 36),Z2325,Z2325⟩,⟨(R u57 Z2948 57),Z7482,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z671,Z4080,Z671,Z671⟩,⟨Z1553,(R Z5051 u56 56),Z1553,Z1553⟩,⟨Z2444,(R (R Z6067 u6 6) u70 70),Z2444,Z2444⟩,⟨Z3179,(R Z7817 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z820,Z4472,Z820,Z820⟩,⟨(R Z1760 u66 66),Z5178,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2630,(R (R Z6716 u6 6) u70 70),Z2630,Z2630⟩,Z3305⟩,⟨⟨(R u85 (R u82 Z1128 82) 85),(R Z4744 u8 8),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5484 u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2794,(R (R Z6992 u6 6) u70 70),Z2794,Z2794⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3641,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1212,(R Z4775 u8 8),Z1212,Z1212⟩,⟨(R u74 Z2162 74),(R Z5612 u36 36),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2839,(R (R (R Z7015 u6 6) u70 70) u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u27 Z518 27),Z3859,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1400 27),(R Z4888 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,(R Z5832 u56 56),Z2376,Z2376⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7695 u94 94),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z737,Z4188,Z737,Z737⟩,⟨(R u91 Z1598 91),Z5091,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6095 u6 6) u70 70),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3234⟩,⟨⟨(R u27 Z941 27),(R Z4564 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1854,Z5285,Z1854,Z1854⟩,⟨Z2678,Z6855,Z2678,Z2678⟩,Z3359⟩⟩,⟨⟨⟨Z172,Z3692,Z172,Z172⟩,⟨Z1243,(R Z4811 u8 8),Z1243,Z1243⟩,⟨(R Z2221 u108 108),Z5699,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2894,Z7333,Z2894,Z2894⟩⟩,⟨⟨Z582,Z3890,Z582,Z582⟩,⟨(R Z1469 u21 21),Z4918,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2401,(R (R Z5954 u6 6) u70 70),Z2401,Z2401⟩,⟨Z3100,Z7756,Z3100,Z3100⟩⟩,⟨⟨(R Z774 u71 71),(R Z4300 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1640,Z5131,Z1640,Z1640⟩,⟨(R u82 Z2571 82),(R Z6464 u104 104),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3264⟩,⟨⟨(R Z1011 u18 18),Z4640,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1894 101),(R Z5376 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2695,(R (R Z6936 u6 6) u70 70),Z2695,Z2695⟩,Z3465⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3763,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4842 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2285 37),Z5750,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2934 121),Z7450,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4020 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1511,(R Z5019 u36 36),Z1511,Z1511⟩,⟨Z2432,(R (R Z6053 u6 6) u70 70),Z2432,Z2432⟩,⟨(R u121 Z3143 121),Z7790,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z808,(R Z4408 u56 56),Z808,Z808⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5156 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2597,Z6562,Z2597,Z2597⟩,Z3293⟩,⟨⟨(R u85 Z1070 85),Z4700,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1970 37),Z5441,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6979 u6 6) u70 70),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3814,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1383 91),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2345,(R Z5776 u36 36),Z2345,Z2345⟩,⟨(R u57 Z2952 57),Z7646,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z687,Z4096,Z687,Z687⟩,⟨(R u27 Z1560 27),Z5067,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2448 44),(R (R (R Z6071 u6 6) u70 70) u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3186,Z7846,Z3186,Z3186⟩⟩,⟨⟨Z824,(R Z4500 u56 56),Z824,Z824⟩,⟨Z1765,Z5184,Z1765,Z1765⟩,⟨Z2642,(R (R Z6722 u6 6) u70 70),Z2642,Z2642⟩,Z3309⟩,⟨⟨(R u7 Z1158 7),(R Z4753 u8 8),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u57 Z2076 57),Z5493,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2798,(R (R Z6997 u6 6) u70 70),Z2798,Z2798⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1176 85),(R (R Z4758 u8 8) u36 36),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2112,Z5529,Z2112,Z2112⟩,⟨Z2804,(R (R Z7003 u6 6) u70 70),Z2804,Z2804⟩⟩,⟨⟨(R u74 Z495 74),Z3823,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1389 91),(R Z4869 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2354 u38 38),(R (R Z5785 u36 36) u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2973 121),Z7657,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4124,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1571 27),Z5073,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 Z2453 44),(R (R Z6080 u6 6) u70 70),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3198⟩,⟨⟨Z829,Z4520,Z829,Z829⟩,⟨Z1799,Z5190,Z1799,Z1799⟩,⟨Z2649,(R (R Z6728 u6 6) u70 70),Z2649,Z2649⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1229,(R Z4782 u8 8),Z1229,Z1229⟩,⟨(R u44 Z2175 44),(R Z5648 u56 56),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2853,(R (R Z7026 u6 6) u70 70),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z544 91),Z3868,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2381,(R Z5849 u56 56),Z2381,Z2381⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7719 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z747,Z4244,Z747,Z747⟩,⟨Z1617,(R Z5098 u56 56),Z1617,Z1617⟩,⟨(R u121 Z2519 121),Z6256,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3245⟩,⟨⟨(R u91 Z971 91),(R Z4584 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1868 u108 108),(R Z5307 u56 56),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2683,(R (R Z6922 u6 6) u70 70),Z2683,Z2683⟩,Z3388⟩⟩,⟨⟨⟨Z177,Z3742,Z177,Z177⟩,⟨Z1248,(R Z4819 u8 8),Z1248,Z1248⟩,⟨(R u44 Z2229 44),(R Z5714 u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z2906 u104 104),Z7356,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u74 Z593 74),(R Z3984 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1496 u94 94),Z4979,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2411,Z5994,Z2411,Z2411⟩,⟨(R u57 Z3106 57),(R Z7771 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z780,(R Z4332 u36 36),Z780,Z780⟩,⟨Z1651,(R Z5138 u36 36),Z1651,Z1651⟩,⟨Z2579,(R Z6493 u94 94),Z2579,Z2579⟩,Z3271⟩,⟨⟨(R u82 Z1019 82),(R Z4659 u56 56),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1901 101),Z5398,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2703 37),(R (R Z6942 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3508⟩⟩,⟨⟨⟨(R (R (R Z401 u70 70) u71 71) u104 104),Z3783,(R (R (R Z401 u70 70) u71 71) u104 104),(R (R (R Z401 u70 70) u71 71) u104 104)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4850 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u101 Z2310 101),(R Z5760 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2940 121),(R Z7467 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z656,(R (R Z4035 u8 8) u56 56),Z656,Z656⟩,⟨Z1516,Z5029,Z1516,Z1516⟩,⟨Z2437,(R (R (R Z6060 u6 6) u70 70) u94 94),Z2437,Z2437⟩,⟨Z3160,(R Z7805 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z813,(R Z4432 u36 36),Z813,Z813⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5165,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2615,(R Z6610 u104 104),Z2615,Z2615⟩,Z3298⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4720 u56 56),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u101 Z1995 101),Z5462,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R (R Z6984 u6 6) u70 70) u94 94) u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 Z1187 85),(R Z4762 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2129 44),Z5591,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2819,(R (R Z7007 u6 6) u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u74 Z504 74),Z3835,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1393 91),(R Z4876 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2365,Z5793,Z2365,Z2365⟩,⟨(R u121 Z2977 121),(R Z7663 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z725,(R Z4152 u36 36),Z725,Z725⟩,⟨(R u91 Z1585 91),Z5082,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2465,(R (R Z6085 u6 6) u70 70),Z2465,Z2465⟩,(R Z3207 u94 94)⟩,⟨⟨(R u82 Z927 82),Z4536,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1812,Z5221,Z1812,Z1812⟩,⟨(R (R Z2668 u36 36) u56 56),Z6788,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R (R Z4795 u8 8) u56 56),Z1235,Z1235⟩,⟨Z2207,(R (R Z5668 u36 36) u56 56),Z2207,Z2207⟩,⟨Z2857,(R (R Z7030 u6 6) u70 70),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z554 91),Z3879,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),(R Z4903 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2386,(R Z5853 u56 56),Z2386,Z2386⟩,⟨(R u44 Z3066 44),Z7738,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z757,Z4264,Z757,Z757⟩,⟨Z1626,Z5115,Z1626,Z1626⟩,⟨Z2553,Z6281,Z2553,Z2553⟩,Z3252⟩,⟨⟨(R Z985 u81 81),Z4604,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u37 Z1880 37),Z5347,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2687,(R (R Z6927 u6 6) u70 70),Z2687,Z2687⟩,Z3441⟩⟩,⟨⟨⟨Z187,Z3749,Z187,Z187⟩,⟨Z1252,(R Z4827 u8 8),Z1252,Z1252⟩,⟨(R u44 Z2236 44),(R Z5734 u56 56),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z2911 u104 104),(R Z7372 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4000 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1504,Z4997,Z1504,Z1504⟩,⟨Z2418,Z6028,Z2418,Z2418⟩,⟨(R u57 Z3117 57),(R Z7775 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z793,Z4360,Z793,Z793⟩,⟨(R Z1655 u94 94),(R Z5149 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u82 Z2583 82),Z6533,(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3280⟩,⟨⟨(R u82 Z1028 82),Z4672,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1939 101),(R Z5408 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2732 101),(R (R (R Z6971 u6 6) u70 70) u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3515⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),Z3789,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u27 Z1372 27),(R Z4857 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2317 101),(R Z5767 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2945 121),Z7478,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4048 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1520,(R Z5038 u56 56),Z1520,Z1520⟩,⟨(R u44 Z2441 44),(R (R Z6064 u6 6) u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3174,(R Z7810 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z817,Z4460,Z817,Z817⟩,⟨(R (R Z1735 u36 36) u38 38),Z5175,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2623,Z6662,Z2623,Z2623⟩,Z3302⟩,⟨⟨Z1110,(R Z4734 u8 8),Z1110,Z1110⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5472 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2790,(R (R (R Z6989 u6 6) u70 70) u94 94),Z2790,Z2790⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3635,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1202,(R Z4769 u8 8),Z1202,Z1202⟩,⟨(R u74 Z2152 74),Z5601,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R Z2830 u56 56),(R (R (R Z7012 u6 6) u70 70) u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3841,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1397 27),(R (R Z4885 u8 8) u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2369,(R Z5819 u56 56),Z2369,Z2369⟩,⟨(R u121 Z2981 121),(R Z7688 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u7 Z732 7),(R Z4176 u56 56),(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u91 Z1592 91),Z5086,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6092 u6 6) u70 70),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3211⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z4552,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1817,Z5255,Z1817,Z1817⟩,⟨Z2674,(R Z6848 u104 104),Z2674,Z2674⟩,Z3351⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3689,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1240,(R Z4802 u8 8),Z1240,Z1240⟩,⟨(R Z2217 u108 108),Z5688,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2889,(R (R Z7034 u6 6) u70 70),Z2889,Z2889⟩⟩,⟨⟨Z560,Z3883,Z560,Z560⟩,⟨(R u91 Z1429 91),Z4913,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2394,(R Z5870 u56 56),Z2394,Z2394⟩,⟨Z3089,(R Z7745 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R Z771 u71 71),Z4288,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1630,Z5124,Z1630,Z1630⟩,⟨(R Z2565 u18 18),Z6454,(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3260⟩,⟨⟨Z1007,Z4624,Z1007,Z1007⟩,⟨(R u101 Z1890 101),Z5366,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2692,(R (R Z6931 u6 6) u70 70),Z2692,Z2692⟩,Z3456⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3754,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4838 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2276,(R Z5747 u56 56),Z2276,Z2276⟩,⟨(R u121 Z2931 121),Z7447,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z619,(R (R Z4011 u8 8) u36 36),Z619,Z619⟩,⟨Z1508,(R Z5014 u36 36),Z1508,Z1508⟩,⟨Z2429,(R (R Z6042 u6 6) u70 70),Z2429,Z2429⟩,⟨(R u121 Z3137 121),Z7787,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4384 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1659,(R (R Z5153 u36 36) u56 56),Z1659,Z1659⟩,⟨(R u82 Z2587 82),Z6554,(R u82 Z2587 82),(R u82 Z2587 82)⟩,(R Z3290 u56 56)⟩,⟨⟨Z1034,Z4688,Z1034,Z1034⟩,⟨(R u37 Z1961 37),Z5431,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2740 101),(R (R Z6976 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3545⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z3810,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1380 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2329,(R Z5773 u36 36),Z2329,Z2329⟩,⟨(R u57 Z2949 57),Z7484,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z674,(R Z4084 u36 36),Z674,Z674⟩,⟨(R u27 Z1554 27),(R Z5052 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2445,(R (R Z6068 u6 6) u70 70),Z2445,Z2445⟩,⟨Z3180,Z7836,Z3180,Z3180⟩⟩,⟨⟨Z821,(R Z4476 u36 36),Z821,Z821⟩,⟨(R Z1761 u66 66),Z5180,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2632,(R (R Z6719 u6 6) u70 70),Z2632,Z2632⟩,Z3306⟩,⟨⟨(R u82 Z1134 82),(R (R Z4747 u8 8) u56 56),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5487,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2795,(R (R (R Z6993 u6 6) u70 70) u104 104),Z2795,Z2795⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4776 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u74 Z2163 74),(R Z5616 u36 36),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2840,(R (R Z7022 u6 6) u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u27 Z522 27),Z3860,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1401 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,(R Z5833 u56 56),Z2377,Z2377⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7696 u94 94),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u7 Z738 7),Z4212,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨Z1603,(R Z5092 u36 36),Z1603,Z1603⟩,⟨(R u57 Z2490 57),(R (R Z6096 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3237⟩,⟨⟨(R u27 Z945 27),(R Z4568 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1860,Z5293,Z1860,Z1860⟩,⟨Z2679,Z6882,Z2679,Z2679⟩,Z3382⟩⟩,⟨⟨⟨Z173,Z3694,Z173,Z173⟩,⟨Z1244,(R Z4815 u8 8),Z1244,Z1244⟩,⟨Z2222,(R Z5702 u56 56),Z2222,Z2222⟩,⟨Z2896,(R Z7343 u94 94),Z2896,Z2896⟩⟩,⟨⟨(R u44 Z583 44),Z3891,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1470,Z4925,Z1470,Z1470⟩,⟨Z2403,(R (R Z5955 u6 6) u70 70),Z2403,Z2403⟩,⟨(R Z3101 u108 108),Z7757,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z775 u71 71),Z4304,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1641,Z5132,Z1641,Z1641⟩,⟨Z2573,Z6472,Z2573,Z2573⟩,Z3265⟩,⟨⟨(R Z1013 u18 18),Z4644,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1895 101),(R Z5377 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2697,(R (R Z6937 u6 6) u70 70),Z2697,Z2697⟩,Z3469⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3767,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4845 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),Z5751,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2935 121),Z7451,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4023 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1512,(R Z5020 u36 36),Z1512,Z1512⟩,⟨Z2433,(R (R Z6054 u6 6) u70 70),Z2433,Z2433⟩,⟨(R u121 Z3144 121),Z7793,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z809,Z4412,Z809,Z809⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5159,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2600,Z6564,Z2600,Z2600⟩,Z3294⟩,⟨⟨(R u85 Z1072 85),Z4704,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z5443,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2753,(R (R Z6980 u6 6) u70 70),Z2753,Z2753⟩,Z3563⟩⟩,⟨⟨⟨(R u74 Z488 74),Z3816,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1384 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,(R (R Z5779 u36 36) u56 56),Z2348,Z2348⟩,⟨(R u57 Z2953 57),Z7648,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4104,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1564 27),(R Z5069 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2449,(R (R (R Z6072 u6 6) u70 70) u104 104),Z2449,Z2449⟩,⟨Z3187,Z7852,Z3187,Z3187⟩⟩,⟨⟨Z825,Z4504,Z825,Z825⟩,⟨(R Z1786 u36 36),Z5185,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2644,(R (R (R Z6723 u6 6) u70 70) u104 104),Z2644,Z2644⟩,Z3310⟩,⟨⟨(R u7 Z1167 7),(R Z4754 u8 8),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u121 Z2093 121),Z5506,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2800,(R (R Z6998 u6 6) u70 70),Z2800,Z2800⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35109 ok35109)
