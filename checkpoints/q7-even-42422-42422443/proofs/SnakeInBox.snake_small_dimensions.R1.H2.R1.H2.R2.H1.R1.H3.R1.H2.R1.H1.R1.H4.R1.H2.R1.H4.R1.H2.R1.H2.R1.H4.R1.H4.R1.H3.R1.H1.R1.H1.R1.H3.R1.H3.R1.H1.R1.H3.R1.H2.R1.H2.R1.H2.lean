import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s21585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963886881576763476) (lf 57349) (lf 57349)) (node (lf 12953526441) (lf 122053777408008) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 140753327095916) (lf 6913040483) (lf 6913040483)) (lf 70926889525345)) (node (node (lf 1253401) (lf 6862963500321660567580) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 939622408) (lf 4228341791) (lf 4228341791)) (node (lf 13282196226605860044840) (lf 8707863122861712195676) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3522869)) (node (node (lf 125906229469349) (lf 963862686750916648) (lf 125906229469349) (lf 125906229469349)) (node (lf 12175328519692063621130) (lf 1153049056546455560) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1007699) (lf 3424627)) (node (node (lf 4362461229) (lf 1144030867007455316) (lf 4362461229) (lf 4362461229)) (node (lf 16846119067) (lf 882795691481792526) (lf 16846119067) (lf 16846119067)) (lf 2072701) (lf 107213658914856))) (node (node (node (lf 873787397950718084) (lf 123158389456992) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 9224227824150620029082) (lf 10335182874) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132963) (lf 8117414159328276348964) (lf 130307766132963) (lf 130307766132963)) (lf 141304224555201)) (node (node (lf 1286173) (lf 954873082634993692) (lf 1286173) (lf 1286173)) (node (lf 8657575997) (lf 127550328258568) (lf 8657575997) (lf 8657575997)) (lf 7449976939) (lf 3293509)) (node (node (lf 15503532199) (lf 6862999537914772619308) (lf 15503532199) (lf 15503532199)) (node (lf 14698602707) (lf 882790193923571724) (lf 14698602707) (lf 14698602707)) (lf 8121131109) (lf 3383707)) (node (node (lf 417811) (lf 1135043458961997944) (lf 417811) (lf 417811)) (node (lf 121510733455517) (lf 103364428267546) (lf 121510733455517) (lf 121510733455517)) (lf 139105067180253) (lf 1144021519279570988))) (node (node (node (lf 13356032135) (lf 1135043458626453624) (lf 13356032135) (lf 13356032135)) (node (lf 68723839311917) (lf 882795691481915428) (lf 68723839311917) (lf 68723839311917)) (node (lf 9003074085041039229124) (lf 8707746011679214305340) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227913)) (node (node (lf 1302685) (lf 9150341752166807830558) (lf 1302685) (lf 1302685)) (node (lf 1459221260487139394) (lf 990876586591076360) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 138554371768492) (lf 3178845)) (node (node (lf 127554691580068) (lf 1035922479812231212) (lf 127554691580068) (lf 127554691580068)) (node (lf 134155184283844) (lf 1044942872669356044) (lf 134155184283844) (lf 134155184283844)) (lf 16443547861) (lf 878294296783290396)) (node (node (lf 417831) (lf 9298276029010826690656) (lf 417831) (lf 417831)) (node (lf 69825364451359) (lf 107764756545596) (lf 69825364451359) (lf 69825364451359)) (lf 9445872513899808129212) (lf 1035935128759353396))) (node (node (node (lf 9961593105863866925062) (lf 8265105198911463276568) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106115557073053) (lf 1112511166905303108) (lf 106115557073053) (lf 106115557073053)) (node (lf 9076870068535266394310) (lf 8707863109667572662340) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195163)) (node (node (lf 15235063971) (lf 837761897184313384) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 1044942872669356040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17047609518) (lf 3457383)) (node (node (lf 7315234829) (lf 954873085050912832) (lf 7315234829) (lf 7315234829)) (node (lf 6510256153) (lf 1153051255569743884) (lf 6510256153) (lf 6510256153)) (lf 9445854497302812360888) (lf 109964250300446)) (node (node (lf 9076653869361316282518) (lf 90163376324616) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621446814) (lf 122059079008326) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9445881518900173848766) (lf 1008913531800387648)))) (node (node (node (node (lf 548871) (lf 116561319690324) (lf 548871) (lf 548871)) (node (lf 16711622825) (lf 1466380) (lf 16711622825) (lf 16711622825)) (node (lf 15504007331) (lf 7305793443383040573466) (lf 15504007331) (lf 15504007331)) (lf 70926621089857)) (node (node (lf 85232590831888008332066826) (lf 783712104586002460) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 103358119641096) (lf 12953575611) (lf 12953575611)) (node (lf 128108608659625) (lf 8707908159957497610334) (lf 128108608659625) (lf 128108608659625)) (lf 3359035)) (node (node (lf 125906229436549) (lf 1008898683024703528) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731143) (lf 10334978060) (lf 7449731143) (lf 7449731143)) (lf 2007267) (lf 3408249)) (node (node (lf 7583834159) (lf 1144031966519083094) (lf 7583834159) (lf 7583834159)) (node (lf 53332555767837) (lf 891816085010481166) (lf 53332555767837) (lf 53332555767837)) (lf 70926889361469) (lf 878297596391964716))) (node (node (node (lf 4630585349) (lf 1035953271707844708) (lf 4630585349) (lf 4630585349)) (node (lf 35738222026781) (lf 13154803780) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307497681061) (lf 8191237164420267802660) (lf 130307497681061) (lf 130307497681061)) (lf 9482770506747171569856)) (node (node (lf 51131384569869) (lf 1144024266984898588) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248559293) (lf 12616957960) (lf 17248559293) (lf 17248559293)) (lf 68726792478821) (lf 3227975)) (node (node (lf 15503581351) (lf 8412580083304722071596) (lf 15503581351) (lf 15503581351)) (node (lf 1744981) (lf 882795691481792524) (lf 1744981) (lf 1744981)) (lf 8389566549) (lf 878287699444989976)) (node (node (lf 1466515) (lf 9150548947436481200212) (lf 1466515) (lf 1466515)) (node (lf 139103053717661) (lf 127553684439066) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719069) (lf 1026927929101942830))) (node (node (node (lf 1188972292462395396) (lf 6198808653873847435288) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 68723570810909) (lf 990882084149420068) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074083391570215076) (lf 8560280145480326545468) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195149)) (node (node (lf 1843359) (lf 1144024267119116318) (lf 1843359) (lf 1843359)) (node (lf 125908377215173) (lf 882795691481792520) (lf 125908377215173) (lf 125908377215173)) (lf 69826572574823) (lf 3342685)) (node (node (lf 12550791341) (lf 954873083842953262) (lf 12550791341) (lf 12550791341)) (node (lf 1108007568553951430) (lf 999907975236206604) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1040503) (lf 109964250284060)) (node (node (lf 1515687) (lf 1117018059967430756) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 127555966140476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023726687) (lf 1144021519816441908))) (node (node (node (lf 14161240211) (lf 9150296715071022415900) (lf 14161240211) (lf 14161240211)) (node (lf 139100905971885) (lf 1112516664463523908) (lf 139100905971885) (lf 139100905971885)) (node (lf 1908841) (lf 9445777908613570691140) (lf 1908841) (lf 1908841)) (lf 3227941)) (node (node (lf 29140078370853) (lf 1008916278968844328) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044231) (lf 999907975236206600) (lf 127008023044231) (lf 127008023044231)) (lf 7584211053) (lf 3244397)) (node (node (lf 12684992677) (lf 8265096213702441074752) (lf 12684992677) (lf 12684992677)) (node (lf 1794139) (lf 13153894414) (lf 1794139) (lf 1794139)) (lf 2056315) (lf 1135014319085289502)) (node (node (lf 3825639449) (lf 107756703342600) (lf 3825639449) (lf 3825639449)) (node (lf 8657838175) (lf 140750776959046) (lf 8657838175) (lf 8657838175)) (lf 70927023841393) (lf 1116999922857476160)))) (node (node (node (node (lf 1204357) (lf 1026938375871692886) (lf 1204357) (lf 1204357)) (node (lf 11585104751533025091634) (lf 140749501890572) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 59930430971941) (lf 8560181047596826542106) (lf 59930430971941) (lf 59930430971941)) (lf 141304359002361)) (node (node (lf 120407060603027) (lf 7084387479601361141788) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 122052099014664) (lf 12819325103) (lf 12819325103)) (lf 136904835899593) (lf 3375425)) (node (node (lf 8412526037914533249156) (lf 1026913081534218280) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449731087) (lf 13288128524) (lf 7449731087) (lf 7449731087)) (lf 2056419) (lf 3187075)) (node (node (lf 7583834153) (lf 1117018065336205412) (lf 7583834153) (lf 7583834153)) (node (lf 12839366271999406669852) (lf 1062957271447273486) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 114852675792889672658419772) (lf 109964250415148))) (node (node (node (lf 13221798021) (lf 1144039662764933220) (lf 13221798021) (lf 13221798021)) (node (lf 68723570860085) (lf 14764703795) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307766132901) (lf 8707755005684329529380) (lf 130307766132901) (lf 130307766132901)) (lf 3162371)) (node (node (lf 14832607389) (lf 1026906484464451612) (lf 14832607389) (lf 14832607389)) (node (lf 581699) (lf 14898937864) (lf 581699) (lf 581699)) (lf 68726792429613) (lf 3162443)) (node (node (lf 2751766537) (lf 963880282963492908) (lf 2751766537) (lf 2751766537)) (node (lf 12544308438262509879364) (lf 1062939679260966924) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7852433461) (lf 954870333587488792)) (node (node (lf 11363716797751741530148) (lf 9150593984532266614870) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1135028616763703452) (lf 103365099356196) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224522429) (lf 1144021519413788718))) (node (node (node (lf 122891) (lf 8412490000317058220056) (lf 122891) (lf 122891)) (node (lf 139101174472891) (lf 1062947929356861476) (lf 139101174472891) (lf 139101174472891)) (node (lf 108203214782563847118798886) (lf 8707755023276515573828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326221)) (node (node (lf 1581213) (lf 8412490009113151242280) (lf 1581213) (lf 1581213)) (node (lf 1026937276696404162) (lf 1062939679260966920) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 69826438291503) (lf 3514795)) (node (node (lf 12483657890) (lf 7084387492795500675124) (lf 12483657890) (lf 12483657890)) (node (lf 9076798001593970114710) (lf 999920069864292364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023655) (lf 1026927927893983260)) (node (node (lf 1466535) (lf 1135043453861691504) (lf 1466535) (lf 1466535)) (node (lf 123710025162911) (lf 108864805060676) (lf 123710025162911) (lf 123710025162911)) (lf 141304358985951) (lf 1035935129162006586))) (node (node (node (lf 10268893319) (lf 7822176177757792567324) (lf 10268893319) (lf 10268893319)) (node (lf 9298023808194401697964) (lf 1112519962998456388) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66528037642343) (lf 8707854103567829532742) (lf 66528037642343) (lf 66528037642343)) (lf 3211569)) (node (node (lf 88253503491431971867082756) (lf 1117002670025932840) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 999920069864292360) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 70926084186217) (lf 3162479)) (node (node (lf 129754989961380) (lf 9371954901322555981888) (lf 129754989961380) (lf 129754989961380)) (node (lf 14967087323) (lf 15570108430) (lf 14967087323) (lf 14967087323)) (lf 8523833403) (lf 878304193193394216)) (node (node (lf 8120705081) (lf 108856349188104) (lf 8120705081) (lf 8120705081)) (node (lf 17248821471) (lf 140752253354076) (lf 17248821471) (lf 17248821471)) (lf 70927023808609) (lf 117661167542358)))) (node (node (node (node (lf 1597575) (lf 1135024766928781398) (lf 1597575) (lf 1597575)) (node (lf 12685107355) (lf 98416625664014) (lf 12685107355) (lf 12685107355)) (node (lf 107598678076773038304280612) (lf 8707908122574102265882) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304358969537)) (node (node (lf 981871590655615122) (lf 8265006121918684200988) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325167) (lf 114696) (lf 17114325167) (lf 17114325167)) (lf 1117020816129425608) (lf 3178821)) (node (node (lf 6912598055) (lf 1116985074618597416) (lf 6912598055) (lf 6912598055)) (node (lf 5839167571) (lf 15838576652) (lf 5839167571) (lf 5839167571)) (lf 1728691) (lf 3416479)) (node (node (lf 1369155863667114024) (lf 1144040762612105318) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 12839492374438441811996) (lf 1062958370958917646) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 114852675792886373586534460) (lf 1035935128222482476))) (node (node (node (lf 4764803079) (lf 1144040762276560998) (lf 4764803079) (lf 4764803079)) (node (lf 35738221977645) (lf 15838576691) (lf 35738221977645) (lf 35738221977645)) (node (lf 134706081079493) (lf 8707863092075386617892) (lf 134706081079493) (lf 134706081079493)) (lf 3547567)) (node (node (lf 52228882882575) (lf 1116978477548830748) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630403) (lf 17180917768) (lf 1630403) (lf 1630403)) (lf 139104127590573) (lf 3293515)) (node (node (lf 89464347826474012186542088) (lf 8412670155297269645356) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 120960574963908) (lf 1062952873400696844) (lf 120960574963908) (lf 120960574963908)) (lf 16712114357) (lf 1035935126880305176)) (node (node (lf 9002857885867424759972) (lf 9298276023513268551766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690034719) (lf 127554355527716) (lf 53332690034719) (lf 53332690034719)) (lf 139104127525053) (lf 954870335466537012))) (node (node (node (lf 1206988891270258698) (lf 1144024266716463128) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 139100906021037) (lf 891820490371940420) (lf 139100906021037) (lf 139100906021037)) (node (lf 131407277777063) (lf 8560280149878373056580) (lf 131407277777063) (lf 131407277777063)) (lf 3260687)) (node (node (lf 15101075609) (lf 810740299420041256) (lf 15101075609) (lf 15101075609)) (node (lf 1630279) (lf 1044938474622779400) (lf 1630279) (lf 1630279)) (lf 110621361578709332299202606) (lf 3539301)) (node (node (lf 3020201997) (lf 1135006070466281524) (lf 3020201997) (lf 3020201997)) (node (lf 8120967255) (lf 1062971565098647564) (lf 8120967255) (lf 8120967255)) (lf 141303956283625) (lf 1135014318951071772)) (node (node (lf 2023615) (lf 12012584968) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 129755526299716) (lf 140202699579551) (lf 140202699579551)) (lf 140203773386943) (lf 1144021520219095098))) (node (node (node (lf 10671546503) (lf 756690506821730332) (lf 10671546503) (lf 10671546503)) (node (lf 9298023808193998979228) (lf 1044956071842349148) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129454227497) (lf 9445732873716808532038) (lf 62129454227497) (lf 62129454227497)) (lf 3375413)) (node (node (lf 99517413531813) (lf 954855487496159272) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012101) (lf 1044957166320730120) (lf 15638012101) (lf 15638012101)) (lf 13577380161132323242088) (lf 3457393)) (node (node (lf 16040452263) (lf 9298276011418640646208) (lf 16040452263) (lf 16040452263)) (node (lf 14967070931) (lf 738675003700232206) (lf 14967070931) (lf 14967070931)) (lf 17114816731) (lf 963877533915988008)) (node (node (lf 12953526453) (lf 120958292295688) (lf 12953526453) (lf 12953526453)) (node (lf 1843421) (lf 129757942218856) (lf 1843421) (lf 1843421)) (lf 70927023611969) (lf 13423370352))))) (node (node (node (node (node (lf 155653) (lf 1008922877850550356) (lf 155653) (lf 155653)) (node (lf 12953526425) (lf 135805256138760) (lf 12953526425) (lf 12953526425)) (node (lf 7181492323) (lf 7231862351899992031258) (lf 7181492323) (lf 7181492323)) (lf 70926889525313)) (node (node (lf 1677910025) (lf 7084324429206577840156) (lf 1677910025) (lf 1677910025)) (node (lf 8523341883) (lf 98312) (lf 8523341883) (lf 8523341883)) (node (lf 13282196226605860028456) (lf 8707908158857985982556) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3359031)) (node (node (lf 125905424130181) (lf 9150548923247225389096) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794243) (lf 114700) (lf 1794243) (lf 1794243)) (lf 111830139851395718072385586) (lf 3473779)) (node (node (lf 7583686701) (lf 1008923977697722454) (lf 7583686701) (lf 7583686701)) (node (lf 9224371956933029675162) (lf 891802890870751246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727732019293) (lf 1116999921246863400))) (node (node (node (lf 1089541) (lf 1117015865977405536) (lf 1089541) (lf 1089541)) (node (lf 1548349) (lf 11006271524) (lf 1548349) (lf 1548349)) (node (lf 128108474425541) (lf 8707709969688055742500) (lf 128108474425541) (lf 128108474425541)) (lf 141303956119745)) (node (node (lf 33537051025421) (lf 963880281889751068) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705601592) (lf 140746078404616) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7449960547) (lf 3342661)) (node (node (lf 11745419427) (lf 7084360466799689891884) (lf 11745419427) (lf 11745419427)) (node (lf 14430134419) (lf 891797393312530444) (lf 14430134419) (lf 14430134419)) (lf 8121131093) (lf 3473791)) (node (node (lf 1482931) (lf 1144050658216755320) (lf 1482931) (lf 1482931)) (node (lf 139103053766813) (lf 107762474844186) (lf 139103053766813) (lf 139103053766813)) (lf 139105067180221) (lf 878300895061114926))) (node (node (node (lf 108862792450183) (lf 1144050657881211000) (lf 108862792450183) (lf 108862792450183)) (node (lf 68723839311901) (lf 882803944261713956) (lf 68723839311901) (lf 68723839311901)) (node (lf 9003074085041039229092) (lf 9445615774628938547260) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293449)) (node (node (lf 1302681) (lf 810734801861902366) (lf 1302681) (lf 1302681)) (node (lf 1459212463387459588) (lf 1044919782924828680) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 138554371768492) (lf 3195229)) (node (node (lf 127555698237606) (lf 1116987273641852972) (lf 127555698237606) (lf 127555698237606)) (node (lf 1761367) (lf 1062957271447273484) (lf 1761367) (lf 1761367)) (lf 16443547829) (lf 878300893853155356)) (node (node (lf 93696104730989123072213014) (lf 9372063005305799114848) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 108864268189756) (lf 69825364418591) (lf 69825364418591)) (lf 9335178535360133824700) (lf 107214464221236))) (node (node (node (lf 9961593105864873598986) (lf 9150548914451132366872) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 139101174472877) (lf 1044942872669356083) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076870068535266394278) (lf 8781650085962545086532) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490077)) (node (node (lf 1368227) (lf 9150422822457658785832) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 1062957271447273480) (lf 127008023060679) (lf 127008023060679)) (lf 139654017630382) (lf 3309929)) (node (node (lf 33538124849165) (lf 109964048597056) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120868889) (lf 10334978062) (lf 8120868889) (lf 8120868889)) (lf 1153058410315284664) (lf 963877533244899358)) (node (node (lf 1515577) (lf 98417296834568) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 127556637229126) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054) (lf 1026927930309902400)))) (node (node (node (node (lf 286739) (lf 1117009268907638868) (lf 286739) (lf 286739)) (node (lf 16711622809) (lf 974860) (lf 16711622809) (lf 16711622809)) (node (lf 1035953273856082082) (lf 8191237158922709663770) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 70926620958785)) (node (node (lf 85232590957989897477251082) (lf 6862999529118679597084) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575599) (lf 107756703023112) (lf 12953575599) (lf 12953575599)) (node (lf 136904835915977) (lf 9445795937305731367006) (lf 136904835915977) (lf 136904835915977)) (lf 3506491)) (node (node (lf 6641602578041397330052) (lf 9150593959243499175976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302181903) (lf 11006148620) (lf 5302181903) (lf 5302181903)) (lf 2007251) (lf 3449251)) (node (node (lf 4362444841) (lf 1117015866312949856) (lf 4362444841) (lf 4362444841)) (node (lf 68725987057693) (lf 1044938474622779406) (lf 68725987057693) (lf 68725987057693)) (lf 68727329366109) (lf 878300894926897196))) (node (node (node (lf 2483134469) (lf 125357412712548) (lf 2483134469) (lf 2483134469)) (node (lf 68723839311931) (lf 16577495108) (lf 68723839311931) (lf 68723839311931)) (node (lf 125909316706469) (lf 8707745998485074772004) (lf 125909316706469) (lf 125909316706469)) (lf 1157564759124213952)) (node (node (lf 1279072875734867994) (lf 954848890426392604) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 17248559289) (lf 13153894408) (lf 17248559289) (lf 17248559289)) (lf 68727060930661) (lf 3260743)) (node (node (lf 1384489) (lf 864785693971841068) (lf 1384489) (lf 1384489)) (node (lf 5704933445) (lf 891802890870751244) (lf 5704933445) (lf 5704933445)) (lf 8389566517) (lf 878296495538143256)) (node (node (lf 64325524299813) (lf 1008922872280514644) (lf 64325524299813) (lf 64325524299813)) (node (lf 1135030266232520916) (lf 129752707727386) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224719037) (lf 1035935128356700206))) (node (node (node (lf 1188972293469052934) (lf 702645112269930520) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106115557187765) (lf 990890335318802468) (lf 106115557187765) (lf 106115557187765)) (node (lf 9003074085041038983332) (lf 8117459212916736180292) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244301)) (node (node (lf 15101075615) (lf 1008893185466564638) (lf 15101075615) (lf 15101075615)) (node (lf 117111478853765) (lf 891802890870751240) (lf 117111478853765) (lf 117111478853765)) (lf 62129856897071) (lf 3162463)) (node (node (lf 12550774947) (lf 1008916279371497518) (lf 12550774947) (lf 12550774947)) (node (lf 1108007568553951382) (lf 1044943972181000204) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 974951) (lf 954870333855924252)) (node (node (lf 1515671) (lf 1135032458745348196) (lf 1515671) (lf 1515671)) (node (lf 123710025195735) (lf 129754989428796) (lf 123710025195735) (lf 123710025195735)) (lf 70927023726655) (lf 878307492936286266))) (node (node (node (lf 945853788618670227) (lf 6420223628153316507676) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 139100905971869) (lf 1062957276212330564) (lf 139100905971869) (lf 139100905971869)) (node (lf 62129454243941) (lf 8781713136357328388164) (lf 62129454243941) (lf 62129454243941)) (lf 3309861)) (node (node (lf 55528357437477) (lf 1026930677478359080) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575462789314) (lf 1044943972181000200) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 70926084202601) (lf 3260781)) (node (node (lf 15906218149) (lf 1008911877164236864) (lf 15906218149) (lf 15906218149)) (node (lf 6376104027) (lf 13288128526) (lf 6376104027) (lf 6376104027)) (lf 8523849851) (lf 1144021518340046878)) (node (node (lf 8120639541) (lf 107764152565768) (lf 8120639541) (lf 8120639541)) (node (lf 8657838173) (lf 127558113624156) (lf 8657838173) (lf 8657838173)) (lf 70927023841377) (lf 1135014321366990912)))) (node (node (node (node (lf 1335429) (lf 1035945575126450262) (lf 1335429) (lf 1335429)) (node (lf 94905178124558541550665754) (lf 417806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 57731139018789) (lf 8707755000186771390490) (lf 57731139018789) (lf 57731139018789)) (lf 141304359002337)) (node (node (lf 120409073885339) (lf 9297996768450533867548) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 127550328242184) (lf 12819325087) (lf 12819325087)) (lf 136904835899561) (lf 3408193)) (node (node (lf 8412526040113556504708) (lf 9150611973642008690728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1843401) (lf 14764703756) (lf 1843401) (lf 1843401)) (lf 2056403) (lf 3219847)) (node (node (lf 1369129474180087848) (lf 1144039663100477540) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 105181121531399715726983196) (lf 1153029265336860686) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 114852675792889672658288700) (lf 954870334929666092))) (node (node (node (lf 13154680965) (lf 126456924340326) (lf 13154680965) (lf 13154680965)) (node (lf 33539064438813) (lf 14765416540) (lf 33539064438813) (lf 33539064438813)) (node (lf 134705812644037) (lf 8191345250811324891172) (lf 134705812644037) (lf 134705812644037)) (lf 3227907)) (node (node (lf 120958896808090) (lf 9150611967044938924060) (lf 120958896808090) (lf 120958896808090)) (node (lf 680003) (lf 15570108424) (lf 680003) (lf 680003)) (lf 13429734148749317144620) (lf 3195211)) (node (node (lf 7046766629) (lf 1117002670294368300) (lf 7046766629) (lf 7046766629)) (node (lf 121510330785989) (lf 1153011673150554124) (lf 121510330785989) (lf 121510330785989)) (lf 16980582645) (lf 963877532842246168)) (node (node (lf 103916265447589) (lf 1026938370301657174) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135030266232471708) (lf 107763145932836) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 139104664527069) (lf 878304193998700596))) (node (node (node (lf 221195) (lf 963880281621315608) (lf 221195) (lf 221195)) (node (lf 103916399665325) (lf 882808893070671932) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214755541699262988326) (lf 8781541999571487998020) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3162383)) (node (node (lf 1843357) (lf 774711502401011752) (lf 1843357) (lf 1843357)) (node (lf 954873085387358340) (lf 1153011673150554120) (lf 954873085387358340) (lf 954873085387358340)) (lf 110621361578709332567834702) (lf 3375461)) (node (node (lf 12483674274) (lf 1144024268595511348) (lf 12483674274) (lf 12483674274)) (node (lf 6510272597) (lf 1044956066809085964) (lf 6510272597) (lf 6510272597)) (lf 2023639) (lf 1035935127148740636)) (node (node (lf 1466519) (lf 1144050653250650224) (lf 1466519) (lf 1466519)) (node (lf 140202833862815) (lf 120959433146436) (lf 140202833862815) (lf 140202833862815)) (lf 141304358887647) (lf 107214866874426))) (node (node (node (lf 14429659287) (lf 8264898035527627112476) (lf 14429659287) (lf 14429659287)) (node (lf 9298023808194401697948) (lf 990900775847247923) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129454243881) (lf 8781641079862801956934) (lf 62129454243881) (lf 62129454243881)) (lf 3244337)) (node (node (lf 88255274378863047984037892) (lf 1144024267790204968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 1044956066809085960) (lf 13490512069) (lf 13490512069)) (lf 7584194665) (lf 3260783)) (node (node (lf 1433647) (lf 1116998268758130752) (lf 1433647) (lf 1433647)) (node (lf 14832853203) (lf 15838576654) (lf 14832853203) (lf 14832853203)) (lf 17114833147) (lf 878307491728326696)) (node (node (lf 3825541145) (lf 108859637678088) (lf 3825541145) (lf 3825541145)) (node (lf 1843423) (lf 127558247841886) (lf 1843423) (lf 1843423)) (lf 70927023808577) (lf 123158725681248)))) (node (node (node (node (lf 1335443) (lf 1144031966183538774) (lf 1335443) (lf 1335443)) (node (lf 16845873339) (lf 135802302988302) (lf 16845873339) (lf 16845873339)) (node (lf 107598382910851810972958756) (lf 9445777885523826507802) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 141304358772929)) (node (node (lf 981886983952629915) (lf 864776897878818844) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 84664140283912) (lf 17114325151) (lf 17114325151)) (lf 1117020816129425576) (lf 3195205)) (node (node (lf 11342766243) (lf 1134999473396514856) (lf 11342766243) (lf 11342766243)) (node (lf 14430150867) (lf 15972810764) (lf 14430150867) (lf 14430150867)) (lf 9224480056518695862450) (lf 3441021)) (node (node (lf 434227) (lf 136352864600176) (lf 434227) (lf 434227)) (node (lf 123709890978005) (lf 1153030364848504846) (lf 123709890978005) (lf 123709890978005)) (lf 141304224768237) (lf 107213927350316))) (node (node (node (lf 1543626759) (lf 136352529055856) (lf 1543626759) (lf 1543626759)) (node (lf 35738221977629) (lf 15973376110) (lf 35738221977629) (lf 35738221977629)) (node (lf 134706081079461) (lf 7305793462074738245692) (lf 134706081079461) (lf 134706081079461)) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 1134992876326748188) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 738675003700232200) (lf 1728707) (lf 1728707)) (lf 16913375460) (lf 3342667)) (node (node (lf 128105521160357) (lf 8412724198492798189612) (lf 128105521160357) (lf 128105521160357)) (node (lf 134155184283858) (lf 891820483057057804) (lf 134155184283858) (lf 134155184283858)) (lf 16980549861) (lf 107212585173016)) (node (node (lf 1098981675520925874) (lf 1117015860944175200) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825498701911) (lf 129753378816036) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513900345131228) (lf 963877534721294388))) (node (node (node (lf 9887652997285959254020) (lf 7896161310237346398232) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 139100906021021) (lf 1112497972765573188) (lf 139100906021021) (lf 139100906021021)) (node (lf 128108608413863) (lf 8707854102468317904964) (lf 128108608413863) (lf 128108608413863)) (lf 3293455)) (node (node (lf 1843393) (lf 9150395800859894513704) (lf 1843393) (lf 1843393)) (node (lf 12027664488512300269574) (lf 891820483057057800) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 140203773452463) (lf 3359079)) (node (node (lf 7315234853) (lf 109963645943866) (lf 7315234853) (lf 7315234853)) (node (lf 6510272537) (lf 1153043558988234764) (lf 6510272537) (lf 6510272537)) (lf 141303956283577) (lf 1144021518205829148)) (node (node (lf 1368215) (lf 16575987720) (lf 1368215) (lf 1368215)) (node (lf 1144037465621479638) (lf 130855037943876) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9445881521099734106334) (lf 109964250579008))) (node (node (node (lf 14429708439) (lf 9150341751067296202780) (lf 14429708439) (lf 14429708439)) (node (lf 4362592315) (lf 1062970470351863900) (lf 4362592315) (lf 4362592315)) (node (lf 66527500738601) (lf 8707908146763358076998) (lf 66527500738601) (lf 66527500738601)) (lf 3391797)) (node (node (lf 95119098552453) (lf 9150539916047970631720) (lf 95119098552453) (lf 95119098552453)) (node (lf 127556839325892) (lf 1062971565098647560) (lf 127556839325892) (lf 127556839325892)) (lf 1007733) (lf 3482023)) (node (node (lf 16040583343) (lf 9372062987713613070400) (lf 16040583343) (lf 16040583343)) (node (lf 16846151899) (lf 1044919782924828686) (lf 16846151899) (lf 16846151899)) (lf 17114816699) (lf 1008913530189774888)) (node (node (lf 12416622761) (lf 120954265763848) (lf 12416622761) (lf 12416622761)) (node (lf 17248821469) (lf 130857453863016) (lf 17248821469) (lf 17248821469)) (lf 70926889590897) (lf 136352865214584))))) (node (node (node (node (node (lf 155655) (lf 1026937276360065108) (lf 155655) (lf 155655)) (node (lf 16711688377) (lf 129754385448968) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 8707601877799440515098) (lf 15504023779) (lf 15504023779)) (lf 70926889394241)) (node (node (lf 12349284502) (lf 9297933718055750565916) (lf 12349284502) (lf 12349284502)) (node (lf 8523341871) (lf 84664140267528) (lf 8523341871) (lf 8523341871)) (node (lf 136904835916005) (lf 9445777921807710224476) (lf 136904835916005) (lf 136904835916005)) (lf 3408183)) (node (node (lf 125906229502117) (lf 8412724196293774934056) (lf 125906229502117) (lf 125906229502117)) (node (lf 1786050) (lf 90162369511436) (lf 1786050) (lf 1786050)) (lf 2023669) (lf 3252619)) (node (node (lf 4362461225) (lf 117661166862422) (lf 4362461225) (lf 4362461225)) (node (lf 1810525) (lf 1153011673150554126) (lf 1810525) (lf 1810525)) (lf 70926889492573) (lf 1135014319756378152))) (node (node (node (lf 872488965) (lf 1135030264486920288) (lf 872488965) (lf 872488965)) (node (lf 35738222026805) (lf 11006828580) (lf 35738222026805) (lf 35738222026805)) (node (lf 128108474425509) (lf 7305793448880598712356) (lf 128108474425509) (lf 128108474425509)) (lf 1157564759124410592)) (node (node (lf 51129237069837) (lf 109961632677916) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575613) (lf 10334978056) (lf 12953575613) (lf 12953575613)) (lf 8255299691) (lf 3162439)) (node (node (lf 15503515811) (lf 810742498443296812) (lf 15503515811) (lf 15503515811)) (node (lf 14698569875) (lf 1153006175592333324) (lf 14698569875) (lf 14698569875)) (lf 8121131061) (lf 3539327)) (node (node (lf 1532083) (lf 1144052857240010876) (lf 1532083) (lf 1532083)) (node (lf 139103322218709) (lf 108861986488346) (lf 139103322218709) (lf 139103322218709)) (lf 139105067049149) (lf 878307492130979886))) (node (node (node (lf 9740061028098481635332) (lf 1144052856904466556) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538661785629) (lf 882795694904606756) (lf 33538661785629) (lf 33538661785629)) (node (lf 8707908163813707907236) (lf 8191246184813662093372) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326217)) (node (node (lf 15100797081) (lf 837756399626174494) (lf 15100797081) (lf 15100797081)) (node (lf 1459221259480481796) (lf 1153006175592333320) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1957999) (lf 3244381)) (node (node (lf 127555698237604) (lf 1135001672419770412) (lf 127555698237604) (lf 127555698237604)) (node (lf 6376054855) (lf 1153029265336860684) (lf 6376054855) (lf 6376054855)) (lf 16443416757) (lf 878304192388087836)) (node (node (lf 1515699) (lf 1035953266137808996) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664186958) (lf 120958896275516) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445872510601273245884) (lf 1116999922052169780))) (node (node (node (lf 1812127763) (lf 9150593950447406153752) (lf 1812127763) (lf 1812127763)) (node (lf 139101174472861) (lf 1044942877702815812) (lf 139101174472861) (lf 139101174472861)) (node (lf 9076843046387410583718) (lf 9445732872617296904260) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490079)) (node (node (lf 1859747) (lf 9297996775047603634216) (lf 1859747) (lf 1859747)) (node (lf 118210990497927) (lf 1153029265336860680) (lf 118210990497927) (lf 118210990497927)) (lf 62129856946281) (lf 3178861)) (node (node (lf 59926403915789) (lf 1117002671636545600) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120967193) (lf 11006148622) (lf 8120967193) (lf 8120967193)) (lf 1121531563521933496) (lf 1008913529518686238)) (node (node (lf 4362543157) (lf 90167939727368) (lf 4362543157) (lf 4362543157)) (node (lf 6510338141) (lf 129755660517446) (lf 6510338141) (lf 6510338141)) (lf 2105473) (lf 1035935129564659776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135023667417153620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34638710399003) (lf 2023436) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876069) (lf 8560172040397571784730) (lf 1876069) (lf 1876069)) (lf 70926084087873)) (node (node (lf 85232590957988797898440714) (lf 7084360458003596869660) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953575583) (lf 108856348868616) (lf 12953575583) (lf 12953575583)) (node (lf 136904835915945) (lf 9445795942803289505896) (lf 136904835915945) (lf 136904835915945)) (lf 3522875)) (node (node (lf 8412526040113757855906) (lf 9298167911833444024360) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449862223) (lf 12616957964) (lf 7449862223) (lf 7449862223)) (lf 2007219) (lf 3473785)) (node (node (lf 7583670313) (lf 1144037464077221984) (lf 7583670313) (lf 7583670313)) (node (lf 68725718556701) (lf 891820483057057806) (lf 68725718556701) (lf 68725718556701)) (lf 68726792364093) (lf 878304193461829676))) (node (node (node (lf 4630618117) (lf 1117018065000661092) (lf 4630618117) (lf 4630618117)) (node (lf 33539064504365) (lf 13289021510) (lf 33539064504365) (lf 33539064504365)) (node (lf 134706081112293) (lf 8117459195324550135844) (lf 134706081112293) (lf 134706081112293)) (lf 1157564758855778496)) (node (node (lf 12684861595) (lf 1008892085954936860) (lf 12684861595) (lf 12684861595)) (node (lf 1153027620231151800) (lf 13288128520) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 62129722662957) (lf 3293511)) (node (node (lf 2751782949) (lf 9298023798844391161900) (lf 2751782949) (lf 2751782949)) (node (lf 6241820741) (lf 990882084149297164) (lf 6241820741) (lf 6241820741)) (lf 7852564565) (lf 878307490654584856)) (node (node (lf 93091568025198314593337380) (lf 9150593983432754987092) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008927827197329564) (lf 130852219371546) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224653533) (lf 107214061568046))) (node (node (node (lf 1188972293469052932) (lf 8486258962213521129496) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 106115557187757) (lf 990882085961695268) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892455) (lf 8191246189211708604484) (lf 1892455) (lf 1892455)) (lf 3260685)) (node (node (lf 1286297) (lf 1026907583976079390) (lf 1286297) (lf 1286297)) (node (lf 125907571875973) (lf 990882084149297160) (lf 125907571875973) (lf 125907571875973)) (lf 69826572574767) (lf 3277151)) (node (node (lf 11678351522) (lf 109962840637486) (lf 11678351522) (lf 11678351522)) (node (lf 1108003719927611542) (lf 1062958370958917644) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2040055) (lf 963877533110681628)) (node (node (lf 2023609) (lf 1117019159479058534) (lf 2023609) (lf 2023609)) (node (lf 140202833862875) (lf 130854501072956) (lf 140202833862875) (lf 140202833862875)) (lf 115457138711704186634747966) (lf 109964250529850))) (node (node (node (lf 2080579607) (lf 7084306414808068325404) (lf 2080579607) (lf 2080579607)) (node (lf 139100905906333) (lf 1112518863486812228) (lf 139100905906333) (lf 139100905906333)) (node (lf 66527500755045) (lf 9445795923012080205892) (lf 66527500755045) (lf 66527500755045)) (lf 3457321)) (node (node (lf 55528894308389) (lf 1035937876733116456) (lf 55528894308389) (lf 55528894308389)) (node (lf 963880284776317062) (lf 1062958370958917640) (lf 963880284776317062) (lf 963880284776317062)) (lf 7584211049) (lf 3309933)) (node (node (lf 15906349229) (lf 9150593972437638709312) (lf 15906349229) (lf 15906349229)) (node (lf 6241869851) (lf 14764703758) (lf 6241869851) (lf 6241869851)) (lf 8389615675) (lf 878296496611885096)) (node (node (lf 4362543145) (lf 107760126033928) (lf 4362543145) (lf 4362543145)) (node (lf 15101321437) (lf 129757136912476) (lf 15101321437) (lf 15101321437)) (lf 70927023841345) (lf 1144021520621748288)))) (node (node (node (node (lf 1597573) (lf 117660831318102) (lf 1597573) (lf 1597573)) (node (lf 11585104750433446281242) (lf 1466382) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 59930162274341) (lf 8560280126788628873242) (lf 59930162274341) (lf 59930162274341)) (lf 141304359002305)) (node (node (lf 120409073868947) (lf 900825489059872796) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 129749619933192) (lf 17114325179) (lf 17114325179)) (lf 128108474212521) (lf 3522881)) (node (node (lf 8412526040113757855876) (lf 1035920280788975656) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1835208) (lf 14898937868) (lf 1835208) (lf 1835208)) (lf 2056371) (lf 3375485)) (node (node (lf 1369155862459154472) (lf 126457259884646) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 12839492374438441861148) (lf 990900775847247886) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 114852675792889672121417788) (lf 1008913530458210348))) (node (node (node (lf 1105927) (lf 1117019164512288870) (lf 1105927) (lf 1105927)) (node (lf 68723570860077) (lf 15570108467) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705812644005) (lf 8707854084876131860516) (lf 134705812644005) (lf 134705812644005)) (lf 3252619)) (node (node (lf 1302559) (lf 1035913683719208988) (lf 1302559) (lf 1302559)) (node (lf 811075) (lf 15838576648) (lf 811075) (lf 811075)) (lf 13429788193594314407980) (lf 3244363)) (node (node (lf 57727112224777) (lf 1144024268058640428) (lf 57727112224777) (lf 57727112224777)) (node (lf 134705007206597) (lf 882808885621522444) (lf 134705007206597) (lf 134705007206597)) (lf 16712114405) (lf 1008913529116033048)) (node (node (lf 134702859460773) (lf 1135024762163953750) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826911) (lf 120957285662756) (lf 1826911) (lf 1826911)) (lf 139104664527037) (lf 878307492533633076))) (node (node (node (lf 1206980094170578948) (lf 1008916277895102488) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103916399665309) (lf 1112496872717058108) (lf 103916399665309) (lf 103916399665309)) (node (lf 131407277777123) (lf 9445624786226239815748) (lf 131407277777123) (lf 131407277777123)) (lf 3211535)) (node (node (lf 1581209) (lf 9297933724652820332584) (lf 1581209) (lf 1581209)) (node (lf 1026930679425286276) (lf 882808885621522440) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 110620845065368920025317422) (lf 3424613)) (node (node (lf 1417261) (lf 1026919678603984948) (lf 1417261) (lf 1417261)) (node (lf 8120885333) (lf 1062970465587003404) (lf 8120885333) (lf 8120885333)) (lf 8658034793) (lf 107212853608476)) (node (node (lf 1564839) (lf 1144052852273938544) (lf 1564839) (lf 1564839)) (node (lf 140202699612375) (lf 122058944790596) (lf 140202699612375) (lf 140202699612375)) (lf 141304358887615) (lf 1116999922454822970))) (node (node (node (lf 10671546515) (lf 8412471988117571960860) (lf 10671546515) (lf 10671546515)) (node (lf 9298023808194401632412) (lf 990900777659367494) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66527500754985) (lf 8560289158177139441734) (lf 66527500754985) (lf 66527500754985)) (lf 3309873)) (node (node (lf 88255274414894044026257412) (lf 7896161319033439420456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147973) (lf 1062970465587003400) (lf 128106595147973) (lf 128106595147973)) (lf 8657969261) (lf 3285391)) (node (node (lf 7449600047) (lf 1135012667536048192) (lf 7449600047) (lf 7449600047)) (node (lf 16846135515) (lf 15972810766) (lf 16846135515) (lf 16846135515)) (lf 16980599003) (lf 109964250382376)) (node (node (lf 8120639529) (lf 135802974158856) (lf 8120639529) (lf 8120639529)) (node (lf 17248821471) (lf 129757271130206) (lf 17248821471) (lf 17248821471)) (lf 70927023743073) (lf 125357748936804)))) (node (node (node (node (lf 1597587) (lf 1026943873429831776) (lf 1597587) (lf 1597587)) (node (lf 12819325083) (lf 108863664209934) (lf 12819325083) (lf 12819325083)) (node (lf 107598678058756990325784612) (lf 9445795899922336022554) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 141304224751841)) (node (node (lf 981886983818403986) (lf 9150449837458353291292) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1581121) (lf 90162369511432) (lf 1581121) (lf 1581121)) (lf 1049465172316979368) (lf 3227973)) (node (node (lf 11745435815) (lf 1144006672785473576) (lf 11745435815) (lf 11745435815)) (node (lf 14698586323) (lf 17180917772) (lf 14698586323) (lf 14698586323)) (lf 2007157) (lf 3539325)) (node (node (lf 483379) (lf 138551887888496) (lf 483379) (lf 483379)) (node (lf 139103322218715) (lf 1153049056546455566) (lf 139103322218715) (lf 139103322218715)) (lf 141304224768221) (lf 1116999921515298860))) (node (node (node (lf 4764852231) (lf 138551552344176) (lf 4764852231) (lf 4764852231)) (node (lf 68723839311925) (lf 16577839214) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497435301) (lf 8117450201319434911804) (lf 130307497435301) (lf 130307497435301)) (lf 3178761)) (node (node (lf 14966579355) (lf 8486258965512056012830) (lf 14966579355) (lf 14966579355)) (node (lf 1859779) (lf 882790193923571720) (lf 1859779) (lf 1859779)) (lf 15906668716) (lf 3490133)) (node (node (lf 101166412513444) (lf 1008900882047959084) (lf 101166412513444) (lf 101166412513444)) (node (lf 134154714497220) (lf 990899676335603724) (lf 134154714497220) (lf 134154714497220)) (lf 16980549845) (lf 1116999920173121560)) (node (node (lf 1098979476296319140) (lf 1135030259722092640) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690001951) (lf 130852890460196) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345131196) (lf 1008913530995081268))) (node (node (node (lf 9961448981879698046982) (lf 8265096191712208519192) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106115557138605) (lf 990899682174271556) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407143526599) (lf 9445723865418042146884) (lf 131407143526599) (lf 131407143526599)) (lf 3326223)) (node (node (lf 1008911880251736216) (lf 9297969753449839362088) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12027736546106338197510) (lf 990899676335603720) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17047609574) (lf 3408231)) (node (node (lf 4094009357) (lf 1144024268998164538) (lf 4094009357) (lf 4094009357)) (node (lf 8120885273) (lf 1062977062656868364) (lf 8120885273) (lf 8120885273)) (lf 141303956185273) (lf 878294296917508126)) (node (node (lf 2023591) (lf 417800) (lf 2023591) (lf 2023591)) (node (lf 1008928926708973726) (lf 140750642741316) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9445881521099734106302) (lf 954870336271843392))) (node (node (node (lf 14429642887) (lf 9297915703657241051164) (lf 14429642887) (lf 14429642887)) (node (lf 4362592287) (lf 1062971565098647603) (lf 4362592287) (lf 4362592287)) (node (lf 66528037642281) (lf 9445777909713082318918) (lf 66528037642281) (lf 66528037642281)) (lf 3473717)) (node (node (lf 125905692598437) (lf 9298113868637915480104) (lf 125905692598437) (lf 125905692598437)) (node (lf 876623) (lf 1153043558988234760) (lf 876623) (lf 876623)) (lf 958563) (lf 3359091)) (node (node (lf 130854635823270) (lf 9372081002112122585152) (lf 130854635823270) (lf 130854635823270)) (node (lf 14967070875) (lf 1153006175592333326) (lf 14967070875) (lf 14967070875)) (lf 16846119099) (lf 1026927928699289640)) (node (node (lf 12416622745) (lf 135804450734088) (lf 12416622745) (lf 12416622745)) (node (lf 2105569) (lf 140753058660456) (lf 2105569) (lf 2105569)) (lf 70926889590881) (lf 138551888470140))))) (node (node (node (node (node (lf 286727) (lf 1035944475614822484) (lf 286727) (lf 286727)) (node (lf 12416524441) (lf 12012601356) (lf 12416524441) (lf 12416524441)) (node (lf 15369789603) (lf 7231970438291049119770) (lf 15369789603) (lf 15369789603)) (lf 70926621089889)) (node (node (lf 32437673631771) (lf 7084333436405832597532) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 90162369495048) (lf 8523341855) (lf 8523341855)) (node (lf 128108608659657) (lf 9445795936206219739228) (lf 128108608659657) (lf 128108608659657)) (lf 3473719)) (node (node (lf 125905692565637) (lf 8486511172588747358248) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 107756703039500) (lf 6375989319) (lf 6375989319)) (lf 2056437) (lf 3375481)) (node (node (lf 7583686697) (lf 1117010368754810966) (lf 7583686697) (lf 7583686697)) (node (lf 68725987057749) (lf 882808885621522446) (lf 68725987057749) (lf 68725987057749)) (lf 70926889492541) (lf 1144021519011135528))) (node (node (node (lf 2483101701) (lf 1144037463741677664) (lf 2483101701) (lf 2483101701)) (node (lf 35738222026797) (lf 12616958003) (lf 35738222026797) (lf 35738222026797)) (node (lf 130307497681093) (lf 8117450188125295378468) (lf 130307497681093) (lf 130307497681093)) (lf 1157564759124410560)) (node (node (lf 51131384569883) (lf 1117002669220626460) (lf 51131384569883) (lf 51131384569883)) (node (lf 17248559295) (lf 11006148616) (lf 17248559295) (lf 17248559295)) (lf 1941613) (lf 3211591)) (node (node (lf 11745419399) (lf 7084387488397454164012) (lf 11745419399) (lf 11745419399)) (node (lf 8043744303020015894674) (lf 846766893925957644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389566565) (lf 3309953)) (node (node (lf 1466531) (lf 8265105231896812109908) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 120956614574106) (lf 139103322218653) (lf 139103322218653)) (lf 141304224719085) (lf 109964250431534))) (node (node (node (lf 1188963496369373188) (lf 5829873772398985314328) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 68723570810925) (lf 1112496871106445348) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003056068993060733092) (lf 8560181066288524214332) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178765)) (node (node (lf 1581215) (lf 109961766895646) (lf 1581215) (lf 1581215)) (node (lf 11953940565910645915652) (lf 846766893925957640) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 69826572574827) (lf 3277149)) (node (node (lf 11745468579) (lf 1144008871808729132) (lf 11745468579) (lf 11745468579)) (node (lf 122609976631495) (lf 990900775847247884) (lf 122609976631495) (lf 122609976631495)) (lf 991351) (lf 878307490923020316)) (node (node (lf 1564857) (lf 9150621013826612281444) (lf 1564857) (lf 1564857)) (node (lf 105784551419033653416149022) (lf 122058407919676) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2089087) (lf 1135014320561684532))) (node (node (node (lf 5570256915) (lf 7822131141761518780444) (lf 5570256915) (lf 5570256915)) (node (lf 103915996946589) (lf 1044942873676283972) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076870067985174806694) (lf 8707908145663846449220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195173)) (node (node (lf 1351717) (lf 864783494948585512) (lf 1351717) (lf 1351717)) (node (lf 127007083520135) (lf 990900775847247880) (lf 127007083520135) (lf 127007083520135)) (lf 70926084202605) (lf 3195245)) (node (node (lf 59927477723149) (lf 1144024269400817728) (lf 59927477723149) (lf 59927477723149)) (node (lf 1549304248285167640) (lf 12616957966) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 1153058410315186360) (lf 107212987826206)) (node (node (lf 3825639465) (lf 135800692178952) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329693) (lf 130855172161606) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841401) (lf 107215269527616)))) (node (node (node (node (lf 1106053) (lf 1008923977362178134) (lf 1106053) (lf 1106053)) (node (lf 67624059232283) (lf 107764152565772) (lf 67624059232283) (lf 67624059232283)) (node (lf 59930430971973) (lf 8707745992987516633114) (lf 59930430971973) (lf 59930430971973)) (lf 116061638510494949099438144)) (node (node (lf 85232590957989897410068490) (lf 9297969746852769595420) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114341567) (lf 120952453169160) (lf 17114341567) (lf 17114341567)) (lf 128108608430249) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 8486529186987256873000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6375989263) (lf 13153894412) (lf 6375989263) (lf 6375989263)) (lf 2023635) (lf 3539321)) (node (node (lf 7583834157) (lf 125357748256868) (lf 7583834157) (lf 7583834157)) (node (lf 12839492374438441861204) (lf 1044942872669356046) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 114852675792889672658419804) (lf 878307491996762156))) (node (node (node (lf 4630814725) (lf 1135032463510175844) (lf 4630814725) (lf 4630814725)) (node (lf 33539064504349) (lf 16577511494) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307766132933) (lf 8191246171619522560036) (lf 130307766132933) (lf 130307766132933)) (lf 1157563659344150720)) (node (node (lf 14832345243) (lf 9150593952646429409308) (lf 14832345243) (lf 14832345243)) (node (lf 565315) (lf 14764703752) (lf 565315) (lf 565315)) (lf 68727060930605) (lf 3342663)) (node (node (lf 3825541157) (lf 954873083708735532) (lf 3825541157) (lf 3825541157)) (node (lf 7852433477) (lf 999889283538255884) (lf 7852433477) (lf 7852433477)) (lf 7852564533) (lf 109964250251288)) (node (node (lf 11363716799950966136882) (lf 1008923971792142422) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1135030266232520860) (lf 140747824168986) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224653501) (lf 1116999921649516590))) (node (node (node (lf 106507) (lf 756688307798474776) (lf 106507) (lf 106507)) (node (lf 106115557187741) (lf 1112510065246175268) (lf 106115557187741) (lf 106115557187741)) (node (lf 61029942616135) (lf 8560181070686570725444) (lf 61029942616135) (lf 61029942616135)) (lf 3293453)) (node (node (lf 12953297049) (lf 1134993975838375966) (lf 12953297049) (lf 12953297049)) (node (lf 125908377182341) (lf 999889283538255880) (lf 125908377182341) (lf 125908377182341)) (lf 69826438324327) (lf 3318163)) (node (node (lf 12483674284) (lf 1144024268192858158) (lf 12483674284) (lf 12483674284)) (node (lf 1108007568553853078) (lf 1153030364848504844) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2089207) (lf 1008913529384468508)) (node (node (lf 1564851) (lf 9298276032309361573990) (lf 1564851) (lf 1564851)) (node (lf 140202833862871) (lf 140750105870396) (lf 140202833862871) (lf 140202833862871)) (lf 141304358985967) (lf 1008913531397734458))) (node (node (node (lf 10268893331) (lf 900812294920142876) (lf 10268893331) (lf 10268893331)) (node (lf 7084401006900703232156) (lf 1071964475467087940) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 57731273498665) (lf 8560280150977884684358) (lf 57731273498665) (lf 57731273498665)) (lf 3178801)) (node (node (lf 55528894341157) (lf 109962437984296) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 1153030364848504840) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8657969263) (lf 3342701)) (node (node (lf 130304812884133) (lf 9298167925027583557696) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376087579) (lf 14898937870) (lf 6376087579) (lf 6376087579)) (lf 8523833435) (lf 878300894658461736)) (node (node (lf 4362543129) (lf 135802839924744) (lf 4362543129) (lf 4362543129)) (node (lf 15101321437) (lf 130856648556636) (lf 15101321437) (lf 15101321437)) (lf 70927023808625) (lf 116561655914580)))) (node (node (node (node (lf 1335431) (lf 1117010368419266646) (lf 1335431) (lf 1335431)) (node (lf 12819341499) (lf 2023438) (lf 12819341499) (lf 12819341499)) (node (lf 107598678076773038304280644) (lf 8560289133987883630618) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304358969569)) (node (node (lf 837756402579759250) (lf 7822284264148849655836) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819226783) (lf 140746078388232) (lf 12819226783) (lf 12819226783)) (lf 136904835670185) (lf 3547567)) (node (node (lf 6912548903) (lf 9150620980841263448104) (lf 6912548903) (lf 6912548903)) (node (lf 1728595) (lf 15570108428) (lf 1728595) (lf 1728595)) (lf 1859795) (lf 3391869)) (node (node (lf 1369155863667130412) (lf 1117019164847833190) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 12839492372788973043740) (lf 1044943972181000206) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 114852565098911132447113276) (lf 1026927928967725100))) (node (node (node (lf 1006706695) (lf 1135033563021803622) (lf 1006706695) (lf 1006706695)) (node (lf 68723570860061) (lf 15570231400) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108474179749) (lf 9445723847825856102436) (lf 128108474179749) (lf 128108474179749)) (lf 3318163)) (node (node (lf 52228882915343) (lf 9150620974244193681436) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 15972810760) (lf 1614019) (lf 1614019)) (lf 13429788193594314358828) (lf 3260747)) (node (node (lf 7046766601) (lf 8265096202707324796972) (lf 7046766601) (lf 7046766601)) (node (lf 1098999269653364932) (lf 990895278289027084) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16712114389) (lf 1026927927625547800)) (node (node (lf 846777897163571364) (lf 1144031961552912470) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332690034775) (lf 122056797306916) (lf 53332690034775) (lf 53332690034775)) (lf 139104664395965) (lf 109964250480692))) (node (node (node (lf 1206988890263601156) (lf 1117002668952191000) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 139100906021045) (lf 990895284127760444) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407277777095) (lf 8191345268403510935620) (lf 131407277777095) (lf 131407277777095)) (lf 3244303)) (node (node (lf 1843353) (lf 783718701655769128) (lf 1843353) (lf 1843353)) (node (lf 1026937276495052932) (lf 990895278289027080) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 110621361578709332567638062) (lf 3457381)) (node (node (lf 4094009381) (lf 9150620987438333214772) (lf 4094009381) (lf 4094009381)) (node (lf 5839167513) (lf 1153042459476590604) (lf 5839167513) (lf 5839167513)) (lf 113643749955258445950943288) (lf 1116999920441557020)) (node (node (lf 1564823) (lf 9372081032898448162936) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 127556503011396) (lf 122610245099679) (lf 122610245099679)) (lf 140204578824415) (lf 1135014320964337722))) (node (node (node (lf 14429642899) (lf 8486258964412544385052) (lf 14429642899) (lf 14429642899)) (node (lf 9298010295745849426076) (lf 1062958370958917683) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66528037642341) (lf 8707863110767084290118) (lf 66528037642341) (lf 66528037642341)) (lf 3326257)) (node (node (lf 88255274414894044227608580) (lf 8265096200508301541416) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638012103) (lf 1153042459476590600) (lf 15638012103) (lf 15638012103)) (lf 8657969257) (lf 3309935)) (node (node (lf 7449468943) (lf 1144019866925006912) (lf 7449468943) (lf 7449468943)) (node (lf 14832853147) (lf 17180917774) (lf 14832853147) (lf 14832853147)) (lf 16980598971) (lf 954870334661230632)) (node (node (lf 8120639513) (lf 120952453488648) (lf 8120639513) (lf 8120639513)) (node (lf 17248821469) (lf 130856782774366) (lf 17248821469) (lf 17248821469)) (lf 70927023743041) (lf 126457260564582)))) (node (node (node (node (lf 1597603) (lf 1035951072684589152) (lf 1597603) (lf 1597603)) (node (lf 16845856923) (lf 135802974158862) (lf 16845856923) (lf 16845856923)) (node (lf 107598678076773038304034852) (lf 7231970443788607258660) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 141304224751809)) (node (node (lf 981886983952621714) (lf 9298023790048298139676) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8657575999) (lf 107756703039496) (lf 8657575999) (lf 8657575999)) (lf 1117020815994978472) (lf 3260741)) (node (node (lf 11342766215) (lf 9298275998224501112872) (lf 11342766215) (lf 11342766215)) (node (lf 14295916691) (lf 846761396367736844) (lf 14295916691) (lf 14295916691)) (lf 8389599349) (lf 3359103)) (node (node (lf 417827) (lf 139651399532656) (lf 417827) (lf 417827)) (node (lf 139103053766869) (lf 90170288537626) (lf 139103053766869) (lf 139103053766869)) (lf 141304224768189) (lf 1135014320024813612))) (node (node (node (lf 13355901063) (lf 139651063988336) (lf 13355901063) (lf 13355901063)) (node (lf 35738221912093) (lf 846775147242684452) (lf 35738221912093) (lf 35738221912093)) (node (lf 134705543946405) (lf 8560172059089269456956) (lf 134705543946405) (lf 134705543946405)) (lf 3211529)) (node (node (lf 999903581552459926) (lf 756691606333358110) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 891797393312530440) (lf 1613893) (lf 1613893)) (lf 16913375404) (lf 3227993)) (node (node (lf 1044936279962468516) (lf 1026915280557473836) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1098999269653364932) (lf 999906875724562444) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549813) (lf 1135014318682636312)) (node (node (lf 1098981675319574692) (lf 1144037459111051360) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 69825498701855) (lf 140748495257636) (lf 69825498701855) (lf 69825498701855)) (lf 9445872513900345000124) (lf 1026927929504596020))) (node (node (node (lf 9961593097067773902854) (lf 9150539907251877609496) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 139101174472885) (lf 999906881429028932) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407143297191) (lf 8560289157077627813956) (lf 131407143297191) (lf 131407143297191)) (lf 3162395)) (node (node (lf 1351843) (lf 8486340035802906968104) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 999906875724562440) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040902830) (lf 3424615)) (node (node (lf 7315365933) (lf 1026922977138868282) (lf 7315365933) (lf 7315365933)) (node (lf 8120967253) (lf 1153049056546455564) (lf 8120967253) (lf 8120967253)) (lf 1153058410315284712) (lf 878307491057238046)) (node (node (lf 2023575) (lf 2023432) (lf 2023575) (lf 2023575)) (node (lf 1144037465621479582) (lf 120959567364166) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9445881521099733975230) (lf 963877535526600768))) (node (node (node (lf 7895918115861830975622) (lf 6641602571436743295004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523358271) (lf 1062977062656868403) (lf 8523358271) (lf 8523358271)) (node (lf 13282160193960349040680) (lf 8560289170271767347292) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506485)) (node (node (lf 99517145063557) (lf 8265105207707556298792) (lf 99517145063557) (lf 99517145063557)) (node (lf 876635) (lf 1062977062656868360) (lf 876635) (lf 876635)) (lf 1007715) (lf 3391859)) (node (node (lf 3154485289) (lf 116561655234644) (lf 3154485289) (lf 3154485289)) (node (lf 14698569883) (lf 846766893925957646) (lf 14698569883) (lf 14698569883)) (lf 1144052860663316666) (lf 1035935127954047016)) (node (node (lf 16711622837) (lf 122052099334152) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 130857722298476) (lf 1859683) (lf 1859683)) (lf 70926889590849) (lf 139651400097918))))))
set_option maxRecDepth 524288 in
private def p21585 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4431846b98e221bc235bc7110d95140e38085028d6b1c0c28143018d6e0c02359c6b506011ac635983008d0f1ae418046338d620c020e1c68703850036319800c8c6318c40064ca5861601446524cff8a9a343a2bdc55119fd0c8e191857a99f3082467c4ce9890a33a2673c55119cd333e2a78cce99a3153466845678a9a159a42fc54d10bd0bc615c82f085d70ae41754c91857232422edc54f0bb5178e2a785e28bbb153c2ee432785760c9a2b2c54d0ac915862a685608abf15342af45e18a9e1782035c1a900d5158e2a685628377068c0dd44658aa211924e6c5511399119e2a8846688c3154423044638aa2118a176c2b905d9102e15e840a85a30adc16842d7856e0b5a16ac2b705a9324e2a98c928693154c1a443518aa60d421a5c55306950d3e2a9834e9aef0adc6bb4d7982d6338237ac32907591bce37986cd8dea1b326aac69b0c7d192602b86490e2635526bbc031066a10fc16b4d758b92274a6b4c3751ad1101e20380208def1b3c37b46358b92135a0b2c02d02ca105431a4d738aee05426b8c37107de0f72374c2c50dd212ca6b7c357008d191634786448dff16341ca4685807234ba08ac1c30a061bfc342410d822a004c0864d6d8a76170a6b5c31d070535a61b9851a925b00b431a4885910a034449646618e261982169c2b705a5012e09b804a9acf18fc6b2c7130c91358e07e81409ac30aec1824d5f856e00c416a4d4b804a352a621cc3d0b0a310a64cc1a519311b1e36386f50d3d35761b883ac9ab70d841cb4d598af2177a6abc29509c119c6012813700ae19c40cc4d558c7e011a110c1a5052608826a9c1a504410d362a9834c9aa3037c0a846df8e161b7a33bc68f0ced353e18d851a9a9b10342414d4b826e32c2332c6d10cc935066a0851a8c8300b42078634809b1c14320804b809a00040254d4985f20c526a3c32d1a0d351615b83049a87037c0884d41857a0c12691c0e50041344e1b88d128abb348c0f0855d0c5d32ae1f5838e8dcf32ac373409b86fa026a69fc0e502a516ae1fa85aa9a7b072c0e6834c9a77142428885c29a73174c2704d37857a146a69ac3e70729194634786509a5b054c696814e8d871c4c3614d33804a015a698c5530a9e0f6a371c6e3058934be01280489a5b037c0b845ab8ba60f7a2cfc59f0b56146a695c133199934a642c83651345349e0b480df021d347e68f80569a4b16340b380a9096a327402c4d23854e0aac0f04d218352069c0104d1f993a12d2078c13101e1332e0128137199519d636786749a3b045c64746ed8d9e1bb22bdc07706950a562a782950af5177e2a785de9a3708240a14d19834607f40dd4d17808e194e32987110c7934560e581c7017d344e1f783ae8d771aec18043418a9a0d02688c7050c8132be2a68cae8d271a4c0d74d0f841632ba109c19d010e084a390c19d04251c7e390871e81130dbc05b80889a1b341402b4d0b8caa1a6e389869a9a131a943724d07855e00b468380548683125c1a04d0785863416328868f0d45340e35487050cad1a2639086889a0302945d14cff8242119267ec4210a3533ee5e281ae99f3153424985608a27144c2df4cf78532137a340c0a9179118e631c8680835f066c0d74cf58a9e15cc2ed466d8df619b2679c389010e2e9a678c53b0b7d06fe0d181be99df15cc2de4ced834607e40dd4bc58cf61c225d0cba1014a2f12675c53f0b7d1a5631c86948dc31bec3704ce98a9a14d467381c90ac11bf62a6853903fe158231dc63b0dfa140a673c40508c91a4e349867b8e3219ea2bdc57b0bbd1a0e31d868303851b6e39086da8df31bec37c4ce58a8606f2671c1a50a9e15ec28d41b9834606e20dec1a3037908460ce821099c3037c0a64cdf840e01cc04245c586360cf20dbc1a3036d17062e285070b81335e2a68cd699bb14f42e148f58a9a23d266dc551024a1024231444b8a0e144c19d4445888a14242254cd9865a2db266bc2090a6e15924dfc971137e18244e149d192e627442f689d299ab15042204903840e050a371c6a108fe18de31b86e28dd31ba434ec7050d3923fe100814310cb07541564567840a159a177c2b905dd218e2a683418412159a0a2c14503ae178219cc3390a160d020a2c54f0696144c2ed4141828207240a2485f8412159242ec85d10be218c1a9886491eb082c2b2486190c2240c485835311f5218643088ff06aa23da430c35906be23d242ec85b10c20d5442e485b86b20d7c42d4cd387e60f82668c5350abd333e03d83d905360d2c28985de999b00ac0ac8ccb80ae33260ca86718c921c4c3384cc7855e103c01482c48c6b015c32586350d3a0b12662c64d19871bd43634cc1855e105401782c4997f007c182466b8d9e19aa65ec3790a3532ee01e8cb982ee018265bc37d060919a6015866900af013c02b4cb5805e32ce0988cb180720122657c5330ac501860288060995b082409e46ff8e321bfa352c7110d4932ae389863e995313a42594ca7803e005c22b82ee994b00f403043d3853615cc1e94ca38c8e328638886528cbf1c4432f4c9f8cc21c4c32a4c9d8dda1b3c327466981e6192c382866887a7153c1e986130bbd326e2a8812103c1326614a857b0441325e2a784db139b04a42334917992a273423c8916992b11ac2378918992701cc1a54c91807e0bc2647c40108a1) (ReplayFast.packedGroup 6 0x34fc03f81511cbe39842058d691cda126424d80fb05ee3972736c1a3067a00c40a181109cc30ecc1b98e609cd70ecc734c3730679399e5c78e5918bd398e7318aaa9b5300a46d44e65981a2af45908e6389e6332a730c31505920cf272fc0dd055205c272ec30303a6010c6904b9999422e646528b729a7f272c312854f06ee0dd41548e3706e60dc41818d3f06a2074c03e80771ad203940a8840b0042041c0b84d3f939618942a783b306ee0dd41548e3706e60dc41818d3f06460d2c0e9807d1ad20bbc0728151081600841648107088934fe1b983710696074c6b480e5084a28b60b881509397186426e495b81ba0aac4d4837706ea0aa471b8551136226b418a895589161592467c4550ac9230e05b88c2918f256c4528087118d23164e5895f04622552461c8cf118608c446240539bd6327c02949b182a634fc0d38d68935b136c31249a981ba0e7c2d4861f0c2a137472e885d90ba1b444d3c9a706b60d5c4d649a793520d844d846d186c61b441ae89a69323121c6734123994a28b203fc3030036005c009807f0245263e22a8d6891d723ac4c8898f08f6266a4c8c47908fa2642475c8ef11e211dc4754e5d8aa20dcc1b8834b03a635a422e8348973331dc6098deb1731396e32380569cb30c3c38c8deb1585395e05a83dc9c9b33141c845dd807a0b7210fce4d1a65087610e821f0bb939561be80bd07b9394e36383969ca30cb4727c2c30d8e0e42726c0370e3205fc6974e4b813a392600d81509c8f0cb41c74e4580720b6a721c02d00a9390610c809c90bf125c42f4e3f8252118a091c0211a42048c0f04e3d8aea0c12142c2850b9938ee157892c9c7315cc30985ba9c6f0a246a94e358a520e342c94e338ad61732718c53f0aee354c0e382911af206e213ec27d0545143e282850f067938be1358d189a6b15cc2ef467d86d634d2336c66d0cf938b60578377075936566ca863c86030c04715ccc3071d38a62a6849a9c4f00343254e1f994219ba374c2af081e13cc374472580521c9270bc5431c2d38260ad84a11c3e3822712c6450091388e1bd83049c430dec1bc8e0c9c3f1bb43434e1d805e10541634e1b807a0c2c02f4e198d521aca70bc105037138560bb806299730c4465c4e1383d6151a708c6cf0b21383e18d833a9c1b109c21c851a9c17135437b865a9c1310546544e0780f60d3a654c4a1195138161b883049c070c343194d87860e361a687c63f1aca343a66dccdb05e13806018838106fe35f416b4d1d861234726ffc2b90609328e02f8ca300a937f609a8cb09bf700b42078df99a0a01526fbc14d02a204746fac29102f937ce1f3838e893b115c24e4df18ca601226f7c15900ad37b6072840a9bb714e46ed4de99bd232926f5c30f016e018a6f3c02d02b2379a682cd05058937a632a8d6500ad35d62aa8d749bcf34346d041bf8a8606fa6f2c0e5088d378e16e8173089a137a6f0c581071d1b1635486c49bbf18dc2414ddd861e1c626dfc30f1b7d376e0ff85629bb3367c0304dd7887a357a6e0cdc10d0937560ff81ba9ba70b746818ca49ba30dd41bb8d529b9f05646e6c1311a66359c6974dcb82aa015a6e4c025026a36846aa8d2e9b8f0dfc28d4dc59ace015a6b0c4bb0b4316cc2d08d691ac2146a6e1cdc11a9532d60ac8cb51b83359c6994dbf816e017a6dec155097936ee0b584bc9b730adc16a82d3060a109c21c831d06f6146a6dbcd6500b536d62d684ba9b6700dc0244db1806210f416b45e38ae6178a67ec42d19f936be2768cca9b5b101423146b588321b5c35a46e18c2216fa0e1c6e1038536ae18d834a9b0b0c446c24da9826e01246aa82c2811b0db40464d8d86d636326d3c65100a936961618da38d4a1a626d0c4130589367e0b98d789b3b0a446a943c7878e1b343554d9b8d4a18f26ccc5d307b508862be82209b2f01d403c80209b2b328402f4d938b0a13d425b4d918a2e11226c7c45705d536361f283909b17161427a84b49b13009c09880489b0f0d1431e86a505b5361601b8cb8884b03842124d8389c60f84226834305c11aee1b586ba9b0300b4392c32d05851a3634687249aff0bfc1ca4d7d885610fc28d45ab86fa16aa6bdc4050885351e2e9862a9a3b113c16e46ad8dee1ab2687c02500a9341e01682c2992b115c26f4c8f806e017a42dc1611a651096212845508151c9e01b80468e3300dc0304717807a1c4e1a282da8e2305dc6524005816e014c002805e8e1712840bb84d68e0b115c1774703807a0b6a380c0370c8e328403046e3855e1b8a37dc04f1a8d1906157864082cb013c6834089855e0592029c05301111bc62a58d1c8dab151419e41458a9e0512368c36510b5155e2a58c8e88a7152c22944518a961142161c2af05850b1e15782c685830abc16042c5855e0b122a3c5470aad17362a485cc85c30ac41704215833a0852047c053011d0236029808c8117014c04542df85620b7a16ec2b105b91a5e2368c9480c7014403141ad833606b20d8c19b03610176028805c80bf014402f42db85620b6a02ac04f00a90166027805880b7013c02d468d8d2e1a32281c70b0a051a3e38586d48cbb1a3c32e46b18e261ac2333c7130ccd1af636886bc8cc71b4433146d78df61b5a367c7190e2d1b2e3678726801b1c1400646bf8e0a1afa354c7050d5118ce38886328c63)) (q (ReplayFast.packedGroup 6 0x4522eac4211ad108566f580530caa000c6db40fb8aa6153442e407580f202c41d1814b00fe08540bc817306060ddc1ba80a106e60dc4110815102aa05c407d840d020e01d418a80d10c5e12442ea82f30aca072c0358021006a19cc17e8e650dd20164323864b194234445558d2f026e399a374cb17166a2cfc58384f311850bf6157892d162e0bf40148a8285fb13cc157892d058a1ba4350869905fa19d4650819500c204dc540467397b2165c58c45d5881a39746be85d50b2e2f6473280590c8e328473384f3199639846528a9e8bab2c5c58c85d5160519be01b803d151917562798b0d162a230c5844597805a37e213cc425086e35a45048123824600b4514407780ee008207dc14b00fe01e4058822102a205c40aa83a3042a0e8407d8111001e008c13c8ded09b60344315427982e60e8c0508d6904f21416068862e84f307141b983710aca074c1a5850508ae09e2282c2f104f32824091c05b0c8e32840918a1481f705e41b98371060603ec13c8d6903a6071472e8d210286115c282849706960baa282c49905ca217213cc179084a37b468d89ac8443069c0728d68842b33b40dd81ff0c5d01fe03f89b082970ddc1ba807901620e8c64c8e370c5503fe22e82f080ff15442a784e280f30ddc1b8807f1a2a01e40a5821504420aa42d882790cde0ecc07f82a78a8a06f210ac14b00f20dc41bb807f1a2a05440a781a701be038c072817b027e02fc0ef8d690b52156410a42938526241c0ae815918450a4e4838b3902ae2cc20a5c07906e20ddc03f814b0526141403a429386e20ddc03f80790296345400980fb02a605e409e414b9a2a08841498169017e076c09e407980fe0ddc1b88303054e19cc03c82930296365c05f40798ce60a9c03f80750b52165c1d9407586ee0dc418185d5017e077c03c80751362051c0104673854e01fc1bb83710cde08840a8814f034e03940bd80bf03be35a4282c5a90a0a0eca337c37706e20c0c15485b104f209d41d981a30a8a0a4c05f81df00f201d46918d68854f0dc41bb807f1a2a004c38a80bf054e054411082a90b6209e41d98545037a042433942a7854e01fc1b8837700261c5405f8d150cde0aa42d883b30ce7077c0e983150c5e14dc4aa8ded1ad119be153885300fe0dc41bb80130e2a02fc03d81df03a608840a98db509b605c46488ded006235a42d483b30a6e126c17d8696854f01fc1b8837700261c5405f81df03a6345408388551ad21014153842109be05240b882a90b6206f413942a786e201fc1bb80130e2a02fc0ef81d310aa35a4202807b0cde10340aa82a706e60dd426f81730ce616b470683b30652008c73746738ce60c5242ac5a90a820eca429c07f06e20ddc0098715017e077c0e982a7016a138426e817310a616a46b48455156605540118b1700ae191c6508b7100bb00dc02e485389ba0dc41bb8d150766189429b88cf1ad11c5614b829302a51a5e34b871510aa0d6442b471586ba0d6c4c546979306214c1b28986854f0dc41bb807f060611a415383b30b5a16c42d482210baa02fc0e981df00f201d46b489b101ca00840a883150ce637b426d84691a2a1594063862c8ce7041c16684448bab076414b89b0854f01fc2348597054e0e7c1b883770c5e18ac2b285d5039602fa167c4bb1cbe18bc70681c50ac90a9e2cb839f00fe0dd41bb837106060aa41538e37017e074c0ef807900ea35a40728151004239a401882cf097605c2337c45d1921165e1cf807f0a0b14dc10ac0c70c5d01fe4d483b3116a150425d853701ba0ddc1ba82a91c6e189403f84db1a5901fe26f817902e626a41d988b50a8212ec2a28537066a141419480dd06ee0dd41548e37054e0aac14e837100fe037c0a88155042a19bc0a188df09e6165c458895f0e2a2332337c1550932126c095819305ee19bc3398ca11a221a5c5848e6d17451a5e34b88e3194a1a1458148e397a239b458846978d2e32946f58ae88d2f2a047368a9e842b03741bb8375055238dc15582a7135222d428283b3066a150429b84bb00fe037c0a8815509be05cc14e8371042a126424d812b03260bdc5cc866e842b03741bb8375055238dc15589a9116a0ecc2a085370a8a12ec26f8179070a2fe40a18215026e2ad22cbc697081e245c4ab847b122901fe26f83b3065203741bb83751c6e0dcc1b8817102a2005c03f834905de0bdc0b888e31236247a10ac5970429247e5dd8bd91bce2c6248dc90709e6250c4a0846d127d241e0b0815b02be2c9a471cbf911bf2c5c5eb88db82c239b245ac9a912b622d418a48c18a4a384a45ec52b049206bc2cc86390e3922d625d83b3059239aa426c47511691c560438715046e08bc4ac4715980e39b458f4215923622fc43c88d911c215b42958237010e08522cbc8df117a165c43b847110f5165e043884d123e236c2b6852b046e08562cb82150d121c52426c471120e0d9442648bd918211c445e48df91c611c446f499788fa11cc4cb49579ce611f423988b712ae39c44e74e739ce611c445e887711be021c5d14e7390f6247c46d8e7184922f02737cbd7058e1a643518ca10ca2015c5b88ca5169539b60168d0d058539865c68c4d118630ea72fc5510a9e137269fc0a300b1272e01f82ee92b703744ad89cb13520ecc1bb8375055238dc15382ab06e6189426f854f02f2) (q (ReplayFast.packedGroup 6 0x66c0784b218342067c71386c8963f187467f4b07817a0df40568098925300f4185892919752a7e218810e950305dc6664a3b803e0532516cd6f05b50e761ce8304941705843204a09857634da4c3c137130e331a503c5370abd273e42a863c886f0be421b8d5e936300946a58d670d9126b601c871293530be421782d4932f00e432386a50e25262e187805e930f3894351498386360d22346c36b1c051736141857104221a342e6495f92b22f144604713860e1c4a2c9c56d0b251646293856d095616422a2c5451a3107d6290847b03ea151a4adcc9d00b1256629281ac92af07e40dcc53f0371255630f8205195d178614c85e092a3218c0884945804a00dc68780488e0b0bdc38249438a7207fc2b2494183fe14e40dc48558616215249fc5af097d24ee2dc84be8d671a74359493985720aec039492d8c2232ba495c12902f924a66818d1c8de7136437983c483db06540f68196924f31040ae8b42924b00ac6f745b78b6e146a491c0b700d524866f88d84923f04c40ac8198923706cc09d810a920f36140bb88ec83c30c3c0f048ed9c3e0652103c2070279239601e8d1c91c7009c6fe48df86120b7246dc40508c1234601c8cb11b363472467ccc900b123360fd81b6918b05a467048c3872a22d66628058910b05bc37a4883887610a428d4881822e1004229487f84c617020a7c219029d1c0e185870290af05ac6a844a58942129435a4855807a32843528de300c1214e01c8345078e0b6a428c2f305a11c0e3528ca1007a1c0c02f83431cad1c5601b8dc88deb037c10c815085bb00e416e46e987f20c52155cb7506162f9c15c830f17ee381415546c982c2015a339c0a10de90aae1558be706162dd2333c2c30cc31b1c1c742ab85562fdc1878b74884b01ec1a5442385e60b4a155cbef05562ffc21184251636198432482d317b519861798bdb0c930cb446d442587e610922d4c3950ab7369c3644425884a0cb45ed844385e60c52212cbff163610945de803111b62f6a212c0e7062a0bcc019442386720ffe17983cb87e60c5217ec069064d0b3e1f88314859714f419d42ab857228ec51e830505560bcc6dc800f05da0f2c18a42ab85720c141be8bad17de2f6c58d8293814a1bea13cce4d00b1085644b8215113109161b883da846704dc5fc42218146001210ac35f1139083e6a1817080e701cc1a6420b806e082a106c30b0e050136026864a83c302dc647417982c6016a08ac3a50a7a16ea083c34b10b903de01882d680ff08fc122823312a1014e029807110fe0894441407180a608a4117892280df265c478847111d901ae01b8d950091014e44089210476249a005c11501ee16a40f0800b084a083a005c1e101be03dc2d885a9073e16b4038811500a6002c1b9837706e20c0c6498e5f01aa35a43168c9900fe05440b9817909b605544818ded081a041c037806b004200d4106821504420bf47314221956a04dc4304215961e0bf458c420d97f20bf45eb420b804a19220f0c0f70b5a16a42d8837506ee05c40f08e5f04410786106814c83570aa431740f78016014c06a862e80f32e5c05b8c1080e301c403c82cb062901e60388335073e014c005862f055602140ef822100dd01c603c81aa80df0c0c038806f004101e608a85a900f216b407b837306ea0ddc0f082d70416397c6be407980f2083e72f8d6883c316a42d6837506ee004c01881e10aa208344d88c9909c108360bd81711aa60542105c44301ca10140f0c4dd193228b20d5c05300160ecc067862e829700b402b4123806e345c03041158016022e0e2808a81f705e40bd81e081ef02c42d883b281eb04cc4884075888205ac223405380ea002c105854d06e6159402980b1055216c431583b3067a01e46b48ce3034609ca03cc42300f1014e03a800b041615941b9837119261534110837701ea124424282eb09ba32640a880f700a635a207bc425084205c2029c155090a137430884df02e615341b9805302e210dc13c833d01420eca029c373086210bc19e83b30142048c0298a0681eb01e46b4808b83a6021203cc4551bd901d600585a90a6e03341d9400b86ee0dc403c80a1074202c41d1800b01820344317862b0ab2156c29c8535193212ec696817302f2050c0458d7700ea350c0aa802301ea2c645b98bf5042a2eaa07ac0f5162e13cc07b840f0dd22c8207bc8c5161903d602b864701ea13cc6fd8ccb155503d665080f516f6396460b40f597e600145b8408b82e2054400982d701ea2c640458b0a81eb0a4c0b880f5123e2fe207ac0590c9e19d407a80f7128a24940ca893f047a03b45d840f78322234425588d481eb221449484ab1255022e073815b011605c449c885106c224ea045c41508222d02002c65f19420c3c002407599c204340bc814280cb165c5eb400b80f20e840a5807f01f6088403a815102d605541d184bb081a0dc41bb83a1016203ec0b980a106e60dd418a80d10c5e12440058597059e2da4206814100ca2edc10a8b9e80cb00ac02d864f0c9619d43358d11011603cc032800700922aa2045c13300cf04c45594065832603dc11e822511c9002e1bb837116062c540058b0880a70ddc5848371081a2c54005c3691bd602dc02986550016000c0d0806700ca19843338b0d1412282c585808b1ad203d4079820d041e0ffc0f381ab025a) (ReplayFast.packedGroup 6 0x368c6604e1985720adc17d49c58a2e14441c14915860e3862489c4731225243e48789c5122211b448a49c588f611d44e2490f88fa11c423b890e9d4f12342bd42e986460084174807d069d3a960ea81c70279261e01489869c4338846a24ea389c2137409484649d43195c35489ac85071a241414e9f810a03722e2c53d0b89166618f831d013916560fd81b889f7165427d85988bc70a642f14cfb8a4a33ec46049d58be617dc48c49d192ea27444ea89769967009c6594b9f973e3a760988e9b826e2ee25cfcad902662b1a4bac5c712e92cfe15b8b9e934f05b459f46d18da2269a385c3110e15038621480e09d0314c474042838506084272ec02d1cb924ce03d89328de70c343794e9982e6338274bc5cf09b93a561de8bc69ba700f42e98d1589c213740b9844d1ba51b1e0b98c9488170ac468a4395858a1b1c1ca40e181c2117420540f382b603ca749c4dd164e3562687cd851a1e1952748c6a70d5e3594322865d043d3a3e1fe83149c2b13b40bb8d2a9aa3145c284833a98db0c4470a4c6985d6272c6d5493387a236aa252c161094924c60b48d50925f24bc499835512611ab63568c6709ee31b2356c4f509e631a2278c55509ee266a272c55509e2266a0bcc0a902f1113e681820c8613239435684e5089e128418484d4878f02dc1e34e8d849e054267cccf9021d34066808bd2926f0cb41f589369d1705640b08c348d2f0d3c34b4ba197422c3a4ebc9d513a225e64ea89d692eb25e44e889d512e925e62f785f70bd225e24ebc60313ad275630485f313a925d62f785e712e927562ff89d48a33074c28c834a91db23b40304d818c961a746c04e89994232e26d6c00f008236b416a4d478c8e32846c2440987ea351a092c125081211921e3c30f068a0f1c1064e0f8a6e383a743c1af0156198c33f4e8588fa2302741c2050a6a188c2b14e8183d206c24e1c15d02b2307a448c5190a1a0cda038c0a316c5014e02980711122222c113888c912308e4116889092e325c4740896d0bee270a740c5f50c1a25ea4b8c6090c0e17bc4b84e7f83b607240424dd9806e376273ec2b71c0908462b882109cf7029402a498b806e262a73cc5b91a8539d60b78e749cef05f47014e75834a068c2dc80b104ed39ce21784ba9ce305540d34a5182da069e0d381a502a12816502813114a139be17a8e68913f227c1188890932b26545974e6b8a86146a2eac42d0ba939a621782d09ccf0c241a289ad0b92399635586cd07893866158836b1c3226b20bcc02b02f1398e3c580ed0f2d39865878e5d80562eca4dbc5c9136d2e7e15e8b9e97430cb458949958b922cca289c50b0a2516de5d080a301522e9a138cce504e116962d285b680df01bc4cd899508ea23ba339c541066e145c22344e7865a2fb21f6c4e707da191c34c86729cb30cb45f54e319c6212f272bc069013939367048716800b02940024c179ae6305a724cdff05f5139e1f684e69c6f14cc2df4cc7805a02a4663867d8b1219f2718c219097e16d45cc4d5d87da3572622c30b061e3112717c4bd06fe33f2714c5c91239389e14784e09c4b068c0d3810a9c3f32bc2b185370761384e17b83149c131a943234e03834a069c0a94d179a2e1c926fec30f0c6512d62c284b49bf7095c0a84df987f20eba340c68117d537be20a840f177137960d181a504dd378e0548bf09b9334cc553449d85ee1272381c32d17bd139e1b88702896b139c25a4dc785c621726dcc0bd015a086404d4db78b8e18aa6d3cc23013d368632b86a90e2d36761968e6c9a2f345c34c4d959aca1a6c33944d38a92152c2694a2d807228b2026c131009a24926bbc1611c75234609b88d0916311ec4584d678a761122664ccc90d91350e05883b29a7f379c57f44a582b230c2251c4a3094934de26d849a9a5b154c2a783e09a4b055460b4d238b1a029c1ca4d1d85160ab268bc6a51359345625083090c65343e34d872499ff038420544b5894212d20d9c0df02d206cc08944e38b8e138a67cc267022133de0d181a7022106de07c81fb04ce06da676c2af1c111ae635c86e4999b068c0d38112998f331402d4cbb86da02941ca4a33865a28ca658c3091c89327e0d181a504ed284e0d481a5013902360468a129923037c60b4c8f8a820cf2620c44f11bd130e2dc84c298470e046e34c1782a236740a64c078036025a5e2c015003e042a5dbc5070a22111a5d6c5511c512e7e25e84470a7612fa5ccc15110ae3792429c5b90162344a31ac30d0c6901fe183885280e301fc038470b89d21c2a590c04f1a4903c601380f092bf07ac4af471786161c5a51cc1671a7d1b4604086d087f7074472e400b87f6002a4acc0271b41255e0f589588bbb0c2c2ee488188de220237ac1690de91bc612b8e308b5702f42d542a788de1bc212fc25f12ad07f60fe82a6946314fc71743238aa60c8a513c53519f106d628d81b50225023e64f808e944306ec08649dd85723812046c08d13b924ee145817c8cbf16e4318c16d097d0236157802d00a206840cf80370c62191c6998155011a28c4590815d147224ec513408d9b021a6432f808d14421a8c328802d0df602a451386c91bde28e44428a22967f08647248096801b003432b408d814a023259cc543088102360d0819d01192c9e67b84dc8ce7341c3398e4287ef0fdc18a40f1833e)))) (q (q (ReplayFast.packedGroup 6 0x2a3c5a980cb89ee032a10bc54f0b5e3ab20fdc53b1731042600782ed064237fa065c4b9020604dc4698109085210c4073853b034e032c13288e7030207ec46b8299047d032e11188d9002a21e410b88e704a21404470891912ae19e434480cb123a0a3c11fc23f1a69032e2b885f10426242406588be847f00542a7890d0609085e469829d030209bc46b829103f60c1469a837919c507ee48e855f13a907ce2a985751cb5070615e8406800313a40b08ebd02ee000466441b782f6054c0a6821702e1062e20086df0a0607042ab413f8ae614cc30885bc81f3180407c413983e604e43368e8081f30e1c27d40c58316034c07c89a312ce07c411f89a50a3e17fc0628953133e275c129895d04f604fc2a3870f0d2a0a8a09fc46908fa11dc23888f3132626640fd8101024204fa062c9a3031603e4454823f134a259c2ff851f03e2031446486930ac103162ff851f03e203144c0838d035e22f4207867f19f606dc25389930d7a11a418b850b0a2e110415f8330818b24cc4c4835d018a216211fc0f91346259c0f8899f0c1208fc1208cfb12a50906466819111e508fe23b823f0a76264a11fc46908fa11dc23888f31326266407e84b91af506de1b1835510b226241e88c9281f3259c0db88a901f22694114895d0292253c11d8953119a061447941fd897235b20dbc0d3031503e6111823d0456254c4ae838b01f223ca0c5c9671d0a254c0fe823f126a062c12089a5048608ac454895d036e23cc1c5c1851dc9090651888cd115223cc1148ee6831708fc49a8e8512a607f44d1898d031609a42a28eea831708fc49a89a31d0a254c0c587090d9e259c4c6860b134a18a428f8bcf04a6099c4ae88a90716164a11fc1fd13463a144a9818b0e1e1a544b3898d0c1607c47778241047e269451888a883fb34a44c6418b931a3bb44b3898d0c16337c47981fd031624d266fc35919be2622775c35f13013a164d1898d12ce182c775835913120d9442c8e8519be23ca742c9a31d0a267a775c9a312ce26341b288591dd6182c0f8870f0d2a3bbe13e80c311913bae11d823d115226941af898106b20ea429e8eea83fb0d7c0fa8981132604140fe48cd84d2165207cc0f911993bb61b288589dd70cec18d89889dd303a44af4ee7830a2574772c149129d3b8e5f58b13155e26c45ef4e87810e0e2c743406d810e01b2770c72906c21d2a05dc2050ac501b603680ba9dbf07e412e82ac9dbb137409484e082c700ac0b180569a83388c6a04ea9824a119415e80209c17316c7548c2689fb36140bb83111c15107e3298db28837106c27e841e9db70f9c76cc32d0ccd3b5e01686c89dab26ec4de85ff12d53b4e15484088c6732842508633001232e2768c17311893b3e2a9855105d53b1e2d786309d2f0dfc4414df3803e0a2414581529b97372c25f4d2784aa0542654c2bd057610d42438e970a351c862cd85a7141119962d185b5141110961b585851be5009e098802712410f5e0ea81c702850e5625f84bd0b0210341ca428187ae109208cc11909a2155a05dc2810e4202ec332868a934f02b44d3471d86d61c72372c16119521b943778ca10ca232e400086c8920f171c270431f82b604c4483408f816e07841b7808e836704747638142823710dc15b80311a4e06cc07b831f0236050a0dac0311afa06d2766c21b12613b2e1bc83049bfb10b46fe84be9cb70c844414dd785e6375a4a6c02d1cb517864a685e1133d3b2618781770b9213624c3c037130d3b1e0e3817c9d8b010422f82ee9cb7215472d4921806e2482375c36b1b2616141f38e2b0dd5241e27489069d8721543234dc5805637144714ec18aaa377c3504e4f8846003c17642d585f20b5271ac02d014a0db47274dfd8b46146a38ec0511bf915860f8827c8a0308142b0440f8a5a06bc31c871d0cfe1af471a8cfb117a140420783309bab09ac67549d7853a189c4eb8bce83ff14e46ea407d8a7207fc0de407780fa01da67accf5097d391e17f83e51c8d399e1f48e669d7f0e9419b497d82fa054a380c97513ae25f235cc7011a6518d601288d0896b18d435c84b48d3b1a746604ebd82ee0c444764e89807a3a2275dc1eb19f53ae61ea8d5890df229c437847d11493ade15e8e8a9a1b00b468682c69d6b0aec15b83af067d15fe2bf8a089d170adc25f8448938f0a3c2ef48bb915622b41c388ba921b15e465e48fd89622fb243ec87d138e0e2c1c3887090fb23f4486838910f92d567458b5502b62cb24e3c9c710e53ace18180209d632fc40528b1c84270a0410947518ea20082586c749004127262488942938f23dc1c6890c92270c0c1d645b78b6e244c5864917981a30fc0518b40916f15342a7862490ef21dc6218bca90ef16242c38c5a909b22dc426887708e221e2426c47d109922de43d88b908e622da489c5b71612029c589490f921e245c4e48913138d249e1c6838b1005047e493815f02c22cd208dc11f0235356e1f88d4899770db46ad8cba9d5f0fac2c28cba87db0dc41f64ead82d6215c06f84bd097e10ec2148c170aee282428d837f060934160148d051a65345601e830b1a293aae2af8cd10a6612ea2cac0f90b29046e08d80209c0f381c19183490642027a708c32d07d6393a292c525118238443844e9b9d563a6c5664eab826604c45794ea9882a104462c4da38e2e) (q (ReplayFast.packedGroup 6 0x18a4253804d057a0adc15d82b910b213ec64b8299097a126c69a8149119a1e84305860910420f3c40a83550e9220223d0c82d106a1f543e2840103ca089429787a089f701343f887bd09f521663f887bd009a13ec36f84b90f7210b415e801f0576338c0a847f18f7a1dcc36f804d0fce1fc43f984068fe31ef436f87730fce087402682991a6a1fc43f487f3841232ba3f8c2b70576181c3f083cf0fbe0d543ee87498a7a3afa36fc7bd0f72013436f87f107a11b7e3de804d0e921dca10ec7bd043a1dcc026801f1c06054c36f87f3091a1e0430487828fe701343a4c7850c061e02246c54d057a15dc2d08e36843b1ee415e801f1c06054c36f821d0a9a124c3f88d610aee38da10ec6df003e054c3de87b9009a0af415d848d0fd21ebc64c829519c608743f987e70a7a181c3ee87e1079e1d223d7c4070fcd12363dc87bd091a01343d784fa901717cc41f47af8dbe007c0a98c99043a137c24781890ff1123636f801f02a601343d2880b0f62326410e87ad09be182424687ae901717dc3d647f1892612ea3dec01f0f7a080435e87f10c611fce26f848909751fc63de8201003e37cc156825104c605423dec7f10f0e1ef402687810bde25543c147f18fe21ef42a7828f055a199413181a68fe31ef402681c7040a1e0c3c085ef0c0e1e1c3bd83f31a691ef602687850f02180406d877a8f7318a415b8bd68f43105c36c8639035d1d261aa87de8d7b347435e82ac8dbf007c0b6814c8d7b0a240a946938392219233fc3cf069119b641a8477105111d606d854486f70dec23a883a8c5311a4755862888df11ac23787808c53013431484f7107518a62aa804c8b2b153c2b98a08870f0e1c3a7459393862cd40ab8b288aeb14d42234571944e042a23ac4750f01158672f8a708abf013467589410ae6101a2abc78101da1f0a207c2bb097a103c2b98cfc87a30f4441e883b0bfe1f9a2a2c545104620942fd88208a8b151441e86071081151630085fd107513ee203883f0be620ea239c7bd0bf21f22207c7a10f3617bc3ce4407880e17dc3048842880f1fb42f787e887a30e543f585fb0fd10e56304860310810e2e304882286fb1d3c189874882470094091437b88e211cc3c143358242119a199c25b02a10cc63e5874703e608bc2ca87b48483349c085422d84821e3c11687b48483089c112878a846f35cc5044217831a1e3a057c1371241013615b8bdd042e02bc0268e190fe60d4c1b087f112721cba026cb1d042e0c540578241157208dc026812b092a37040aa8161097a3002026c217048200a40268bbf066210c42068d0502c23002198c039003e005424d844d021e055402b86470c961a946888d6f05bd090615c8be8809b0134098836106c6242a11bc217062a02bc55c801f002a376c1a0849102222efc026813106c21dea057c2b7057202bc3f782fb042e007c00a83170682376c24887770f720444402880901da2ccc0c68e6c842f0fe41f98217015e0c4c11b87ee842f0aec15c8349056e3154632834506261fc2057c329056e0aec58e8241042e028405780b1067a141c5ee801f005a0b0c35186511a4a016a18bc8031016099615d82b906ca0d6439880731001090615b8338847f14ec2204237865a2fc210bc303056e0aec19c833d0a7a37e20f9c7470f9608dc3f541a9913e0426112823d1125040e1b882b7066a0ccc6a040bd843205b4725409b88622c5a037c0ad017a026a034c429087610f42188075097d01960d480691105004e03784b9034e004c2d7800f1bfe07cc032406f886210f417d806e819700dc6d4406585e2154475640138862032c58b80cb087a10c42068065002610c41c58bea8197103425c8103034e08fc00a8597060a032c08480a513be0904552410980262aba081c43d1456005425c83050206069c1204103821200541828369072a08fc0818013004610f42c08d0101962b741bd8ade8197004c29d80151c7a16fc06583948207004c0818015087a12e4182837d042e340413281a7062d09962a8854d1a5a03044264217802a0c14011800f097210340d382c50662085c18b81f30d320bc435289df145e310451e423f8972069c11f8a0d062d08fe21e8b0f0a76004c13285750b7e08fc1ca80230b022c541b58eda872b2c74009843d081a2f742cb8eb11bc62f3c37a8bae848315d474b41098a7612e421e8013034e04242a883e3002a0c1471e83690b7e220c1bf839507a2340412043d18026008c2c08ed917e2032c55743958a76004c00a8e3d0b7e12e4182836907c6008c1e8823f072a09021e8c013002a103421e830506d20f8c01185810b2e16a45e9410980de0054007843d08620c140f982f105f501be08183d1062a12e4203861d00de069c084440787a2040c21884b9034e0424755806e821304246bc41299dba339c26e4109885210c471f81290212339a1e8c31507e60c540098023086216045f58b1707c62fcc1b585a90717029434086f51751042672f8108842f085c19884dc821304246ff857511050dee1f385a88663154418bc015060a38f41bc888284f70dec4414265802a0c12129c4651dba236a009c013002a0e7418a4013897210c421e85b9002639241bb8c16842f12e40d385730a9e005421e8431097214ec4418ecb042e0a545cc4241887a10c45a28b4101962a2a11fc43116ae) (ReplayFast.packedGroup 6 0x1f842fa86070fda1fa4299813f19c6179a12ac1e5003e005412a826708de09ac136811284cf0adc02681e904ce1fac03a8bd90b0e2f02237c1e904aa01341e8846f1bb617fa237c01f002a1bf44a84267848207940f48075009a0e9c3f087e70bea181c3f6813f0fd1095612081e503d201d4026825504ce0e9c29d85bd0fc215cc199c7ed0bea1f9a133c1e900ea013442c87eb056e2f642c382bd187e110429a85550fd109560f2825504da07a403a804d056e1f9c42c86ac84ab07940f48267066609544984333809a007c00a810b144e0f42133c25b126109060f2824103d2099c19987ea84cf07a403a804d056e1e2413384450fc611bc7054267856e013403a87890cfe21dc0f486bd0d261f8c3cb877301da03ac1334797892e1f6a133c78f04ce1ed23c4c6bd009a01d415b88770b02007c3c4879584ce349a3c4c1e90fce01d415b86ad0bff013400f801510b21f6c24b81108483079415b804d00ea17fc43b824104ce1af40b482b7009a01d433f86030d2620ac3e180ed0ed312c43c0467f9856161461344b186821fe2141c2bb057219fa120c04d0c0601d412086bd0d261e6c41584b10505090615b804d00ea21dc00f801504820adc026807510ee007c00a86bd144e349c08946bd809a160435e45ff8bfe0794199c0750b8209b400f83328bff17fc36c475b8a86112236cc04d0d7b07a41e845ff83ca17fc35e86df0db21d3613389408db31b7c36c87c700ea1a4c417878501da0adc5d94693857a0adc34946df80ea0af415b86df0a6a1ee422046df803e00546ed81110db30d043fe46bd8bfe1e7c0c7883c8d2714d422445ff83ca01d400f85c10a6616ec2bb85e784da0542141c2b717b107960f48075009a1d1c2f385ff0eae079430285f90eb21d6c29985730b7507960f287430bfe376c3ab41e58e9e17fc3ab85e703d21d1c03a82b70576079434987590b8214cc111833f0b7638e43a585770eb614c40d78745050619e2349c5e700ea013415b85008c7316145e945ff83d21d1c2ff804c8bcf07a43a3804d0bce1d5c2ffc6090ea9179e0f48747009a179c3a7860d0ea9179e0f487470bce2c7c39483a50e960c0c15d82b91c3e072c1a683570e99179e0268303056e0aec3ac83b10bfe1d5c2a2c537067907a606d81e88a5f20ec41f85e7107907a606881e888cf208441d835f1011086e2f8883a83d307a403a8303056e0aec10d85c1075a103e29e833c843701342a2852b01aa086c410880906c21cea10dc01d0606031c04c840f009907a603a804d060600740f4821b04c20934131809d018e035406d8545075e14ac233852f0fae20943b48cf3101914be15b892709ea316a295c3030a6e3ad2207c303056e0ebc24687590c021d3a10dc01f1d1a007c125821a84ef28a42d2421b8a5607a42078075009a086c3cf86010a5d086e64f8277043613d415b801f002a29b45a18a0902b230ac21a81128a57007c05d41e983d2034400f824b0606007431c80c7013107a6111825d04c2093413187c30eaa1f4c41e852b018e035406d87670e7620840f48e868c731d5418182b7091a036c1d746298516389a2c9c4ab0f2d14065e9846f8b0a2f62207c2bd0572103c349846500ea0adc356883301a21d5400e8303018e026447f891708de0dec41585350a01157e41584b11079103e03a8303056e007406880c701b61ab404c840f04c60ebc2468754881f01d415b86ad0eaa00741818099056e103c246cd01161d103e181801f075e092e128815080eb18a415b807517ad078e00f816d02a102ee125815080db1d943a787cf00da1cd203ac07503c612ec21680bb081d119e770874e881f078c03a821d88ea01320f1c21d0256013415b81e30abe123423381cd038a19942c9840e88cf01d412f821d056e18e43cd87c302fe03a43d68a43148e119a31cc04d031a1e74303852f81b61e52246c1e3043a04ac2af8075040a12340c681870f121e8468e448d80ea08142a6825f043a0adc3cd87c302fe03a43d68a4308cf199468e41e380ea007c13181e3040a1af20f1c07504c61a4c10e812b097218a4253804d057a0ae424d848d08ce13841458d1d1dbe078c31c852f106220ac2f7882c8c731f0c3e285ef0f91123610e812b097201d415e82b705720a3c64b8edf0dbe12340c3882b0837106c3e1448d856e1ea43d1841b81da2eca03ac07502da123420d821c8abf007c00a8a9e80eb123410e807508371e3c0c687e680eb013403a841b02d625041e8441b80ea123410e8629094e013415e82b909721f8c3f3818709de157c3d280e708361b4c36d82a70fca325c4494075891a087431484a70f6a079c03a84b90fc614be076852f08361b6431c81b080eb12ec246804d057a0adc1e8853510b201d22afc04d057a068c4a083d1080e12e42af854f1ac1224e6ed87ae90cb398c07480eb0f7d21663ed849107a11ee624887fc891b1ee410e8191091a0a7402684bb0fe30f4424887f889f70af415b84bf097605bc2ba426984d237ea246c4fb09191e8615b87a10cca27bc0988a4689f713ec15b8a2a891b0adc3f88a5509191fc6150804c8f7b0d5440747a193d604c452146df803e0054218811089f72944332448d856e2f045148664843b1b7c10e854d0fe20adc6578ddb038a0824332876f091a1dc41128bc0843b1fc436f821d0f72))) (q (ReplayFast.packedGroup 6 0xef440d41f3899620e20f4c4c90f55079e15e82b70ae907961f181fe83630d7c1324109847604220d7c531035d066e15d8eca827317dc4bc40ef86420a02036c58100d903ae1858dd281570af415c8ea6810f21943be876f01de1db2036c07d00da013404387e10c021f9a043c06d00fa021c07580830fda0a0c3ef80d70fba0d5c396406d81b6021c041830305760ae403681d7039e0a3c146828902720a9441387d90ed60f7c29c83510f92206c1188e9480db021c10282ad0606007c0368151049e0ebc00f80bb097e013404382550d2614ac05586010f361d54415892711f902ae410874f103a249c2558bec80db021c10282ad04c214ac18183af049a013404180ab0446031c06a85630a0e271c1da819b0f9e15b4036419b803a0c0c04e86011dc21f4c4048cf30ecd02ae41f8601104d021e026819b0bfa020c03e821d0fda1f840438295079e1f7c1ae80d70e59021e026819b0bfa01f410e87e1019201f410e804d033617f43f080d300fa1d7c3e5856d056e1d1c0f98213010e1a2c33180ab070a0e3419c87dc835b03f4222419b809a01f423a87e882730c0c0ec82890afd020e041804d0b8e14bc2f785e91081020e026801f002a07940f480eb0272376c0cd87c70a62159c741846901061ff20cdc04d03d203ac09c85290bd2079400f80150ace3a0c23487f901070d042458111010504e640685e91011020e0268083105e20f43e38785106e079c07684c9054e1b7433d81b08107171c26e85490bd215ac3e1882b0f0220cc0cd81e701da100408b80831272205418c863b0cf21b4c0d685870831020e3e181e70336152439d8e8102722ef433c85cb01061a0a0f4c1e90bd217ac41041e9907a17d441241e580fa01343f585e90fcd01f603e804d045e0c4c3fe40eb856e0aec2a2407d80fa013430183130ff101f6117804c80eb013415b807500fa0284075824104ee0d545ec81e50c7221120f2c0eb009a09dc19982b700fa02841aa81e503d217b43e3823b178209cc10c826a866701f405080eb04ee0d540f48075009a0adc28087ea84ef09040f4804d04ee0e540ffc1ff0665028e5e08ba301462c3a1cac24103d2013419bc1ff0fc109de1fc8276848307940f4833704821fac075807d014201d402682bd056e0aec1aa887704e6338c29b87dd071a2f4a19bc0eb00fa028403a83030a6615cc2ca85bb038a387a120c24100fa0284075835500ea0adc19b8bd886ab0c0c15b82bb0a8a0ec219bc07d04860adc1ca8c42848301f405081e5003a07a415b87c704762f041398295160e344c135422f845e20f43068824845f180c302882083cb376c075c1e9009a0f440f4804d01d608bc0d1853f0b2a101c40581e9009a068c29f85950fda17c43f0801d00fa0284181807503ca027415b82bb0572123412083a507de1cb43ee834906ae1f7a12bc53d056e0aec19b422f83d2095c3da822f056e0ce43ee836306aa1cb449c87de845f01340f4807d07a608bc3d743d3856e28a2117c5730a9e028418182bd056e0aec00e85a5141214f41d683d3178202641178c990f95095e02682b7057617cc207825704ed0e5603e80a106060074135809d160e0a5213bc07d056e123403a85c100fa0284181801d1c8109ae15b848c84af01f40508303056e0eb412b8bc1047608a43e487b307de0a5212bc2bd056e0aec515827681d701f40f482bd056e0aec3f480eb04d61f1411d8a2b1452095a135c07d03d21fa403a82bd056e0aec0d181e50faa08a451582578b4a2f02120c53f03460af415b82bb1a3228ac2d241e58a7e15dc12b85bc81d7013403e81e90fd20e540508303056e007441d840707a60264246407d80fa03ac12081e503d2013413583d10c12182c1d3882084d701f4075824103ca013413583a7072b11bc411426b80fa1b62133c2bd056e2ce203ec26b01d609040f28075009a01f41d3813f03ff106c30685f7104d01f6133807d01d607a403a804d057a0adc00f801503fe044436f85350c0612c20ffc26b03fd099e02680eb02560e54133426b88e603ac02681e504d601f436f860303d201d415e82b7003e005467c853509631fc4220447381d60134135826780fa1b7c30184b084ab007c00a8571022501f612a807d04aa03ac12081e500ea013423986d9074e14fc677826688e7007c3ca425583d2013412a83d104aa03ac12081e5009a0e9c1c5c46f07162082237c60d0c1620ea133c267104e17cc41142678c1617e4421425584ce09541cac1e504820e9c075804d0fe60e5220dc83f0bf220821cac7810c1a1dea135c54d04820af415d85a5038a32ba12ac2670a66079412083a704aa10340758075009a0adc1358515148616f4136886484d714cc2a682bd056e0aec2d28a09027e15dc23980ed183e08943e785f90fb1099e13387fd04d60d043c2426b81d6064441e426784aa03ac02682670c060adc20d426781d60134301876884ab03ac12081e500ea013412a82bd056e0e9c1338d67103a182c41642678d262074306882a84ab03ac0268255105e180c4154255809a0adc03a844503d203ac34983950fe103ae0f48075009a0af415b825501d61124222853b10b103ae0f487e304aa09040f281e900ea013415b87e704ce1fac1e884ab185609ac3b980ed01d61ed43a6878e84d707a43cb886284cf0af400f82bb074e) (q (ReplayFast.packedGroup 6 0x203410480d504ed099e15b8266866f047426f4317862e20343ac838910490c5e49383870e9509de39f83611049020e0f1808284af1d5c39483630e95092e0168b0a847f13ec09fc4910975020e02683030756020c181801d01aa0aa406880c7013216dc1e9872906c20df2026c13f01560c4c026853d04530aec15c835f062e06c4411835300e6205a026c13f01560c4c15d82b9009a09fc2ca81d3069a022c13b421b87520d7c203404d827e02ac189804d0c2a077e03d80d504ed013609f80ab06260c0c15d82b9009a0cdc10d8573138e077c2ca81d3069a031c1ee41df83be04fc0558313009a0cdc29e80d11225077e09f80ab0626013419b81df003e170443f824a83cb0af415b823e827f25542998475027e01340f181e4827f04fc299854d057a0aec30e859f062a07140e781d10aca122c26e8e76827f0e9430e831503be04fc299830300f60f6c1d6885f079e08a45e3826507de0f7c12b8191107d099641087e103221dea12bc26507de0eec0c8881484531344299831510be095c03d83bf08ce106411481910ee1106620c87e088cf1f9c11487d2879f14cc1d2861d062a217c1d6825703be04fc03d844109a20f3c518824e879f077c00f849302a10eb629981df074a187418a844109a2153400a859d08da07f40e28565092e33dc1d68493010e08b451f43ad8a660e9430e8303056e0aec1d643b1892202aa1d2c1df027e01340f184cc83bf077c0f1c3130155077e0ef857303c611cc23641e3874a01340ef854f06060af400e8337051e078c1e785a10cca0344063809908ce16dc1be86070ead078e0d281c503c60ab21d2c1df0ae6153c0fe82bd057618542d685a70e42338c12b83a5045a28cc237823b0fb90e962d681df0a9e18442d7872104ae295c196831683bf13e42cd85a703be11b40e2856509f2077c26883a5062a0ec400f848b09ba25f20efc4f90b5e16b418182bb04fe01ec12b83db09961c840ef80d5020d132e12b80d1099628cc1e944f9809a086c266804c88830af415b8491088113460d2857708d90e2e3e1838b0f1513364aa81e489970c0c00e8a13013a02642bb80c704fe11b62a68533141108b611687cb08da1eca258c2bd056e359a249c01504da083a11dc23b0e8608a43d9423b847608943a243ad867a0eb2238c557105511be2a78303003a09b406980b30182034420d809f066e0694390804c88d70c0c2e883da87a320f43f581910f09099e22282671789085e0c88216877f1d043a381910ea90ec60ec81cf0e410e9e0c381910f4907de0fb8840868305dc142c02d1bd1086e10d8843076220fa13fc3370c5a01320ffc27d104e07fc3b5427d84fa1d941dd876284fb0efc1e1880e84731e0c75d876e844f0c0c03d83da84230d043be420981b601f20fec2bd057611ba0fbc83b095e1e720f8cc970299046618185411d6903f629d859481570c5425880ab0ff609f407e81f103ee1f6c06a872e81fb132c3fd87f90ffe17bc0268209053a189c1e887070db61a24108811901fa1eda08cc2270f9a15dc11187ff003e005400c801d047608e45868791074e05240fe84e10f4e1fd414281190fed03f63fc88cd01f9089e11282270f6e23343c8421184fe06240c787a70f22052410887cc84fb1fe425880ab0ff6082426685e50c26186c3fe87db0a3e07c42a3870f0d2a007c00a8019003a034c0648b0d0ec2090c13e4209857a0ae423484710af61fda07ec18f0f2102ae05587ff0c2e01b424987fc815712c410480ab0ffa187465740ab896202ac3fc87f70992160403685e901fa188c3fa87db095611ac13f8e330e461be427c44cd809a182426544b18962132e06d87da89631dd40c887f887a3151c29183d10fdd124e29984758b2a11ce0e2892c82430af415c812088df068c29f851a88db08e43c64407880e0c5a20dc5730a661b8220cc7df06a61f72207c1490fa50e2e25687be866f0e2c3f087e90c0e1f9a0f2c1e5066d0d7e0d8831712720d7a203c82306a6205a1afc35f0f790fbe3ef83bb0fd90f7e132878687a716dc3a5421b843617d42f788228437086c41043d1856e0aec3a443a98a7a0ea21e7c53d0b290ea615b82bb07520cfa1dec7c301d21e6a1d8c5ef0c0e209a0f9c3b103e620fa1d8c4cd09a220ca132c265077e1d721d2c1dd03a21c821acc81f06b2204a132c3b5077609943bc4395901a12ac4044105820a0a9a199c3330eb10e3625d8e17097d08f641e87c3047a1f9a1aac37b0efe20cc23e883486a30d0407687c309561f1a1a0c78509561e0219ac49103cd0cce00f8015003200743a884ab0ea90a9e15e82b70eb50a9615e82bb034639aa146c54d0a9e189a144c28910760a24419846d10550a26336846b08e220b207ec49301f90a1615e82b906690486090848f08c90a060e581db028506c618b81b106c60d8441141b18e6a06c439e424f85021ccc127873085030a04127835b10050a064078361100109de13b8255101e0d9440b42778e6a1cf41ac873280f70c0c15d82b906920d3403d83de84cb0aec15c807b06a109561ae835b1045093e1ab83530e690936148885684831344142407d80fa01b43f5408380da020c42240fd857a0adc0f3853501fa12fc220422f843a1e7c2c9879a843b157c25784ad105d084e41e82b7097e1e6c222826701ce1f0c123895e83ff) (ReplayFast.packedGroup 6 0x6bc1118170819f129c04e80a3107601b43cd810501d20dec3c08117019e1f0c02680750bca2304383871f0db61034073843512be06b42c084b70dde19dc0ef87e70362089420741df889a013403a85e5053a18540cb883f03e6090427f8450835b1f0c055804d00ea0af415d883d04621f4c671815f86261892067c7c3009a01d42f288c10e1219ec15e82b703ca111466a883d01ce20244af8e81047a092439d80cf0ea903a605582b7092a06b2051c09d01560adc15c80a3092a0bea051c09d014603a40268075056e0aec15c80fd0c2a074c52c84e9069a29bc2e98a5f068a0e1a074c0ab0626077c13f40bb81560c4c11440a3813a02ac0268075062618bc154804d00ea02ac189862f01aa02ac189804d06060adc00e80c701a20264051811904ad027604e80bb0156013403a8303056e0074189862f01a2031c04c80a3066502ee05d809d01d2129c036844d009a01d42f282b7107620ac3cd84010a42057c24d878114ca078c0fa870d0dae1074073847104be06ee29f859504fd057e290804d00ea179446687c311821c3436b841d01ce05c205dc4e9089a03a404e80bb0156057c18980d9045102ee055804d00ea0adc00a82bb0572068c0d281d3038a07445328a6f14a6126c18984dd027a0d3430a8ccd043608ec198409d8156013403a82bd056e0aec05d85b1013a13a40af859f0626062e448822882bf013415b8560813b013403a85b100da0c0c00e879b04da09643aa809d04d502ee026807503c606aa036c15500da12f405d821d0225055e02682b702b6057c60f4113856e01345ec40bb80da03a40aa84bd089a013403a82bd056e007c00a82bb0176126c0c58a6b14da167c5e581571856044c0dccd7303f9062e0aa801f002a057c0ad811f022604ec29f81f70375047e0268075057a0adc15d8a43183e291c2cf40e9889a0a2205dc04d00ea0af415b82bb14d22994633859f02be30fa036c155017612fc05d806d025605540268075056e005415d859b01d20dec712843114d2220a074c04d00ea16bc2cd8155056e0aec59f8e7119fa03f40e68e5f14e2291c0dc80e9077a13243e440bb80da04ac0aa818b178a047c0fb820902aa013403a801f01760a320fbc155003e37ea08fc04d056e047a0c5c27700da013415b82a70316055c0af8c2a8317063402680750bca20ec77487c280db0554055804d057a0adc00a827700da0a940c5850d14ca3a2c24a8e24831701b4152827702aa02ac02680750bca0adc0c5849504ca319c22281f701ce084c25787c702be257a0c5c06d04ee013403a85e5031608d41538238846b1e041528785095e062c5e5804d056e29b40aa82091789062e02682b70f020a943c284af14da055413380ab00ea0af415d8247046a1dbc3b88543054e338c654818b0f0d0a960aa844d0156013415b801f002a0794258853b092a38943c080fd09ba1e1c2648a71046d01b613b81550156013403a82b7097e01b424a8a6514d21c82036c155097e39c43c0844d009a01d415b80fd0e42137403687868507013403a85af056e294c52a872084ef11a41af42658a86040475b42099d9a0a920f4c0cd075d06c61d3837d0fcd06760f987ad03e607a43d8418b899231aa06cc04d00ea0adc15d853d067e1674504408184ee1cfa03ecc51068a3182036c4c914e101360f18081009a01b403e80ab0c5e020e24b835e810301b40f182b90576020403980d90832020c132819105060d4c40a408180da013403e81e30c56020c040835f041215640d884bb051a005415d82b9031633dc502418b941217441a480d9049d020e0f1804d0f0a06c43be852703161d7403687730f020d7c03e82090ab2179415e82b7057602ac315848b19c6020c3bf87710ef2152c200819d0ada08ac2c8871b0a060c641d2418b86be0134036807d0412156415b82bb03160e241d2c33d0eed0e260c5835f009a01b403e82090ab20adc15d833d050508462e8834d03a628220c5c21107120134036807d0412185c15d82b903160fc41a4418b865e0cac196808104120d7c23481b1009a01b403e85e5102a2064408881b0a9215ac055858f09161c6c40984c903150e26108832901020d7c026806d00fa08242ac81b109760a3418182bb057218ac1d5832d14f628242e88349102a0e1e3ef81910ef108461968329016a078c1a18081009a06c425d830305720eac1ee8c71068a3202040c21101b20ae415d80730102078c0d8880510220d4c40e40d986be0134036807d0412156406c4081809a08441ca804d060602ac18983ab010206c410e82b7019a0c5c66c8ba104162aba108c04d06be01b403e82090ab20a3415d82b904220d241a681d3141217441f8862a84230e1c10881b100da1f9c25587e284230e240d8804d04210e260d8838704ee01341af806d00fa08242ac82b705760644415881506ae0cf41ca4387809a01b41e8437d830a1eb21afc303056e392405541b183620ec41044283901206443ee4209809a01b40f3c20900f906c6026806d00fa06c40f3820981560c4c31741b181560134036807d062618bc29a8069088101b602681e300da0c0c15b80d1075e0ce206cc2b705760cf2041c2bb05720f641a4406d809a020c10481b10c360364141806d103221041ae873e8363082406a81b084ef1cec25587368413020c026861900da))))) (q (q (q (ReplayFast.packedGroup 6 0x320208fc16d098504661bb804c8227036472f8cbd0099044605a81731b05005600a839c820b00546cb4077802a01da07ec01505d103e600a8cb681db005469040e9802a38f206cc0151c45008600a8020819f0dcc1ba8883098102ee42a86988157005470240a79ca60b02051c36f078d027e32288e2813b0a3c30a8d34810f174c094408385420662040c0a90dfd01f626d85e280f702dc18780a5194501d62a08d4e80e7128427484fc80db00546ac830480d304cc553404d802a0c1200fc219015a0076603815280330bcc1768dad05d5005600e80150a3a02ac00c801f094e110415b82bb067a0054026882f0a5a2032026c0150a5201b200fc04d00ea006403486170c32007c00e80150a3a153405582b700e6297c6308a09097608fc2e7849113922f1c6318c5f09da08f2039c0150a3a020a034c0ab062601a2036c527100901a600f801d002a147400c80ab009a01d415b862b044e0814630813f0ac9007e00e806909760adc15c804d18a20ed400a82bb06920d1400f881880d302ac00a851d00320cd422080690032013403a861f00e5007e2938810802b02ac189807d003a0064055804d00ea0adc1af84910ab212ec03d8083002a007c0408c610146007403682b705760d4c36a83950139020600c80ab06be007424884bb009a0c0c15b82b9010e0d14628806d06b60f9404081e91895021e026807500320d7c2ac854d0156124403d8083002a28242b4848b08d200742f288151032203c408881307ca12ac200858f082e1a3c38d401580fa013415b80150572068c52c8cf714be290c1a2809e810701ec00c854d009a01d418182b71b3211ac504808714dd01ee00c854d009a01d415d82b90692084403d407d8032020c055401f803a00642a680ab009a01d415b801f002a0ae4248855909760444504846b00fa30ac6128c29068a028e40a88190956204203ec04d00ea00642a68559141211ac0558491056e0aec04f833d00f9027e3dd881101da1de203ec01d0976013415b82b9013a0d4403e409d903a0d4c4024087803a0064055804d056e007c00a81a3038a14342b2885f0922044425d8a4314d613a4238401d803202ac0268075056e18441af848b09ba00740e781d114de05f40ce401d803202ac299885f009a01d430e861100f6089c268861f0a9a0c0c15e82b705760074236859f01b2167412780c303fe027c62b8c0b178e029c06683be80e7006429984d10a9a02ac02680750882166c14184b903fa08b2036c821104a12ac40e401980da00640f3406d803201cc0368283010e1f9404e81a3034a1f0411287d0813b01b404381e3103e01cc02680750b4e0c0c15b87210b2a154c698883910260eec530408780e6013403a85ad01561544390831301390066039804d00ea006431085ad010e15440514087809a01d400c861500da20e403985ad0c42021c051c09d0e41021e0268303056e154c6988a61018e09f200cc073010e12fc25d80bb019e03a400c8d6306a900660438073009a01d425d80bb019e186c2a78303057a0adc00a8019003a0ae42308ea90b9e074450480a30756034418b8bd281d3021c039804d00ea12ec05d80cf0c36153c18182bd056e0ae453280e908c2173c50480a307563164068831681d301cc05d806d106e1f04074824901a21d4a074c06d106a013403a85e500e6021c05d87c111821c2436788370c36207c41984bb019e12fc25382b701f230fc40382610231033e03984a700da02ac02680750bca0af415d8469085a121c6718835106e1f043e8856d0462149205dc1f9097e09741c64087815601340af807480e701b4055807306be021c24a812110661e6441484ad0225021e039808700da0d7c05584870efe02ac2438833031a1e62043c35f00e6013415e82b70572126c043822f18a202ec51d89cd1a2a2e4205dc2bd003e0ae40f8408780e6005400f810f06be2eb402682b7017630ac0dc8086817701cc1af8bad003e06e4039835f175a005400f810f009a0adc0438a43046e01cc00a801f021e021c08f822307160d7c234853d009a01d42f281570f3a1e6c3b687931182085c38480d50cf63a04395407380da02ec41a80ab0626207c15d82b906b20d9403987388177033c05583130aa204841af8487017608a40558313009a01d415b8015141e083c06c81aa819f01b407480ab0626013403a82b705760ae40828adb0316033c41a84dd0ba60d241ac40cf809a0ae415b8a5914b602ac1898075057a005415d8121035a033c13f862f0b3e03f410741ad82aa013415b82b9053a06b462784f30ce106b60558121009a0c4c03a8015090e02ec154820e8317055469986471942013415b82b918a636145c6410582aa041415b804d15550416055831300da00e469980250c8e192c3528d1105be095402340e981560c4c0aa804d00ea0c0c15b82b918a22b8c01c8b4301d20b7446f82df060e31ac1a18d9918c103a67048d32819f068c0268075037618ba05dc2b705761b54114409d856e062a036c06d013a02ac0268075056e28a4515872106260134282807480db013415b806d17b10276036804d00ea0adc5148a2b17b21c8404e40a38a7a150425d409d81560c4c25d8119017501b604e84a700da013403a85e5057a0adc051883b0f3604143e181eb01d20dec46087090cf6033c22485411012) (q (ReplayFast.packedGroup 6 0xd9401383f30762110c54643b192522a4a1b2c141150e3a741b282f3059e23a41f58b32875f054419f83ad004e385457943ad870e2b321d5caf513f627dc02b4201986a2934524820115990ea633082c6874f1554600432f8d722aca184cae706122bd215cca8d05722a2a195c31111ca0d1473240478b1a088c023427186560cbc13843a595da27cc4f88056873b27a44f6805715c50e264948aec850b2ee44948aca82a30e140dd8389073a0a140138e5d071a351c32f8150850b2a9c55583f902ee05641428e1315590e761c4839587f235221c6cbbb144a288c02b438b948a290402b8c2a87130e245dc802715650e261c281bb070e38545534387804a3a74490437d95a227944f0805686f7298c02b8c6686f30bbc634800f08450b5620682d486df0bcc6af80310032108c215831b0696076c23189ca86cf01dc42e4365977224a4595436385f239a21afca95151a2a2c6d18a9086bb2a546608a8a86b3009c5574355804e2b721a8c02715e10c5e2778316867f06ec5894333967a2e8416341bb86662c0c1fc8a830156384c0dd433d9b421c420ddcb110376340c6c2433386662c4a19ac92916d90cce58b8b0306662c3c19a8a8286670ccc19bc3f908850cd613280ae86672c5c198cb0312522c42193c4eb1ae901ce5988b0500e62a1a090c12118e10bd66dc81e683db32840f642c182820b0214bce9900c1080615e885a823f05ac08f84c10b662882034c069156505461008d32829b115c6c789cb0695010622686f2802f005c02081511bea05320c6c8571af201341488dd08307060c0c6841f0e3109c613884a30d62135c26a856f08021ad2138c5490a96136210cc58711a9085e2e984dc83b3103423d80f706520d9a0d9cd310205059e65086b700c20f140b984e2829f05b4072410f806235e421e816b01be06cc08740e58432085c4d3815101de005c66d40e385ea39bc2178e0f093d02060b38080803729440b6814f0432054400d80e301ca05f449d81d9038e0a5c6d385b504e21302000c00117290bfe59082ff01010c660ae81611795000663886c90c8e328432786f70cea29cc0008c7080af058402b82bd8c9e0af432343178b921782182c4111b250c0e07d88c485d702ac62c42e9849a24aa000ca750001063e0c789688003000463942df8b023b4a088c30b02210b761ae83c483c7078c5e9427584e609d40b781bc85833a7447742bd8cea1bdc6508000844308843238a388577078460241d188ae0672076c1d303a2010c07642b9805e0a1e1968da50e2d07b60f6828281eb13cc07a41ed8e160f0463640f38266104407941ad868a06b44d74081815222d404040f5882203d20e1c0b5003d045e4cb885a8077052426f400182c213a4250817706221b940008cb90e161c4463681ed09aa045c440803b050e070a005c00b00990a7e2e18cdd087e0b5a13fc2cb1cdd04be21c84ba825b176c2bc804c820b05b44a340b982ee13bc18685c9011a34ac0ac892515020a143278647025e04b433a86f71942065c08284d718da0a7c2a5840308a602e40e1422982da08a471841638b1209fa0afc163198a057a114c0ad017b08a405e42b7909622e41b188aa849f25c412782b70c1617e44e942b7849e25c44bb85f112e50a9e73f8902854b02b472b427792c6266c2f9899e846b05ac25f420182b208d20d2c1a504ed01d62a98074828708040a1428f885233fa146c4211bf90a2645b855c850701443194253880a094a082c4ef1d9102fe08280be84ff02a42d4427d8a1214442df41cd839a07740a1427b9d660c9a13bc57d064a146a135c34910b9099e1bc827a84cb00a40168a82844f099411388b90c16226a113c60d044d099645788ad0c122262130ceb1175d09761eb820104b9091e1238bce84bf1a0458b418584be226c43c81851111097e12f8189030e21b212fc86b0322221a115ced504562704304896e8457180c30085fb12d906a60d4888b111e08ac446425d8502050c64d83368133308c04c425b81d233c212bc5d307ea18b212ac8a5112a1824453424f92e226fc4dd85f312d507d60fa824f08fa22c2127c8b908f222ca124c84710ce0d8c43442479bc62c7209cc9750e02274409c85fb12f5090e62e859716ad029e19680a6848300dc1878db30ca6018211fc29b1a6908f63928d551b1108ee3258d111b6508e61a183c4846f0574663423582ba2ec2118c5350ac908be5db81d50bbe04a2038c07116cd08b6190838284530e0471742278c0e2272112c6af0c8a3622109c03d0425088e0528cba843b32bc0e38d3480ef01dc1a7421b9b02249210bc0ad0179084e6d08dbe842310f46dd41fb84b607ea104cbb70411083e1928020841327141c1850b088d07fe74e8133150d07f62b986130b7d07e62e38d1483ef26ec189899a810713dc04141f590f221d423b887a83e7090c46e41f1838a07440a18e2483ab07546738b2683d710f425e41e9955202a455741e7814a2a920f2c6f51755078e0548bc083bf1bd45e541bb950626b458a41b981be00820ccc3b9076e06620d8cb09016e2c520d7c36d1a4506b61a780df00ed06ae1908348834705b42db419d964e01b426e414f82da053a0ccc44f1c35062e6cd8cb082bf02a433e4111807a328435280610222386a0abcd87196501a609b8068827f0da402641218e2e) (ReplayFast.packedGroup 6 0x2ad2006c177000a039c10082af00a20cfc01680af006e04346c2819f03420032057c201000a039c0bb833f01b206cc19e8269015e0bdc3748af4815f080400280e702ee0cfc0168ab5021a02bc53f4269805a0e9453b810c83672bec53e810c82ef080415780d900a212840d98269005a05dc34686470d9109a610081b3065a128415780d906220144134836b07ca1a3434383010d321bdc2c085850b1a1c9454b8a8907fa0aa46db870a84d3343c54841b384020cfc01682690d92193c32386f7036509a619f80d902ef0c440bb81610d722ac20f6cbd501b3001402080e703da09fc253808d021a0364141828481b3010400280e703da09fc253808d021a03620c1c4311b75043601682af02ee0c440288d85015e1ae40c186550cb61a6c37b82c504e2341a06cc27f000a1314142816f10a627e44fe80df01b2066c6fb8883021a09a4260428581b203e408a427f83da09fc68780411b3a0c64141c2f50df509fe02081ed02ee0c4413f8d850d7219540b08d650d36390c68380a1065235745f6427f805a02ac1d541ed8082000400281ed040210c413f8025124204ac5d6823684ff27bc11bc16b034e3ab40cd8056840301040008aab1b0a009432a8d650d922f620f6c04102ee0004002831103da080411b8d85004a02bc35c865502ba359461f8e7b1b72303211bc9ef13d605ac114c0d90336086e44184bc840301040008201004a02bc1754201800202ac56e41ed808200045558025015e299c1bd4167861e059a0d9c31103d902f60b680bc8037221400d415194a208a20a7c031053d04f61798378822b05ac648410386fe0a9203ac37f05f9015e14684bc8083000419f8b0f1a1e2a0a000c005008210dc2628001021e131421b836f00ea040c0128bf9146e28d402b410380ea2ab419e8af880eb24a45568073804a02ba000c437098a00041c28073021e01d4012831102ee248435c813702c22fe203acaad12522aca000c437098a043c1f980310002110c076400181b20fcc21b8031098a040c09e8d5f05a610ac03a81150032000209ec103004a0fcc21b82f30002045407b840d12421b941194001804a1314000833517d504561b881b28207036421b8031098a040c6af82d3081a10ac03a80190229040e21b82f3020603dc20681158dca0e2457f4103822a2bcc5018102822b05dc494830913ea040a072c0e90b7502e65038cd101ed01060028437067e0e14262804101720dbc58840b9898a2c44039c43700620bcc00c84231abe0d1c21f833a80832c5c16c8330805705b425e4027933a03a42dd811508660b42002c1510082080403980e5004e001410d80051a1e0cb401689e713c62b3c1be83e5067a38d45658abb1c2608a41fe8ac7046e2b4a002c177062202e40158159124a1ae4323839d15be27bc4f58ca1000a1c4455e8adb0452384c56a83fd02be2b9205cc311159230a45238a43006e009435c807b0716270c1148c02804f04f40ac832b004e0d041a88ae70172384c1fe8af6827b05dc2628c33067a30b417b8e1307fa0c5c61b40e582ee01cc262833f01ca09fc6878a910572384c17b83fd062e2a5a072cb291a1e2a1a039c31100a213141418073050a03940ac813d057a009c70a836b07ca0cb4676827915fe02a40f3814f15b103962628387159200b419686fb06fa39b405481e702aa03945634285875a0a140138de715e50b56482867311ed0806020815107e60b5418f832f0402343c10d802d13ce0df44f180d9033633f46de8d9c840305dc1008159004e0d047098ae684030c445668201149e292c35c815501b2066c1aaccfd09790cbe0bb83111766056449286b90c8e3284709871115b50cae1aa8c26863f0cfc18f832d1a1e2a1c0178e130cde0b0c6858cb8863f09fc59442d58082054414183b1057a009c6f38ab2857b05640bb83111c2a1ae45704285870e2b72141c141067e032c13f8027065a2a4c09984ed082623e4339891081972ca419680ca84ff009c54540cb96522ee40658a8680830544188836500820a140bb82d502b209fc1ac836b07ca249435c86470c9a0a0c6618ab506c60ca46f08e7284ff05640bb82f90622249435c864713fe280465082bd19721c4457d803515d20d8c1768e73063609fa16ac17706220b542178aa71b7a1ae216ac2d5004a0e32142c15106ca010418881770762056470a832e827b05640bb83111c2a1ae457c407382ee0c440398159124a385435c86471d122baa039c3870509010619f807300820be418f89a906c6003c19582ef05da038e22d8dab01c6072c09e432b867e0c7c1b1844b098a19bc195898306d60f941c985db004e2a3454b834509de26da1c9c363065210bc0bb82f907fa12ec25e85810b5e0b2c65c86550d860e4c05085b70b3205244a5431f82ee08e418f8027152a2a5c250815b09d212d218fca91063e2d62195c027152108e61fe8d48808301cc19f8141004e13145488a9306d60f940bb813309da24241fe8a970b920cac54682f300320de41a1804080e70cfc1888b2f06d60f945438d850cae196435486cd135a2cac17983af00e626a418a800f07fa0bb44ca823880e70bcc039844d06f10ebe5dc84ed05810d961f98d4906c90b561be8ad100460b543724365875e0d941d8802707e63854492864719421c442218aea87630e1c553436587e6))) (q (ReplayFast.packedGroup 6 0x2154625416594ba0bdc3828457192a272c0078173032e06541508131187a09c461340f587e6384c0758c4a817700fc01480af15ba08ec62c40af8156017e01f8029015e017c6308adf189a3b0c42d405f861e02ec02f8c5118b62b8c1a2836b07ca04844d6405f80be0d1418780f50e2d02ee0b28c51042602ea02fc30f15b6312c01b802502c2216c1b583e500f61ae43238081181205cc6508c3b0386017a0b2c1650e2e084c3538d6510b6046455e416595b6216c3238ca10232078460440f58d4e1aac3578d650d9a191432e80f5043e2b7207ac36b07ca03d2044c03f005202245eb414d85b6048635586cd01eb07e41e240af807e00a405780f505ee1c146c7803506862f64555845702422f5442d836b07ca059c323412198ae058418786c70d7103d607a8bd681f73a7469740f581122f62057c03f00520fe470980af15c631846338137004a0c3c03580b70177046460740af87f2384c01f802901122b8462f803710b6191c6508dbf02323032044c23b155501264848863137500fe5878029807e00dc05d80490052022407a83ed17c9022601f80bb009200a405580ae805300dc044802901eb05940c3402987e600a41b88e131b2a18fc1198db2811300a44c381610d9239b4682864b081a34446d9812b093a02ac72c4049807e02ec024808901f603d409040fb82ca03d65f28bf51d420532044c0290d920584736820b06ae191c352820d19420ca405783f91c5a2f840f08ba4809300fc05d802901ea022402481b70c7e36cc07d8e9c836f359434d8d330e4a2d520c3cbed047a2eea024c029006e0fe47098e9d009218fc31e8d651b2a32844928377057630e2044c089130e05845dc82891a0903d607a818702cb139c5f68e6d02ca02940f28318830f03d4014803707f2384c5fc814d026e37c20a6cbf503c204645d540f58052261c0b086c91cda3414323864b065210346508d111b6604ac24e8e5907f238b45f981e1175102ee01f80f5029a02ac05d414d81ea00fc0a680bb96261c9405d8b10829b0fe401f80f500522c4418580bb05860ca471688550c7a28b4357865d0362386a07dc2f703be0a0c0a640f5963200fc07a82f7079600dc17b8d8f0dd200a40a6831b16260cb4392897f0d321a8c65086451b66061c030830f162903d601f8987162d00fe07d803f01ea06dc5688aed02b225320dbc0f5007e00b407d81b702c21b246ce864b0d3a2b320dbc08915960fb411040f5807e03ec0db80f515a22bd40ac832d1bce343457f8289881a077a07ac0fb01ea0bdc0ef8283029a0a1e1f98e128507142c6c841df85ee3b1422b849d195a126207ac03f01f603d20dbc03f01f60fe470981b71a7e2b420dbc0fb007e0fe470980f59bde35da01fc0fb152a2a1c01f8a8d0cde0d7c185835d07e61a6434f86a51986177416d844d0686395454280ab151e0cb41b6821703be2a5a01fc0fb152a2a1c20a89d9055e0a0c547832d1c3a1a8434c869f0dda330c07a82f70e0a115c7628ca7007e056c6c98a97036e0ff410b828915221604723871c81eb03ec54a80f5150d0a0e54a8a8707f2384c07aca93088a050407a412197ca00b4090815916aa0a1c61c41df8b0a32aa07dc0fb156904ee05481de81f72a0c09d816101f60a0c14640fb82c219044ee80fa8277058409d8221051b36744a68ae684430584320802d0d92191c352822107f20464005804d06e60d2418a8e93091639b44a6832915d22afc577885d016e13d41f480c31195088657c871715d504ee01686c90c8e32840b08641044203ee71d8d9d081a27f44fc8af3093a1c1464a813b007e03ea110c3f90232384c5618af9044237ac7688ad885070fb455641218296191c3528d9d024109fe2db818484e3037c0b4891b060508ee012885b026e08ea006c00d0099091626e82e3048909ae25e826d097509a618e812e846314ec202844684370f3410d420188ba169c100856484370f5442e420583522f3a100c1c5022507b611381f517f907760b6827c8367137425d862b0c4a121c102823080a710c425c81bf00a5068609481d51a6900566a28015029e0dcc1cf826a833f16cc72f804d01da263c74941778976397c02680ed0ba9053e02680151d260e7c6e38314813f027c357412f859604bc19d411f912e21c40c888aa821b30cc5a88c571bce31fa073cc3d166e30846f38c4881b335742e28d12815f05846ce894d17bd02360008ab680ab03a40a7404180022c6a00dc00117ed005e3818c4a801b0dfc1c0821a800b35f46af40018622003400b80050002006c39286991942376200dc001008200b400b8055070a0cb400684c500e607a400d81e680ab03645584001808200140008017070a00341888d9f011a009438c86551aca015426281e300361232046c001155501ce2ad8d8c802f0034253833f000a039c039808d021a02bc006800501b21314578833d15ce05ac42b8d79002e37fc14882e905e205f419081db069502be002800d03060fe40028001001a0364262811e80e70004057807317a6001400680011b3e0fe47098aab1bba195c35489ad17a101ce262800d067e000400280d900e60fe408f407395ba01cc62c411f82d6069c42b8d7901be37dc14882e902fa0a3c0ed81dd039239fc08f843b0aca35a46ff8e490d2d02be00081ec801b08040bb800d1a1e) (q (ReplayFast.packedGroup 6 0x7c07c81371a5e18fc321863d1aca1b2c650807301d63294024855509ee04442e38bed07d6370c0c0860e80e7304c73d8c7080d71a946888cc307d628b41c840558052000c1f98d49004e2c62024cc871cf63072023c02900060fcc6a48ab5004f000c07c8005003e009c024804700aa2fac42d864d1986192c68886470d4a0584105806b1d5e2ea2035c02518fa306c1858e45145a02941b6835b04f10156013823b0091011e012803701d6058442d823b0416192c3268c6f18223444661804704460b7c62340498006001400f80f9004e0124771805182c2079c2c283eb00b2193c32686ed198635fc6c54049957203ac556403186a60762013cb170062000c1f980051506009c27a81370aaa2c4c1f5804880632c74013ca830006007c00283f30ba603ac5a5813709e6066c76e8ea30a12009c2b288f51a36072c4278909069a0d6c48040278ba6095c31282a91a75007e01483ff000500160148e7d000700a40018005006e007c5ac8027086e373c61c4027800a000c00f8b59006e00a4644802718ee273c6a5402799120bcc7478c8b00de04dc2aa84f71a5e23c432181410c6e35346af401f8052001401b8003003e01fc17c8437062a1ba41f18027061e00dc0188345135a1aac35786cd0c8a19746ee817300a20dac48383c480a3362461a4031986212946e64027969a055c598401f861e001400180270062015408c801f18f63a444d6401f80a200941878c71026e0904035894502e602d4054801f1795015602a8c19042631ea02ac025061e01446098137124501464d686af0c8a352a018c0031631009e014800500060bcc747806f004e2fe419b802505e63a3c037803700a200c403d84f1183900c61798e8f00de0cdc0288031028204dc1d388f0806300940188423065204ec039405189e2321a013cb5d09e22d82002cab5000700a4001800500a201540138037086e216c323864b1a2221546c48c2e804f0be411c83150dd22bc40138afc80ab0144002800300520c3c02a816110b61ae4323817319421a940f0898b135a02d45d282f9062a034c11c8d57003901561878051000a000c0148aad068a00f411c843702c23514749844d05c21a9c6b289251b910146002800300a2015442d823b0c8e215463a405595620146002800300520c3c0b0805110b608ec35c864702e63284352898b135a02d403c81191a8a31bc00f836907ca02046234051956600140288aad068a00f41f2836b061e0532028c029000600140288055159a2b9c726892480ab04641fc84f31a8a002c1b98349011213cc5658aef124a104409985551bbe193a028c4f30052001402880b9011e2b9c57b83450aaa01541098ac080ab037c01886f500ee2b5c02a85871371023e01883f90232037c03b8aad01130d141098ac507d226ba028c0290062001418780510112002c57389fd13f20ac41a282130e2e06646a280df15821a9c37a837f070201dc35880551afa26d425489b2811300a400283fd0062002c0d68ae6800b00a403f8003000a2ac411d8bf2800b00a4001830f011200141b583e502c202040478037004a216c11d86b900f6191c0b98ca1131602d45e4801f1751023e0b08ab9011e2a9c4928ab3193a017a047c2f30062357c211840d06521baa002c02905e63b3c044830f00060584047885b0d72191c0b98ca103c2262c05a823b013e028c53c8c151a8a0dfc1c0801f000a05c42e08c4902823a7410c40a382322ea204fcc850232306a047c06f15722acc17984e4811300a401fc2f31d1d000e014803f00060be411c83150112009c5ad40898052000c03f82f9062a00fc11c84370cde009c5a78a971666089438b4027870a13d42c2802680ff115c09e4003962a2c5c01f8089000619bc03f808f013e2c2c02f86e71b11027e5a78b33013e1c5a047ca8d152e2a1c38b8d0900bd01fe014803f0112000c27983e5070a023c09b8b1d0b0a155403f83130091023e1f28a8d13b6276454b871701461a9c54286c31a8a10941948e008007022401f83e506d60ff404784f3000605040ff8908811f0c3c5a5834502421c5a001c029006200fc1fe808907ca17941c2800109e603b404781371212000c14081cd069e26bc1a28b231a8a380437a825d19ae0154317408f835a2a32044c03f00520bcc7678a83006e022427a82c10b0a0dac18782f307ca00c46af8423081a0ca4375838f02aa1b04650829681133a3c1f2800114222d7c27981371a8a000c592837f07020014160407f8172357c4d0843f01c9017e0ad8304807f00a401f82f9086e08e418a86e9165a2d5c1f180c901a62d440ad84f5151e0c3c01b813111da05cc6a281d109c20da45a3829500fe00740d8403f962a00a402f8b130016046404483e9007d02265a782131649017e17983371d1e017c037ca0719a2214202fcb5709ca2d4a001c36b061e078405b86550cb201ac36186cd000606bc1e485cd011d00fe58880a3161100a60148bd9005200fc02f83f3015e022405d806f10b6191c143885517a101be572816109ea0fac2c2893d05fe26f456a826d04b222b403781e681770fcc2d585d31c2602ec01b802510b6192c3268d1119861c9c0758c090446011c2c08ed3187502ee0f38adb02c201640888646815f017c72f8029007e02ec0578add02c2216c32786470cea03d462e84f502ca) (ReplayFast.packedGroup 6 0x37540858cbf064201aa029c40d070a03741f1831300a61234132832d058e013434f83691c55007600b800300163aac00283850672007403380b3009a01b41bf81d7038e0d2c042806b81a62172033c003000a0e140058017003a05bc05682091bfd00f6314806c803b0a540b58bb70bbe013414d8299003a082200bc005070a000c27084dd00d612f403a801702d600cc0a3803c802f002c00b8005070a01d4289800309c23aac19c806705160ab40e5820301b6041a033c00b002e00141c28075000601ac25e858109ba1384755833902d600cc0a0804d028e03f41b4807707c60c4c475825f00cd01de0a0824f10c2091c74e81f5160101d6001806b005501ce09f806680d7005c00184dd1cbe12e4118801303e23ab400b853b000612e4002807300d609445cc40738006005c25c81fa80d7397c26e82310972004c0f885a31106003429d840d0b02117476e84e1070a0ce442b80df009a05ec07e80bf0de206941b4810b04f6240c17380dd07c6019c2468265065a0ea2033c38500aa16a4012802d1555015619c8ba11141014e1c2833910de013404d8369023e16a419680251555005e00184dd09c2002c7558005070a0ce425f84bb046a005c01981bf02f605240a380fd007a0124156820301b62172024c139048e081201ec07705ce009e0698314802f18c4001400b80063a3c00b800b0922009c25d400b80060ff400b8e13000a0e1419c8047001612f40248033007a137c039849a807b000c00584bb0b5e01342d38005070a0ce41fe80171c2600f47478e5f00d501260018dbb001700141c2833900060ff400b8e13007a397c2068431085a108401980550b0216bc04e804d06d2002c05985b71932014c0538bc0808f076c73f834f10b900f631680d510ba06ac026401780063a3c72f82fb002e12f425d859b0b4e00f4308856509c213740b5804d038a051c22e82e70066083c28d403d8006005c25d85a70b3616bc74782fb07fa00141c283391cbe00ec6dd8141009a00f46f6890f00162ee41c1832100ce218201ec2fb08ba027417d833908be0b8c03e885d019a022c481851b00ea09fa01dce8f07fa137431682e3003f035442e401780063a3c17d83fd000a103400f80171286184429a885f0c32159425f81cb02aa05ac76384470a2e11741a584df01fe052401a803b014200f46ce8aab1d3a251201ec0cb007a2a4c11e8b40807b0e145d08133162a0f9416a403b870a0ce443e8b9f009206a200bc00307fa3a3c00f840d05f600141c28339007612fc49f85810b4e005c0198141046201340238b9906d208245cf8093007a0126054825f0266032a01ec0a7109a2f5a00bc93f097e397c00b403b8b9e3a3c1fe84b90c5e031c06a80d110ba0c8c17184df0292025c116804c803f397c0d984dd0b5e12e41188017802607c475640058006001419c801f007601ec0e8803d002e12f42068bdf10aa345434c8d350092075c0e38b27176a05641a78487195e24ba00bc03d000a00ec001807b03a2007c19c81550972005c68a8d3503ae071c752834f195e021424f831310b900f6002803b000601ec0e8801f097e12ec0aa840d002e00f442a86470c7a1a640248bb502963624555407b8076007c00280031d5605045f58e9b00f6155427b891880f72d5c62e8c370e2a2bda03cc12502a501de059804d01220082030c339165a2e84547813511f500ee00f80050672000c72f83fd1d1e00cc01d8e1300aa16bc2cd85a7004e018425e8155002e013468a806b09be126c08e8073828e081c1b3406b813a123c22a807d001602cc13f40618006384c72f84b90842121c26e84df013a05cc02681a700160d540598c990642014c3688b3715ae3114091405587fa384c74784bf0976121c24884df0c5e035442e814700ed00ee00f800300663a3c1fe80050672397c0a08beb1d360bec01d85af0b36169c0268047097a0154308856509c213740e2814708ba0b8c173851b064a09ea02ac86105c6243a023c04d097208c422382091732137404a841b03820b94430403b800a000c00f810d061e3a3c17d8e9b02820ff419c84bf097606cc0aa840d1d8e06fc026820906fe00ec29a8619088e159422e81cb09be0d2c0b9814901fe00d407380610caa196c6b2869b0cea064c02380a10092397402d4049965a2cf40178332808f06a408481f280772184317832305c603bc068803b012d007e0018183003d005e62580171cda2d1a00fc0050006007c11a8beb008e096c6dd40478006001419c801f1d5608d42d1816f097a06840098e5f0b6a10a40f8851b001a011c18a80d70192034c06d840d00920a5402a826109ee09da02ac2b709ee090a024c26f020221bc5d3826109ee231a023c04d1d260c9417381b8805304a40ea806c804f184424584dc803f397c11a85af02d6069c756400b98460dfc0e9808b020d001600186e90016007c019800505ee067c0bb40058dd20bec7558005009a009c22e8e92800b3aac37482fb07f20014066804d1d260e846e3401f8006007c0c640279cbe1684045814e800b0fe46fc84bb000a0eca00fc3f91cf216e40588df9097600161b98c8e800700a400183f301f23524013801f008e01540128005009231ec60c8c83061603ac052836d1cf63234323864b00d61932024c005008e015401280370052000c1f98d49004e)))) (q (q (ReplayFast.packedGroup 6 0x3ea00fc05d00c60c3c5744017951a2d2474e8240802b35146a48eab062a0bcc72f84bf097606cc21c82cd0b9e159407681cb039238340218991064a00840a384de80230ff4755800d802e39ca005c0050006003400f8027001603e418a8e7d002200bc73e8d4504d20c5400884bd1cfa351407c82f31a9236c40a0816d04fa16dc75181f507aa086c43080d5044e3a74580401185e6397c16680ed1c41002e001801f00160334002831505e6351400a80288017000c0068027000a007c18a82f31a92068425e800b1a8a3a4c0d5801504d20b5c42e80470022030c2328097138900560018005003e352418a82f3004e35147498125035600340d084bd00160e7c00a8db101aa0a9c430815309b6093c68a8e9d15dd009e0018005003e0c541798d49001a16bc2d6802701f2095c04385d301d6034476e81430b6e07d45f14029835609a442e4027801a000c2d680051a8a09a40018005003e0c541798d45035635246d8814110c23a74034401f801a0014001801787fa0fcc1fc8d4501d20c4c06d80d3002e007413482d0803b10bc01440179d26397c22e801704d2214200bc439097233c46f28c231c1a35ac1908e4e801b00140018e5f097639cc006831505e60b34164812903aa351407685791c42177c0d5801f0c5d003600183fd07e60fe400284bb1ce6397c6a2802901b6034c17984bb087a09a4211800f05da1464190834b1c1a072c2bc857d19ca09cc024400b8292355a002c003000a0fcc18a800b001a122c2488217097632bc29981c51bda044a006c3151d560bec2e981b304021372005c003000a0fcc18a80f90016003406680ab067202cc1358487004d00360018005001600341f98e13062a005c31480c701aa007419c885d004e11644c884bd0976098c15685131a79009e26e821b0099007606c8d70802f000c002800b001a03e400b84bd0156068c0018005001600340558339002e0fcc07c8227003a175c0138e7f005600cc08a8206806734dc0c2401d80060014005800d07e6384c033401787e60c542168421090e13740558339004e022c089400d87e6384c18a8e5f0ba6085c0d984550b4e08dc026811300660fea005c003000a03e400b801d005e005c19c800507e60c5417d800d0076000c00e84bd002e0ce400283f3062a0bec006800b01f2009c15381a303d9009e06e8ccf10b9007600b8339000a0fcc18a82fb001a00740668026803b005c19c800507e60c5417d800d003a00ee06a8027843637fa00ec0170672001400183f3062a0bec00685d7001603e400e84b90a7633c4013803d0076098424683eb126e0cb40c789aa8077089c01d8bfc807b37940a080e1022500ee0c284db1099009e00b800500060fcc18a82fb001a175c005801d19e212e46f283390bb2397c026821b1d72099c73f89031d36218200ec40d002e0ce4001800507e60c5417d800b01f212fc6b1801d10fa009c13083eb0455009e45d8191042900760aa8017000600141f9831505f6002c07c8beb003a16dc130848d02de155471d8060803b089c121401781560012006c3f309ba0914171833910ba030c669400b8156174c19c803a800b000c00283850016003400b801d004e087425d402783a233a40ce401d89ba121425e84bb0a6603a40b685be802f000c006800b03a200141c28017003a0c5406d83e301a6009c25e84bb093e12640aa85811a6a04ac26d8ea502de00f402980a903d237045e1405386722e844bf89490312258201ec385009a0da44618054804f0c5414a81d11cbe10c421684210066009c01e84b91a6a07f40e381bd04dd00f614a804d1ab20fec0e38c2304ea16da013c19d09b612240c2401d8016005c14a8003001a07440028385067200740138047019a067442e89911c0e00be13580b2804f000c002800b001a005c069801d870a00f40e883390626011c0ce8991097634d411f81d7038e3a7a00bc003001a002c0e88005070a0ce426e844d005e12f425d85810056144c00b8629055a05ac02681cb04060da408383e300ae00740f18b0e802f005c029802680cf34545f44057803a39842d4838517422cec1cc86c50bb9005e0058003001a074401784bb000a0e140158513069212f419c8053062a035c064801680a7003400581d1062634541278be8802f005c12380c504ee17dc2f78964805f003400184dd09c2002c00283850862121c18a80db01a600bc029825b097d014e0df84b902920122017c003001a1374243831501a6036c1f18431000a0e1472f816d097e37942c080bd009a0da4017801d091900be006800309ba121c18a80d301b605b46f28e5f00ae013419080d70192002c0e88005070a0ce400bc249115234544518255078631e2006c00b0006003400b84bb005e0a5469a8b27053201e2017c003000a0e14005800d002e12ec25e81dd1d4500761968667005e092a00bc22f034208d2006c00300163aac00283850672005c00684bb1a6a075c0e38085003a09ac28980d3020d007600180170016003425d8d35164e11740eb81c7010a0f5c0e7809d047e15cc2c084bd052a3aac00283851cbe03741f1831311d601cc559825f006e05bc2da8bb90a36040c11e848c801b005c001800b1d5600141c283391cbe007425f85810ae634d411f809d0a76075c0e781c7164e0f5c042845d0462146c009800d00a6) (q (ReplayFast.packedGroup 6 0x13a40458161094200ec42d864f0dda12cc206804f0c8e1a341598009056a0c3437b84d30c9634441b5840b0cd619d40128d1f0b0a160c2c58b21076a003c07d836f01ee01a4033805302363b34002400f886e017401280f1123e04c431d8045032a1a440f781750545002e01d808b00aa0084013800f0022004c02b8ec7076a04dc276800b008e05b467a83e51c52155443181f680170c341b5800b09da04dc186836b004a0f943928ed91b3a1a8434c86a30b02055431b86b70c8a1304025840d0dc6120c26782dc802700ec02a808b0042009c007801100ae0ed400982f31d9e00642218dd70a320c8c06983fd019205040a2806f11d621bc21c8427014a026401880888027015c763816d1d560ed467a8635064e00f2008c00f004e00ec0458011002600bc012804d0152008a009c08b001e004402680270042004c6eb8bb902be00fc01940138116003c008804d0042009c01d8041021e2ee44cb8178802300d401d80550026003c01383fd028204dc1f28010802700d4010803b0116015400f808d0025007e0b58ce102e6007a01ac087004e022c02a803b09d600d401b8063026a00e4024895908263b0201cc03b0116009c02a8037001e0dac2e483b51cce155402982f300de04b44d1403787ce0dac0128162806b009c010805500760ed40b580df19ea37dc018c4eb026e38a200fc15d1b5d003e0108027076a022c01d804f00aa00c417c8363001e0b644c1803906d60f941a28915130a131c00f400f801e01aa018c03b01160084013836b004a0f9401887251db21a8c2c086511b9500c601383e500760154045802100620dac1da802500860bdc7478047030617240b184ef025a01940248159020900c601c81831b9e345c0324027802a0202011c36b0121005600a805b0116025414980950046022c01380f90062379c72f807500e60cb473681550451009e0138031812a008c045808500f2015c1968e6d0df6057405080a500f600a605e807c804f008c04580951bce01e402e8013050a36e4016807d010e0db40528e108047008401d801500b6025439286a30ca2216c04540158116008c1f9831505e600ec00a805700d600e46e18dcf02aa07ac02e402380420fcc6a4809501f2008c05281e700da009442d864f0c9619ac31b8d110051008e01180250075008e0108161012a025c07c83f31a9200d401b805109e6009c01188cf02e634e2011c3f3012e00d404a80f900420144013807706da352401b84f302c201643268cc30c961afc32786750266018469c8173032e0a742048581072e16a41118031004500d6010816100b2192c688864f0c6e19ac1f98d4900ae00a60108161012e02542798ccb02e600d469c8028806b008417982cf00570bcc27981371a5e001c01a80f305de113423f8481081a15546af802a812f008402a803b012a128404b84e9164236e403d409787e6110c03580950942009427481611a3e161442d8647009e2344205836d00da356c04440958156006a049c18b0d0902461f28e5080bf1034428402982c2216c4d88ccb0ce2193c01e817305421bb4029805f118a00a200fc307003d01c60768e0c80030004038408f80023362046c0011435022e0008b02811300045be408780022dda042c001142902060008b6e80fb00045b1407b80022d9a03cc001142d01de0008a9a80eb000450c407380022de2036c00116f501ae0008b6a80d3000450e40678002287a032c0011701018e0008b7e80c3000454e405d80022d9202dc00116d1015e0008b7080ab00045ba405380022e22026c001171501260008b86808f00045c9404380022e32020c001172d00f60008b9a8077000454c403780022a82019c001173900be0008b8e805700045c2402980022e0a013c0011545008e0b0895b096d00860008b72803f0d147328712803700045b6400d801a352200ac2f90795004e6bc885702d608d412684bd0b5e166c6a9801300ca35e406f824d0042049c0be401189da2422005c04f055e1acc392400581be05a46a881b480070abc35d4001801600540018001002200dc0028437003500160058011006e005400280030002043c00d400f9352003c21b82f906c6384c17782ed0dd20fcc0714015802a00440058025003e1c9435186451b661a646508d9d00060004155817f0e31007e008800b003e00dc00180010035007e0058011000a000c0008bef0556005c5e6815d1b3e1ae200bc3f90b7205bc73a80b11a8637e428780ce800b00040018bff000a005c21b800b0006000400880370037373c5de401780160044000800304762fea008c00301190016000800317b6007c00580050016005400880010006007c00b801b07da2f9a008c01f0dd20bdc008401b8006006a00fc00100062ffa002c0030002001200bc00300023b5c32386a50e2e2f9a00ac00100062f6a008c0030002282c5fd400b80060102002c64917dd000e0018005001600446a480150a6615940e5831505e63aac3088ea30a2e0d3400b83e1018203e468a85ad042223d442f85af025e16dc5568e9d10e221cc1b08848802f000c00580050022352475580150c22137418a82f304a612f40aa85331d46145c27081731a2a16b410888f50b5e255409782d70046005c014801f016a0374050805b0c9634440138aac8053195432b8d651a22016c0f48027806e) (ReplayFast.packedGroup 3 0xdcc1ba801300ae000416680708003046404580091b6a12ec75585b907460e7c0008db1028207d2009cd4507ee0c5400e839b05a1004619b80088017002c1fc8009088601aa005c05500160e140dd86350075002e0558081070a01540dd8009068a00ec0498057026210dc02e400980b60024045802100160044320805680230fe405580811c26003e01d811700d5002e0458161004100261fc808b0076002402b8e1300d632d40c1805c8013022c01d81371bce017400b807b02ba34cc682864f081a19d40418db5010d001600d80a900f5000e013800b00aa022c250803b10b6013c18686510006016c1c2800b00aa))) (q (ReplayFast.packedGroup 2 0x400d805b0006002c01d8001001a015c09b808b1a8a0844134805d02b2373c6e2800700d6017c334400b81160084040800f004200ec03f805701160094179885b0c9e192c33586371a223a3c015400980b6282c010400180120e5402b803b00020044045806b13620082000c011001600240558e5f1a8a) (q (ReplayFast.packedGroup 1 0xf940118e35000a01f40a880088017000c01d80070e4a1a8c328802d0002023c03c808501020f94011885b1c6a028400280290041001e000801a8007) (ReplayFast.packedGroup 0 0x540458003000e000404782bf005a002c03c808100ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21585 : (runProg 6 (evenMask 217) (s21585,get4 s21585 0) p21585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h72 h74 h80 h85 h102 h103 h104 h108 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s21585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4592,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1425 91),(R Z6011 u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),(R (R Z7291 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3278⟩,⟨⟨Z565,Z5090,Z565,Z565⟩,⟨(R u27 Z1565 27),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2672 u36 36),Z7834,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3570⟩,⟨⟨Z924,(R Z5393 u120 120),Z924,Z924⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6880 u68 68),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2924 57),Z3837⟩,⟨⟨(R u24 Z1203 24),(R Z5760 u36 36),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z2322 101),(R Z7085 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3158,(R Z4300 u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4660 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1496,(R (R Z6169 u10 10) u74 74),Z1496,Z1496⟩,⟨Z2568,Z7516,Z2568,Z2568⟩,Z3306⟩,⟨⟨Z671,(R Z5148 u36 36),Z671,Z671⟩,⟨(R u24 Z1621 24),(R (R Z6744 u68 68) u71 71),(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R u37 Z2703 37),Z3639⟩,⟨⟨(R u91 Z971 91),Z5431,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2102 121),(R Z6922 u70 70),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2948 57),Z3881⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z5786 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2362,(R (R Z7177 u10 10) u74 74),Z2362,Z2362⟩,Z3192,Z4368⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4724,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1515,Z6361,Z1515,Z1515⟩,⟨Z2588,Z7694,Z2588,Z2588⟩,Z3353⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5205,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6773 u68 68),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R (R Z2804 u102 102) u117 117),Z3742⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z5499 u120 120),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R Z2169 u74 74) u108 108),(R Z6997 u70 70),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z2980 121),Z4128⟩,⟨⟨(R u27 Z1368 27),Z5850,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2398,(R (R Z7238 u10 10) u74 74),Z2398,Z2398⟩,Z3208,Z4452⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5029,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1540,Z6552,Z1540,Z1540⟩,⟨Z2641,Z7760,Z2641,Z2641⟩,Z3443⟩,⟨⟨(R u65 Z866 65),(R Z5359 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1791,(R Z6844 u68 68),Z1791,Z1791⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3789⟩,⟨⟨(R u24 Z1111 24),(R Z5708 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z2236 44),(R Z7035 u70 70),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3100,(R Z4216 u36 36)⟩,⟨⟨(R u91 Z1393 91),(R Z5973 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2433 u103 103),(R (R Z7260 u10 10) u74 74),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3262,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4608 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1429 91),(R (R (R Z6034 u10 10) u70 70) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2529 121),Z7353,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3282⟩,⟨⟨Z640,(R Z5111 u120 120),Z640,Z640⟩,⟨(R u91 Z1580 91),(R (R Z6720 u68 68) u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2677,Z7843,Z2677,Z2677⟩,Z3589⟩,⟨⟨Z929,(R Z5399 u120 120),Z929,Z929⟩,⟨(R u37 Z1970 37),(R (R (R Z6901 u10 10) u70 70) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2932 121),Z3859⟩,⟨⟨(R u24 Z1210 24),(R Z5767 u36 36),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2342,(R Z7119 u71 71),Z2342,Z2342⟩,Z3174,Z4316⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4676,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1503,(R (R Z6194 u10 10) u74 74),Z1503,Z1503⟩,⟨Z2574,Z7526,Z2574,Z2574⟩,Z3313⟩,⟨⟨Z691,(R Z5156 u36 36),Z691,Z691⟩,⟨(R u80 Z1648 80),(R (R (R Z6753 u10 10) u68 68) u74 74),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2758,Z3645⟩,⟨⟨(R u91 Z980 91),Z5458,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2117,(R Z6949 u70 70),Z2117,Z2117⟩,(R u57 Z2952 57),Z4052⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z5793,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2374,(R (R Z7184 u10 10) u74 74),Z2374,Z2374⟩,Z3196,Z4400⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4905,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1519,Z6377,Z1519,Z1519⟩,⟨Z2592,Z7719,Z2592,Z2592⟩,Z3373⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5276 u36 36),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1752,(R Z6796 u68 68),Z1752,Z1752⟩,Z2811,Z3749⟩,⟨⟨(R u85 Z1070 85),(R Z5542 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2217 u108 108),(R Z7004 u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4152 u36 36)⟩,⟨⟨(R u91 Z1380 91),(R Z5857 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,(R (R Z7244 u10 10) u74 74),Z2406,Z2406⟩,Z3219,Z4468⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5070,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1544,Z6556,Z1544,Z1544⟩,⟨Z2647,Z7765,Z2647,Z2647⟩,Z3491⟩,⟨⟨Z894,(R Z5375 u36 36),Z894,Z894⟩,⟨Z1811,(R Z6851 u68 68),Z1811,Z1811⟩,(R u24 Z2863 24),Z3813⟩,⟨⟨(R u85 Z1126 85),Z5718,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2276,(R (R (R Z7043 u10 10) u71 71) u74 74),Z2276,Z2276⟩,Z3105,Z4248⟩,⟨⟨(R u27 Z1397 27),(R Z5989 u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2441 44),(R (R Z7264 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3266,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4628,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1469 u21 21),(R Z6098 u70 70),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2554,Z7366,Z2554,Z2554⟩,Z3291⟩,⟨⟨Z651,Z5127,Z651,Z651⟩,⟨(R u91 Z1590 91),(R (R Z6726 u68 68) u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2687,Z3614⟩,⟨⟨Z933,(R Z5404 u120 120),Z933,Z933⟩,⟨(R u37 Z1974 37),(R (R (R Z6908 u10 10) u70 70) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2939 121),Z3866⟩,⟨⟨(R u24 Z1219 24),(R Z5776 u36 36),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2351 u38 38),(R Z7134 u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3180,(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4692,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1507,(R (R Z6209 u10 10) u74 74),Z1507,Z1507⟩,⟨Z2580,Z7536,Z2580,Z2580⟩,Z3317⟩,⟨⟨(R u80 Z713 80),(R Z5179 u120 120),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6759 u10 10) u68 68) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2771,Z3661⟩,⟨⟨(R u24 Z1001 24),(R Z5465 u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z2142 u10 10),(R Z6956 u70 70),(R Z2142 u10 10),(R Z2142 u10 10)⟩,(R u57 Z2956 57),Z4088⟩,⟨⟨(R Z1331 u10 10),Z5820,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2380 u102 102),(R (R Z7204 u10 10) u74 74),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3200,Z4420⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4960,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1530,Z6390,Z1530,Z1530⟩,⟨Z2616,Z7738,Z2616,Z2616⟩,Z3380⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5321,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1759 u102 102),(R Z6803 u68 68),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2824,Z3763⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5587,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨Z2222,(R Z7022 u70 70),Z2222,Z2222⟩,(R u121 (R u91 Z3040 91) 121),Z4168⟩,⟨⟨(R u91 Z1384 91),(R Z5869 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2415,(R (R Z7248 u10 10) u74 74),Z2415,Z2415⟩,Z3240,Z4496⟩⟩,⟨⟨⟨(R u91 Z546 91),Z5079,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1548,Z6564,Z1548,Z1548⟩,⟨Z2652,Z7784,Z2652,Z2652⟩,Z3546⟩,⟨⟨Z904,(R Z5379 u36 36),Z904,Z904⟩,⟨(R Z1817 u103 103),(R Z6869 u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2870,Z3818⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5737,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u101 Z2304 101),(R (R (R Z7049 u10 10) u71 71) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3118 57),Z4268⟩,⟨⟨(R u27 Z1401 27),(R Z5993 u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u104 Z2469 104),(R (R Z7282 u10 10) u74 74),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3270,(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1481 85),(R Z6106 u71 71),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2563,Z7392,Z2563,Z2563⟩,Z3297⟩,⟨⟨(R Z666 u69 69),Z5141,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1597 91),(R (R (R (R Z6731 u10 10) u68 68) u71 71) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2694 u120 120),Z3632⟩,⟨⟨(R u27 Z954 27),(R Z5412 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u57 Z2067 57),(R (R (R Z6914 u10 10) u70 70) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2944 121),Z3875⟩,⟨⟨(R u24 (R Z1227 u8 8) 24),(R Z5782 u36 36),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R Z2355 u38 38),(R Z7142 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3184,Z4352⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1511,(R (R Z6221 u10 10) u74 74),Z1511,Z1511⟩,⟨Z2584,Z7558,Z2584,Z2584⟩,Z3339⟩,⟨⟨Z742,(R Z5187 u120 120),Z742,Z742⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6763 u10 10) u68 68) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2797,Z3668⟩,⟨⟨Z1013,Z5475,Z1013,Z1013⟩,⟨(R (R Z2165 u74 74) u108 108),(R Z6989 u70 70),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z2976 121),Z4104⟩,⟨⟨Z1355,Z5835,Z1355,Z1355⟩,⟨Z2386,(R (R Z7211 u10 10) u74 74),Z2386,Z2386⟩,Z3204,Z4436⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z5020 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1535,Z6534,Z1535,Z1535⟩,⟨Z2627,Z7755,Z2627,Z2627⟩,Z3386⟩,⟨⟨(R u80 Z822 80),(R Z5348 u120 120),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1765,(R Z6835 u68 68),Z1765,Z1765⟩,Z2831,Z3783⟩,⟨⟨(R u24 Z1107 24),(R Z5648 u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 Z2229 44),(R Z7028 u70 70),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3089,Z4184⟩,⟨⟨(R u91 Z1389 91),(R (R Z5954 u68 68) u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R (R Z7254 u10 10) u74 74),Z2427,Z2427⟩,Z3257,Z4512⟩⟩,⟨⟨⟨(R u91 Z555 91),(R Z5084 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1552,Z6658,Z1552,Z1552⟩,⟨Z2660,Z7790,Z2660,Z2660⟩,Z3563⟩,⟨⟨Z920,(R Z5386 u120 120),Z920,Z920⟩,⟨(R u104 Z1856 104),(R Z6874 u68 68),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R Z2880 u40 40),Z3829⟩,⟨⟨(R u85 Z1187 85),Z5750,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2313 101),(R Z7054 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3143 121),Z4284⟩,⟨⟨(R u91 Z1421 91),(R Z6006 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R (R Z7287 u10 10) u74 74),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3274,(R (R Z4576 u36 36) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1426 91),(R Z6016 u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2499 57),Z7310,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3279⟩,⟨⟨(R u44 Z574 44),Z5091,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1566 27),(R (R (R (R Z6714 u10 10) u68 68) u70 70) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2673 u36 36),Z7837,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3572⟩,⟨⟨Z925,Z5394,Z925,Z925⟩,⟨(R u101 Z1898 101),(R (R (R (R Z6884 u10 10) u70 70) u71 71) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2929 57),Z3839⟩,⟨⟨(R u24 Z1205 24),(R Z5761 u36 36),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2325,(R Z7086 u71 71),Z2325,Z2325⟩,Z3166,Z4304⟩⟩,⟨⟨⟨Z35,Z4664,Z35,Z35⟩,⟨Z1500,(R (R Z6177 u10 10) u74 74),Z1500,Z1500⟩,⟨Z2570,Z7519,Z2570,Z2570⟩,Z3309⟩,⟨⟨Z679,(R Z5149 u36 36),Z679,Z679⟩,⟨(R Z1629 u16 16),(R (R Z6747 u68 68) u71 71),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u37 Z2712 37),Z3641⟩,⟨⟨(R u91 Z973 91),Z5432,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2106 121),(R Z6923 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2949 57),Z3884⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z5787 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2365,(R (R Z7178 u10 10) u74 74),Z2365,Z2365⟩,Z3193,Z4372⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4728,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1516,Z6362,Z1516,Z1516⟩,⟨Z2589,Z7696,Z2589,Z2589⟩,Z3357⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z5243 u120 120),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6775 u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R (R Z2805 u102 102) u120 120),Z3743⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z5503 u120 120),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z2170,(R Z6998 u70 70),Z2170,Z2170⟩,(R u121 Z2981 121),Z4140⟩,⟨⟨(R u27 Z1377 27),Z5851,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,(R (R Z7239 u10 10) u74 74),Z2401,Z2401⟩,Z3209,(R Z4456 u120 120)⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5033,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1541,Z6553,Z1541,Z1541⟩,⟨Z2642,Z7761,Z2642,Z2642⟩,Z3456⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5360,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1799,(R Z6845 u68 68),Z1799,Z1799⟩,(R (R Z2858 u103 103) u117 117),Z3799⟩,⟨⟨Z1112,(R (R Z5713 u36 36) u120 120),Z1112,Z1112⟩,⟨(R u44 Z2239 44),(R (R (R Z7037 u10 10) u71 71) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3101 u108 108),Z4224⟩,⟨⟨Z1394,(R Z5974 u68 68),Z1394,Z1394⟩,⟨Z2435,(R (R Z7261 u10 10) u74 74),Z2435,Z2435⟩,Z3263,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4612,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1430 91),(R (R (R Z6035 u10 10) u70 70) u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2537 u117 117),Z7357,(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3283⟩,⟨⟨Z642,Z5115,Z642,Z642⟩,⟨(R u91 Z1584 91),(R (R Z6721 u68 68) u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2681,Z7847,Z2681,Z2681⟩,Z3595⟩,⟨⟨Z930,Z5400,Z930,Z930⟩,⟨(R u37 Z1971 37),(R (R (R Z6903 u10 10) u70 70) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2933 121),Z3861⟩,⟨⟨(R u24 Z1212 24),(R Z5771 u36 36),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2345,(R Z7124 u71 71),Z2345,Z2345⟩,Z3175,Z4320⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4680 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1504,(R (R Z6196 u10 10) u74 74),Z1504,Z1504⟩,⟨Z2577,Z7528,Z2577,Z2577⟩,(R Z3314 u120 120)⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z5161 u120 120),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u80 Z1651 80),(R (R (R Z6754 u10 10) u68 68) u74 74),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2764,Z3647⟩,⟨⟨Z989,(R Z5460 u120 120),Z989,Z989⟩,⟨(R u44 Z2119 44),(R Z6950 u70 70),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u57 Z2953 57),Z4064⟩,⟨⟨Z1325,(R Z5798 u120 120),Z1325,Z1325⟩,⟨(R Z2376 u102 102),(R (R Z7185 u10 10) u74 74),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3197,Z4404⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4917 u120 120),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1527,Z6378,Z1527,Z1527⟩,⟨Z2593,Z7735,Z2593,Z2593⟩,Z3375⟩,⟨⟨(R u80 Z813 80),(R Z5294 u120 120),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1753,(R Z6797 u68 68),Z1753,Z1753⟩,Z2813,Z3750⟩,⟨⟨(R u85 Z1073 85),(R Z5544 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z2219 u108 108),(R Z7005 u70 70),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 (R u27 Z3014 27) 57),Z4156⟩,⟨⟨(R u91 Z1381 91),(R Z5858 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2409,(R (R Z7245 u10 10) u74 74),Z2409,Z2409⟩,Z3220,Z4472⟩⟩,⟨⟨⟨(R Z455 u74 74),Z5074,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1545,Z6558,Z1545,Z1545⟩,⟨Z2648,Z7766,Z2648,Z2648⟩,Z3495⟩,⟨⟨Z896,(R Z5376 u36 36),Z896,Z896⟩,⟨(R Z1812 u103 103),(R Z6852 u68 68),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2864,Z3814⟩,⟨⟨(R u85 Z1128 85),(R Z5734 u120 120),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z2278 37),(R (R (R Z7044 u10 10) u71 71) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z3106 57),Z4252⟩,⟨⟨(R u27 Z1398 27),(R Z5990 u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2447 44),(R (R Z7279 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3267,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1470,(R (R (R Z6101 u10 10) u71 71) u74 74),Z1470,Z1470⟩,⟨Z2557,Z7367,Z2557,Z2557⟩,Z3293⟩,⟨⟨Z654,Z5136,Z654,Z654⟩,⟨(R u91 Z1591 91),(R (R Z6727 u68 68) u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2688,Z3615⟩,⟨⟨Z934,Z5405,Z934,Z934⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R (R Z6911 u10 10) u70 70) u74 74),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,(R u121 Z2940 121),Z3868⟩,⟨⟨(R u24 (R Z1222 u8 8) 24),(R Z5778 u36 36),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2352,(R Z7136 u71 71),Z2352,Z2352⟩,Z3181,Z4336⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u74 74),(R Z4696 u120 120),(R (R (R Z87 u68 68) u70 70) u74 74),(R (R (R Z87 u68 68) u70 70) u74 74)⟩,⟨Z1508,(R (R Z6210 u10 10) u74 74),Z1508,Z1508⟩,⟨Z2581,Z7552,Z2581,Z2581⟩,Z3321⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z5180,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z6760 u10 10) u68 68) u74 74),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2776 u38 38),Z3663⟩,⟨⟨(R u24 Z1002 24),(R Z5470 u36 36),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2148,(R Z6958 u70 70),Z2148,Z2148⟩,(R u121 Z2973 121),Z4092⟩,⟨⟨Z1344,(R Z5824 u120 120),Z1344,Z1344⟩,⟨(R Z2381 u102 102),(R (R Z7205 u10 10) u74 74),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3201,Z4424⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5013 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1531,Z6494,Z1531,Z1531⟩,⟨Z2618,Z7739,Z2618,Z2618⟩,Z3382⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5323 u120 120),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1760 u102 102),(R Z6805 u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2827,Z3775⟩,⟨⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z5616 u36 36),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u44 Z2224 44),(R Z7023 u70 70),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 (R u91 Z3041 91) 121),Z4172⟩,⟨⟨(R u91 Z1385 91),(R Z5870 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2418,(R (R Z7251 u10 10) u74 74),Z2418,Z2418⟩,Z3245,(R Z4500 u120 120)⟩⟩,⟨⟨⟨(R u91 Z548 91),Z5081,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1549,Z6577,Z1549,Z1549⟩,⟨Z2654,Z7785,Z2654,Z2654⟩,Z3547⟩,⟨⟨Z906,(R Z5381 u36 36),Z906,Z906⟩,⟨(R u104 Z1845 104),(R Z6870 u68 68),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u24 Z2872 24),Z3822⟩,⟨⟨Z1148,(R Z5747 u120 120),Z1148,Z1148⟩,⟨(R u101 Z2307 101),(R (R (R Z7050 u10 10) u71 71) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3132 121),Z4272⟩,⟨⟨(R u27 Z1402 27),(R Z5995 u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z7283 u10 10) u74 74),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3271,(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4648,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1482 85),(R Z6128 u71 71),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2564,Z7394,Z2564,Z2564⟩,Z3300⟩,⟨⟨(R Z668 u69 69),(R Z5144 u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1598 91),(R (R Z6732 u68 68) u71 71),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2695 u120 120),Z3633⟩,⟨⟨(R u91 Z964 91),(R Z5413 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2093 121),(R (R (R Z6915 u10 10) u70 70) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2945 121),Z3876⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5783 u36 36) u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2356,(R Z7144 u71 71),Z2356,Z2356⟩,Z3186,(R Z4356 u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4712 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1512,(R (R Z6226 u10 10) u74 74),Z1512,Z1512⟩,⟨Z2585,Z7688,Z2585,Z2585⟩,Z3341⟩,⟨⟨(R Z747 u16 16),(R Z5188 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6765 u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3670⟩,⟨⟨Z1030,Z5488,Z1030,Z1030⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z6992 u70 70),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2977 121),(R Z4108 u120 120)⟩,⟨⟨(R Z1356 u74 74),(R Z5847 u120 120),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2388,(R (R Z7212 u10 10) u74 74),Z2388,Z2388⟩,Z3205,Z4440⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5021,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1536,Z6536,Z1536,Z1536⟩,⟨Z2630,Z7756,Z2630,Z2630⟩,Z3388⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5349,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1787 u36 36),(R Z6839 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2850,Z3784⟩,⟨⟨(R u24 Z1108 24),(R (R Z5668 u36 36) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 Z2230 44),(R Z7030 u70 70),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3091,Z4188⟩,⟨⟨(R u91 Z1390 91),(R (R Z5956 u68 68) u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2429 u103 103),(R (R Z7255 u10 10) u74 74),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3258,(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R u91 Z557 91),Z5085,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1554 27),Z6662,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2662,Z7791,Z2662,Z2662⟩,Z3564⟩,⟨⟨Z921,Z5387,Z921,Z921⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6875 u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u57 Z2915 57),Z3830⟩,⟨⟨(R u85 Z1189 85),Z5751,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z2316 101),(R Z7064 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3144 121),Z4288⟩,⟨⟨(R u91 Z1422 91),(R Z6007 u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u80 Z2477 80),(R (R Z7288 u10 10) u74 74),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3275,(R Z4580 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4600,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1427 91),(R Z6018 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2516 121),Z7317,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3280⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z5100,(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R u27 Z1571 27),(R (R Z6715 u68 68) u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2675,Z7839,Z2675,Z2675⟩,Z3574⟩,⟨⟨Z927,Z5397,Z927,Z927⟩,⟨(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117),(R (R Z6887 u70 70) u71 71),(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117),(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117)⟩,(R u121 Z2930 121),Z3854⟩,⟨⟨(R u24 Z1206 24),(R (R Z5764 u36 36) u120 120),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2329,(R Z7094 u71 71),Z2329,Z2329⟩,Z3172,Z4308⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1501,(R (R Z6179 u10 10) u74 74),Z1501,Z1501⟩,⟨Z2571,Z7522,Z2571,Z2571⟩,(R Z3311 u120 120)⟩,⟨⟨Z680,(R (R Z5153 u36 36) u120 120),Z680,Z680⟩,⟨(R u80 Z1635 80),(R (R (R Z6748 u10 10) u68 68) u74 74),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u37 Z2714 37),Z3642⟩,⟨⟨(R u91 Z977 91),(R Z5439 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2109 121),(R Z6931 u70 70),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2950 57),Z3886⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z5788 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2367,(R (R Z7179 u10 10) u74 74),Z2367,Z2367⟩,Z3194,Z4380⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4732,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1517,Z6363,Z1517,Z1517⟩,⟨Z2590,Z7700,Z2590,Z2590⟩,Z3359⟩,⟨⟨(R u80 Z810 80),(R Z5254 u120 120),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6778 u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2806,Z3745⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z5504 u120 120),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u44 Z2175 44),(R Z7000 u70 70),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2982 121),Z4144⟩,⟨⟨(R u91 Z1378 91),(R Z5853 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2403,(R (R Z7242 u10 10) u74 74),Z2403,Z2403⟩,Z3210,Z4460⟩⟩,⟨⟨⟨(R u1 Z417 1),Z5039,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1542,Z6554,Z1542,Z1542⟩,⟨Z2644,Z7762,Z2644,Z2644⟩,Z3465⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5361,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1800,(R Z6847 u68 68),Z1800,Z1800⟩,Z2860,Z3810⟩,⟨⟨Z1114,(R Z5714 u36 36),Z1114,Z1114⟩,⟨(R u44 Z2242 44),(R (R (R Z7039 u10 10) u71 71) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3102 u108 108),Z4228⟩,⟨⟨(R u27 Z1395 27),(R Z5975 u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2436 44),(R (R Z7262 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3264,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1450,(R (R (R Z6036 u10 10) u70 70) u74 74),Z1450,Z1450⟩,⟨Z2541,Z7358,Z2541,Z2541⟩,Z3284⟩,⟨⟨Z643,Z5116,Z643,Z643⟩,⟨(R u91 Z1585 91),(R (R Z6722 u68 68) u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2682,Z7850,Z2682,Z2682⟩,Z3596⟩,⟨⟨Z931,Z5401,Z931,Z931⟩,⟨(R u37 Z1972 37),(R (R (R Z6906 u10 10) u70 70) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2934 121),Z3862⟩,⟨⟨(R u24 Z1214 24),(R Z5773 u36 36),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2348,(R Z7128 u71 71),Z2348,Z2348⟩,Z3178,Z4324⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1505,(R (R Z6198 u10 10) u74 74),Z1505,Z1505⟩,⟨Z2578,Z7533,Z2578,Z2578⟩,(R Z3315 u120 120)⟩,⟨⟨(R u80 Z700 80),(R Z5174 u120 120),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1654 u88 88),(R (R (R Z6755 u10 10) u68 68) u74 74),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2766,Z3649⟩,⟨⟨(R u24 Z990 24),Z5462,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u44 Z2128 44),(R Z6953 u70 70),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2954 57),Z4080⟩,⟨⟨Z1329,Z5799,Z1329,Z1329⟩,⟨(R Z2377 u102 102),(R (R Z7186 u10 10) u74 74),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3198,(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4947,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1528,Z6379,Z1528,Z1528⟩,⟨Z2594,Z7736,Z2594,Z2594⟩,Z3376⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z5299 u120 120),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1754,(R Z6800 u68 68),Z1754,Z1754⟩,Z2815,Z3754⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R Z5547 u36 36) u120 120),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R Z2220 u108 108),(R Z7006 u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 (R u91 Z3029 91) 121),Z4160⟩,⟨⟨(R u91 Z1382 91),(R Z5863 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2411,(R (R Z7246 u10 10) u74 74),Z2411,Z2411⟩,Z3233,(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R u27 Z518 27),Z5077,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1546,Z6560,Z1546,Z1546⟩,⟨Z2649,Z7767,Z2649,Z2649⟩,Z3512⟩,⟨⟨Z898,(R Z5377 u36 36),Z898,Z898⟩,⟨(R Z1813 u103 103),(R Z6853 u68 68),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u24 Z2866 24),Z3816⟩,⟨⟨(R u85 Z1130 85),Z5735,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z2285 37),(R (R (R Z7047 u10 10) u71 71) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3112 57),Z4256⟩,⟨⟨(R u27 Z1399 27),(R Z5991 u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u104 Z2463 104),(R (R Z7280 u10 10) u74 74),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3268,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4636 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1472 u21 21),(R (R (R Z6102 u10 10) u71 71) u74 74),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2560,Z7384,Z2560,Z2560⟩,Z3294⟩,⟨⟨Z663,(R Z5138 u36 36),Z663,Z663⟩,⟨(R u91 Z1592 91),(R (R Z6728 u68 68) u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2689,Z3619⟩,⟨⟨Z935,(R Z5408 u120 120),Z935,Z935⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R (R (R Z6912 u10 10) u70 70) u74 74),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120)⟩,(R u121 Z2941 121),Z3873⟩,⟨⟨(R u24 (R Z1224 u8 8) 24),(R (R Z5779 u36 36) u120 120),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z2353 u38 38),(R Z7139 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3182,Z4344⟩⟩,⟨⟨⟨Z88,Z4700,Z88,Z88⟩,⟨Z1509,(R (R Z6217 u10 10) u74 74),Z1509,Z1509⟩,⟨Z2582,Z7554,Z2582,Z2582⟩,Z3322⟩,⟨⟨Z724,(R Z5183 u120 120),Z724,Z724⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R (R Z6761 u10 10) u68 68) u74 74),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2777 u38 38),Z3665⟩,⟨⟨Z1005,(R Z5472 u36 36),Z1005,Z1005⟩,⟨Z2160,(R Z6982 u70 70),Z2160,Z2160⟩,(R u121 Z2974 121),Z4096⟩,⟨⟨Z1351,(R Z5833 u120 120),Z1351,Z1351⟩,⟨Z2382,(R (R Z7209 u10 10) u74 74),Z2382,Z2382⟩,Z3202,Z4428⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z5014 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1532,Z6496,Z1532,Z1532⟩,⟨Z2621,Z7740,Z2621,Z2621⟩,Z3384⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5325,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R Z1761 u102 102),(R Z6829 u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2829,Z3778⟩,⟨⟨Z1095,(R Z5639 u120 120),Z1095,Z1095⟩,⟨(R u44 Z2226 44),(R Z7024 u70 70),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u44 Z3069 44),(R Z4176 u120 120)⟩,⟨⟨(R u91 Z1387 91),(R Z5871 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2420,(R (R Z7252 u10 10) u74 74),Z2420,Z2420⟩,Z3246,Z4504⟩⟩,⟨⟨⟨(R u91 Z550 91),Z5082,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1550,Z6579,Z1550,Z1550⟩,⟨Z2656,Z7787,Z2656,Z2656⟩,Z3550⟩,⟨⟨Z908,Z5382,Z908,Z908⟩,⟨Z1847,(R Z6871 u68 68),Z1847,Z1847⟩,(R u24 Z2874 24),Z3823⟩,⟨⟨(R u24 Z1157 24),(R Z5748 u120 120),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u101 Z2310 101),(R (R (R Z7051 u10 10) u71 71) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3137 121),(R Z4276 u36 36)⟩,⟨⟨(R u27 Z1403 27),(R Z5996 u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u80 Z2471 80),(R (R Z7284 u10 10) u74 74),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3272,(R Z4568 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1487 85),(R Z6134 u71 71),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2565,Z7396,Z2565,Z2565⟩,Z3302⟩,⟨⟨(R Z669 u69 69),Z5145,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1606,(R (R Z6734 u68 68) u71 71),Z1606,Z1606⟩,(R Z2696 u120 120),Z3635⟩,⟨⟨(R u91 Z967 91),(R Z5414 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2096 121),(R (R (R Z6916 u10 10) u70 70) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2946,Z3879⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5784 u36 36) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2358,(R Z7169 u71 71),Z2358,Z2358⟩,Z3187,Z4360⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4716 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1513,(R (R Z6228 u10 10) u74 74),Z1513,Z1513⟩,⟨Z2586,Z7691,Z2586,Z2586⟩,Z3351⟩,⟨⟨(R u80 Z754 80),Z5203,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6769 u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3713⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z5490 u120 120),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z6995 u70 70),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z2978 121),Z4112⟩,⟨⟨(R Z1357 u74 74),(R Z5848 u120 120),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2389,(R (R Z7213 u10 10) u74 74),Z2389,Z2389⟩,Z3206,Z4444⟩⟩,⟨⟨⟨(R Z321 u8 8),Z5022,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1537,Z6546,Z1537,Z1537⟩,⟨Z2632,Z7758,Z2632,Z2632⟩,Z3390⟩,⟨⟨(R u80 Z826 80),Z5350,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R Z1788 u36 36),(R Z6842 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),Z3786⟩,⟨⟨(R u24 Z1109 24),(R Z5671 u36 36),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u44 Z2233 44),(R Z7031 u70 70),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3096,Z4192⟩,⟨⟨(R u91 Z1391 91),(R (R (R Z5961 u10 10) u68 68) u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2430 u103 103),(R (R Z7256 u10 10) u74 74),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3259,Z4520⟩⟩,⟨⟨⟨(R u91 Z558 91),Z5086,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1559 27),Z6677,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2665,Z7793,Z2665,Z2665⟩,Z3568⟩,⟨⟨Z922,Z5388,Z922,Z922⟩,⟨(R u37 Z1880 37),(R Z6877 u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2916 57),Z3833⟩,⟨⟨(R (R Z1199 u71 71) u88 88),Z5752,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u101 Z2317 101),(R Z7067 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3150 121),Z4292⟩,⟨⟨(R u91 Z1423 91),(R Z6008 u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R (R Z7289 u10 10) u74 74),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3276,(R Z4584 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4604,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1428 91),(R (R Z6030 u70 70) u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2523 121),Z7343,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3281⟩,⟨⟨Z621,Z5104,Z621,Z621⟩,⟨(R u27 Z1572 27),(R (R Z6717 u68 68) u70 70),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2676,Z7841,Z2676,Z2676⟩,Z3577⟩,⟨⟨Z928,Z5398,Z928,Z928⟩,⟨(R u37 Z1969 37),(R (R Z6891 u70 70) u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2931 121),Z3858⟩,⟨⟨(R u24 Z1208 24),(R Z5765 u36 36),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2341,(R Z7118 u71 71),Z2341,Z2341⟩,Z3173,Z4312⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1502,(R (R Z6189 u10 10) u74 74),Z1502,Z1502⟩,⟨Z2573,Z7525,Z2573,Z2573⟩,(R Z3312 u120 120)⟩,⟨⟨Z681,(R Z5154 u36 36),Z681,Z681⟩,⟨(R u80 Z1642 80),(R (R (R Z6750 u10 10) u68 68) u74 74),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2753,Z3644⟩,⟨⟨(R u91 Z979 91),Z5443,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2112,(R Z6948 u70 70),Z2112,Z2112⟩,(R u57 Z2951 57),Z3891⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z5789,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,(R (R Z7182 u10 10) u74 74),Z2371,Z2371⟩,Z3195,(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4904,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1518,Z6364,Z1518,Z1518⟩,⟨Z2591,Z7701,Z2591,Z2591⟩,Z3372⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5273 u36 36) u120 120),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1737 u38 38),(R Z6795 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2808,Z3746⟩,⟨⟨(R u85 Z1069 85),(R Z5505 u120 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2207,(R Z7003 u70 70),Z2207,Z2207⟩,(R u57 (R u27 Z3003 27) 57),Z4148⟩,⟨⟨(R u91 Z1379 91),Z5854,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,(R (R Z7243 u10 10) u74 74),Z2404,Z2404⟩,Z3211,Z4464⟩⟩,⟨⟨⟨(R u1 Z424 1),Z5064,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1543,Z6555,Z1543,Z1543⟩,⟨Z2646,Z7763,Z2646,Z2646⟩,Z3489⟩,⟨⟨Z883,(R Z5369 u120 120),Z883,Z883⟩,⟨Z1801,(R Z6850 u68 68),Z1801,Z1801⟩,Z2861,Z3811⟩,⟨⟨Z1115,(R Z5716 u36 36),Z1115,Z1115⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R (R Z7042 u10 10) u71 71) u74 74),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,(R Z3103 u108 108),(R Z4240 u120 120)⟩,⟨⟨(R u27 Z1396 27),(R Z5976 u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2438,(R (R Z7263 u10 10) u74 74),Z2438,Z2438⟩,Z3265,(R Z4540 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4624,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1457,(R Z6062 u70 70),Z1457,Z1457⟩,⟨Z2553,Z7359,Z2553,Z2553⟩,Z3289⟩,⟨⟨Z644,Z5125,Z644,Z644⟩,⟨(R u91 Z1586 91),(R (R Z6725 u68 68) u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2683,Z3613⟩,⟨⟨Z932,Z5403,Z932,Z932⟩,⟨(R u37 Z1973 37),(R (R (R Z6907 u10 10) u70 70) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2937 121),Z3864⟩,⟨⟨(R u24 Z1216 24),(R (R Z5775 u36 36) u120 120),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2350 u38 38),(R Z7133 u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3179,Z4328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4688,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1506,(R (R Z6200 u10 10) u74 74),Z1506,Z1506⟩,⟨Z2579,Z7534,Z2579,Z2579⟩,(R Z3316 u120 120)⟩,⟨⟨(R u80 Z701 80),Z5175,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z6758 u10 10) u68 68) u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2768,Z3651⟩,⟨⟨(R u24 Z1000 24),(R Z5464 u36 36),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u44 Z2131 44),(R Z6954 u70 70),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u57 Z2955 57),(R Z4084 u36 36)⟩,⟨⟨(R Z1330 u10 10),(R Z5819 u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2379 u102 102),(R (R Z7187 u10 10) u74 74),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3199,Z4412⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4948 u120 120),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1529,Z6380,Z1529,Z1529⟩,⟨Z2600,Z7737,Z2600,Z2600⟩,Z3378⟩,⟨⟨(R u80 Z815 80),(R Z5308 u120 120),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1758,(R Z6801 u68 68),Z1758,Z1758⟩,Z2817,Z3756⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z5550 u36 36),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R Z2221 u108 108),(R Z7008 u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4164⟩,⟨⟨(R u91 Z1383 91),Z5866,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2414,(R (R Z7247 u10 10) u74 74),Z2414,Z2414⟩,Z3239,Z4488⟩⟩,⟨⟨⟨(R u91 Z541 91),(R Z5078 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1547,Z6562,Z1547,Z1547⟩,⟨Z2651,Z7783,Z2651,Z2651⟩,Z3545⟩,⟨⟨Z901,(R (R Z5378 u36 36) u120 120),Z901,Z901⟩,⟨(R Z1814 u103 103),(R Z6855 u68 68),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u24 Z2868 24),Z3817⟩,⟨⟨Z1139,Z5736,Z1139,Z1139⟩,⟨(R u37 Z2291 37),(R (R (R Z7048 u10 10) u71 71) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3117 57),Z4264⟩,⟨⟨(R u27 Z1400 27),(R Z5992 u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u80 Z2465 80),(R (R Z7281 u10 10) u74 74),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3269,(R Z4556 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4640,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1475 85),(R (R (R Z6104 u10 10) u71 71) u74 74),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2562,Z7388,Z2562,Z2562⟩,Z3296⟩,⟨⟨(R Z665 u69 69),Z5139,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1596 91),(R (R Z6730 u68 68) u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2693,Z3620⟩,⟨⟨(R u27 Z945 27),Z5409,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2064,(R (R (R Z6913 u10 10) u70 70) u74 74),Z2064,Z2064⟩,(R u121 Z2942 121),Z3874⟩,⟨⟨(R u24 (R Z1225 u8 8) 24),(R Z5780 u36 36),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R Z2354 u38 38),(R Z7141 u71 71),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3183,Z4348⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4704,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1510,(R (R Z6219 u10 10) u74 74),Z1510,Z1510⟩,⟨Z2583,Z7556,Z2583,Z2583⟩,Z3326⟩,⟨⟨Z739,Z5184,Z739,Z739⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6762 u10 10) u68 68) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2779 u38 38),Z3666⟩,⟨⟨(R u24 Z1008 24),Z5474,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z2164 u108 108),(R Z6986 u70 70),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2975 121),Z4100⟩,⟨⟨(R Z1354 u74 74),(R Z5834 u120 120),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2383,(R (R Z7210 u10 10) u74 74),Z2383,Z2383⟩,Z3203,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z5018 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1533,Z6510,Z1533,Z1533⟩,⟨Z2626,Z7754,Z2626,Z2626⟩,Z3385⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z5336 u120 120),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R Z1763 u102 102),(R Z6833 u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2830,Z3780⟩,⟨⟨(R u24 Z1106 24),Z5644,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u44 Z2227 44),(R Z7026 u70 70),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3074,Z4180⟩,⟨⟨(R u91 Z1388 91),Z5872,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,(R (R Z7253 u10 10) u74 74),Z2421,Z2421⟩,Z3251,Z4508⟩⟩,⟨⟨⟨(R u91 Z554 91),Z5083,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1551,Z6589,Z1551,Z1551⟩,⟨Z2658,Z7788,Z2658,Z2658⟩,Z3551⟩,⟨⟨Z909,Z5383,Z909,Z909⟩,⟨(R u104 Z1850 104),(R Z6873 u68 68),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u24 Z2877 24),Z3824⟩,⟨⟨(R u24 Z1158 24),(R Z5749 u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z2311 101),(R (R (R Z7052 u10 10) u71 71) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3138 121),Z4280⟩,⟨⟨(R u27 Z1404 27),(R Z6005 u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u104 Z2475 104),(R (R Z7285 u10 10) u74 74),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3273,(R Z4572 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4656,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1493 85),(R Z6136 u71 71),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2567,Z7512,Z2567,Z2567⟩,Z3303⟩,⟨⟨(R Z670 u69 69),Z5146,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u24 Z1615 24),(R (R Z6738 u68 68) u71 71),(R u24 Z1615 24),(R u24 Z1615 24)⟩,(R Z2699 u120 120),Z3637⟩,⟨⟨(R u91 Z970 91),Z5415,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u121 Z2100 121),(R Z6921 u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2947 57),Z3880⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5785 u36 36) u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2361,(R (R Z7174 u10 10) u74 74),Z2361,Z2361⟩,Z3188,Z4364⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4720 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1514,Z6358,Z1514,Z1514⟩,⟨Z2587,Z7693,Z2587,Z2587⟩,Z3352⟩,⟨⟨(R Z776 u71 71),(R Z5204 u120 120),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1712,(R Z6770 u68 68),Z1712,Z1712⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),Z3727⟩,⟨⟨(R Z1037 u88 88),(R Z5495 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2168 u74 74),(R Z6996 u70 70),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2979 121),Z4116⟩,⟨⟨(R Z1358 u74 74),(R Z5849 u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2392,(R (R Z7214 u10 10) u74 74),Z2392,Z2392⟩,Z3207,Z4448⟩⟩,⟨⟨⟨(R Z322 u8 8),Z5026,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1539,Z6550,Z1539,Z1539⟩,⟨Z2639,Z7759,Z2639,Z2639⟩,Z3441⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5358,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1789 u36 36),(R Z6843 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3787⟩,⟨⟨(R u24 Z1110 24),(R Z5694 u120 120),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u44 Z2235 44),(R Z7033 u70 70),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3099 u108 108),Z4212⟩,⟨⟨(R u91 Z1392 91),(R (R (R Z5964 u10 10) u68 68) u74 74),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2432 u103 103),(R (R Z7259 u10 10) u74 74),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3260,Z4524⟩⟩,⟨⟨⟨Z560,Z5089,Z560,Z560⟩,⟨(R u27 Z1560 27),Z6689,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2670 u36 36),Z7833,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3569⟩,⟨⟨Z923,Z5390,Z923,Z923⟩,⟨(R u37 Z1885 37),(R Z6878 u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2923 57),Z3835⟩,⟨⟨(R u24 Z1202 24),(R (R Z5757 u36 36) u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z2320 101),(R Z7084 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3155 u117 117),Z4296⟩,⟨⟨(R u91 Z1424 91),(R Z6009 u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2488,(R (R Z7290 u10 10) u74 74),Z2488,Z2488⟩,Z3277,(R Z4588 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21585 ok21585)
