import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375401) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 138549069316126) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115288670369) (lf 14764925020) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361843598311464) (lf 129754184122416) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 900812293645844612) (lf 3342687) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128655344124066) (lf 16644964472) (lf 128655344124066) (lf 128655344124066)) (node (lf 184724396580942) (lf 999873890375827464) (lf 184724396580942) (lf 184724396580942)) (lf 141303419347177)) (node (node (lf 2214797321) (lf 1966091) (lf 2214797321) (lf 2214797321)) (node (lf 1080969475564880044) (lf 900825490133614636) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14967070875) (lf 8707908114877520871436) (lf 14967070875) (lf 14967070875)) (lf 1121531563521933496)) (node (node (lf 122606352326811) (lf 1035935129564659776) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325083) (lf 16577036300) (lf 12819325083) (lf 12819325083)) (node (lf 70925010313249) (lf 9445723842328297963546) (lf 70925010313249) (lf 70925010313249)) (lf 14167680482238152835136))) (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 16107536428) (lf 15503515783) (lf 15503515783)) (node (lf 8486430125394151096454) (lf 17181892736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803241) (lf 13288456262) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112161730035853) (lf 3162479) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879686309) (lf 1117002668952191000) (lf 11879686309) (lf 11879686309)) (node (lf 761941) (lf 639588120282644492) (lf 761941) (lf 761941)) (lf 2023651)) (node (node (lf 85231410240267290920763402) (lf 131954482855966) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16443154597) (lf 1117024661869101120) (lf 16443154597) (lf 16443154597)) (node (lf 139103322218709) (lf 792711605111881742) (lf 139103322218709) (lf 139103322218709)) (lf 2072701)) (node (node (lf 8191210140077751713934) (lf 1144030866671910996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980025501) (lf 12013649934) (lf 16980025501) (lf 16980025501)) (node (lf 15772459235) (lf 122056528871456) (lf 15772459235) (lf 15772459235)) (lf 9482770506746634698944))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826474012186542088) (lf 139650862661696) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1679555) (lf 8117197971152999383048) (lf 1679555) (lf 1679555)) (node (lf 1941739) (lf 140752387571806) (lf 1941739) (lf 1941739))) (node (node (lf 679955) (lf 3473785) (lf 679955) (lf 679955)) (node (lf 11142112670088899641358) (lf 9371720694350722990108) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1108003719927611542) (lf 8117306059743079727116) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389566549)) (node (node (lf 1946378253) (lf 1116999921246863400) (lf 1946378253) (lf 1946378253)) (node (lf 1368215) (lf 1080987070099095636) (lf 1368215) (lf 1368215)) (node (lf 69825364451359) (lf 8707854072781503954958) (lf 69825364451359) (lf 69825364451359)) (lf 17249050861)) (node (node (lf 123708011454623) (lf 136355548954691) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228243487) (lf 10738393120) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132963) (lf 8707863089876363362336) (lf 130307766132963) (lf 130307766132963)) (lf 3244301))) (node (node (node (lf 11208351879) (lf 3260753) (lf 11208351879) (lf 11208351879)) (node (lf 128105521225897) (lf 123159664394326) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449747535) (lf 8191093033839028895752) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590605) (lf 1062970465587003472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 13087506460) (lf 5838725143) (lf 5838725143)) (node (lf 11215908654132681343016) (lf 9371783751342576058408) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1794139) (lf 140746884644876) (lf 1794139) (lf 1794139)) (lf 1040503)) (node (node (lf 14832345229) (lf 109964250480692) (lf 14832345229) (lf 14832345229)) (node (lf 12416622745) (lf 12013600776) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 10335420442) (lf 1843297) (lf 1843297)) (lf 9445881521099733975230)) (node (node (lf 55528088969251) (lf 105563585773596) (lf 55528088969251) (lf 55528088969251)) (node (lf 35737953509409) (lf 135800692785188) (lf 35737953509409) (lf 35737953509409)) (node (lf 61029808365639) (lf 990882084149657636) (lf 61029808365639) (lf 61029808365639)) (lf 3227927)))) (node (node (node (node (lf 155655) (lf 3457327) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 13423149096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 16577708126) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 990888681219424304) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 106507) (lf 3457381) (lf 106507) (lf 106507)) (node (lf 59926672416781) (lf 139654620758136) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107586579) (lf 8191345235418162102280) (lf 6107586579) (lf 6107586579)) (lf 140753663525096)) (node (node (lf 3825475609) (lf 16913031292) (lf 3825475609) (lf 3825475609)) (node (lf 434227) (lf 1117002670294368300) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 1152998479011627020) (lf 1810525) (lf 1810525)) (lf 8389615707)) (node (node (lf 122606352326799) (lf 1144021520621748288) (lf 122606352326799) (lf 122606352326799)) (node (lf 16980123835) (lf 135799081926668) (lf 16980123835) (lf 16980123835)) (node (lf 70925010214945) (lf 90170691190816) (lf 70925010214945) (lf 70925010214945)) (lf 141304358904033))) (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 116560715481146) (lf 26940786663433) (lf 26940786663433)) (node (lf 15570903238) (lf 16576790608) (lf 15570903238) (lf 15570903238)) (node (lf 8855486620552901755048) (lf 15570108496) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9961593097067773902854) (lf 3309935) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906250925) (lf 9150539907251877609496) (lf 15906250925) (lf 15906250925)) (node (lf 134155184283858) (lf 7305604284502109274124) (lf 134155184283858) (lf 134155184283858)) (lf 2056403)) (node (node (lf 85232590957989897410068490) (lf 878300894658461736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 93696104730989123072213014) (lf 131955624050772) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8265136760400524181660) (lf 120955809267726) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 68727329366109)) (node (node (lf 53328528793625) (lf 131956428505155) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135012671697354908) (lf 806232304564568090) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 8634112179769926238370) (lf 140748226822176) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3260743) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 15302459492) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794255) (lf 630578722004631560) (lf 1794255) (lf 1794255)) (node (lf 68726792478821) (lf 15838593132) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14161240211) (lf 3375485) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 1144046257217454108) (lf 12819243183) (lf 12819243183)) (node (lf 5839167513) (lf 8117360102938608271372) (lf 5839167513) (lf 5839167513)) (lf 16980582645)) (node (node (lf 6241394717) (lf 878307491996762156) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 9150593984532266614870) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664121374) (lf 87971265249306) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16980549853)) (node (node (lf 1008894837821505688) (lf 1135043458626453624) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575599) (lf 11006271524) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132901) (lf 8117360116132747804708) (lf 130307766132901) (lf 130307766132901)) (lf 3162383))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 125359358771296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302181903) (lf 8117360100739585015816) (lf 5302181903) (lf 5302181903)) (node (lf 8855504637150434525356) (lf 122053173428304) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893319) (lf 13087703092) (lf 10268893319) (lf 10268893319)) (node (lf 1369129474381414440) (lf 9371810772940340330536) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6241869851) (lf 999876089399083020) (lf 6241869851) (lf 6241869851)) (lf 2089207)) (node (node (lf 34636831121435) (lf 1116999922052169780) (lf 34636831121435) (lf 34636831121435)) (node (lf 12416524441) (lf 135798813491208) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051105) (lf 129752707727386) (lf 53332690051105) (lf 53332690051105)) (lf 70927023841401)) (node (node (lf 55528088969221) (lf 125354795368476) (lf 55528088969221) (lf 55528088969221)) (node (lf 11806492703664705568800) (lf 990890336124108848) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 128108608413863) (lf 1153011673150914596) (lf 128108608413863) (lf 128108608413863)) (lf 3277083)))) (node (node (node (node (lf 286731) (lf 3260721) (lf 286731) (lf 286731)) (node (lf 6912548903) (lf 136350717116456) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 15839158380) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 8191345257408394657840) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1206980094170578948) (lf 3228009) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879686285) (lf 6346436649659320827928) (lf 11879686285) (lf 11879686285)) (node (lf 14698602707) (lf 6493893502061884063756) (lf 14698602707) (lf 14698602707)) (lf 1153054011597586608)) (node (node (lf 828750302635278472) (lf 109961363521547) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482931) (lf 1117024660526923820) (lf 1482931) (lf 1482931)) (node (lf 53332555767837) (lf 87970459942926) (lf 53332555767837) (lf 53332555767837)) (lf 8523833403)) (node (node (lf 122606218076303) (lf 126457260564582) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980074653) (lf 1044912087350706188) (lf 16980074653) (lf 16980074653)) (node (lf 141302345474209) (lf 9445471644047699640352) (lf 141302345474209) (lf 141302345474209)) (lf 141304224686305))) (node (node (node (lf 872488965) (lf 3506491) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 136351925076026) (lf 57727649128485) (lf 57727649128485)) (node (lf 15570903176) (lf 120958292443228) (lf 15570903176) (lf 15570903176)) (node (lf 7449976939) (lf 122060555403356) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988614) (lf 3391859) (lf 95668115988614) (lf 95668115988614)) (node (lf 130303739076749) (lf 6346436651858344083484) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376054855) (lf 8559982881516640485388) (lf 6376054855) (lf 6376054855)) (lf 1728691)) (node (node (lf 981871590655615122) (lf 109964250382376) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515671) (lf 1008923977697722454) (lf 1515671) (lf 1515671)) (node (lf 9298167940976408625308) (lf 9530359822) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 17249050875)) (node (node (lf 10625756950164884652056) (lf 1144037463741677664) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1564735) (lf 16577151002) (lf 1564735) (lf 1564735)) (node (lf 64328745951333) (lf 999887084515360800) (lf 64328745951333) (lf 64328745951333)) (lf 3383707))) (node (node (node (lf 4764852231) (lf 3195211) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402121) (lf 16913072252) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925339) (lf 84671522357256) (lf 1925339) (lf 1925339)) (node (lf 1639370194860933164) (lf 999907975236288582) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 5704687641) (lf 3359103) (lf 5704687641) (lf 5704687641)) (node (lf 11745419407) (lf 8264952085320225423400) (lf 11745419407) (lf 11745419407)) (node (lf 8120967253) (lf 792710507613519884) (lf 8120967253) (lf 8120967253)) (lf 16980549861)) (node (node (lf 10805813403) (lf 131952938418187) (lf 10805813403) (lf 10805813403)) (node (lf 8120639541) (lf 1117024664285020260) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862815) (lf 90170288537626) (lf 140202833862815) (lf 140202833862815)) (lf 70927023726687)) (node (node (lf 1008911880453062808) (lf 92369177608216) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819325087) (lf 891811143516471332) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040484) (lf 11006509092) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3293455))) (node (node (node (lf 9740061028098481635332) (lf 3244381) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560118009301034107016) (lf 138553498501216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14966972615) (lf 120955406614536) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324327) (lf 129749754937424) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10671546503) (lf 14227767363) (lf 10671546503) (lf 10671546503)) (node (lf 132503030849705) (lf 8265105207707556298792) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107586587) (lf 8191345237617185357836) (lf 6107586587) (lf 6107586587)) (lf 8121131113)) (node (node (lf 52229017165839) (lf 1035935129162006586) (lf 52229017165839) (lf 52229017165839)) (node (lf 1414164371814629402) (lf 806222408020246540) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 70925010329681) (lf 990876586591518746) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577)) (node (node (lf 88255274378863047984037892) (lf 139648446742556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575585) (lf 13288529990) (lf 12953575585) (lf 12953575585)) (node (lf 1108013067185733798) (lf 999889284612472868) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 13423181868) (lf 15503532199) (lf 15503532199)) (node (lf 12027664488512300269574) (lf 1466478) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388457) (lf 120959567364166) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552966797) (lf 3195245) (lf 112711552966797) (lf 112711552966797)) (node (lf 15906218149) (lf 954873082366558232) (lf 15906218149) (lf 15906218149)) (node (lf 6241820755) (lf 8117206980551277395980) (lf 6241820755) (lf 6241820755)) (lf 2056437)) (node (node (lf 828750302635278472) (lf 1135014318682636312) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482805) (lf 954873085050912832) (lf 1482805) (lf 1482805)) (node (lf 12839366271999406669852) (lf 8117306060842591354894) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16980598971)) (node (node (lf 8191075032088930599054) (lf 139651400097918) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980123821) (lf 135799082172428) (lf 16980123821) (lf 16980123821)) (node (lf 140752589668512) (lf 8191147090228696973344) (lf 140752589668512) (lf 140752589668512)) (lf 141303419248833))) (node (node (node (lf 2483134469) (lf 3408193) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 125357211287616) (lf 57727649128457) (lf 57727649128457)) (node (lf 876611) (lf 6051162634893771505672) (lf 876611) (lf 876611)) (node (lf 8255299691) (lf 140752253354076) (lf 8255299691) (lf 8255299691))) (node (node (lf 927837191354310790) (lf 3375481) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 61027123601455) (lf 9150341751067296202780) (lf 61027123601455) (lf 61027123601455)) (node (lf 122609976631495) (lf 720652911562194956) (lf 122609976631495) (lf 122609976631495)) (lf 8121131109)) (node (node (lf 1286173) (lf 1026927928699289640) (lf 1286173) (lf 1286173)) (node (lf 1466519) (lf 1144037464077221984) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 891790798927478798) (lf 69825498701911) (lf 69825498701911)) (lf 141304224719085)) (node (node (lf 88521357631641) (lf 1135032463510175844) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523358271) (lf 98416626352154) (lf 8523358271) (lf 8523358271)) (node (lf 107598678076773038304280612) (lf 1153009474127659040) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260681))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 101716168319113) (lf 125358553464916) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480269) (lf 6493992579054663139336) (lf 15906480269) (lf 15906480269)) (node (lf 139104127639781) (lf 1153030364848586822) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10182981059645553180690) (lf 3473791) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 26941189365801) (lf 7084387486198430908456) (lf 26941189365801) (lf 26941189365801)) (node (lf 1549291054145634328) (lf 122055186694156) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16443547829)) (node (node (lf 14832345243) (lf 1035935128356700206) (lf 14832345243) (lf 14832345243)) (node (lf 3825541145) (lf 98418102820912) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161194654) (lf 792718202181648410) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358985951)) (node (node (lf 15235063971) (lf 16107372568) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 990890335318802468) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 129753378816036) (lf 1892455) (lf 1892455)) (lf 3227925))) (node (node (node (lf 110512261111941) (lf 3162463) (lf 110512261111941) (lf 110512261111941)) (node (lf 102266259734690) (lf 136354743648356) (lf 102266259734690) (lf 102266259734690)) (node (lf 184724396580942) (lf 9127706632) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538450182190) (lf 9445732885811436437596) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 2214797335) (lf 15033172035) (lf 2214797335) (lf 2214797335)) (node (lf 132504104607913) (lf 9298275998224501112872) (lf 132504104607913) (lf 132504104607913)) (node (lf 16846135515) (lf 9445723834631716569100) (lf 16846135515) (lf 16846135515)) (lf 141303956185273)) (node (node (lf 86441664369572064459407374) (lf 963877535526600768) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564859) (lf 792710508217499660) (lf 1564859) (lf 1564859)) (node (lf 8657838173) (lf 84669777969178) (lf 8657838173) (lf 8657838173)) (lf 70926889394241)) (node (node (lf 125906229436579) (lf 123155906297886) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953526433) (lf 974928) (lf 12953526433) (lf 12953526433)) (node (lf 66527500754985) (lf 11811815472) (lf 66527500754985) (lf 66527500754985)) (lf 3326241))))) (node (node (node (node (node (lf 155653) (lf 3408169) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 139648580960286) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695649) (lf 16577691740) (lf 141300197695649) (lf 141300197695649)) (node (lf 1621361843598295080) (lf 11812061232) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 7379454317793297612932) (lf 3514795) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 16913399932) (lf 1417261) (lf 1417261)) (node (lf 22549364817) (lf 1044909887320621064) (lf 22549364817) (lf 22549364817)) (lf 132507057856689)) (node (node (lf 270361) (lf 1966147) (lf 270361) (lf 270361)) (node (lf 1080969475564880040) (lf 1080969475228434476) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698569883) (lf 1044912086746726412) (lf 14698569883) (lf 14698569883)) (lf 1153058410315186360)) (node (node (lf 88521357582479) (lf 131954483134528) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845856923) (lf 76971183071244) (lf 16845856923) (lf 16845856923)) (node (lf 8657838161) (lf 8560289133987883630618) (lf 8657838161) (lf 8657838161)) (lf 141304359002353))) (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 136350985551916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 120958292295760) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789159081) (lf 140750776959046) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918828892453707908) (lf 3211631) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390243469) (lf 1135017067461705752) (lf 97318390243469) (lf 97318390243469)) (node (lf 134155184283858) (lf 9445372553860781031436) (lf 134155184283858) (lf 134155184283858)) (lf 2023635)) (node (node (lf 85232590831888008332066826) (lf 774711497837576203) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098979476296319140) (lf 1135039060378615872) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890928797) (lf 8117360104038119899150) (lf 123709890928797) (lf 123709890928797)) (lf 70926889607277)) (node (node (lf 1318945) (lf 1008923970718318603) (lf 1318945) (lf 1318945)) (node (lf 16979959965) (lf 9530433550) (lf 16979959965) (lf 16979959965)) (node (lf 15369789603) (lf 127554087092256) (lf 15369789603) (lf 15369789603)) (lf 9482770504547611443392))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582280) (lf 14228717652) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1794253) (lf 8190984947447971807240) (lf 1794253) (lf 1794253)) (node (lf 1925347) (lf 129757942218856) (lf 1925347) (lf 1925347))) (node (node (lf 5570256915) (lf 3539321) (lf 5570256915) (lf 5570256915)) (node (lf 11142328850567662002214) (lf 8265096193911231774748) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1108007568553853078) (lf 8191093036038052151308) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389566517)) (node (node (lf 6241361947) (lf 1135014319756378152) (lf 6241361947) (lf 6241361947)) (node (lf 2023591) (lf 8412724221582542372950) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 8707863079980758712334) (lf 69825364418591) (lf 69825364418591)) (lf 17249050845)) (node (node (lf 123705863938201) (lf 136355549569144) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341871) (lf 16577200160) (lf 8523341871) (lf 8523341871)) (node (lf 128108474425509) (lf 9445732852826087604256) (lf 128108474425509) (lf 128108474425509)) (lf 3260685))) (node (node (node (lf 13355835527) (lf 3293521) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289417) (lf 16107880534) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465167) (lf 738665113061720072) (lf 5436465167) (lf 5436465167)) (node (lf 139104127590573) (lf 1153042459476590672) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84023517438318590189256710) (lf 13087604776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1369121227842879528) (lf 8265006128515753967656) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6376104027) (lf 891789697402585100) (lf 6376104027) (lf 6376104027)) (lf 974951)) (node (node (lf 990879889489084556) (lf 1008913530995081268) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711622837) (lf 9127780360) (lf 16711622837) (lf 16711622837)) (node (lf 6510338141) (lf 120956614574106) (lf 6510338141) (lf 6510338141)) (lf 1153061708849987774)) (node (node (lf 29140078370853) (lf 13423050780) (lf 29140078370853) (lf 29140078370853)) (node (lf 70922862534705) (lf 12013928496) (lf 70922862534705) (lf 70922862534705)) (node (lf 61029808136231) (lf 999889283538616356) (lf 61029808136231) (lf 61029808136231)) (lf 3162395)))) (node (node (node (node (lf 286727) (lf 3506479) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 123156577386536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 15570722920) (lf 680003) (lf 680003)) (node (lf 132506789404873) (lf 999895880608383024) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 122891) (lf 3359079) (lf 122891) (lf 122891)) (node (lf 59926403915789) (lf 139654889193596) (lf 59926403915789) (lf 59926403915789)) (node (lf 102157552558725185994768402) (lf 8707863076682223829000) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 132506990739632)) (node (node (lf 3825410057) (lf 17047249022) (lf 3825410057) (lf 3825410057)) (node (lf 483379) (lf 1144024268058640428) (lf 483379) (lf 483379)) (node (lf 68725987057755) (lf 84671925010446) (lf 68725987057755) (lf 68725987057755)) (lf 8389615675)) (node (node (lf 122608365609119) (lf 116561655914580) (lf 122608365609119) (lf 122608365609119)) (node (lf 12550840477) (lf 999876089398845452) (lf 12550840477) (lf 12550840477)) (node (lf 141302345490653) (lf 738678305187987488) (lf 141302345490653) (lf 141302345490653)) (lf 141304358904001))) (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 123157785346106) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490503816) (lf 140746078945331) (lf 13490503816) (lf 13490503816)) (node (lf 9150634525732254580904) (lf 15838576720) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961593105863866925062) (lf 3342703) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130304007577741) (lf 9298113859841822457880) (lf 130304007577741) (lf 130304007577741)) (node (lf 16376365269) (lf 693631313797922828) (lf 16376365269) (lf 16376365269)) (lf 2056371)) (node (node (lf 102815008792731) (lf 864783491727163403) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515699) (lf 1117009269243183188) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344028) (lf 122055320911886) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 14020102025499227619436)) (node (node (lf 53330676293663) (lf 131956429316192) (lf 53330676293663) (lf 53330676293663)) (node (lf 1135012671697289372) (lf 806234503587856410) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1876069) (lf 891800692518862880) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402149) (lf 15436677222) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925327) (lf 78074452492296) (lf 1925327) (lf 1925327)) (node (lf 68726792478765) (lf 140753327095916) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 945853788618670227) (lf 3391869) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11879702671) (lf 1080987066475216926) (lf 11879702671) (lf 11879702671)) (node (lf 8120967255) (lf 8191147079233580695564) (lf 8120967255) (lf 8120967255)) (lf 16712114405)) (node (node (lf 51129505521677) (lf 109964250415148) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543157) (lf 1117024664016584800) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424395685918) (lf 7305631313796454940698) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 16980484317)) (node (node (lf 8265006124671624773784) (lf 1144050657881211000) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575583) (lf 12013830180) (lf 12953575583) (lf 12953575583)) (node (lf 134705812644005) (lf 8191147092427720228900) (lf 134705812644005) (lf 134705812644005)) (lf 3211535))) (node (node (node (lf 9740061028098481635332) (lf 3227993) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560081976655523119240) (lf 126458870415456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7449862223) (lf 8707655911099364409352) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007368015970476) (lf 1153043558988234832) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429659287) (lf 13087801408) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526761) (lf 954873083440300072) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376087635) (lf 1044912086343876620) (lf 6376087635) (lf 6376087635)) (lf 2023655)) (node (node (lf 52229017165851) (lf 1135014320561684532) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622825) (lf 990890333439754248) (lf 16711622825) (lf 16711622825)) (node (lf 6510338129) (lf 10335666202) (lf 6510338129) (lf 6510338129)) (lf 70927023841377)) (node (node (lf 55528894341157) (lf 16107405340) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806492703664705503264) (lf 98418102747184) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1108013067185963206) (lf 8191345250811324891172) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3326235)))) (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (node (lf 6912598055) (lf 138549740404776) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 15838666860) (lf 1859779) (lf 1859779)) (node (lf 128108608430249) (lf 8707854091473201627184) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1206988890263601156) (lf 3309929) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15906250925) (lf 7822194189957278826520) (lf 15906250925) (lf 15906250925)) (node (lf 14430134419) (lf 78074720927756) (lf 14430134419) (lf 14430134419)) (lf 1007715)) (node (node (lf 87971199107208) (lf 1008889885857701912) (lf 87971199107208) (lf 87971199107208)) (node (lf 1532083) (lf 1135039059036438572) (lf 1532083) (lf 1532083)) (node (lf 68725987057693) (lf 720654011073822734) (lf 68725987057693) (lf 68725987057693)) (lf 17114833147)) (node (node (lf 122606218043535) (lf 16107765955) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953493677) (lf 76973196337164) (lf 12953493677) (lf 12953493677)) (node (lf 140752589668572) (lf 96767761055776) (lf 140752589668572) (lf 140752589668572)) (lf 141304224686273))) (node (node (node (lf 73733) (lf 3522875) (lf 73733) (lf 73733)) (node (lf 57728185999397) (lf 138550948364346) (lf 57728185999397) (lf 57728185999397)) (node (lf 745551) (lf 1153057309192093790) (lf 745551) (lf 745551)) (node (lf 7315742819) (lf 127558113624156) (lf 7315742819) (lf 7315742819))) (node (node (lf 113260302033030) (lf 3424627) (lf 113260302033030) (lf 113260302033030)) (node (lf 15906218125) (lf 6641584557038233780252) (lf 15906218125) (lf 15906218125)) (node (lf 5839052823) (lf 693631315811188748) (lf 5839052823) (lf 5839052823)) (lf 9224480056518695862450)) (node (node (lf 981886983952629915) (lf 954855485616971816) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023609) (lf 1035945575461994582) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 140747018862606) (lf 1826911) (lf 1826911)) (lf 139105067180253)) (node (node (lf 10625756967207516225564) (lf 1035953271707844708) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592315) (lf 990890334647713818) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971941) (lf 1044923081460154400) (lf 59930430971941) (lf 59930430971941)) (lf 3178761))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 101716705222821) (lf 17047289982) (lf 101716705222821) (lf 101716705222821)) (node (lf 1053962173398220994) (lf 693629114774667272) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1639378441399517228) (lf 1044943972181082182) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 5704687645) (lf 3383707) (lf 5704687645) (lf 5704687645)) (node (lf 12819226767) (lf 9150395800859894513704) (lf 12819226767) (lf 12819226767)) (node (lf 6510256153) (lf 108861046964236) (lf 6510256153) (lf 6510256153)) (lf 16980549845)) (node (node (lf 121506840682651) (lf 131952938606636) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543145) (lf 1135043461646352504) (lf 4362543145) (lf 4362543145)) (node (lf 122610245099679) (lf 738675006653104154) (lf 122610245099679) (lf 122610245099679)) (lf 69827243663455)) (node (node (lf 1335331) (lf 94568200896536) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 90165322604580) (lf 17114325179) (lf 17114325179)) (node (lf 1099005867797004452) (lf 120957285662756) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326223))) (node (node (node (lf 1188972293469052932) (lf 3277149) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12550791341) (lf 139653010145376) (lf 12550791341) (lf 12550791341)) (node (lf 13893165199) (lf 122054918258696) (lf 13893165199) (lf 13893165199)) (node (lf 69826438324271) (lf 1153051255569743952) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429708439) (lf 14228676692) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607919) (lf 1080987067146305576) (lf 132504104607919) (lf 132504104607919)) (node (lf 8255135771) (lf 8560280119092047478796) (lf 8255135771) (lf 8255135771)) (lf 8658034793)) (node (node (lf 52228882915343) (lf 131954483085370) (lf 52228882915343) (lf 52228882915343)) (node (lf 1414197357364863026) (lf 806234502648332300) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 53332689952801) (lf 999883785980477466) (lf 53332689952801) (lf 53332689952801)) (lf 70927023611969)) (node (node (lf 88255274414894044227608580) (lf 13423067166) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691323553) (lf 16577511494) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108012517094375590) (lf 9445732855025110859812) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3178785)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 116559775957036) (lf 11745419427) (lf 11745419427)) (node (lf 12027736546106338197510) (lf 974958) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899593) (lf 122059079008326) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 94568470126724) (lf 3244397) (lf 94568470126724) (lf 94568470126724)) (node (lf 1417357) (lf 963880281621315608) (lf 1417357) (lf 1417357)) (node (lf 696403) (lf 8190993956846249820172) (lf 696403) (lf 696403)) (lf 2007267)) (node (node (lf 101165808427144) (lf 1144021517937393688) (lf 101165808427144) (lf 101165808427144)) (node (lf 11363716797751741530148) (lf 1008916280579457088) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12839492374438441861148) (lf 8191093037137563779086) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114816747)) (node (node (lf 8191210140627843104918) (lf 131955624009812) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980123805) (lf 1112477078420455438) (lf 16980123805) (lf 16980123805)) (node (lf 140752589652128) (lf 108862389141536) (lf 140752589652128) (lf 140752589652128)) (lf 9482770506747171700960))) (node (node (node (lf 303109) (lf 3440961) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 16107700288) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 876635) (lf 6493884492663606050824) (lf 876635) (lf 876635)) (node (lf 13355992209000642732130) (lf 127558247841886) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 61026184060943) (lf 7822194192156302082076) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976533143) (lf 8117288045344570212364) (lf 122609976533143) (lf 122609976533143)) (lf 8121131093)) (node (node (lf 2214830107) (lf 131954482937896) (lf 2214830107) (lf 2214830107)) (node (lf 1564839) (lf 131956832010342) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 990869989521752078) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719069)) (node (node (lf 123705863954589) (lf 1117019164512288870) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341807) (lf 135800021696538) (lf 4228341807) (lf 4228341807)) (node (lf 13134568226422340206628) (lf 8191345248612301635616) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3326217))) (node (node (node (lf 11208302727) (lf 3178833) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160357) (lf 16107864148) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 90169080578056) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 9445777909713082318918) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182981059645553131524) (lf 3539327) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 35737416622125) (lf 8264979106917989695528) (lf 35737416622125) (lf 35737416622125)) (node (lf 12691900407449786155032) (lf 127552744914956) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 16443416757)) (node (node (lf 10805813389) (lf 1116999921649516590) (lf 10805813389) (lf 10805813389)) (node (lf 8120639529) (lf 806221308240166920) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161129118) (lf 8117360110635189665818) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358756543)) (node (node (lf 1368227) (lf 139648178307096) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 999889283538378788) (lf 1581121) (lf 1581121)) (node (lf 57731273482311) (lf 11006754852) (lf 57731273482311) (lf 57731273482311)) (lf 3277077))) (node (node (node (lf 110512261243017) (lf 3211615) (lf 110512261243017) (lf 110512261243017)) (node (lf 128654538801314) (lf 16108011622) (lf 128654538801314) (lf 128654538801314)) (node (lf 184724396580942) (lf 140746616209416) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503516619794991923246) (lf 9445777921807710224476) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 204823) (lf 15033983072) (lf 204823) (lf 204823)) (node (lf 864788446912544936) (lf 9372062974519473537064) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832853147) (lf 8560289126291302236172) (lf 14832853147) (lf 14832853147)) (lf 1153058410315284712)) (node (node (lf 88521357615255) (lf 1008913531800387648) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325083) (lf 9395658764) (lf 12819325083) (lf 12819325083)) (node (lf 6510321697) (lf 1153006175592775706) (lf 6510321697) (lf 6510321697)) (lf 70926620958785)) (node (node (lf 125905692598437) (lf 125354929586206) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953460897) (lf 2023504) (lf 12953460897) (lf 12953460897)) (node (lf 66527500738601) (lf 120958090969136) (lf 66527500738601) (lf 66527500738601)) (lf 3195173))))) (node (node (node (node (node (lf 286725) (lf 3457321) (lf 286725) (lf 286725)) (node (lf 8412526040113757855906) (lf 94569274638376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197630113) (lf 14898937907) (lf 141300197630113) (lf 141300197630113)) (node (lf 132506789404901) (lf 140749300564016) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 900812294652502150) (lf 3375461) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941055082509) (lf 17047617662) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1062924286098538504) (lf 5839167571) (lf 5839167571)) (lf 141303419347121)) (node (node (lf 204809) (lf 1966275) (lf 204809) (lf 204809)) (node (lf 1080969475564863656) (lf 954873083708735532) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16846119067) (lf 9445777877827245113356) (lf 16846119067) (lf 16846119067)) (lf 8523849851)) (node (node (lf 122606352326807) (lf 1116999922857476160) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953542837) (lf 98415686582284) (lf 12953542837) (lf 12953542837)) (node (lf 6510223393) (lf 1044919783328120858) (lf 6510223393) (lf 6510223393)) (lf 141304359002337))) (node (node (node (lf 1597575) (lf 3424567) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 13423198254) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 135804584968272) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835670185) (lf 14764703824) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1171471) (lf 3260783) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 8265096191712208519192) (lf 130304007577765) (lf 130304007577765)) (node (lf 14765695186) (lf 5903651734897633214476) (lf 14765695186) (lf 14765695186)) (lf 2023603)) (node (node (lf 85232590957989897477251082) (lf 774711499381112872) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516153) (lf 1008922878186094676) (lf 516153) (lf 516153)) (node (lf 139103322218653) (lf 108861181181966) (lf 139103322218653) (lf 139103322218653)) (lf 68727732019293)) (node (node (lf 18144022470681) (lf 131955758227542) (lf 18144022470681) (lf 18144022470681)) (node (lf 864793395117523100) (lf 16577052686) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15772475619) (lf 129753110380576) (lf 15772475619) (lf 15772475619)) (lf 9482761497348356702400))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 89464347826477860678565896) (lf 14362935382) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1925325) (lf 8559919828922833928200) (lf 1925325) (lf 1925325)) (node (lf 2056427) (lf 15570157672) (lf 2056427) (lf 2056427))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 11142328850567594819598) (lf 1080980469271134236) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510272597) (lf 96766418878476) (lf 6510272597) (lf 6510272597)) (lf 7852564565)) (node (node (lf 51129237069837) (lf 1144021519011135528) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023575) (lf 8486511197877514797142) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664186958) (lf 999877189984567310) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139104664527069)) (node (node (lf 123708011454617) (lf 138554572824700) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 1112497970349654048) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681061) (lf 96768029491236) (lf 130307497681061) (lf 130307497681061)) (lf 3293453))) (node (node (node (lf 13355901063) (lf 3342673) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 136353804124246) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989319) (lf 96766150443016) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368016167116) (lf 1044957166320730192) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268893331) (lf 11543273516) (lf 10268893331) (lf 10268893331)) (node (lf 1369129474381430828) (lf 9150449844055423057960) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6241869907) (lf 8117459182130410602508) (lf 6241869907) (lf 6241869907)) (lf 974935)) (node (node (lf 1302559) (lf 1026927929504596020) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 16577003528) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051153) (lf 122056126218266) (lf 53332690051153) (lf 53332690051153)) (lf 1148555360443547838)) (node (node (lf 55528357437477) (lf 116558702215196) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862469153) (lf 16577331248) (lf 70922862469153) (lf 70922862469153)) (node (lf 108203214755541699262988326) (lf 1062939679261327396) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3195163)))) (node (node (node (node (lf 548871) (lf 3178801) (lf 548871) (lf 548871)) (node (lf 8412526040113757855876) (lf 125355600674856) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 811075) (lf 16577790056) (lf 811075) (lf 811075)) (node (lf 132506789404841) (lf 1044931877553176624) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 221195) (lf 3408231) (lf 221195) (lf 221195)) (node (lf 11879686309) (lf 6346382606463792283672) (lf 11879686309) (lf 11879686309)) (node (lf 14430150867) (lf 1062924286232985608) (lf 14430150867) (lf 14430150867)) (lf 140753663525040)) (node (node (lf 88520954929289) (lf 878294296514854936) (lf 88520954929289) (lf 88520954929289)) (node (lf 417827) (lf 1080987067414741036) (lf 417827) (lf 417827)) (node (lf 68725718605853) (lf 693632413309550606) (lf 68725718605853) (lf 68725718605853)) (lf 8523833451)) (node (node (lf 87421577519247) (lf 123158725681248) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980074677) (lf 999876091076919308) (lf 16980074677) (lf 16980074677)) (node (lf 123710025212065) (lf 8117306070738196004896) (lf 123710025212065) (lf 123710025212065)) (lf 141304224751857))) (node (node (node (lf 873787397950718084) (lf 3391803) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31339370061861) (lf 125356808634426) (lf 31339370061861) (lf 31339370061861)) (node (lf 127556839325832) (lf 140746079264848) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150666052578913616040) (lf 901200) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9961593105864873598986) (lf 3482023) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11611185293) (lf 9371900836136794882072) (lf 11611185293) (lf 11611185293)) (node (lf 1761367) (lf 8117261023746805940236) (lf 1761367) (lf 1761367)) (lf 1859795)) (node (node (lf 102815008776339) (lf 864783491928686632) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564857) (lf 1135023667752697940) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811278492) (lf 127552879132686) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 14020102025499227619420)) (node (node (lf 35736342732825) (lf 1117015865977405536) (lf 35736342732825) (lf 35736342732825)) (node (lf 1135009372759752860) (lf 806241100657721370) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 59930430972003) (lf 891800694532128800) (lf 59930430972003) (lf 59930430972003)) (lf 3416479))) (node (node (node (lf 1543626759) (lf 3342663) (lf 1543626759) (lf 1543626759)) (node (lf 97318121824393) (lf 1966280) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794243) (lf 639585919246123016) (lf 1794243) (lf 1794243)) (node (lf 68726792429613) (lf 17180917870) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3557007385) (lf 3416479) (lf 3557007385) (lf 3557007385)) (node (lf 97318524477583) (lf 6862999535715749363752) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510272537) (lf 8560081960708442816524) (lf 6510272537) (lf 6510272537)) (lf 16712114389)) (node (node (lf 6241361933) (lf 1026927928967725100) (lf 6241361933) (lf 6241361933)) (node (lf 3825639465) (lf 1135039062526099552) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862871) (lf 8117288053041151606810) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513900345131228)) (node (node (lf 1008911880453079196) (lf 1144052856904466556) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114341567) (lf 11006828580) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079461) (lf 792723701753053220) (lf 134706081079461) (lf 134706081079461)) (lf 3244303))) (node (node (node (lf 1188963496369373188) (lf 3178845) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8560118005452542083208) (lf 16107962464) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6375989263) (lf 108860778528776) (lf 6375989263) (lf 6375989263)) (node (lf 9298226494919463764140) (lf 127550731649104) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546515) (lf 1638467) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849709) (lf 1008916278968844328) (lf 132503030849709) (lf 132503030849709)) (node (lf 8255168603) (lf 1062926485121794060) (lf 8255168603) (lf 8255168603)) (lf 2023639)) (node (node (lf 18144022421519) (lf 1144021519816441908) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622809) (lf 1062947927477813256) (lf 16711622809) (lf 16711622809)) (node (lf 8657838175) (lf 140747824168986) (lf 8657838175) (lf 8657838175)) (lf 70927023841345)) (node (node (lf 88253503491431971867082756) (lf 136349911810076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806492703664302850080) (lf 13288128563) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 1108013067185963174) (lf 8707854084876131860516) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3408159)))) (node (node (node (node (lf 548899) (lf 3326257) (lf 548899) (lf 548899)) (node (lf 11342766243) (lf 139649252048936) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 16577822828) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 990888682427482160) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1206988891270258698) (lf 3391851) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1417381) (lf 1080958478769815576) (lf 1417381) (lf 1417381)) (node (lf 14698569875) (lf 7305550241306580729868) (lf 14698569875) (lf 14698569875)) (lf 111830139851395718072385586)) (node (node (lf 101165808427158) (lf 131954482806808) (lf 101165808427158) (lf 101165808427158)) (node (lf 1466531) (lf 1144046258291195948) (lf 1466531) (lf 1466531)) (node (lf 68725718556701) (lf 6493992582353198022670) (lf 68725718556701) (lf 68725718556701)) (lf 16980599019)) (node (node (lf 122608365592719) (lf 136352865214584) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953493661) (lf 98415686828044) (lf 12953493661) (lf 12953493661)) (node (lf 123709958095008) (lf 792721500716531744) (lf 123709958095008) (lf 123709958095008)) (lf 141303956250849))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 13423345728) (lf 57727112224777) (lf 57727112224777)) (node (lf 876623) (lf 5239505895649074839560) (lf 876623) (lf 876623)) (node (lf 8255283307) (lf 129757136912476) (lf 8255283307) (lf 8255283307))) (node (node (lf 113261375774854) (lf 3539315) (lf 113261375774854) (lf 113261375774854)) (node (lf 1433647) (lf 6862945485923151052828) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 9445426597056309575692) (lf 52232641372183) (lf 52232641372183)) (lf 2007157)) (node (node (lf 981886983818403986) (lf 954870334661230632) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564851) (lf 1117010368754810966) (lf 1564851) (lf 1564851)) (node (lf 53332690034775) (lf 8117459183229922230286) (lf 53332690034775) (lf 53332690034775)) (lf 16980599021)) (node (node (lf 10625756967207516225560) (lf 131956697751652) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592303) (lf 1112511164086730778) (lf 4362592303) (lf 4362592303)) (node (lf 64328745918501) (lf 1062937480238071840) (lf 64328745918501) (lf 64328745918501)) (lf 3211529))) (node (node (node (lf 4765048839) (lf 3260747) (lf 4765048839) (lf 4765048839)) (node (lf 97318121808009) (lf 117661971955796) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906611405) (lf 87970057289736) (lf 15906611405) (lf 15906611405)) (node (lf 1639378441399468076) (lf 1062958370958999622) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10182836931263069306884) (lf 3408255) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 855780697969049742) (lf 9297969753449839362088) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120868889) (lf 9395896332) (lf 8120868889) (lf 8120868889)) (lf 16980549813)) (node (node (lf 10537361549) (lf 131954482970668) (lf 10537361549) (lf 10537361549)) (node (lf 4362543129) (lf 1144050660901109880) (lf 4362543129) (lf 4362543129)) (node (lf 140202699579551) (lf 738675008666370074) (lf 140202699579551) (lf 140202699579551)) (lf 115457138711704186634747966)) (node (node (lf 11208532131) (lf 13423018008) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 98417297195044) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260004) (lf 122056797306916) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178773))) (node (node (node (lf 110511187370119) (lf 3293533) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772016813) (lf 126459138850916) (lf 15772016813) (lf 15772016813)) (node (lf 14966972559) (lf 127552476479496) (lf 14966972559) (lf 14966972559)) (node (lf 69826438291503) (lf 140746079191120) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429642887) (lf 14362894422) (lf 14429642887) (lf 14429642887)) (node (lf 132503030833321) (lf 9150593959243499175976) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967087323) (lf 8707854071681992327180) (lf 14967087323) (lf 14967087323)) (lf 8121032761)) (node (node (lf 86441664369572614550798358) (lf 109964250579008) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11585104751532957909018) (lf 792710503654096908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010329633) (lf 1044919782925271066) (lf 70925010329633) (lf 70925010329633)) (lf 70926889590881)) (node (node (lf 95119098552483) (lf 116558836432926) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197744801) (lf 655411) (lf 141300197744801) (lf 141300197744801)) (node (lf 1908841) (lf 1062939679395774500) (lf 1908841) (lf 1908841)) (lf 3211553)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 123156845821996) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489772093634) (lf 2023534) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899561) (lf 127556637229126) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112160656171140) (lf 3309933) (lf 112160656171140) (lf 112160656171140)) (node (lf 1941677) (lf 1008916277895102488) (lf 1941677) (lf 1941677)) (node (lf 6241820755) (lf 8559928838321111941132) (lf 6241820755) (lf 6241820755)) (lf 2007251)) (node (node (lf 1269787) (lf 954848888547205148) (lf 1269787) (lf 1269787)) (node (lf 12416622757) (lf 131954818678848) (lf 12416622757) (lf 12416622757)) (node (lf 12839492372788973043740) (lf 738668411596603406) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17114816699)) (node (node (lf 8191210140627843104910) (lf 1117009268907638868) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12148121757) (lf 806234502782550030) (lf 12148121757) (lf 12148121757)) (node (lf 6913040483) (lf 10738073632) (lf 6913040483) (lf 6913040483)) (lf 9482770506747171700928))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 89464347826477860678582308) (lf 136352327729216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12175328519692063621130) (lf 76974940848136) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 15906726115) (lf 129757271130206) (lf 15906726115) (lf 15906726115))) (node (node (lf 188435) (lf 3424633) (lf 188435) (lf 188435)) (node (lf 61026049777679) (lf 8486276978811053899804) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553951430) (lf 90169349013516) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121131061)) (node (node (lf 18143888236557) (lf 1116985074618007563) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564823) (lf 136355549610104) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 1152999578523009038) (lf 69825498701855) (lf 69825498701855)) (lf 17249050869)) (node (node (lf 106113677910169) (lf 1135033563021803622) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 10737836064) (lf 4228341791) (lf 4228341791)) (node (lf 13134604255219359170596) (lf 8707854082677108604960) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3178765))) (node (node (node (lf 13355786375) (lf 3211601) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 136353669906516) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465223) (lf 738665111048454152) (lf 5436465223) (lf 5436465223)) (node (lf 132507057823949) (lf 999920069864292432) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10182981059645553180676) (lf 3309953) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 35737416622121) (lf 9150422822457658785832) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549304248956272664) (lf 129751768203276) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 9298276040562678857908)) (node (node (lf 121506840682637) (lf 1135014320159031342) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526453) (lf 806229004821676040) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918370892693662) (lf 792718204194914330) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1153061709118619870)) (node (node (lf 1859747) (lf 92369446043676) (lf 1859747) (lf 1859747)) (node (lf 35738356162593) (lf 1062947929356861476) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 140748495257636) (lf 61029942616135) (lf 61029942616135)) (lf 3293461))) (node (node (node (lf 756688309476966532) (lf 3277151) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128655344124076) (lf 136354877866086) (lf 128655344124076) (lf 128655344124076)) (node (lf 22549241934) (lf 891787498379329544) (lf 22549241934) (lf 22549241934)) (node (lf 13503584176538449985582) (lf 1062970465721352284) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2214797335) (lf 15302418532) (lf 2214797335) (lf 2214797335)) (node (lf 8855301943827497320616) (lf 9372080988917983051816) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967070931) (lf 8707863078881247084556) (lf 14967070931) (lf 14967070931)) (lf 9445854497302812360888)) (node (node (lf 88521357615247) (lf 1026926274868174912) (lf 88521357615247) (lf 88521357615247)) (node (lf 1532059) (lf 12013633548) (lf 1532059) (lf 1532059)) (node (lf 70925010313297) (lf 8560280126788628873242) (lf 70925010313297) (lf 70925010313297)) (lf 14167680482238421467232)) (node (node (lf 125906229469349) (lf 16107421726) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559281) (lf 14764703795) (lf 17248559281) (lf 17248559281)) (node (lf 1621361843598311524) (lf 122057602613296) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3227941))))) (node (node (node (node (node (lf 90119) (lf 3440943) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 105564391079976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933327044768) (lf 14899634270) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608659657) (lf 891809488611885104) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 900812294652502148) (lf 3391845) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59926672416805) (lf 138555109113976) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107619411) (lf 74774173319176) (lf 6107619411) (lf 6107619411)) (lf 141303419314353)) (node (node (lf 2214797321) (lf 16644595832) (lf 2214797321) (lf 2214797321)) (node (lf 1466419) (lf 131954818514988) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 1062926485256241164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8389615723)) (node (node (lf 105014166282383) (lf 1135014321366990912) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953542829) (lf 76973800554508) (lf 12953542829) (lf 12953542829)) (node (lf 8657838113) (lf 9445777885523826507802) (lf 8657838113) (lf 8657838113)) (lf 141304358969585))) (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 116559910174766) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 129754385449040) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063144) (lf 14898937936) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879686285) (lf 1080980469002698776) (lf 11879686285) (lf 11879686285)) (node (lf 16376307922) (lf 84671790792716) (lf 16376307922) (lf 16376307922)) (lf 2056419)) (node (node (lf 85232590957988797898440714) (lf 878296496611885096) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 466983) (lf 1035944475950366804) (lf 466983) (lf 466983)) (node (lf 9298167940976811344076) (lf 9530114062) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889492573)) (node (node (lf 35736342749213) (lf 1026943873429831776) (lf 35736342749213) (lf 35736342749213)) (node (lf 1135012671697354924) (lf 98415821045774) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 15504007331) (lf 10738319392) (lf 15504007331) (lf 15504007331)) (lf 3162371))) (node (node (node (lf 1543577607) (lf 3227975) (lf 1543577607) (lf 1543577607)) (node (lf 97318121824421) (lf 15034024032) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695939) (lf 8707493781512778776584) (lf 1695939) (lf 1695939)) (node (lf 1941613) (lf 140753058660456) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 1080987066340999196) (lf 11879702695) (lf 11879702695)) (node (lf 8120885333) (lf 792710505600253964) (lf 8120885333) (lf 8120885333)) (lf 7852433461)) (node (node (lf 2214830093) (lf 878300894926897196) (lf 2214830093) (lf 2214830093)) (node (lf 9076653869361316282518) (lf 1080987070233313366) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105784551419033653416149022) (lf 9445777878926756741134) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16980549869)) (node (node (lf 864779649745649816) (lf 139654084452478) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575611) (lf 990890335050367008) (lf 12953575611) (lf 12953575611)) (node (lf 134706081112293) (lf 792723699739787300) (lf 134706081112293) (lf 134706081112293)) (lf 3326221))) (node (node (node (lf 13356032135) (lf 3227987) (lf 13356032135) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 139652339056726) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449731143) (lf 792708306576998408) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007368016167084) (lf 1062971565098647632) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671562903) (lf 13087637548) (lf 10671562903) (lf 10671562903)) (node (lf 1369129474381430824) (lf 9298023796645367906344) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8255152219) (lf 9445624755439914237964) (lf 8255152219) (lf 8255152219)) (lf 2040055)) (node (node (lf 18144022454287) (lf 131954483036212) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711688377) (lf 74774777298952) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329693) (lf 127553684439066) (lf 70925010329693) (lf 70925010329693)) (lf 2105473)) (node (node (lf 55528894308389) (lf 123155772080156) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806492703664705568816) (lf 98418102501424) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 128108608643271) (lf 90167336108068) (lf 128108608643271) (lf 128108608643271)) (lf 3244315)))) (node (node (node (node (lf 155659) (lf 3211569) (lf 155659) (lf 155659)) (node (lf 3154452519) (lf 126455112319016) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 15838576691) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 1062946276331094064) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 3457383) (lf 1155085) (lf 1155085)) (node (lf 1450157) (lf 7822122132363240767512) (lf 1450157) (lf 1450157)) (node (lf 14295916691) (lf 5682236762817187397644) (lf 14295916691) (lf 14295916691)) (lf 140753663492272)) (node (node (lf 101715631349897) (lf 878307490654584856) (lf 101715631349897) (lf 101715631349897)) (node (lf 417811) (lf 9371954890327439704108) (lf 417811) (lf 417811)) (node (lf 68725987057749) (lf 693632415322816526) (lf 68725987057749) (lf 68725987057749)) (lf 8523833435)) (node (node (lf 105014032031887) (lf 125357748936804) (lf 105014032031887) (lf 105014032031887)) (node (lf 12550774941) (lf 1044912086343639052) (lf 12550774941) (lf 12550774941)) (node (lf 141302345490593) (lf 8191093047033168429088) (lf 141302345490593) (lf 141302345490593)) (lf 141304224751841))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 16107651130) (lf 26940786647049) (lf 26940786647049)) (node (lf 127556839325832) (lf 999920075568562268) (lf 127556839325832) (lf 127556839325832)) (node (lf 1925227) (lf 17180917840) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044522893318) (lf 3359091) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15906218149) (lf 1080987066072563736) (lf 15906218149) (lf 15906218149)) (node (lf 5839151175) (lf 8191048000041778364428) (lf 5839151175) (lf 5839151175)) (lf 1859763)) (node (node (lf 837756402579759250) (lf 878307491728326696) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515687) (lf 1144030867007455316) (lf 1515687) (lf 1515687)) (node (lf 9298154428528259072156) (lf 129751902421006) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224768237)) (node (node (lf 10625612834976808796184) (lf 1135030264486920288) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1135012671294636188) (lf 12013748250) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 59930162520101) (lf 990879885126402080) (lf 59930162520101) (lf 59930162520101)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 3162443) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289447) (lf 16644636792) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925315) (lf 8707502788712033533960) (lf 1925315) (lf 1925315)) (node (lf 1639378441399517284) (lf 990900775847329862) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5704491033) (lf 3539325) (lf 5704491033) (lf 5704491033)) (node (lf 105015240155279) (lf 7084360464600666636328) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120885273) (lf 8707655913298387664908) (lf 8120885273) (lf 8120885273)) (lf 16712114357)) (node (node (lf 88521223397517) (lf 1035935128222482476) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639449) (lf 1144046261780856928) (lf 3825639449) (lf 3825639449)) (node (lf 123710025162911) (lf 6493992588950267789338) (lf 123710025162911) (lf 123710025162911)) (lf 2089087)) (node (node (lf 1008911880453079192) (lf 85772107743256) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325103) (lf 16577232932) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611234) (lf 108862657576996) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3260687))) (node (node (node (lf 1188972292462395396) (lf 3195229) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8560118009301034123400) (lf 136354475212896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449731087) (lf 9127460872) (lf 7449731087) (lf 7449731087)) (node (lf 9298240007367613317292) (lf 1153049056546455632) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429642899) (lf 1638595) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783081) (lf 131954818482216) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376087579) (lf 76973196574732) (lf 6376087579) (lf 6376087579)) (lf 2039929)) (node (node (lf 52229017165847) (lf 878307492936286266) (lf 52229017165847) (lf 52229017165847)) (node (lf 1531963) (lf 98415418392584) (lf 1531963) (lf 1531963)) (node (lf 6510338081) (lf 891797393983979546) (lf 6510338081) (lf 6510338081)) (lf 70927023808609)) (node (node (lf 88255274414894044227608610) (lf 138548935098396) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575601) (lf 13289021510) (lf 12953575601) (lf 12953575601)) (node (lf 9076843046387410583718) (lf 990882085357715492) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440927)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 98967589650476) (lf 11745435815) (lf 11745435815)) (node (lf 12027736550504854511682) (lf 901171) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789388489) (lf 13288210502) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887652997285959254020) (lf 3178861) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11611185293) (lf 7822284261949826400280) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 639588118269378572) (lf 1744981) (lf 1744981)) (lf 2023669)) (node (node (lf 101165338640520) (lf 1116999920173121560) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466515) (lf 1008916279774150708) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861204) (lf 90169483231246) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16980599003)) (node (node (lf 7010483411371519295630) (lf 138551888470140) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980123829) (lf 76973800800268) (lf 16980123829) (lf 16980123829)) (node (lf 1153045214564941984) (lf 8117360113933724549152) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141303956250817))) (node (node (node (lf 106501) (lf 3375425) (lf 106501) (lf 106501)) (node (lf 31339370061833) (lf 123158187999296) (lf 31339370061833) (lf 31339370061833)) (node (lf 647179) (lf 5682227753418909384712) (lf 647179) (lf 647179)) (node (lf 7449960547) (lf 14764851292) (lf 7449960547) (lf 7449960547))) (node (node (lf 113261375897743) (lf 3252619) (lf 113261375897743) (lf 113261375897743)) (node (lf 61026184060967) (lf 7822176177757792567324) (lf 61026184060967) (lf 61026184060967)) (node (lf 103367511432038389123694614) (lf 87970325725196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8389599349)) (node (node (lf 981886983952621714) (lf 1008913530189774888) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466535) (lf 1117015866312949856) (lf 1466535) (lf 1466535)) (node (lf 53332690034719) (lf 8191246159524894654478) (lf 53332690034719) (lf 53332690034719)) (lf 16980599005)) (node (node (lf 10625756967207516209176) (lf 1117018065000661092) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592287) (lf 1062947928685772826) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418583777378) (lf 87968312852512) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3227913))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289445) (lf 123159530176596) (lf 128104984289445) (lf 128104984289445)) (node (lf 14832738445) (lf 720650712538939400) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091627) (lf 108859033780294) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10182981046451145162756) (lf 3441023) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1450033) (lf 9371756729744811786280) (lf 1450033) (lf 1450033)) (node (lf 8120967193) (lf 120955675049996) (lf 8120967193) (lf 8120967193)) (lf 16443547861)) (node (node (lf 121506572230797) (lf 1116999921515298860) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120705081) (lf 1144052859924365436) (lf 8120705081) (lf 8120705081)) (node (lf 8265145767599913156766) (lf 96767358402586) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 115457138711704186634616894)) (node (node (lf 1351843) (lf 116558433779736) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 90167940087844) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611172) (lf 127554355527716) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3195157))) (node (node (node (lf 110511187370117) (lf 3342685) (lf 110511187370117) (lf 110511187370117)) (node (lf 12550774947) (lf 16107995236) (lf 12550774947) (lf 12550774947)) (node (lf 122059683840142) (lf 129751499767816) (lf 122059683840142) (lf 122059683840142)) (node (lf 13503584176538450182222) (lf 999920070938050652) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1253401) (lf 15033171979) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 1080989266169593896) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832853203) (lf 990868891218182156) (lf 14832853203) (lf 14832853203)) (lf 113643749955258445950943288)) (node (node (lf 86441664369572614550765582) (lf 954870336271843392) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1414197357163462682) (lf 806241099718197260) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 6510321745) (lf 1062934181703188506) (lf 6510321745) (lf 6510321745)) (lf 70926889590849)) (node (node (lf 125905424130211) (lf 117658348077086) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953526449) (lf 1466448) (lf 12953526449) (lf 12953526449)) (node (lf 57731273498665) (lf 108863462883376) (lf 57731273498665) (lf 57731273498665)) (lf 3277089)))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 125355869110316) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 17180917811) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 129755660517446) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112161729912964) (lf 3342701) (lf 112161729912964) (lf 112161729912964)) (node (lf 15906218125) (lf 131954818351128) (lf 15906218125) (lf 15906218125)) (node (lf 7852499029) (lf 8707502790911056789516) (lf 7852499029) (lf 7852499029)) (lf 2007219)) (node (node (lf 32437673631771) (lf 878307491057238046) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702591025317) (lf 1080987068756918336) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441811996) (lf 96766553096206) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16846119099)) (node (node (lf 8191210140627843072142) (lf 1135023667417153620) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980025517) (lf 9529876494) (lf 16980025517) (lf 16980025517)) (node (lf 15504023779) (lf 120957017227296) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171569856))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 89464347790445215167578120) (lf 138551351017536) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1695949) (lf 630578719991365640) (lf 1695949) (lf 1695949)) (node (lf 16846266603) (lf 14899069022) (lf 16846266603) (lf 16846266603))) (node (node (lf 221203) (lf 3449251) (lf 221203) (lf 221203)) (node (lf 61027123585039) (lf 1080958479038251036) (lf 61027123585039) (lf 61027123585039)) (node (lf 1108007568553951382) (lf 738667310071709708) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389566565)) (node (node (lf 51129505521691) (lf 1116985074618228776) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023615) (lf 138554572865660) (lf 2023615) (lf 2023615)) (node (lf 69825364451415) (lf 8191345238716696985614) (lf 69825364451415) (lf 69825364451415)) (lf 141304224653533)) (node (node (lf 123705863954585) (lf 1144040762276560998) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341883) (lf 12013797408) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418583777316) (lf 9445723845626832846880) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3195149))) (node (node (node (lf 10134610055) (lf 3244369) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222793) (lf 138552693194836) (lf 101716705222793) (lf 101716705222793)) (node (lf 6376005711) (lf 8117306057544056471560) (lf 6376005711) (lf 6376005711)) (node (lf 139104396091565) (lf 1044956066809086032) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080579607) (lf 13087473688) (lf 2080579607) (lf 2080579607)) (node (lf 35737416605737) (lf 9297996775047603634216) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549304248956256280) (lf 9396142092) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 991351)) (node (node (lf 14832378013) (lf 878307492533633076) (lf 14832378013) (lf 14832378013)) (node (lf 12416622761) (lf 9127223304) (lf 12416622761) (lf 12416622761)) (node (lf 9371950412022486253726) (lf 108861986488346) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1153061709118619838)) (node (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 70922862583857) (lf 98417297440804) (lf 70922862583857) (lf 70922862583857)) (node (lf 57731273252903) (lf 891802891542118436) (lf 57731273252903) (lf 57731273252903)) (lf 3326229))) (node (node (node (lf 900803497552822404) (lf 3318163) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128655344107682) (lf 139653412798566) (lf 128655344107682) (lf 128655344107682)) (node (lf 184724396580942) (lf 990866690986868744) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538181550126) (lf 9445777922907221852254) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1677910025) (lf 15436636262) (lf 1677910025) (lf 1677910025)) (node (lf 1080961229026328744) (lf 1080959579623637036) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16846151899) (lf 999876090472939532) (lf 16846151899) (lf 16846151899)) (lf 1153058410315284664)) (node (node (lf 105014166282395) (lf 1026927930309902400) (lf 105014166282395) (lf 105014166282395)) (node (lf 2056379) (lf 9396215820) (lf 2056379) (lf 2056379)) (node (lf 53332555735073) (lf 8707854079378573721626) (lf 53332555735073) (lf 53332555735073)) (lf 14167680482238421270592)) (node (node (lf 125905424130181) (lf 136350046027806) (lf 125905424130181) (lf 125905424130181)) (node (lf 17248559265) (lf 14765416540) (lf 17248559265) (lf 17248559265)) (node (lf 1621353597059760168) (lf 127555160834096) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3326245))))))
set_option maxRecDepth 524288 in
private def p33671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2443e3c7c7106a219423e4ff382a63b527f8c10500d93fbe2b8847e810f098c042c0850032021a7f6c04b1ebd3a860258fce841b0ca434a8ea110450816106801d04093fae0c683469f8b13dc359426584ca0d1a414c329108220a23f2c8c70fc91fde7e287f69f47190c7d14fe9807e09741064fd98a0206447ec4fe78f6a3f9646387be9fc7041c08989d89fc310442294fdf80663a9a7eec04b1fb700cc7e74fd9826200840594f6380623d8a7ebc27508a53f5616983469fa71ed40364fa79f4e119c2328e3e9fa3290451b876f1479130637684c08fc71f8c06b88c50fa93f3e083806c9f9b19143594fcb852e3f260eb827e902b20d440a4fc7891a1aca458c8b10d29220e01182068fe3220c3f84fc5914e1ee27e1c4a514b53f0625085189e57039c7954fbf820e01ca7dec13d02d615bc74d4fbb8a323ee6437885c91332264463885c8faf231c3eb4fb78206035a3ecc8b70fb13ed60828073806601ca7d9c6451f63190c3594faf835e3eb63f188c50fe53c7627a8f1c9f5721943fcc8350ff13c063768f009f530b940d982b502ca02e27d3ce2108c2385a7d2c50102653e8e0ee82809f4300fc0878259010d3e260208f889f3f104c3594f9d852e3b6a7cdc1d704f13e660eb82029f2f053c04e844302613e56019806c9f27006c09a4f9188a20a027c0c04103ae3e027c7c501026d3e3641a87c69e0f008c05a4437886e10cc7834f8b80ae02d27c4c29701453e1e45387f690df231c4374f859ee600640594f838b0a120a7c0c29704053dfe27a855a9efb13d42c5855a9ef721747bc4f6b80623daa7bcc58309053dde02b80b29eeb1404098487390e6229c43084829ee7115c0ae809c9ee300c40494f6f89060ba47b6c81310c53dae21a8f489ed31bb4374855e9ecf075c0164f65866e1abc2f64f6381221ef43df88c5118e1f8c3da8123001201ba7b0c15f03a13d7e018806e9ebb0df40994f5b827a3d6a39ec73d08ba11847104f5b9e5a02fc78247e9914e1fa27acc585196d3d5e2bb8f518b0a367a39ec46108c63d4469847318e621cf43594f558d9a3b5a7a9c2311d793d460318f3b08c210fc2c28da71e9f06240594f4d852a3d2e0eb82069e933d040494f4785420bea201c3f508060d1a7a2c4411e870c5c18a802c9e833a2c3294f3f8aee16146dd4f3d8aee33c275dc03104723aea79dc45f08c238fa79cc5771a51204e43f88129e6f06242ab4f3590ca21dc23d84330a313cce7998f350ad615dc73c4f359e66398c2b18e6a9e6715b42c185791cb93cc600d8f2f88b2028a758c4551d613cb60448037028e0242795c08100fe0da408a4f298306061c1a34f278afe120a44ec037012e3a2c328455d90fe22722acc55d08921562792c44b08a2155a791c0ef097d3bbe37483d31ddd1d8637487609e4301b43e4c7c9118a1eca78fc331065a068278ec58d0a59216642c843c9e37024c78cc47b1e2f1f1c41a88649d931b9c7644f1580de1ede45b87b68e071b9c1b3861f0e053bce373870291a33bcc4684f138f963c4646388989d4b1b9c7524f0f86da3a921bac30b023e0dd2786c30b06e9234e46988d09e171b9c1b586fc9e1313bc0b981229e0f02fc0914f0582463c0e74787bc9d9318947644f01891a130277fc847116e1f3277ec879118a216a40dc8bf103520ae469882a9df717043594eeb8dce0dac7754ef98dce187437e4ecf8dce3baa74fc23d06523a7c400481f82ea0ca476787ee8f5f1ebc40f4ef78dd21c4c3ae4ef582863522779c8d311711eb63d6882d06e520164568804917b20ec40cc8bf1179067640c88ba8333066419e819c994b050c6524ef183621fd63df88c70fe920fe3d7883e911f22b444748af8dce1b3c1b186fc8f631ec445786949033233440c4eef8e3a1d82410c7b110420ca2445c83711a6222a776c21f0be13bae36486fc9dd31b641914ee78dd20f5c3b14ee586261ba438e86b286470c441914ee39c021c9c6fd4ee18e160dce18583729dbf1c4c3af4edd8c823b6e0eb827a9db3039408b422383aa088a3edc8a70fb53b5e24684a69dab13ec0984ec386ae0d445674b558dce1b2c76345d78dce3b0a2e8c6eb043a169c2f6411b8ba21a6c2eb411382360cc40894b538e7e1e94293836b0d9a1c02590c32d067609b2449cb2116a61db45aa47ab8f56224a769c2b108b2010404f4ed18652201c767c8bf1049108620784209d9b1b9c764c36b0e0512ae764833d0ec51296252869d09553b2e151809e91b32364404c8ad10113b2637484bf0d521d72138c2190be109ae135832f04e13b1e1b587009d8b0db43814ec386da1c02760c21f0b3e17b275fc6cb0df53af601c82851d77024c75cc2e30f7e231c4074eb7816602d4040807f01e60f541b48e869d6b1f0c759c8a710e53ac632084529d5f0a7c3344ead80a23aae15d80aa812702240494ea9845e3a9e025806e9d4b1b2437f40ab811602aa50cc29314313a8e16580b49d4323344584843918a210a74fc8d310413a7612a80809d3704040d84e9980a202aa74bc25d01011e161ec87130f093a563de8e93918a1f22748c10d068d3a3e46287e29d1b1f9446387ca9d17227443f87c48ffb22dc3fe4e898b6619423c2c6e90aa21e143b04e878dd608641a34e8583ee07fc0164e83843217b2740c0eb097d093e130824f068d) (ReplayFast.packedGroup 6 0x4f474ac0a91d2a02427e9c1d71fa543de11a8ea6a1eb0d8408c50f38f6a43c67f28f2ca1df09ec13f821721db0f3c16a50e988b243a2875c4590562010405150e9853e028a873c45905560282872c0d70122438e3ed87c2a1c30a1404945a983ba16a285bc6cf216d22c60b988b0a0e300fc83850df8962434286ec2c704f5436e2368173015943660c484751eed435e258905b218a434286ac4ef2151434e2c8852ca1a3119c2ee8416a19f18fc31e86b2a183115486050cd817e050442850cb83ba174a864c685218f1cfc33550c5908e21c2861cfc50d6618fc22950c18cd219b439f868ea17f17b435684bea17b14141c18134a1770a4c33450b9a08a1f2403550a188da428285bc3630dfd42d60138206a1470a1411790a31fd942ce77f8e989fc30a141178fe0a1630a6410350af9fce3d7a856c641052609ea7f0cf710f821edc7da47bf808a1efa3a2c5030d651cce3a287331f8a3f8435950ab82ca42a60a09050a14f012c3dfc031029a04143df8090a14b3f9c04850a39fce3dc2850c1730151427e22c803d213b0a7c04f509b90f6151a84cc29304c61a0c17f509791ba01f239cc7390d65425622a873f0cc9424e3de8096a1231e943d187130ec9423e1e9871d0ec93bee2e38efaa11b167c2f6508b887e112c334488f911e0ca2844c2b505c5421e059805f068d421624684bea1071a0c2e9504588de411278acf150f9942063f4843ca0ff0b2c76e507d89d2049a748c10f1d21416e271905aa0f73e340485043856a3b720c2c4050b1e0c0418282c911ba04340c29042a0f318040f285fca0ef3f94048507590861eca839c0410546026a838c25d00f941be24780caa0db02fc0a18122a0d70d1c078c0ed01e200b2834ce930151419e3f487cf01514196253852ea0c71b5c25450618e4e195282fc22f006a4176022810500d5416e2b18518a0b33a34057505780ba00b282ac035045e01ba829c7cb0fca414605f8122a09f12c43d988430831413621f809ca08f0104823504b90da1462824d00300f9411e14b809a906b20d446b5045808a3aaa821c405039d410635484c0a07f0b241a3503d84c60c0a81dc3e9105a20e281cc2cb016d40de274812491b720cc46d5035803a09ea819c83f0d2940c608688dca0533a3c2749029024540be0a68094a05b1f8446b502b9d1e13a409390298026208a813c4e9204b02fc09350238bba106a80fc03f203d40863a78676a03f095403e4ff1808a00c47f8501d8062024280dc4ef1161406602280a8a02f0a247b8501585123daa809c04500d9404602280aa9fff112c13d4ff588e6018c05c4fd99fca3dae01b80929ecf024c00080aa9ecb01447adc4b108313c2615d8e989e0b05cc4288eb7801202a25a9c631057619f246ec24d04be0d1a466c0510831232e23980630165231e3de8e930155231602e840f1ecd22fe0188ffe916f11545a948b580ae3ada459c08d1eb52276044889c916300dc78248ad88ba3fd2450c45d08f922561448f6a91230a348084851811a3c2237bc6db094d12ae37484aa8bcb1b8c2f2437186160dc225bc6e5096d1b7e36f86f68eaf1b843ab47558dc21d521bbc30b06ed04a60468128824302340904127811a049a092c08d0249105e20484168837102420d4123811a048a056c08b01590c6e184831a814f022c05340af811602ba054c08b0151106620484188123022404840958112025204bc089012d210623a8fd8906721044194835917e21423f0c8bf0fc11ffe41a87fe8fd720d43f547df906a1f7a3e9c8350fa5209e4638826802f231c00b47fb918e1fea444c8ad1111221e46688b08c77233431d487f919a232a43cc8cd110d20b6466882c90d721fc46e448b916e122a071c8b701c5219e45b889090af22dc4354847916e211a411c8c510451e9e46287a690ab23144504853918a21e234ac8b50d29214645986948c77225431d448b90ce122a21ec8550879213e429843c904f214421e482590ae10f2411c84f08790ca641383288fc3209419447a990460ca2071c7e101c5005e3d480168f4f1e9c00b4e9988d2022c74c4f0f8dce3c3a381c7970e053c8e2498f229dbf1ba476f4ef986d63be2776c6eb1dd93b0e1ad8ec29d8b1b9c7624ebf8dce3afa763c6e71d8d3b063758ec084e31bac1384425881e109220ec40f08391d76374875c8ecb1ba43b2475f8dd21d7a380c6e70e011bf637386fc8df71b9c37d47638dd21d8a065c31701951bfe37386fe8bdf1bac2f745f38dd617ca2f5c6eb0bd53a0e3758e828bdb1bac2f645f18dd617c2211c40f0845107e207841e8b53104c2d44e818dda3a0225ec6ed097912fe37684be89871bb426146a58d4a3d9276ec2991db92d5630e8b54a0230b2c0be80b708963b6a453c06308e63a8a452c67d0a92229443ec8a710f93c160448141017e3c1404b4277804e09dc09a500f851a3b6a7e9c28d040d1efe3df88c71fa53f1627c8fc4a01b1bcc5404f67807e3d9a805c2cd068d22a643f88a8a0131d4433e4f3788ea13d42c68f368393022c3da87cb00da02a407b81650391400e02c9002a00f115c0ae9005852202827fac0891fe9400e02d8346a00318c433e4fff9ebe01b41ac8e9e9ffb17742fe48078652209445f880705853fee0198ff09ff3115c0ae8ff7807a02727fac0311fe91eee41a87ba9feb)) (q (ReplayFast.packedGroup 6 0x3cc25f528d8b92199a83dc51b20f621da945c585020e49dc24152898312232a943cf0301214a163a08666a417482c04a52838a9e2a72881c03124e101960329102a50300dc0488f17114146960ab91a48b7f200c2df44818b06120293fc587036d49f6430847aa4f73c640485279808a3fea93bd17900e549d60318473083d130607584c0a4e721e445d5271808a118c937d19700d949b620d917708f949ae22e92698b0a11ea933c62304d5499623488cca4c7118c23d526182e6406292fc04124bb0a5c04f525b88ae057405052598aa2495e1ec8762a4ab345c69785b31a59494e22b81610145494602287b300dd2cde05f8037166e049a923c3130622491a41ec15f07552026404883ca49f039c0d040e581d20394016524d88c602aa925c4631e43011479080aaa493057c3a1852aa48f057c1ff8743075149161188af6a487216c23e52418b66336a782ce8f1d2611b4782523f8fd2218291ec7c7012548ee2e08fc4a47303bc016523780963fea59bc7e90f86025a59ac6db06452cc6076802c8e771cec36b852a814f01140534a9b8e5a133e43f88d4899b2a6c2668a9d09962a82266c4cf099a2cda54dcb311536135c59a523588c602b2919ce2702e6349a918c56b245f117c240514d8d7a4532916c7af119d48ae41588c8a453114422180a3244f007413f522588c611f2911c0650841488602291c6a43f13dc253521da1b621467468850a437128490652198c621184411521782a247aa90ac165095a152a8c1d18308fd484e1448652a42305942ab520f807a01fa906c14d23be482e75a8518a4133c64796520789c6117c41352058ac214aa298c051083514ae29584430a61480e2bb847aa1ff04ec87f5201827a0a2404a51ff87020e0c3af51ed9fca3a4c8f68090a3fb00f489f51fb8ea21522802c161200909b61b4826c9e833d0404b51f98a0206042ab50979d22425a836c4e920d947de14f91f58c8209fa8f9c4a120b547c63f5887685b300c4022901101523d7c03683c101be0b6410788bea3df1f143e8809323db000405451eb888a110c1be91e9826a479e013827ea3cb11ec8f1c85d23c33f948efc03723bb053404851db809610628ecc07f0102039c46e504d807a41347c551d786fa04d289fc459227d19be3b1875d065a1a6437f46678cce111433751d5843e17b210dc02d1e86086c1a347158e2a1c5c22951d388ae05742944ec78f461e843648ec6a2df00e42d9916e9e1b1c4478651d180c6473e23980b49dbf1e0c1eb8edea39b1db48e5c3b907d1472622f84791dfa15128e3c46308fa461405547618e261d828e2c0390516024a8e1c46108f9470645091851d3146fe02591bda3723faa8ddc5ff0f56212a8dcd177114146de0a5917522fd1d961ec8764a36b15f423c51b38c5e46c6390866aa35f208c44b86529d97010476551ad900a20728d5c189039d46a627a9172a34f114433451a589f614a2401c8791005468e1a5820ca343467478b917ea33f3e3479a519d8062466e0a58090a3331edc7505197a2f211ea834c15d21cd1ece83487b2a32b1b9c3135139806e050405f80910f7a1f0442187d92271464e0a9918ca273106489c84cd01ad3d3e23a8f4ea32306240e6518f8e7e164429684510cc946360c081cca3173f948c5885d08f5462e02587bd0f82210c3db8419099a01b28c4c10501ad461e2028304a30b1f4c43251839046216a8c0c167015145fe2bf847a8fff1ffc44f517d90b611e28bdc8a122f31eec4325111806244428bbc84710bd45d678b80909f733ee428f517388ea155a8b8c651113222828b7c6511d16024a8b6c03122d7228478b8092a2d313a4413516785c602b4406ce931019459620785a30b3e00b4211842108e23c8a8b1c58b0a594586280819ea2bf1c84336509d88b242728acc29122b14576805915b832602ca8acc2cb013e02d4222802304f544ee27f913a904b1574412515780a211a4054484f908e213a8aac7d321f5454e7bb83d51f15454615d80ac916b11cc02e8421116a107a755c46f1d55453e39385810a3d45361a886dea29700f489a5147a28e035a8a4c52d0a521b4c38a86b2a28f00240365145817e444a1e9c71d07a61d7a8a1c47503223dda8a0c87f0e5544fe155809e8fef1fdc0d8510582e215a4882513d809600cc7f590751f9d10f6759843ca277191422950ff806601147e787b50f661f9474990fea1371f9484d4f2b9e5601fa89cc4c5083144de14880a2a26b0a4404f47e7908e1f9a899c4550cd144c67c68096a25f03cc261512d8c621942751c0571d4509961288264a09713a488985691d1e412a895c2cb213144a627a8eb0a24f11ac411500b8166402c05a51258fbe21da858c1d72161448e0b2836f02413f561688fd4a0170f5480551218926130288fc00901ad447601b8090a09f3a840258465209d43ce01890f31d41446e07b81b086532224194511983f200b288bc16b09de22ca88ac8330d29444e0b584ef024544460a390a5a14a3f3a811c5d108493fae2339022831f063c7f5510f89d2059c091910d9f5a06c2833c4e902ce419c091510b80460822884c8211002090a7dbc4a11f6d441e0b881b0a20b43ec0d887cf9f0e1f3a881c067068d43ee23690faa203044c4e750ff82ce10dc05450fd817e035a87dc171015143e6028846902ce) (ReplayFast.packedGroup 6 0x200e63b80571c92436471e82f905ae304460a810d021e402c2398e1f0852130c25885f50c2e187c3058b4316922bc45a286b906b6178c2f08243100616da522c03d00ae02024f9c9f308c239224f9cda5083743c423e416d809a05b405441a5883636940d28e2b0b0a291a20dc1a51c560be420d8cdd1412291c4f98d2f08c6291471a925b1ff23dcc0ae82f718ee00bc0e881cd008a03dc0b287b38f6601b2522ce2b034a28962bb8a4693e738ac4f98c77144a38f40c484751f0a4b72512ce2b0ae24b347258e350d0e496c97f8e42883706947158a47083634bc33ac9f318ee289433a8189235611d417980b6944b00c471580f7144a38f47a792890086387c8bd806c944b15ac71549f3a1b219d62b58e3c8837291c231847d10ba3f9401b85830ad602447258e3d02720504202918d1ad106b6022803108fa217442d885f1fca3a4c3db901d015201b409c81a782ca03dc0e541a59c560be40d28e430d0e069c69785610906217c3db885b1d2621747f28e4908c206b463b804508363f6c6d2441b808a02ac15a867519ba00c40498283083519d6148841b87f60bea0d6c5610906216c4218e9310ba3f947248085035a36940e2841b19ba3fe471a84a50942290a20dc561090621747f284611c96479401b80931c6a0a0c2c682fb1c7a3b9c97b41ad9c9211840d68e490042010c02e80a9015643ec70f816502ce38f420d8d690cea140409b91ff14a5069e2b08e2b090621747f282f9148a36940d38c7700ae06b6040803d2071069e2b08e2b090621747f28a451b4a40d471a81a51c861a1c0d68a35034e278c80e816119b906b62b08e2b0906216c42181a51c863924230868705e628948e88e1f0096106c33a8a531f2a0f3423a8762834f392c0d381ad13e6275492c8a530ee21db45278f0f14a140e67968cdca06b29140d28e430d0e14242cd4f9594a6496481c4a458ac238ac241885d1fca069472186870b3e337452291df1c6929167258e490b1a38f43a88a5324b212ac4658a450962387a2cfc2a72069069617c81a50b3e34ba0d2ce2b1f2a33742b0848310ba3f940d28c770bea0be450492e5008600040408093007e376408d81e514914b9617c8a091c56118c2b0848310b63a4c2fa80ab056a1a243ca8799149e0bec2fd828d023629227cac5611c56120c42d8843034a31dc17c803d0102010c02e92e51c3d06962b08e2b05f24be46978463008a120c42e885b1fca3a4c05582b5034a04e47ca901d19ba282417d92ff846a0a8c6ec52fd808a3f6a7cac5f50f321a220d2d2f91a5e011471584630ac2120c42d8e930152217c3db8f9501ee05942fa81a51b4a071c97dc4050d1106960d289e29f2b01147ca459f8bea167a878d0f110b94be62fa82f90b3f1a243ca85f51412293c2fd85f91492292c2cf8ec123a217aa97bc75114a5220e00c8882a5eb1f44454867ca5e7008c2e88420a1ef00d487b52f188ce4a62977c03f1fa54bae02e8420a5c7167c2f5445b8de6293a17cc2f91c5501c683a807085f3116c6d282f505e2304460a82f918ee09549658dd91a5e4b8c66e92eb1c6a00e4231847d10ba3f940488139028235a41be84fb25db09e40138134a5d73054608845b1b4a0bc417c8c77259634bc9718cdd25d3118c973d1e308f94b8e22d8da505f231dc970c03d258d4b762bb8e3485f3116c6d282f905e208946088c1525ba34bc8e88e1f08ba012c970847d10b6217c42187b725c6071c0c18187049e390c972cfeb1c914b8e07b8072a5c30bc496e8d2f23a2387c17a8139115a40d466e52df82ca03dc0e352dd844a4b6e01992d988c6011423e87f7a2f201ba22dc2f505e20894715845b18ee1fdc697846308fa00cc022885f0f6e04040354f5f88fa45e47af47f78fee33747f691d11c3d3fb645091791fd91fde96c8019016a02c421f847502ca04040508e3d00e604e42b987f6a5b3027c21f80b50086018c70f92d791424b4e42f87b71fb5473e21f809e88b738ac17a82f125a6017422d91cf1a5e161423f885d1fca1f947968cdd007a026c04f84571c6a4b560aa8d6902ce02fc94e445b88b6118c96a52d384c64b4a96ac0b51a5d4b4e7218e1f1c9209c4968c5dd0852292a967c137004e09e2753c04b1d4e41d47f552cd8aca38aa965c05704be093479480b0a5933ae404a51e1a3c21f2a7b0c3fb1ec14b1e0ad82a701354b1622b81571fed048e004812282f703140bd8130a5870a6c960c15b01354afe14a8edaa57b09240ea8202a577051409152b984aa0c1295bc2af0c824a6a95ac5cd0b8a1aca452c0b3016a059415a88a4a56711d405952b188e6218c42d88a910a615242a28165095a02e421282b50bb219fa0ddc1bb11954abe2ec874f0cfd48be2b2922e8e7b11f439e8482a55b0ffc1fd868ea34f110c8d352ab86c2045a954c2110bcb16742f252a788c211fa952c37d04f9233623488cca54716140839270a54317342e28fc4a2b30a647e448d791ae1d5a81ac2cb206a027c00c801d1ffe02d281ac2cb087e111481a9158a53f116415980a0a2ab3d94028915510994a76274813f0245484644c86509e573cac7bb48cd90863a4c02888cd015212b4908529b83ae0df413f465788aa114432b852ea533012c20d52978512024a93fc3e524fd4a5609c8090a52702cc0e7805f00c2100a948c48d251f))) (q (q (ReplayFast.packedGroup 6 0x28e42f086c5141629bc534835b0d7616dc93986de8d8b1d9c3cc87910f121b1251cca7d098e105a362c5e30bc228e425784b3098e284451e8a8914f22a1c1a983dd0e0a1b141064a398832137402986bb14921b7c45c88c1104222241ee85b7147129261168a4386ae281a51ad2f9013231dc01e80570bea11840538e011826303c04086190c1a18842c28a4f1492292c2418a4714861aec2ce85e310b61e6426385b7108628d420c888507ba0f840298820a5f3125c972c09918ee015c01e920901ee1614241885f10ca215c3fc84d9096238f48a184751ad202cc0b281b1027204fc04e84571c69482603f862300f9092e97c80a71c023f941258dd921c300e4870424b9fca00dc04c8c7704ba00fc02b80930506075c103861701010266053809919ba00c49048e2b0496387c45088ad10ba04e47f2809305064b943468d690e8613ec1be91eb0a5a1e641d5530988c6011411c8f5e849738ac0538e011c92092c6979305a08a4ac674990e590b6470a125c09919ba029c7009305050a3764141868d0d16482401880632562369487282d1049617a411152b18132337487892b0a60f13ec8eb50e58e86304460a83ff02be164441e83af0a560df418e84971ad23ca40e58141017e03dc87253059c56392404c8cdd260700c4980c09325ff3f9497cc85d23854bd63a486b29e2b3c5482252e58132050466e52dd827a02427aec4fb02b23d7296ac29504094b361a38fd506f209e2958ce2b23863922933c2b523a148269048e34a4c315f48f252099c92026466e91df1fca21748e18e2aa3ff08bc17151ab80c600b28c6d04505760d5204cc0a71c0202646978a0d008a2d263e68a258f6e3fea50ac46d24c1203601a92d886ab20341714319853602820dfc29b01450266512856106aa06fc6d28b491ad2285404c8318969305541aa43198272058471a84e923fe00cc08080bf10ba219443787d70fca1fe428d80d5204e06dc390831906de0f6c1d34a1586aa058492f8a14837f0d540ae8a150082497451283550376387c0a78d6902ba285471a8139088a38ac0df88a086ab0d546d28b49208e28525a4c0a71ee601048d543559692115c7c480a71c0201a46ec8355045e04048c64b49944a158471a8a1523fe217443287d70fca1fe490491cd0082028c22180a71c0215840b28b49006604040db83db07ca392c3c883af07560c641b780d5204e02ec0988d68a4130a5c50a51ff9e4e38aa8e6c1491d3528968e68041014e47fc21f844508ae38ac71a82971f3a411c16882d303ae3f2c09c836f0d1628940b2812b1ad213a409287e910c21cf2512cc11182a02cc02f834704b6081c30b8a24a3ff497c8e6c0a723570d547008dd9045e01a4082918d93aa284c504517ba2f2120a3fbc04b0fed2bae23980631196107c0b284ad0a8d285671a8355014e38046ec822f00d2129408284a115322bac509c369022e0d0413343559bb200d40538e01045e0d547158a1319ba45ec697856b1c7a285471a857f1b4a4a247a78e1f00861fde3fb88a0942b2854507c475141d45ee0538e01006a08bc96c4a158b0a3692509c0a71c0238ac01a822f1d7a3fb496c82b51c3e47446974a0f83123e12506d0451c910d56053806924ce3e541aa8dd89117041c6d24355806a029c700822f14162834715848310c6217c40987b700de01cc0228049009634bc70f91d1056a0b9c1aa868b0d1a17d430587910f12283c5098a15020e179444591cca203217c3db8fbea1ab040c0d8504d8ae6482281cc0a72072109c3455039a3a2232c1ea8165056a018c23980a71c02304421088b5043e00bc01e803f19ba376481c8085044a3af281cc0a71c020a146088c1501ee3a446d28147012e1f0c7c381b10b0a38aa81ac06310c64ac4454843b0ced3fc697a80aa93d3017404049df80a23faa4eec057209a06e4058467588ae452a17cc44504fd06fe42e87e5204e06961b78fca814f029c33a8cdd034a38ac17c82a7037e056c83989df13ba37640f289e91f2b185c08d41bf854e36940df81611c6a3c9c42e87e525aa167c69741bf9b4a026c01e8c7702024402053c67519ba069471582f9027206fc15380a71b4a052471a84570141029e09c82a7013600f463b816507f6028492d82fb0e7a38d415a885b02863a4c6b480a702fa34ba0dfc139054e2d246d283fb037e071c963807718ed06fe01981be969304e409d81491ad238d476a84570036028a0dfc0691c560bec0e381cd056a03dc0df924b1a5d19d60d28e2b0cea34bc231847d10ba216c42f8fe51d261edc5a48ff118ed2d267968da51c56118c17c803723be3dac0488e35050604e41fd82fb056a3a640568e1f02ca109c0e68b438b221a2233ace2b0cea27ca578c4b114c1200e87884828ceb38ac33a8561100631dc86c80571c7a117c23c885d0fca2bc416580b095e343645a18e3c900719d42b081a51c5601a4241885d10b63f94429901d100605940be81891ad238f40a284ef08be392471a85490b221d4472541bf837e200e465842a8ceb38ac40180310cea120c42e885f1fca1edc80e8af101ee01b40258e1f119605f45a2c1411ad12bc609c83fb03a119d633a8e2a900738ac63b90d91c7a15ac7158c7721b238f422f81a508f221743f2880321b238f402b8af1168705940be90d51ad12bc60e782f30161) (ReplayFast.packedGroup 6 0x4f2e32082cb04f94f2632082cb25494f1e18b8313026939e62b985891cf14f1622f8feea78711d40c880b2a783096403e47458a0a1d129dfc14101214ef67f293b4a6ff19049bf53bb804e04ba9dcc443276f114433653b590ba48ba9d9c57308be3c629d8c6f309bd4ebe22a874b0a5d4eb623a8189016d4eae23a80b8863b0c7410253a9887e112c33653a78d321a9c2e950879e52421a9d2c6ed01e60d1a8cac6eb23294e8e320827f22b2432a9d0c4550e96057c78e539f90aa216a9cec1410241402623590089663015c46e807916614e6e36885d2a7331d445425397a676216a991c0e7022919ce21a8672a2cb1a848b25067827e419a887c13f221d40ae046902aa0530234814531d9dee4c8a95dc6bf26393d9e2318f66a2ab051495d446988d245529cac45d22fd22c627788b0966f050459b518f88aa463a8b7c28b22dd412e23091b486a304fc82541d9854a07620cec351033928e62c78a389ecb11a47b2448b8816122a9b4c29926d13ab614e8eaca62f0d4498b52bd807e4af2989c3b9262514c62348530a5cb0efc97252a98bee4aa294dc295253549262c89248a00b115c8024f0d877e3c32813c143204d16ee22b85baa2b319048ac45a98c8616a259ac36116693c060758f009e471bb47914ef98d963be29c9c44b0cd541be746812895171d44520ca8914821ddc545462788aa41ba2f9c3fb060907661318683007e1724102820703aa0764333873f0be6008c9c945f3884e17cc85b8626a727020c787862ca72311c42079128a71f13ec0a9852ca71b0f94172538b87920b529c4c85d270f161493153858e964dc29c1c4550e961904335538189c6151a9bfc37d23ce04ba339c4e30aca19cc9178efd0a914df636c85ce86170c3c185907ca6f70c3c1848037029a036a9bcc10301a94dde2778128a6eb15fc28c53738202035294cc45d25314dc627d81590a5d40c69b8807f206202029b8c05b00b23a4446e8084a6db06049b6536f851e0de41648278a6db14040a881309d5b19041bc827c946b01442348a351d593a7601f8e9ca6d7190476e83cf22b14da601f825d03ae4d9e2e48206a6cb0aec75e4f1786da1bfa35dd17f1e2e1aea9b1c46324054d862ee8a7aa6bf161486a535da6aa48fc8a2535b857648729acc47108a54d5e09884490165236e46d8548839301140e451338c8244ca9aac45f265d137625684dca6a7011487d535189c6146a9a7c4eb269b1ec4464872c9f3f10447cf5145827645129a5cf350f761f7c8a350fd827643f29a4c035045e1fda9a3c6cd0df54d164378f110a3210ec328534380624d061459300a67f3fac99ec84d0f763fea99dc40909c61194411533980963d6a99bc04b0f7a210c7ad527d9d6649f299ad1791f69467e2bb91df029a12848cf53338c8209ea406c23510194cc60229110a34b115c8d2532f8ae611ea996c46322fd4cae23680a8969301145a48eaaa653123425e512789c6449a993c285012d4c9623885ea91b70efc388837311b61d520ced317033a45327adc4651eb54c8e3b18eef079a0eaa990c70b0e594c7e0a0814319e94c76326872a8d731ae42fd931b86b61b7a0d0c0f30341133e267872aa633188476653178d7a0c6a98ac15f25f14c4e3b687050ead4c46396887f11754c3e749800d01513fc62378ff0a61b461486d530b88fe217442d8fe51d263d9a95dc4e925763c0c04a52f98e8614b2972c7110ead0d7e1af86d903fa0c8a957c6cf255d1f86026804f0fc14abe1b18700a4e71a143a0866aa0df1d2c3355039881e10442604f9791f600b253ec17d029e3e5c04e8021087e02ca524c6f314dd0d961b28114948b1b342eb4a43843e0b5251cc75b0316156a51aceff1fd5281e7628ecd010922063e98880910b059483646bb829602522f1c167027a02b43e58fe50fca024400181208bc300fc18e82590405092e2b0855a814f00f496040999c56026463b80a71c921a2c34684610496017481c84271a5e178471a920310ba218c42d8fe510263a4c2f18e3d08e2108430691df0d763372362c2e306a60b922f1c0a71c023aac0008461057602b47f2809918ee05c486d8da51ad2178c04982e319ba089435dc03d0101178e04c8c770506477c66e803d029e026a2f0c0a71c02026463b90391a5e0aec21384610bc236948e1809918ee3fe466e8591014e380481c8d2f084e017442e885b1fca3a4c87080ad1bb2059401f825d010649244628f5d021a41ba2f0c0a71c02026463b90391a5e0aec02e84610b0a11fc431885b11523a4c056816502e238f42388f7d255e10822dfc29b24a516ee0b08f888b6f055c051424b9c563924053868b1c3e1a341258d2f08c201440538e01057602ac1f0ce9310b62282125c09918ee015c70f824b19ba00f490483e11b4a43647fc810d1c7a38d425284c30962128452a43e1813231dc02b803d241203dc2fa8461014e38046098c0f0b6e376412e8a450c2e187c30592e50b0a120c42d885f1086215c51c85e30bc216fc26e8a6f14f212cc3cc85bb147a22141ee83e1104116fe3b386bb098e106402985bf0f321b141ad8a428d8b1b7c45c88c1104220141ee8241140d16fe5058a6906b616fc12045b7813231dc02b803d241203dc3b385f508c2029c7008c13181e28d430b86230c3e182c97285850906216c42f884310ae)) (q (ReplayFast.packedGroup 6 0x3ec413f54ef8c8253baa7ec2a90cad53ee149866aa9f3098c34182a90be553de0b58d0ca31711748c5528585524a12a7ac4510a5d35162308d44a9e7076c14054f18c72208aa77c37d0cd61d1c9d154ed884e107a934cfe510ba49a29c4cfe52711469e1648eac8a07469c2818efaa9d71d2c22a866c8d471a8c25154e98c824f628fdc46f09de05cc8fd54e78d0644ca32bc74b0cad53962d592ee8833106402a87a8860b0ff418254e386220c5410143ef85920fbc17d5463a3d6458a983c159260d1226244934ca4c73a9437f86cd0a5d3f9e18894628353024c7f2885d0f7a3a4c2318fe7203206a493154e18542056485a8ed4a9bf010c88854dd90861ef2a6dc68729ad1fd609e81b10fea0242a6cc2cb1fe9535e1fe82fca9ab1a1ca69c3fd0601534687891c29fa31d3c7e887710ee629baa67c405294d4bee97d82faa07b1014343903ca99b517c42d54cba8a6532645494c790c6470a7a3c3fb1e8d531616593aca9630fec16582fa97770a3ca584bb997722eec1a354c38e4e5062a60c5d50c5552fe759851ca10302242779081219952f612b803f13d152ee02e8422a973170c2d454b7871a09fa2d4c5e70b514bbe12a92eea96b019425d8424a967091ca58c2c705f552be318864e8f6701143d954ad89c6145a9f8d3f1238552ae42d885f05b33a4c3db82d8a953118c91291850159529e14782faa94b0a3413f54a388ba11e245fc3fb117d3f9e7b88fe72025522e1fd948aa943160c536549f8dce1ba43d1549d9e863a42a4dc463247952662f0948ca92f06040a8837d1f490af623780450f7a1f0474987b7015202ac15e806ca92b074407381cca9271c843a787a08e8b1d1409b549183025162a47c43f0aad27a621389e8a91b3a44824548b85420c1245fc28f06010af606f83c1057a22faa44c28d05f9521e031841ea90b1b843718676a90713ec0ac852c9f9b0a047d18fcc9a9f04f46a750938282517c849421b80ae4f0401f90d9081e4f749f3821aa7ff15bc9ff40c381864d329a8c56926a1520624b874326e2111494d547f856a3af2a3ec0571d2d51ee1ff81510395448e7fa912304f151e60a984fb232951de0a687271e8151d62758822a8e711949ea546d84723a9a943c13d250e51b2a38c3e5036d13b631c84ed104551be27d8136a8db04f4889546b8da2175275cceb9252d514e2309452a8d313cc278934ca8cf057c295546582fa5162a31c35d068d5186306868aa6af1f1c7b54e97807e3a5a960c041258129f69ab8a7ca8bf11ac9ea545d820a050c06b41a5834a409aa2dc5910d19516694d837d28af05442288132a8ab47c483654538c6219eaa28c1651195513e256816527014d5e00c801b02fa053c9ab544d8aee5044a25c46122f93d6e91891771eb5512644c8478a88f3a44132807ca5830ab496054458dda1ba42ac54438e42125c295544188e6108446585e9030e50fe0c1943d84ca3a44042543b8bba17faa1cc17d1eb950de0be8ff2a86b217c9184f298ad629b210dc40f08e6474446581871e52086c10f94339e4610929e0c03f021e4f02a18c21704d1195644c86548f5b1eb43d44faf82d63ebc8a2542f883e181c21241a58c5e0692a16c63108ce208aa15c63108ce209a408cf87102150a61e68762a84f12b48ed542582d613bc2a45423a32e3a82a10c43108414ff622f93fca83f11147ce541d800e449aa0dc425095a4faaa08c08d2821458e27a9162a83318c43294f4b80820a5c7a55417811a4f5aa0ac431149922e63d888b8a8270e74104541189d24862a07c0c5005950361968114a8170f942c481b4a8130c4418a82089c2315fc708525d807a4972a03c47d280b3db4171525d88ae4972a01c311062a1a7c35785cf041150062588416896b0964124834681c702f402980f9096a038a9ffc4b127d54ff631893d4825b039c1a340ed816a111c2258475005a0a0405880ed02594fee3a79000a7f306447ae53dd88e64f72828c13b20a14fde27493f6a35f18c48d753f7827e14622dbc4570b6d4fd61f2857503654fb60eb93eca7e70234274917f27e3486442d467da2fe40a442d424b8c62217445192a70cfa1d3c12553ef82ae13ec29753ed86fa0a5413c47e38202451409d80bf0fc54fae0b584ef0a8d1ff604684ef21024512008c7fd002207c27c9c29b06fa05548f592291f26028a9eac08d27a94fa61be83aa825b0f44096819aa42348449aa53e780ae00fc7a14d4d8282051c0a68d4ca233080488c53e5840a0e5c18250b5803642d28adc311062a082a02fc05f22b54f8e207842d11dd4f861fd83aea7bf110c228866aa017018c465818320154f7637586ed00c610928cac17d0265422e15286830b92095c8ca82050622422a32bc4550cce195c33653a588c2120285dc2cf030e02c2845d08b21760b34167908704c310041308304a17702d405b82ff00be061c1274e87855244ca6e1c641217536b6230845d1b592cc62b2857d1b851a96375842480f3474416788cb08e6015c131825f166201e4210841f0d4a03cc7434b3184be098c8e882cf059a232c239840f00ae3d0c45a93a5084a1bac2e88b30a7b710a404053d98552189a861c45521854e4e21f9392a7af117c9eac4ef10454f4e0808fdb001203529e8c68325194f3e27484e31ae5457623a805722b94f36277816b0249) (q (ReplayFast.packedGroup 6 0x42ee14792a4a137177411a85b323764bc2038c04b046a01c47f5504d89f605649764b0f894a12844eb454ba1e631ba03cc07904aa152c53fc28d296129d686794ea8d2f538c15294028a9701e401f80570596075c076407980f2307403c86970a9601e49ee8bf317f643646048bcf14ea14d46064a75a1b230249ee8bf30812015c165912b016230540be8b0f1761152e03c8bc30a961a5e2cf8b808a9701e42a595311811152e03c8bfb27ba2fcc2338bcf0dd21a8434b86eb0a9630342e985dd14ea29fc53d85b30ea202643428c208a9700e4997885d1fca024c145912b182901e603c8c190a9601e47d5c8a71c413ad67d581b08fff1ffc3284ead89de426c8544dc3829a40bc4eeceb523e5152e03c854b0b3e337a2a5c0791bb61054716854b1b4e370c1458e49225627726e1c54b1b4e436471f8057059602c40b2817d203635aa2a5cf2d1fca21749aa95311c7d01e603c854b114e2fba2a5c0571796152c5be803d1e8a44d22a5cbf70a9654c4603454b8812370c5d7854b1d5a2ffa7ffc17d0166112409b4ead8aca119c8f2454b8626152ca3c8bbe9b870c4c58782eb18212c3e01d86310516424a2a5c46720990bb623387510ada12c42a542eb85264f2a167c13d2766024203cc05700f242ec167803d05d60bb403e42eb80ae42ec17588dc957b218491742cf80f243641678057157a229c16584291c3602c49658cd32a4205940be901b1abd2af603c82cf082a277616592cb08520214a6791d90d1254a223cc6310b66194444b889b0aba210c433886321a217f4265847890f716d41b2c5af269901e62cf807906ca0b2c8e88cd286cb01e416782cb19aa336c02b80b508ea04aa0c7c6851b8504ae29a8cd880f304ac03c89dc825704ac141803900f221ec02b82cb016247447ff801d03b60d9412f818f2386352c8ba487b914e385a03cc079059e21ec165805701621054a9184291d5a369243dc46702560a0c03c8057059602d4058844b08ea05947158e271b3a4a94a698d611c5e4514277887a928f49a40494535929a437a095c8a7025601e429a8cdd0596015c05a847519b232dc9aa885d0fca45146538057016a112c14992a48a6b04ac23082cf00ae0b2c05a8475128e14d46cd8b0f1c35251e02b80b508ea251a095c8a719aa367416780791c56385c1658057016a11d471380b1028e059471485dd2036358414993cb215a04ac2e88abc9d47112c21f90c886cb01f41b282fa961f4ecc796494d908e50d229ac461247a00048de4079859e14d4141863107ee1184587828b129a32dc12f80791d460b2c8ae8cd30896336420492a50ffa329a587d541197927764538dce929b0a0c32382cb294e546c17f4535914e0b3c1fb953108c254dc4a38535225a16cc91e8cbc8a6b118444b889f0aba210c7c68863129a4d5465b8d9b0112102490c92a70bba14d420b494d99b23cb46d0494799b6368c8268e3a8987251c0f3894c87fb16cc97a43f79c5233546ce8dd1060716cc0a392f485db3a4416689dc859f167c16740eb81d6130a167c2cf04c654f2167c05704c60b3c14182cb1ffe529c058801d07ee4c8c03e42cfaa720bb418195310d0e338466a8cb70b0a33642cc875107fa334c16791d087fb1d442c2810308c218c420484b10ffa3fbc8e48ca710ba217c2718f1110ae335ca0c84d902b2510a181c30322ba0fdca96430384c60c0c66a8cb70b0a3364a9683fd2a7e3382176d5392a6e0bb46e880570c620a2c6ce8147012e1f1475184751c4e1ef404484731c2e4cec71287c31d663a3c4548b0f0d0e3d043908e2f1b3a389c2cc91452012358415a9482961f54b41fb83fd22ba3674713856f228a47cc6b08e2502b2166456342edaa7254dcaa142cf859e0bb43b18b0eaa874c0414595419b12051c45392811b9d520e05a843f290554fe3a887630b322d3aa9cc2632a7254f61fd94a6aa773f9442e9230aa53015c85d8e91059a54a2a9cd12b1c563694a688cdcaa6f00dc01d8cbcaa6b226489655338bfe473e433885e85d7093412f803d00ae42ec19c83452596421c17591ce80bf11d402f553188ea3a8a856c2cb21594e6e2098441089e19ac9cd8668a6e300fca71463da6e21b5c31e487b8ea215d42a4c7e510f61522a97c46108be33fa181c057059e02c41e583028c7b19ac333863d0ba554b613194a78596529aa95c1830435527603b949caa53015c05881bd0605549e202859103a1549677483a6860b0aa418254d385521a14a69539d817e4e72a91c147250154861418057010200747ffcea305963ffa182c6850609547e00e90acaa3b1d2ca41551b87fa1a228ecc05701620a4c9e5933307a2476297ac28b0c622272756c2a926663ab48ecc01d23b11cde39b92f4a9831b9c37586970d42530273cc57f1cf139762c08e5c9a97051c0a08d4aaa330a3c13d5517a72602ca1b2c0e706c92cee59e8b3b0bf22bbaa8ac2472169544e35684a6aa23458409a53b18b064ec2a87c1e30c05543605d936caa1711bc3d9424784a6091c1a34eb782ce3adc94e550990be3de2a77d21729de19a2a83c15f07f60aa43a583af1d0e0d7c2f9550586820cbc08a53e5854a4f9250bc1e7142d540e0648134a7cb1a0c12b85c927ca4f42976c37d25d954061be8136a9ff05947ae4fb189f6057c1be883d026a1cdc3a480270192) (ReplayFast.packedGroup 6 0x3e448b04a1f88c6404250bca17143d4e2615282570b920812996c74b28cd4b4e0ad929ea3ef08bc75e51ab862a0c5c20791aaa3eb054c9e951ed86260c441fd82a107493ffe1898311054e0fec1d24a9186260c5c7ff47e99f1e30443f48a91051245868b08fd99fb221728b0d1c318312a465488b7ca0af217442d8fe51d263d9a80cd1c70002526a7f4c2af074d3db67b6938c9f230a0c7a24f8f853a3d1618a831323e92ede15785c91fd12a4654887e905ae3d1414d8bb69e8b00f402b8f450536027a548c29b152130be1178bca95232dac19583370fd20b5c617826706722efc6088bcb16c20a1c117811102022a42617c041055a0c4c5eec09f088a3f2a5e3c13b26bd2ede19b8335062a0c4c16a8278976700cc5d5c2390fed2db615d91c696d70c5418991f68fd32f8c5e38bbf2a861fa45d048c7806248f23f4c4630fd2231c0b3813d270e2d7642e91ed10b5231e3f48b6b00a2231c5d581a916da2d725d5c8c70fd24e247c78095027245825b6c46322c204e404a87bd1fca3a4c42e80a921f605947c8917f185d231e5b580510fd2118c18a831305062f445d58bb716da45849b8813917ba09e401c82b5118e02425d5c28305162d849b88bab22c205649e48bd896d71fa45d98b6b16ba2f4601892a296d72ecc3f4846322c204e479687bd0f863f947498f8710ba2f440d48b6b200b05949af4b6b9f2245fc5b541a9806206a25e8c28308c605645e893c916d52f4623183150626404415a827897671fa45d987bd1f1e458409c8091012a00bc01c828320ae4dc45e84f8f976e47145d582a126e12ece2318e9317663e3c80280a89f1f3e3c802c16520093e3e3f48f8f200b2ebc7c8c313062e51ba7c7c001066a0ce40cb9161027202443e18f8726bd2ece3f4846327922ffa3f4c7e916fa2ecc7c7803d20ae3e440288bee9f23118c74980a902ca2ebc1898317026e110c8a54f8f97663a4c80287e908c63e445b580451f1e40627c8cbb308c64b4c7c8804516c13e46749831506260c5c05480ab02ca0ad47c88136a5a71fa45ae804525a64cb25d9c85b200a2df43f48bb302aa45825d9d32d176540165be87e92a4219d4a8d8b5c8fd340143f453c7a78e4a7642d932c8fd3059c23180bf17fe4a743f4886122fd551601e9056a00b40145be5543aa822f8a9e3ce931d1e3ada8b0c33506720c4c18b812f22c24f1a7c7d0fb02ca30be189831717663e3c6175541862a0c4c14991f4aa632174912537184aa4dc25e3d531177d2ea609c814d02822f1c9e98ba8aa7f161440153b388ba4ecaa98d52d2a6154e6390851aaa632df42c281472a52118460c552d8b3e2f8a852c031250e04f400490a4aa5300dc93d5057862a0c5c2079056aa43055c9e9551d88ba012c969917eaa3700cc95154e9944a217aa67c6c32641521e05f9066a7a713ec9e352cb80ae00b2861c5c721854a0e11a80728cfb04fc33e51c9800e003490c51138026444a891c7a50f421be43ad8346a22311cc941948689bb17642fc84dd08493efe842852e8b4b16942f64e638f863e1c0d8816529b10fde73185691cd5012603c83f708c24b2c080804900f2044c21889d480930fdc230807925960fdc23081010066534423e885d10be219478887d70f6e1fe47ed8073009232f41db93d30276329ca588e9f8292335a1dbc1e703c644b2024c04700922dec5bf81010bea0b5c0ef8e9f19ae05242bf83b69d3f077c023804916f62dfc08085f505ae16141db813b2962329a1dbc1b703620d4c1db8e9e87ef01b47df8e1707ee01e46378cd51e5a1ef474782a1028e444400482cb03ae47248918d609f7f01b470b807918de3efc66a54b18596520e147904c9f7f01e4a4180631f7e051c6e88e2502020a2c08984a50942370c5478e272786058a7dfc0310c6201e46e88101028e3cb414587c10f6e1f6408994b11ac202fc06a8fbf03ce2272a58c159139d520e03c8c6f19aa01b470b82a104ae04040a38f2d05961f0ca6d8ff51f0e38bc0b2858703610c7e18f85cb040911e62ee8467051611e2a21c03922d550d601c91b6a477171c91d427184e24b8c2e88206a2e318c48b85423827a358aa01c4490a5d4ed690393b4a5af44b42ae94c6a2e7012c96b406d8b3e01b48b98cd4a797064405c517380da01e463790f300da3672827c501032245ca036c06d209e49a603c8c3ca09f49a465b806da09e01b29e4c57f23c94ece01892f080db01e462a806d115a050416593ed1a914bd622a951ca5db412c44c94c2929b253499c51d9a3b23fea8e4c2cb051e0df413c454982d645142778548a37711d4894504f88ce106a783c37d254a09e42258f068a9700e48dd406d80f201b462d8d8921e632f2036d53708ce01e48e492ed0096152c97a8cb7020201b43db885f22fe335c9978ce1196e040420a8113085616148278a9d0b163362997c58909054bd6a9b92f5265e367c99dc14d11594cbe8df8da326471a0ca7452f588ce4bc62c29422a5db119c03c8c6f18aa4b2e20d8c3ca39354dc8e48d9d196e46ec6d251c980f254dc8e49269809643cc66a8fdb23b345e48e151c998ee31bc61e91bb851645aa8aec46709624ce43a8884910fa15122a5c59f00f233542a58d9c9d4f00d4753513185524f22753c2351d4d44ae898889ea1bf1024271884f909e4ce2864c727295d))))) (q (q (q (ReplayFast.packedGroup 6 0x4aac8018081084e1c0c191869d0d3213043af954b0a774ea429d93b70ab518ae1c291590c553cfe0a691df21c60372315c39707260d8419d86670d02101c0de83951b2a085459a83230cae1a7434c86cf0ebe045c03b862b0bd213042ac954a842b0e4c10b8215070a09e26cac1c50f32101a1bac3bd06e927964f289e69b03015c05849e59b0227924f8c9ef13e21da44f64d8189a227b26bec02705012f762b485651b29299e46892e4940710fca0149f78ad63cfa2a1c04117b9144609c95e50a2114f66be86f31b0114ee21f84430ab514e62a1853b140614e44fb453b8a7614f453355e786c2071408a41d583aa081aa7ac44529e9150e5398a610a8627e27cdc28d1f351e6e37386e90f3518b62e4862c81db0f2c07643cd8dd20f347f340ed81da065aa88c361022903b6a88812e80c3076c03080ecabcb14542898a56859b018416680b0abc7131447a4a5f8a22279c28789e48a2327bc52f851114e15786305868aa8bb00cc250945ca23b04e488e55df914245dc9324b33882a177425885f101d62ccaab6c4ef2ad95776231841a8feb00c43fa55db82ca57663fc8bc6aadf03bc0985139a27255baaddc0512b763faaaebc6fb1d7e1b2433255d588c6059c94ec0a91d264a72ae9c28723fd574601e809eab9f05c48a855cda25e3c8c25e8491026d2f7614b8bdc8e371c6c3ae55cb842e0b52ae4c6db04153b4676882c09f7315fc7dc917eab8f1af48a69141a28222ea0f9c64104f907be01a806a800b07cc00281eeab8b16cc71955c3ab86368a353c6ad0d4e141a86fc46521bd570e6d285b31b11570614d827aa78f118c9e3558dab1a554aadfcfe510ba54c62bb8482a0ef41dca9855bd82fa3ddaa25d219289556ee8bb9224ab7305cc75655b79fca4efa746d0cd1d1a2852ad6c0bf09d200ccad6550182ca5402a9ad535254d4d2e0a4934aa4df012c93755b593be45dc24155b38c861cdaad8c10321f956be0138136a35b1f043db91478fb2451a1f6c5fb03ce46b21f5c3bd1dc10c961f6832507d522f645e914c82330cbc1a08118aa8743ec8c293549d5300d475454e7845e08e46eb510d82d64432869c45521a54efe01b93be87df0a3c1f754b3851a52caa39c2a929cd05be204947281c705bc07147e380661f8a9bfc29d26fd2cc62bf8b30a0174f7480548b5a35622d25a9c46f16a53ffe0ad8ffe9753051c5d454a5877e550a18fc25b063d4a163429284a7a3075ca525121854a4f422a7c0f30a9d03be0779120984f2dac61348a588d622927b1c08d1ec522dea4f88b6a06b11ac81a51478066451a8a4c451229144160809104a23f1f043db87d9223e01aa905c57b241501c601a8070ab5b12847e0912528b93f062bb8fc0ab5705f446555a9806615dc0829270aabf1174aaf8f08a5e31174978556788c6559aad3c46d01163a4c411800d21f544368a285730276040488655a58c6211ac33d542d881250b2833c14508de059c81487bd233600040019066a4fb49f428c55a3806e526aad0c2852479473e11888a10b66473ca1d559f800200247dbc1491f6d3a5e02e8e96a1871704861559d853e19b2acdc6852b331cfc9ef90d2ab2f115c0ae8f88ab2b15fc019810124dd564e117928aab2311f48bc9012ab1f01148ec4f9d856a3e72ac6cfe510ba1cf2285c85d0a164a9aac5c239251549be22e926ea69700cc2bb810526952096318882522593c4e8968f131e11484e3189212ab130aec7a9515188de454240fc3c1103d153e2a790849f930a547e455878942296aac2c0390125119e2ee863108ce19eaac1c14d259156062508dfaaaff355c6fe81731a3d504ea098206a4830f5c3af434da48232f2120c34d048155f600d8021010155ee1ea924e9bdb008c00e808096af0a141448dec964755d404c4b158942335a449ca4111262c8c3b88b1496471da45914b158eee2d5a589cb0316261db458a557999a655de0288c92aaeb0a2c1448dc4aae70264662828719790d561aa80aaa8630bc4a1850d58ade4352882c149220927768ef814d13b9495e2ba875113f2495c539533d80964cf499c421f843e1692ab8c4e30ad6486aab7c1412a5155b601b90a91e064efaab5c85f24f31edc93c5569828e3bc67788f2caacf15ac23d91771ec9434e39f90d2aacb053c7fb5197a7be14b27e7c585232e3f3a9acc501081e4d62ab1c2b324a555862808181029e04c400d90e8a69712849a5555f9d26557642d917e857b1ef4749904505790c660b08318aab7056c18c555983023fcaaabc0311fca5482aaac57b24354d460a49350aaa7051480e555188c2480aaa7c031012d4eae02b93aa8b4f08742d385eeaa9b059c8ab51ad8eee0672120c31b235a0902074c6151d7d039e07380e90165552e7998a6114de131c52b4a3f8ed228faaa4ceab2a8f4614241510b816a0f540594083807e442c04155438e220dca805c473201554860a28090a34311748d054718b0251c2a37c49301de032a995c0452655519e3f48bf6a53300e4a4d51b9a3724a629b8cba128ce2f2c912885b1d26118c14691ed26e20ad48088b60a3db0c54189828d04f11aae5b586470fd21aac34f831306220fec8f682a102be1d341d3546796d60a2c01c949b1741458601c828b22de10d491e4c1180c611cc2104b6b982245845b58b7ca7a7056c87551619822) (ReplayFast.packedGroup 6 0xee48e485410fc21c3c46b437788c218c4a428e9305762d4c75580ad05ca1b1438283b9239215043f088d685c32fdc5f182e106ee2d8460c822f16d64c0c8e1885d10b63c44749912d208a16ac5b8853917390efe95483bb8b3a223443c85bc86ef2fdc5f182e106ee30bc5b0437796d6306419a8539008216ac8d5917117dd0cd65b0803326022df2170c313062220843b382e117d62f9c3f48b6b248e0ffc5f4833507520e943909419113e3e3414d902f16ed0cd65b586310fd2068c5ac83070272056c0a88b77175a13a4817889d006e2cdc3de8f4128221afc385840d081624b4443883906490b864108bf716d6191c34582e102722dac3f4831506260ddc1dd82b502b60cd41df850f04f20a545b9450f82724bfc04a43bf86222e545ef889d0b564b5219ac7e902a2056c923837702720cdc19a832b06720efc5ca8c311772438427487c31d663f021dfc46103be1fa40a8815b16d61a7c3588bff16fa54dc5d784a909d2022487091e51e921ef4287893324310eee1dd8b6b0fd20c4c188924702b605441ff83bf052a2ffc60c8baf124a248c1d384e908c21c848d743bf97b2560c5b943bb9d7a1fa40ad8b7c86ef2dac3f48315062618bc318815b1f920a045ca947f17bd0b865b5831506260b8431786311f920a0413f8bdf056a0a6c75e8b9485c317d43b38313062220ac1708ad9159a2ad43c587970f261e645708add15be2b6c38286bd229a144c98842e1905617d45b587670e2220643c18787105a0eec1de83bf05c2203c78887e50ca60ddc572878b15f50dde385914d117621fc1bb906d299d1e0e3b387210f261e0c3c68653125a24ac5748ae5112e3c348a693d714cd20b64158711103220b47708ae6905b1e2ca528ee115f91e1e3b387970f0e1e545748ae3106e20ec46448198bea1d9c41788331032233c8a6883715ca1e4c41648378ece1e5c3ca89e515c615dca67482d8ece2b9455c8af90f32533c2898af48e231d9c1888acf15661e2c3cb87930f322b5c5698ad515a21c441df86b70a260dcc915872c90571fa40d1876706260c441ed882b159a0ecc41b8ad50e160dcc41688d510720fa47618ad30f0e1e5456b8ad10ad64c4a41bc3b30ece1e443c1878d15a22b5c569835707d220dc41dc8d30ad64b92415c3db0bea1fa40d18b6b0ece0d2c45e83b307d220ec41b88191056234c8a689f50e421e0c3c68653127a24fc57d88971e1a4f5c97249f586260c441d448bd87b617d43f481a306260c441d4834b0ece1e0c3c68ae115ba22f48e549e58f2e1e3457348219f1e1a3237fc45d26ad1606ac28bca8a7b3ffca33453980825022288ce932499131608289ee872b117c2b8847f1dfa151a0fcc463118d07565b08b7d17ee45b45f740df8782037c41041bd8afa16046ce412fa556579c0ea8395070a0e5c1b09511037a0fc41ff8ee906be08040fc83cd00ea04ba1e6c52b0db2129c208848f223107e625281d50dfe579ca8883ff06c23ba40fc820106be0fc40de8395070a0e5c288812f098a2792097c311010255f402d9003025e0f3429c44c580ea13144fa8a5b11e6297452b8a29023e185c01684cb0a7a28c452a44c5898a29bc7cb8a2b14da27e42638617023e2984518853c898b1314268890714ca00b4a378a3189263e947404a2d9b322f746cb4a2399ba051c6d24a01a10617524ffc68f0b921a32381d4f50c4d1a8e3818cd68ab70dd474f8cb6842b353410a8cad027632ea1c9cca70286335a0ead2ab0726075459a86db0ab60d84188853b022a0fc43518e908a7700fc29d49fb8082026a4f6c1491de907561b081d5022908560a48ca483ab0e541cb81c50a2207542ad8393072a0e1466b809b042a02824f1c03d01350dd60a681471b3d0be601b8f3e83ab579c37f839313da0e541cb851103a9085600e82f883ab1bfc0ea855b042a0e541cb8a4713c629441ba81bd13f619345118a7893f7156c10a81471b790dd61c98395070a0dd432689fb026604bc22891e693f7023c4ff437594f228b44fd87750d6e1c2c1ba922b264127fe98f8d7e8dff1b3c1b086fe83ab0d840ea86cf0dff27fc37f49ef88c656420eac1d51402156c1c989ed038a166a0ead2ab03aa579c4f7855b042a0e4c1ca807b00ee026c5188e1319920a2c7a68dc894630d841fd81149447134452c49ef872a0e5c28841d586c2045ca8883f1037a07145008393072a0e141cb807b00ee27bc85a81d5025e0f3429c8fe693df0e4ca8880a7038a156c10a8395072e27b42888b5713dd28061b089ff87fe04524f7ccf5050e33024f6ca1d1446134450d49e7807a494a2add5e7072a0e5c2958b35072a0e5c1c2855b0a5a11147e4455b88a23f2229dc24903a914e6a228538842b0c441b08397070a0e541c98215079a156c29d81148c5711b4840453ba77207140de83f11d220ffc099853b0a71156e10a83cd072e0e4c9dc8395070a43d40e281bd07e20ffc099853b1fce14e637386ed0a722ed4619862b0ab508561cb8393042a199c1c282f303e51c0ea118d9e8a23144452f46578286050467c462b8c56195c08f89e70eea27ba32bca330eea28aa315c9f90eea28022adc9ed1462047c4ff4215872e0e4c1b08215022a4ab4333433b8882113c3364215872a0d841cb83930cce0cec6ca821506860c443408407037a18ac0ea8b350cae)) (q (ReplayFast.packedGroup 6 0xf4451c90031d2229c42958b3505420f3429d43d1839a01e4abd924f207a0f441ec83a9255e1e7a545c52b1e3a14b492784f707a21bdc1d44a6f828235b409c8141028e352456e8ae915fa0fec01b8a6f027205040a38d4915d200dc2c18a8b216e0a0c9f04a8b80f22d5c78d4a71851e4f82537ca8b00f22d5c2c18a6f0b1a3b9c538868915021bcc6b34a7184c60bec1418f1a94df29c45378777146d2a2e5208fd10b1a2a2a5abc46308c2343a545cd6b1516359257ec74b2742541c1fd94f905520ebc41e8685211e4abc57e8d831b0a2a2c6c34afd9ada1bcc5208a870eda28f257dcf1921c12ba65738ae915ba051c0a08d49006e2bec2c88d69252e3f9442e92310e7a29946b24afb9ad235b494b8fe51ef52be6144923c95eb3c6494b4aeba476463a574c1390282051c6a48add15ce0a749d08d652a762ec43238b6b21c23544320898b29d6189c95a89ff09ee434a573c1411aad2b967498631104600347554ae38c820a74313441d8dda1bac20e4adf95be2b860a08d6095af0a743208eb115ae53aa49ec28512792b7e56f8adc834f069c0544adf828235ac0a08adf1aae563c68591d90096229c6af46a98d521a6438f906495bf35ac7f08105006e11848e1923d10be0a0c14487b71ad21904a7580731aa2172411c8d6695bb05040a68d6295b71d04340866695b3196433084528e071d2c3814ad789ee11248614ad5850648f2569c7350cd52b461c5827e917322e436f4acf8da6128a39ac7350e8e3e7a566c1db05a24cca55cc29f08b2190433690eb0722456255ac22f006a2152559c4570145154e2a9928e90631fc44184a91841e0b7411e4021a86e05f401080b094f305449bf4a678ea2402433f843b0bb2151425694ba94cb13d498a4a5f88c64a7252ec86f104e46cc28d4a558206137a528c03525e1227e318916e912f0a248968897113e3a4c7c68eab00024a5a519c2931d463ac2518d5390cd90f861f091569457190422c8452945328540b984ef20a527e615d91c0824f0a240938da4931719141bf8fc8824f0a141418127131527d62b291e493cb2e6c9ee8bc4824f3d143208d9d1b122f0c76d85c922b217342e2929b06fe0ad46d1836f1a924ad47cf89e513ea02ec0a093bf0f7a3a3c093902709de367c4fc8da093eb190494d8d4922b20dbc0eb89f51b4227e46cf8a291a2211d4229958d18aa00fc9654a29a612470462a88c51b3527e675891bb08e234448e08d9a93eb13bc0a093bf1e0640924f2cbc309fa3f146d095711b3d262e1418285131627946c6919f1b152796141898b256e35248ac836f1b3e409c78193be93171904a75493f8e821a3a49ec2392319066e885819a92674ce4862905a925b0a7c999492b852e57422a3c45d096215ac2a347c9808a417c3e4924c924b1a048634855808a3c5240ac2bb112e227c2ae850f10aa20544318b5305ca1dcc95349238aee3c6a08ac0e50229235e1458f7091a710c493a48bd8a123532446c0c52a290d9e1b386fc90f30f54835412d87aa04b2430c6c3063520ee3668f168d9f1b3c1b1832281eb03d491c48398e363bdc335483784c627a2338c2b302c21d2c8cb443582c24a7a128c4b1087610d42b5825110fa15143389231105b45dc20b425190c248c202dc25100b60164a1e425180fe02041288e90905715b48ae482188c61184650480f97521aae5f186ab101e2fdc9b88be2901f203c8fa8baf03aa54b45be81411033057c4f5480f97ee2f8c5ff880f233e167c5be480f8e222fdc5ff8b612b522e823cbc63121bd1e2e29084a28f0f02fc88747838c6211bc42c471197c61aac5fb8be300f24dc2358c5d928a51abe018853daa4214e63e083378fb20c5605f945c84f30b2c8f6426f838202ca0eac27917c607541418f4504de07546138287179509be0ea82831e8a07541378289013109be29e826f03aa0a0c18a83110a72186419b820a8a73075414183150622080c19bc04116f909be13c81d505060cdc195826f0a7114f60ea8283007e538c12e853d04f21a2a29ecf9103a914e6357869f0622173c1024279aa8214f429c8c2703aa0a0c18a83130d621c445b9827905964dc2388c1d5184e0a2c35546b197aa0a2c5c246ab8a7a2df229cc5390d0e1aac5fb4539aa82075414186af0d3e0c5418983110b9e14e4102458180c611cca10451388ea16340c48f7e866b11cc03192750c1610920eac1d50a2601e460c8bf70b3e0cd229cc2f104f1144e5fb851303aa4dc45be45138a7a07521aac03128d90c1e40988a905ca1db45a942e1857611bc1aa41d597ee0b845b586470d16518430c8623060e0cdc1958267044a0754020829722b507560ea8c110a262d6c96d8b708a2700dc7b587c10f6e4c045b7905d174d0c1e5b5822504ba306431884610fd20c1c2898be317422f2c9b28b7c8a27015c86c8c1116fa16045f78a91180e1ef420493d5175d0c1e3f4869f0d623fe401e84a917c60c1c02b8bff1e8612844c54307aa8a4ac429c42e197c62fdc5b586470d1a1a2c3b382e11832144c5b5830721ca3a4c42a85392a8a470c42e88631fca3c444098f6b28320ddc5b8453997423c245f7451388c22dac3f4805721b2301c5488baf246215ac04684ef10b650b44298bef084e2baa287c4610c62225c42a9485113e205474982bb16a63aac05682e50d8a) (ReplayFast.packedGroup 6 0xb5413d424583c60754068854d044a197c32d8245072e130c1cc432783c6187c47741e3889e1104545854d044a0c9c12280d1072e15344aa896703c62f2c1cccbcf0e690c9e1cc80d181a223aa122c02b003e4d9a11fc245064e08fa261c4c303c607944b2476192ea128c30d8bde8cc71d84251c6170c2a2b4a068c0d109460f6c0dc844f0882198c332876197be186c4c94663894603443318615053a0cea331c1b917d62422068c1b909460f6c07680d10d1e2f7a30ecbe913921dec4d740d1915e3b14474934711e6034446f4619873e52da251c6190e961d1c20884a3175118663a58bff18061cd22a6c61d0a9a1b24373844f0882104c20884471d4a42dc787832b06d624343998929094624d22a6c6190c3a26fc0dc84110cc63b7c1eb876113861dec4d5854d134a131c3c5899a8cc706e45f186190cc6271c4a289410c4626524a2c771128a188c4cc49c7889e110433489c71385198e30c861d0372196c5ee861d0cc62f8c2e3844f082600ac2088ee504fd186630c8be3125e260c606c62312e91e2e369878a8c3b18645f181b9181a1874617cbdf0c462b4a60cc9cb0eda2722606c61917c606e426b893b0c3e24c24e3c7770ee2273432f89c6981706e44c389850ed21dd44c4925912f5187622784410c421874332461997c6238c604829d089e1104335861906753026227802b07120e6413f4bef96d62fda5f5c777120d2fa63bb8779135924d6068893497c7250c34bcc0b181a1cd422784410d2e2a2e14e866a937f113c015829d04f526f6209840f0bd526ee2a684bc9287250c2fa844f0882575c4a189c30de606e24a5c6e90e263e7a430c34b10c117e62fc8994928717d434bc0ed0d1d135e5f3894285e3177466f40ed89ae06e41788c0d183a103c5f986e90dce0d14375844d088e00a42ee89bb137e1da43b88751137a260460483fb07120e6c7b4806d01d90bc626b844f00561a5c545894b05e254624c8cbe31379252e154844f08821a5c0ea87350cda104c2e986cb0db2103c2f58429129624c44ca8961132217e40f18dd695170aa4227844109ae1a5c0ea87350cda10445454be7925e1ddc4a04be393761ddc4c04ad392ea26543bb89968d2f0aa416b844f003e103c9cd93d915a62dcc34b871116c22fbc5ff8225009644fc5be90af2339135e0dc868309ae3e3c56944d7889e1104154866b0dce1ba426b89c713861dc44c144d78712135a0dec1bd1c4a16246cf4bdf938a270c3bb898297bb271c3b889c297b31aaca3344d7889e00ac149827e879b271c3b689c48373103c71183cd037236a4a918e2e89831044207890709ae132c46f84c111e92f5677f954c978b00c47904bbf8daa08221e6c3cd19c12ee61c8827e976b2b441014bad81a625da400d39510be1edc97e43cd975a0f3400f909c879b241416b868c847b3e7474c40df81be200411e41b983724f8c1e68e05176a377412b88ef003e3f4c30b948a976b06e49f18c21079a1aac7028bb51c961a0c5694bb59c5e06e463d8bb519c200c49a08e4c837306e45dc8ce08373007c01283cd1c0a2efc723826300fa06e47174bbf881e388c1e68e0500f234cc0288e2f237a39325dcc3cd1c0a11048a54ad3889e11041548ad28be7185c2f94bb5879a2eb67028441003e44d21e6c3cd003e33847b98e39094a2ea625088f2974f089407b807c879b0f345d0c40f085623ba1e6ce2f173a23bc00f8025081e388c22e81b900fa237c83886251bba241c01c828509ae3c6a0dcc40f1c46113420884470052130447a919f096238e472095590b1a155c1e681b911c12e76477840f08512e6e82191c08fcf43343f38f64970b05947be4b7780ba53b258bc4e902863f02444c16514f11e3e320837d053a56bc13f46b982a205f49bf466186fa0a748f446598b92336a18bc31701924ad2100c5c90d72196c0ff8b17040219643c78b768cb32c5c0ff85c90cb2198432d88892bae2cea58bcb170b9238a2100c5c9040238a41008b178e9601042e48cdb0e2b467c71942018b921964330865b04021d04aeb42018e96129410081ff0082196c3238b3b170a2dac59484a119ae1c54718856b08be2c5c06995288e2b1bac00f85c50b921964330932508a61c5427e92b4972b13fc95a4b85894a38942508b2896ef2cec444c5c50b92475476e46b9807e10c2349cd7d0269008616580208bf70a2417082bb00023ae22dcc1e50c9a1afc2fd86b9118222ec444887f0b721a4c95d4b738d562efa287c50f283117860eb82950bc12dc636585ce92bb0cb4197832b06660cc484b495b92ba1ddc4ad4b6f84b200fc0428ded06c2080a02cc059281d21a63d7886896b70d2c0f3886096b33be43334b5789ea14b2032c06508492d361e88cb70276329a2f7c6170851169e2d385ef082600b21a9c3b5041e0d4c8844afd9c6a57146e941fb83f63b6a575c57d28924182574d30d245d29d61578a7495c315dc56fc4631e352a2e4c592b494e32d2c5a68777163d0f4656f814107a23142537c59125f128e6869868115d50f4657083cd95d20b5c40781470282352403c8add006e04e457e83cd0e8635a45d88d0b1ada0fec231858308fe21747f28093238a0a0c6a8803f04aa52cc0eb83ef29310f3609c8141028e352456e8ae905ae203c03c83fb14de1644a9381cd021e2ec4545843f0886))) (q (q (ReplayFast.packedGroup 6 0x2740dc80a3047e0f4c10480a303ca04e40f183a88413079409c81b90146187411f8209026b1134014813504de04c211fcc190eee1dc44e6420982721134220841101da033e37b852e8147079409c81b9089a00a4067820906221b541c681351296028c3b885ad064603b411f8521123613544d0432382720cca051c1e50272110400f8323073e028a191c1e303720c4436a894b13121dbc4bd802903ca04e4226838d026a104420780ed169a08fc290858d121e25dc25e84c912f10bd6374871303aa3e7a104c1e30412257c17a84a512ee1354263890f207225e217ac1b903c6079419182f513121dbc4bd852117590c8e0ea898285eb1c4c3748f9f0da62eb2104c1b908221dc41cc8209037d08ee0f28139089a00a411d813526da3bba0dfc1e50272110400f81bf03ca04e4226802923ad08ee09c8441003e06fe0df80ec841307942268441027214a4209841100521d240fd86e90f0a3b9439b813103aa2ebc490811f12e507ee4d080d312d9033e0f281e30372261411d82090a4226740fd81b903ca078c4c2823b0a42267409c844d00520e3409a823f019e245a11fc6d5062204e4220841308220d8419187371f122ec40a08b808413104456781e5089e00ac11f871904120e7c13f423f933a03440f2874d0daa07ea11dc5ad135a1ba4389861503aa3e7c36986d5041326740fdc0d312d107960f181b90826104447081e5071e08fc1b583a103f6082429285ad0dd208ec4d683c90c2908ee0dc81e311c207941c7823f06d60e840fd82090a4a16b438986e90ef626ac0ea8f9f0676188c4c642098056007c5ef8c2f094608220fdc3a106d608fc0ef838f03c603440dc844f08260bd42e786990da20e8c4b489c918320d2c43089bd248220744c8895b100a08ec0fd84d68477084c20782dd152208ec2fc806908590e8e06881b905ea104c2e786d10c410bd61d0823f0056007c10588e1074608fc00f83a1005608241b5820b03c603440dc8bdf05ea1a421d0c38f07420dae1b581b911c2153411f81e301a2104c015801f28261b2c33185ce86d708fc470836b0cb508fe11f86cf047e0e3c1d0c8e10372241c3bb83a1121108fe1c781e511c2078c06881b9082610442a885ab047e17545ef861d0132148c36e8625139225a460c864d1dca255c223840f02be05640b0953709862f9c0f38dcf1b12354465e90f91a2d130e227802b098518962ea81b90c430e3c3bb890889870bd426182808bab08fc1c781e511c206e429285d5135618563bd89c28bab06e41c7823f11c2079429285ad0dd2104c20883c88b5b16b44d88771135916b63bd8773139508fe11f854d8dce0794242c41308221cdc1958ea4847f08fc4cb8615138908fe2a8838f03ca238406881b90baa08fc1e6c61511dd08fe35f8779081e0f344b389ab0a9a0c240f38523134a37645e68dcf10c2266c242872302be058440b881d0f62362465e88050b5a0f94879823e8bab1cd498c8615126115461c781e511c203440dc8551082614942ea946b134e1dec4db45d58826104437385d5079226d22a8c38f037215444dc8777136a26dc4c78615881e187c21445518372034408d81e30cc5130e1eb95ca871f078c475436b89863b320f2c8e106d6113c0f181e50cbe261a0f2c1e301a206e41c781e5023625fc57e87270132260a0f2c1b901a20e3c38e81e30c2a17544bf8621125e079c0f285508c4318944ba4615837203441c7871d0e42078c5ef8c0d03c606e4068872117be02645f386150ec225fa30ac64d03ce15464a4839d12bd0e3e0dc872103c600ac00f838f17be15446068761282515460dc80d10e42078c5ef80990e4e154471989bd1302177471b438f81a2104c1c784c316e20e3c015801f2632504a261c02b003e18543109412871f078c4c1436b91c21a5c261839d071e1dac14a836a8ed72fac0dc436b8372034438e85d506d626d44b381e70e6b196c49d471d9bb21c9c6e9465b9d92264a2a8c40f1c3e1c9c70c454d8822103c4dd436b81a217540dc80990e4e374c1b5854d15fa187c4b081e71261153649c854d0c3e263a2a6c01f004a38cc762823500fa31c21b5c44f05ea0dac3108269286253ca261c0d1089e00ac38e865b09860dac2a68621286209ea2a6c5d512aa26d42a8864d0a9a259a261c0d10baa130c49d8955136a19340f28dd8898703442ea81b901321c9c6e987350aa2193426189388e6b374c06885d5124e42dc261471d889e00ac00f8bb5089e00ac00f865b1df22b44105465b83721ddc390844f0056196c60c4697889e2424470865f874600ac5dc465b84f6113c01592410e3a09fa223c025088e496405945d588261b2c2ea4551889e00ac568454d813237640f589548793075439b43c78d9a129a1ccc6d3094d0e1e1be83d083c7078c482433b8056007c3688bbe8667110400f809c864f2454066896685e7364c09d8d5683c703440f1868c84df15447774245964655ca0f1c2f7089e00ac179827a81db2b741c940d192861a5c06880ed0822078c0ea824504de26fc1e482d5053a15341a1865b067509be122832703c6075406880ed0372104c208854d070e0f1c19d85c71dca0e6413784070666196e1bf8efa8a9b113c015829d04fd0e661cc854d13621da44d7454d8ede1dd44e643999392272c3b589ac84df0094223826e872f) (ReplayFast.packedGroup 6 0x2b62078c01f01e1197e00f887881eb007c07a4115803e045232dc01f1455039600f80e48cab007c8dd426f803e09ba30dc01f223116b600f93e68a97007c8944517803e44ea285c01f1d61135e00f8e8488a7007c229402d803e00b2261c631011200e414591c51e921ef47f2850b28590b161f488090589124e1bc82d304f90dd628b84d706ea186c2618c551b4e007c03c8d1100a22f0c22e87e9237a368c2a58d89007e075c977898b0bc24dbc2e585c30d6600dc801802d0192031c2498d49169a065c1a385ad24f60b1c2b08f25257d0dd66d284d718aa130c30d8da700f2344415495bb1b46098c34183750f96217474c82b50c82535c9ec8da92096367a1bac6831fca0dd46c481d923be367a1bacfe50072024432093d906e918965988dbe8c434da46c444c38c36145c261461f824e4d5a261c4c31b251876157928c8987117401b84c28c37145c65b4615854e278c12a85430bab0e2c7c0452189c649f228bc5170a42135c22b914b18a916b66d080bf10a2428228bc5170a4216b46cd803d227e022c0288d9f054e278c0aa8d4909d2369c2ea91bd0f9621746d18e992096098c15a94db1b5117e6a0f914a8a4314846c94439914216cc32a4015802a10e43ff81f08bdf11742e7c5cf08f917566d280d11b4d173e42e886f162d14866cd85211a22173c8e18da68b9f216c7498f091b4d16e6749885b26c516b62908d108aa715dc7dd93628aa321b458b452589c6159428d8eb3157914862908dad09ae366c6d38c55007a14942df8d9e8a9b007c22b95d108ea13d47eb8f8a8a4b10242928f931a91149601e8631011a13a442c87eb0536027c21f8523910a3dda290c517213e369228bc4d718a91456340909486b30a9c9294213846a3fb206fd1b904261fdc4f7835901bd13b62b88da889af131c6cd44cb8aee145a261c4c3196d131e02594e91141130e093923c89831cbc39c44a38b922ae2242c06d1b35113e6c082d1288d11360a8837d23290c36186830f0f4d111e00f8a32825304a400490a0888305cc23681451d29104e36b8fc6882313a4459440f8b2a29b21f6d1f120a10f9e3b68771150d0376299817124ad036606e800301b10f3690c87bc87934614ae74221a2ea4cba10ec01f043a088401643b3967250a458d43a38b6654cc450439f88ba49b21cec03707a2025a1adcb7505eb0f84aef91c101c20bd21abc3c31da10ce603191d108e60ad4358842485030df40a893bb05010bd61e0880684f709ec76d90ca84e70ffc3d2424380f237da120c631102a19420dcd39f28a5027635b809c819f11744669242813b0d5c36f88d1262500ae3618861245a1caa014c15521d1009635b835722821b7a00fc905079a009400f88ee804b00ac014401f920a103c214801f004a10ac9049039019d00a6482809d037200a43c6839e819f241c47984c711e9027604e824111d6033c47d424180521b2447d809d11d600a43b9890505ea242a067c77b120d02766048028805700a4208878a805302741d1801f004a2e8403e808100d2241481c802b00521e541d9861f255e175c35a80cf2bc624dc4d38963042217dc0f38240819f0e8c00f8025174201f404089050052187c52288f2805300a4483402b920a0e8c00f80251742020447f8413081e182c2f54029819e0e8c5d0802b0052007c0128f9700fa40e426588f4819f0e8c00f8025174202740408905081e1e642f784290bea182c06783c911d60274484835b120a0b7c47e88e707ce0fb4470839d11d1033e1d188e312121adc04e8767174201a41ad931b1182230c402883f04860844067898113660ce42dc897104e6253a1f3c7670d6e1b7c461883f117621fc3c4890b0e0a472c0a4872c87930e8c47143b38d96007c012808100fa186c2eb43a1876640ec1d043a3920a0e8c5ce43c7879e456210bc21727150e7e015801f004a00a41cf43a38c4623ba1d0c70b07660dca1cfc4c11f2d0ce61d983e684130ce410443998c8219821c7c15f14dd0dae15492728677162c532406185a20182199c1432b590cae23293fe8633115c18c43278922154a191c01d21390af601882bc8623527c891426f80ea527211fc037212508ee8fa8fb0841f00dca3b4209866252d20fdc4452291079622a959a83c71154acc41bf80664dca09ac039268101260d18048823f11ac27640d382763eba068c4092855033e107821112b103360b98d488147057c296409d83ca04e404e80cf0146034409a80cd094a07ea066c1b901a20e3c0f280a30eda25ac06980cd1231034e04e80d1014625ac0f2883b01a503460df809d0dce1212067c0a303c60344067895f013a079409c841308220ea477286cd1759034604e81e50272034422684410d921c4c4a5874d0656498a067c09d03ca04e4068844d0882033c41d852f0412047c04c8e350a2a266a104c1e501460274067883b12d6034e069899e819f033c0f28139013a028c09a80d1023e02641934135889a110420883c70a5d047e0dc872703ca028c09c81e301a208ec1d7855b1b3e0a9c1f28ee2819f07940518919019a25aa051d0b7013b078c0dc80a3013a26144c3876913120f4c0f2813903c602740dc80a3130e26143ba897b0ed2262409a80d117be026439380cf1816247a067c96f027211342208411023e358c06783a8813b079409c8441003e)) (q (ReplayFast.packedGroup 6 0x184364836103c207a41878a510a12005c0458457081216149c3944b10b61384749954d22ae0594098914b08333e4c6ab41318fd6314414881570262006c2db430f88ae1ec48a5958f18b507a60f0830f03d10d963c987990a590c3e3648a510dba191c28484090d92312c5af8b630856044c03685850ef6040c4888a9d18ca4a9c346944b0b161e443ca828710b61d9c6398aa3154254d408f84eb0d6e0d920f4c6c922e6345c62d92c51aa24d742a68dd483c31b246ed8a510dba31e200bc63100a2022c204828705763c241708f131fe21f2c3e881e90b5e16d40f086e11e220344409801728321c3c9c6830f09110d8603084570d921dac20c8e491bb20d848a587a718ed0d861b08e008dbb0a6c4f3441980c21dac364878508321dfc8fe811318ea10ac34186dc8eff01443f5803d0b0a552414f85b709061dfc6ab47eb86c231923d8cdc506c30d8478444198d9201a408984190f4f00d4951441980d2014420c842b0b0a11a40838a9d0b1637523c2c78518f21e3601e95628f1700742db478580d21b240898107085627523bfd1852a991dae364876b0f0a1dfc6978c77258a15346b4935d1c791e166ec876b88ae1b24320829f0ed61e1449285850f16427c63a478ba2f63f723c2c6c90efe161484f8113189610ac32a81030b322a723bfca510d911dae22b8dd7124a1dac02584188ef710ac36e477580da31e23b9c10313a91dbe7ad8dd48edb115c27a847508a51dae22b95d118b510666ee84191ff51d868bd9054883345e499741b38b1215cc6f9412d9bb601b468b4061825a1b2420c81b300c20144aea857f194e337caaf9543254e331466c885b0a023a4c8ab8e990e73059415a8713851e0df4967412d8366018464981b300c204b466f46f7962e329a096c6c9083215fc096845d0366018423f885d0fae216c20493f30c62329c1be810919b21654ae691270962268a084c501032254dc08444198366018466b412d8366018466e4109826e02ec7db40c38afe120c43287f910b6210c42e845d0211018609680c30d92018420c8f931acd106622e840927e63912030c12d0d92030c20c80610e723e4c364806100a257546ab86c900a2117437b95430e251ce67c986c900a2557caea8d6a80c301847c9873908ba102468593f31a611ce622e840900f2355c9f98e028e57345c03c8dc480c33e4c3f4872b050e00f43b087391a162ec40304761850e15fc22e847f10ca1fe4431881310ba21bc0a48b171aca342c23a8749807a015c7c58f77056a05941718ba703611cae2bf845d0e5611fa39cc40908ba15fc23f885d09c621943fc885b10a61f9409f941102d64f349fa88da8e571cac7c98d508e57216c20494111bb504b6061872b02591cd6153815513c51cae364805108ba521c38ecf931ad104b60618419025a1c2669780791c0104b63648e491f2611748bf88650ff2216c421885d0afe303c60981091ad1030e20c86c9025a38cc71a80c300a2550c7188dfb0def452c1488499887e110c131805108ba471c23e885b056a233417f86870b35030e24c8e3717fa30041438051011611742048f09057618c440a824105c21f2c3e888270ca616bc2da81e903c2204c3848f93002e4e340618d6289330b5c052871c86c33a4c42d8f82825b10647198dd31c6a00f43f48c031a5201e46fd828700c3018414d8057007a5744510843f24123ddc7c58f2b00f604b47ca8a0506c2285a20cc6c90832126440086c900a2575424f46378afe12840818f350fbe036224cc6c90832547424c845d08121b2463c93f3093d126636484192a3a313c31b849918d518de364857f08ba11ec42e885f10ca21bc3eb88570ff21cd224cc06d1919037e02891c310b6471c74980df22ad06ce0d984990c6e01e48fe8c932af21b2423493c714be336465381650a021e3a31bc1b3093218dc39c86c88dbb040c54f46378d92167c8b984c998964f1c24fcf9318a112660d9841923fa335a20cc6c918e229446e943b380da38da0d9c6c90dba0ecc2bf864708ba3314241885d10be219443787d710ae1fe458a855b0ded04264378409027e13a49fb86d10a36126424f86370c721ec444388c90e560f94a3881b301fa0424264816908311ce639c8a5118791ce68b98c388767427c1d947358292128437bc1031f8203647dc84df28e2139cae343b38d920ecc37b8dd687671b2439a83b314a2319239ac6c908ba45fc42f87b7076648dc62c43b38d9211741d9917e8dbb335c84f86dd1c651cbe01d95b08e5b11643208eae8e3b37bc6e489f91a311bde6ff8e330dee31d238cc1650f1d1c4ea438d648e1744541f546f7a72a45e475446e986de0df48138ca68dbf3e4c6b543b390be1edc36487e907661b7c75486f710be1edc42e886f0afe11647548641053e1ba43358c730e424d421d9c85f0f6e1b241d986f71d521b7a37bcc792abe312a1d9c6c90d02217c3db886310d62174437857f08b21fa436f8ea918f231ec1f28641053e1ba463985970ea20ecc3bf861722bd1ba63208b6508ea145c22984e10a0213f46288efb027e28c236fc85f0f6e3f7462d46dd88b237ec6e98c711d521edc42f8641053e4cbc71c86d38e821a0433546d1811a45a2364c3751b351b0e82b91c28d2f0a2c744469181ee4ec202cc4f5088d007e00f80588cc7007c56b4661803e) (q (ReplayFast.packedGroup 6 0x5c07e845d19be335c9a48c3d107e480c66c885b21b23a4c7848c92907f094441f4817902e310a41fc45d0aee11ec42d8409283a3d6a41dc2d3103b061c6c048178da22026a4b8c36900f03f465e480588ba248c63848018e1637623ffd4271e6d1fde22e8ea920ea476a3f5c45d0fa300c457c47b188361b223c9d5230d911e1614486fe8ef713ec0a990d28eeb3d7465345b9856a16e474c472381fa32f49a48cc48e1700dc57c4707803644da360d59f237907c62d9857f11422174143814903e103f67c980fc8cd32db4724463380663f3a2f7c2b51b0103f618c80fc865719a4096c93f0cd9037e8df80de81fb03f404784151ac604b436480d10bde31c419588a110ba218c42d87e511523a4c8a2954d1c6234a423a8f8b056a119c71b432b81fa105409686c9011e03442f7832b18e117be89e8e36825b04b4970845d01fa358c096832b08fa216c20485ef1a52436471893fd1c6d17be6fd8051093b2db471b432b807a427471a412d81fa131c63840fd825a03f4047845d082a17bc36480d113da45fc42d8843093a0cac03c8d0b13be35aa24ec45d22fe21743f2886f0afe102427493c70da24fdc185851b0e0e1b042cf8d2f174641b4813849d0c661c2a2f7c0fd0bde0a4439180a718a11c8e2cf95a91a1504b607e812d23fa1054628951d25a61b220e9c36f03e504b607e84591d9603f48fe845d082a1c8c96986c922fe4f1c42f87b7025a43dc3ba8c4a81fb074c3bd80fd1aad1dee3bd81d317661ec43c288a110c622a46b482ad0f26111495f82b508ce35aa3d8c77b1766074c22c82b10f0a1e4eae88c508f0b074c07ec8a110ba117420480fc8ef7074c04784152582034207ec7e501f9074e3c2877b114221744318f110ff6204c3c985ef03a507c6250934483a735a46a882870b6600ec1188e8903e20b8c31781d28f4f15fc36441d3856a074cae047938ef6427c5d985ef18a11dee3bd878588ba173c6ab477b811e105406885ef0ef61dfe01e92c28ef731449a48d508d0f1a1c8c3476b91064f6a3a4c42d14111ce691f90248e47023c20a92d301a113fe9cb922e89bf13fc22941a5834a380211ec42b149906968e1885b1d263c24697419d88ea4f2a07ec1a50da1034600b86c901fa08f40ce8c9319ae337c26f857f254e216c749915702ca3a6415a808b10ba034427080512baa17e63898ca689bf557c6624499a2e630f20cec6c9033a34b4719857f1c8a557c953885b1d263a6415a84990bf237fa24cc57f254e217c3db80511fb631d20cec19d0d910cae8b98c50833b067419580511c6e550c26f8e3113f237ec15184991d95137e8b98c70865734a4698845d08124fcc7c98d0a847b005c07e823d19ba336c00b80fd047a1b2466b8c9319be557c9f28cc4847b0cac11e86c908ba3b4c7248c771a5e0144aaf8e01290e128e39a8d68847b1b247698e7d1a8227e4709926b1d96216c2228e9304790cae364804b2b2a3b4c71a40fd802e1b2419580fd0946137c22e84090fd2337c5c08cd9129a4fcc61e8637994e157e01f81d70bc213c69f6801f1fa9137e00b832b01fa337426f86c900965654251c017065603f466b440f855e2b6a07ec6c909e203f40cec1df0942067207ec4f10d9203f42bf84a30132103a278c6c91c6638c42b9917318e2015c83880eb0b2a2bc2195c6c90c6e13c400b832b0abd1c2615a93fa8abf15fc23a845d08121fa466f93f3254e2e046538863032214044549173187a00fc9d582b520021d3c2af81d7052a178416880f5259918de00b832b19ad13c636480170656335ca8e8cdd09bf336c234d36918790cae364846909be111419584f108ba45fc43287f910ba21bc23a84090c6e4fcc94d8c5113da40147bb463798f2450c58b8d6a89e30cac23a86c918e23e0c8a18f7710ca576c6b144df88d2137c364419d8b0a117423d885d10de217c42b81490339137e765847503be11742c2847b10ba218c42f886510de204c42b87f922e613c40a484a1033b18dc081914f033a137a278cc711bf63fdcae8813905061d22234c0fd0d92161423a845d065611a422c806108f631dc43291431eee015c3fc8d6902ca41c409f911a88d3128c4958c76865745cc36440fd9da6390a030c4591c69005e00b8cbd0d92018400b832b19be11742c2847b10b63a4c07e957919263d6caa4954d22ae3a6466c8cc5194e059415a84f50e2503f65bd845d0b0a11ec43188a90c62521442e8f1110b6191c28484090092331414395350ca616bc2da80fd19b212c47ad80072392047c275934d041b1d9c3a885990d1a2d3c2558b4681fb11742c2847b10ba01246628b7b10c622a431894850a1203f410693f9194d083614395350b6a16bc78886310ca60234a3480d081fb16140248cc5050e54d42da85af08ba11ec42e8f110c62194c5288c3d16f6218c454948510ca1fe4409872307ca4e3417482b505720adc11693f92756329c0b2808d036a034407e84f104190cae00b80610d920cac66e8cdf0b0a0144aa48469198a336427a8709265e111c670470990b63a4caa691571d321ce46534361a476142a195c01700c21b241b08cdd1f06216c4298cd906561b86653848989f6122235bc4fb0a1515362d5852d8c820a74a75448982b20e621b0cc93061f195466e41e982ca2f1a0f0c72b18b504c63848c76802f) (ReplayFast.packedGroup 6 0x1eac454845d0bba277c31891bd2876119c33b805500a608cc1ab40ff81c203f466e80170462038407e88a1239e16cc143843907462174431885f17262e5c2ed8f110ff61eac32880050c0610ec31a86bd0de64d34257849b0182122a070c01701c205d40f988ad028a4684018804b01121174204894d0aee480c937885b021603fc749830d1fda46e48e0915704561b8c40f41f382ea105400b80e1115a46fc1098def17a2253436487151be105d6070933b01c200c400b8bab115a203c09c91bf042610546f78dcd1a3a2f849d9894d0d9237c42c6818908ea464416683f30802421a070d19f002e08f4add880503e6014416b845d07c2471caef839f01c20f042ef82c310161fc489c841b02e92016ab3823d83e6084c40281f30426220c44281f30426005c22e84150bba470c8de885d10b600047f288430122105c25687b110b23cdc11e488583e6084c00b85351107318c03c8d1c83e7467c0f94809a3c622820f9c883110a005cadd82131bde005c450885b1d2621747f291c1056a559cadd80510426117420a8df11ed60a0c0f9837d274220246aa48859106005cadd82131b9a220c00b95bb0426228442e8fe51109220e4418213002e10544608def18be34648e191bd0a6a21740008deb1fca024486c88069183005c450885d1fca084c32088c10caa23246f888c323792326450885d1fca3d6c461c0010e460242460c017114221747f28455042617d422e8d1d237a14d40008d1b247a024414181390c4e1d2c8b1868e917721747f290149107084c00b8415110631646e48d151b9a470c8de853510ba00046e58fe5012243649fc8d4f0d91220e10988a110ba3f944418885a02a37d2441c017042611748de800115f23762109c8830426005a441d19f1105149e2b584b10a4d220e441801708ba16e48b0928107a20504442848918e238dc03c95bb096522162638dfa9107117400b85b90072458420a923d25020a0c0a383d10d9238d47008c1510f30fec11d4809a3021b222dcc0392b41131e70084891aad12ce0988d29088f122468543538d723542180d1df1a510bde07e8cde802f131c00b417b929a33620b7c0fd107e335a067c2930601005e0b7817b01fa49a40bd80fd19b605ec07e8c3d02de05ec067801701fa324c66e8cd70b72426200bc16f082a05ec00b80cf01fa0bdc2c684f519ba1a0c22394a119c10bde16b86ab01fa105466e8b810d060a4c23b8360819f05bc20a817b002e03f420480cf00f231241a98c41107e0bdc621435380f203f401082cb186e4eb44308c42819f05ec07e8cdb02f603f40678c3c85ef513440440cf882a05ec00b816f01fa102464995792ace33640678cd719be5134a4b8ca6819f03f4ab38cd909ea16345bd8b7f04c60b5c66f91c3238e033c42d82b508963a4c421903d22ae49946708165095a12cc2c18559141629b41e9835304fa0bdc51b417baa4605ea42ccd1b00f23182402cd1900f2317a38ac3d103023d7237fc23b07a108f61768d1a82f705ec11e84c3a33e374a11ec16f02f608f420a86c90dfe0a0c028817b179e05bc1fd823b1aa2117489c423d85ae10543648d17098607820bdc23d0e2a05bc11e817b233e00e420a95671c6220145e8918b0d9221460488827a92e2b72402c03908ba1054638916b051638d4a7c87b08f27525c6b444c387f6529c1128fec82f708f401c816f05ae03f422e84c303464ecc2c2817b08f60a2c42e81311fca02448cd86a3226234a2261c4150d92130c3c98805082a1b243418827082a01a44414805a33e34a23c9c68300721e4c03c8805104f0a0c1804793a9f2312a261c4c310f22142261c03905ae117409884c3051601e479c8f1a86030b2c1fd8300898731c463b84c318f108f611e84150f250d861b09132847b209c11e93a10912391471d88611acd209e11e8e43026a391211ec23d02de1a0c01c916b05064e0a11ec16f047a014422e944305060a2c60a83fb047644e46b4423d82de209c42c84150479220e2158a18847b01e4341823c90b353e4625894d274234aa413c16f10b2209a43cd16d129a0a2ca628e3c90c31174204856b04a2533423d48598072228442e8fe5012200841e848519a5e0a2c8b648279a6204d46974807828e1b22400c5911e5105ee22e894682df05ec70180fd198a11740b792e71bf505be07e8cc51b8a04d4700803908ba10540b78dfd10021b242c2847b10ba12247f292dd1aad200607e8cc51b8a04d49d08e0082df03f46628dc5026a380422e856b04a211ec42d848902de355a3b7d49715cd05ee0bd876f00720a148b547f79a5e436471e476f82f611746ed91c310b63a4c7848d17233e374c3b7865510011dbe6ed91c310ba3f9442d808908ba10246ea876f04a200044139417252e02442708d511bb204e41cc472389120f42176d49707a105ee07e8415002e201c4288cdf19b605ec66e8455089e1c8c61e90d919b212c42b582510906149c431885b19c222a4429900905da0ad40b28d808e4703f402587f71eb612b479b8cd8889f03f420a8c932af22db20bdc0fd17022df420487230c62470c61e885b1d263c2464990d900ae33647ad94172392329c2708153286e51e40be817b00360e0422744ab896215ac2938d050d1e1d4453184ab1509149e2c8873f14c212f699484bd09ee149a428c807082a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x337200bc059082a1b2407e812b002e03fc0b78c9d000a005c07e82d702ea311412a8051238e0ad414692fb05fd05be095801701fe001420a816f007e09548de804327b505be07e91bd237e014461a40ff81fa01e40b780ff188905be03c821c802f03f400b81f3002e03f4abb91bc802f1a2c09580fd082a005c07f8c4521b233ec43084b11962298c077943681ff03f422e88a110b6210c8ed84ad1e6e4cf467d40178d16001420a91bf01fe00fc02b93611dda17ac2f880171b021ab41a0817d019504ae07e812b058205bc64e8d0119e6001407e840900a2471ca2682b527da32c20bac0fd171e2e4400281df0066037a0b7c2c101fa001422e84090bba46f48e191bf00860144431885b10be05bc64f8c991152210ca0888570c6205d433b90d1191e407c2508c9b0e9e12b40c080f70ab24ec42c78ca2858303f4002840900f208746808cf3289a2244658421d81fa46f48df8043188e3d3c0ba8c42825703f4002845d08120874052808b00a204ac8de8eab1a0233cc3e586310da2481c658949119f5087607e8cdd19b646fc0ba822b01fa11742048c451882311c8e1863102ea205c42e405985ee087402c93e5000908f69c4838d22b1016602c821d047a012c07e810b04e32db4662423d81fa11a4002421d80b203f410e91bf19b5087600280fd082a087432c8c45007e08f415282550ed508f607e81f3043b001407e84150bba08741528429047a56ec61a423d807e09c4525421d81fa087451a8c9283e707cc666421d81fa56ec64841f381fa27e464e416f81fa30d4add8c44825703f464895bb1999016609584150d9201644a688a101fa117442d88430ffe3362095c059009603f422e8cd729d2480a070c63f09bd016620a86c9000a016407f936901fe01e486c80e108aa03f420a8d03095633ea070c0a501fa038411580fe81c30014070812b26d203f441f8d02825703f40b78cf681c3001407e8c410aca120c42e87e522b20dbc81386b9186d016620a86c9000a03f42fa812b00b207cc86c80e125a233fa0f9c0fd08ba312462185dd1e6e470c256882c80b304ac2fa84150d92001407e805900f2015c07093c103e6177410e868f1a123bcc806421d8a66115420a852683e71b2453d868f0b2215ac535412b814a105436480fd025608ac07e8c49188646f40f8c0431e9d04ae07e812b0a6a33da095d22f10b6210c07e82f108ba5002070c03f055e09c202cc0fd0a6a312200bc21d0b4d001607e80e1197a03f400b80051d4e038466f4005802e016422e857708f6216c42180e101fa00144ef8cde8213128452a400583e604ac00b80e101fa07c407e801701c2016422e857708f621743eb841505821b2400280c38d823282002c4150d92016422e857708f621743eb80050c8e038407e823d16f62dfc66f8cc50186329c1be8108847b1054364823d002e01642bb8509000a191c07085f501fa33fc5c58b8d199616542ee80c314d632bc77682338c8208ca160c23d03e6038407e822a847b07cc00b805908ba15dc23d885b10a6210c4318813000a191c07080fd09c612c441f95671eb6151c20b854517262e5c6688ca1000e015402981650bb60f1411884ff0bde1c34173863b11aa1ea41f1875484670a74952422b9926436466c405980b207ce07080ff81fa30f202cc00501fe016407080fd046633da02cc05903e5084e2c18a4880b301447ad80e1002e03f466f89df108e542402c41f381c2005c07e81f1998a28d466f405999b2016467040ff800a03fc095c07903e103fe095801701c203f466f853501fd04ae00b841502561b242c2848301c203f46488c99194208c443187ab0a9a50ea095c1f121b2038400b80fd0256337a0f8c0e1021703f464940ff99ae195466c400581c2005c07e80ff000a311c0858079193e01448de8d068217038407e8ccf1142216c749810b193e3c24683410b81fa03846838017114221743eb80e101fa105441f91bd19fa000400490d91f6e1b22002c0ff002e22842d988630f56084c00282d703e608aa002c0171142218c3d585b3042603fc42d884301c203f4085823d2bbe14c437285df06b6228442d88430a62176caef84af0dca01448e383e10782218c3d585b30426204c42e87fb08ba08c414381f115d6180c21c82e9000a1bc439283e9061240ca11ec10b002e228443187ab0b66084c07f80e101fa0b0411e8c3a858316cc450886310261174118828703e22bac1d182e305d2177c1da82c4847b042c00b85b31142218c3d5881301c217d407e845d082a1a2c6688ca104620a1c0f88aeb0c0610e417486c91a121bbc39083db074243643ce908f145d07ce450885b1086218c454885d1e2211742ee89df0c6246f40ba94af2192119c33b80550e4a0f0c3ab88d90581042e070801701fa473c5ba8b79021503fe07080fd01fe07cc62380e101fa341c07e80e100f2327c119c051237a005a0f9c01703e6005c2d988a110c61eac109822b802e228442d884305ae038407e8c4917262e5c03c8ca10a62177c17a421384661bd430141f39142218c3d588a910ba3c4442d85b308ba177429a8631237a52bc2338ffd0cee472437986f10e1e0f0c54d875682eb228442d884310c622a422e85dd0c6246f486886770a7e472207fc0e1002e03f407f8ccf16ea2de4668810b8b66228442d884310c6) (ReplayFast.packedGroup 6 0x1a760fa92b4873f0f4434e43458d9236aa12cc63b08a507d601f825903ee0e7c25a40f1807e02045b7900281cf015c059910b007e0cc41a280e701e207d48244083915e10a47668ec501051a766728143195119668ac803f070b0e147cc44958e3e125435946258ad637f22b3c46d2b710fde1fb86250ace39746d840cd819a53dc68946578cae34ac6d081671ac9195e0668d1102d6342a097c657021a04bc95e8e908caf12945a58b4109aa2aba31fc2af163e2c3416f8af28c7713f45ca4635915e3b3410245119b26355c9ae8dfc87ef14441fb8db88acf15d42b38dae81d303a41f346258b122cc42b88dba8bf338942b38e268be322bc78582048bd7195c1e88cb48bbf28b42b98e108bb74a6c0b145b195022a143b48a828a4f149c71745a794762a043b88a848ab32a0c54087771475151ea37802c8a8b341473d919f1cdd0f9e52083e7147e28f229fc6ed0d4914c65a78b4b0ee22c7a293cce11c8255c471c45119cf21892283cee9075d0d761d683ab06ba3ba2282c7470d65140e11885fe89e33e4c6af43a1874248ba26fc59513ee291a267c7670b2512be2748f62895712b42a2449b828a3d8a24cc463240645e482f448b850a370a0cdc19b016511a69de90e088cf002474a444f850a2b7a21cc10309b1105e2319363236e216c000851087e70c145aa879c87d33db48da43e3807a00a21f0cd572afe55b21e1cdfd0b7237520e9c2b503a50e560b983948783204c84443b388c615c4782917c8747117c2318d36874321744378058873f400c063802c86b7141428140879d22021a187c5cd0d6503360b880cc861b2774713430982a20e6217bd5212336352217acc6f1b3a441471342f182b6439a162cf531ba10b061f28fa884e3052c905421da74e1a9c283869d0ba503f607e8c8301fa319c1188c5c81fb539c70682351b8d037e2c981ca818752c46b5400588ba00143db885f08f9001691b8004802f51941e840058186014400b8005238e4a0415a93ed07a1030e00280c31896037c63c806d16ca2d84075c3fb03ae0b2c9b78a7f29665464129844b210d037e06180df18ee03f463240df8186312c06180df000a03ac63a81a58b9214b2075c0c318f2037c8e1885b1086195486884b118e5037e00b800503be03ac0d2803104e22ff460082c11c6a1fac06f8e3681d7001410e81a504e234a41628e37237e03ac71942cd82fa2b72162c2711a520ecc10e4271802e4cec0d2c0c3034908760618017043a20246fd87eb18e1087610e8017000a2b7413892b71c6909c60a68016843b030c10e81a5834a31c210ec8ad002d0696404801682df09547a340c3843a030c0d282708187030c028800504aa05ba10ec017018601e422e8415174a00dc940923d029a0f440a382831a5221e436440c3802e1054138821d0186051c36495670ede37f210ec271002e10540618d1f029a0f440a38dfb09f6113436441a5802e105440340c3818603f63c280168187005c16080c3000a0b5c03480fd0262087401b90768187001413882c10186005c07e8a2307a251940d242c38582380471a80c30582005c22e841523be4f248f287bd0d9215947498f090fed0b06138801707a24adc0024271a502005a10ec2550132522c511420d828e0f44a3286c882eb164c10940c39c92030c00b87232501030e00b80c3101238d2061c0c317360012061c01708ba105406186c91c6e34c486c89f51c7d030ea918017802e03f424c820d01fa0bdc0ba80510116005c20480c323864fc48e3885b09c20ad474991572a9a05942fc40c3841a030c00280fd043a076466e421d800a083417b817500a203f48de8d010cb24bba106c2f702ea014407e827082eb03f464981750186005c0d1800501fa102410e864719be336403686310ae64d5442d885f28be215c65384b1041a3384081948109b108760ba800501fa337466c821d129a11a210ec0fd19be005c0d1806d1702030c002894d187a00fc02b81d722b20a64320802d21824d746538383062d07ce22a938482eb03f464981f3002e03f40ba8cc5002e3e0c43287f910c622a407e8cdf0b0a11d406181a308ba10548b98103187a0874670858b05822d349af81651efa1c249d542c189ea064482781592add08760d183e5281606dc0b28f5d169907ce07e8c93018603f41874175834601b466f410b83ae03c2068c2af29d5030e20a801703460344061805101fa46f466f40c3882a005c0d180d101fa11740858c9922fe21743eb80c28217105400b81a301a203f4085858519ee01b429a8483199233c443188652b1622a43fc8c4102ea33d423382b5275605940c88bc7195905d632381748217105400b81a301a217d4085801708ba45fc42e87d703461fa400280fd0d8200fc5cc85cf03ae17842788cb282eb17d421484a5162a2ca4592868f0f2a1e643c487910ece2cac58c8b2f165a1bc49898705099d042e0d1842f02261dca07fc7290b62193a02cc5652959005e07e8cdf002e016420a86c901fe001412b810b00a205be8e3812b856a3d1a07fc00501d7095c53f4059802e016420a86c901fa03ac2278cc481d703fc052800501fa10540958c3d21b2015c115907101d612c42b58a6328b62982095c0fd2386216c42180ff08ba476c2568f372672336207fc0fd01fe00142048cd7289a519465340ff81fa)) (q (ReplayFast.packedGroup 6 0x350c23186dd191601146e0863319150dde6d08e270b4615642ba81a906ee044c08189d886ef169c21383770b62174c2dd846317b6143c23e88630a4e216a2e9cdf1052e2c1a2d8c3770b76346a1bbce3f0b0a0dda2d3c28313cd168e20e8e268b2f0aeca294377850e4a9c42e886310b63c4440988a91a5630141bb94188b1316544fb8a6c8aeb06a471385590b7636840028e1b0a9231ccac98dd48ab306a47138e3d1c7e3684718857f0b2a26a4a268f931ac9152601e842711690f160838113155d06a66fe8e3d1c4e0f1420e84ab035115163de85318a1e149e40988a906ed06a666c82891b4234ac0d48c728957109c526441d800a386a1e2cda119b20a240028e1b078a31cc51091d1202e0ad43e2881305c608bc14a8dd4878b001470d847316ee3cec0028e1b1e461614462853087370a249814211851218c415d846f112e17ec7558b531e124544362867b04224aa402683c5111d0e260a28abe86c30d8471387670152135c20e84ab09ae149c1b080a90ece165c2c48459056637f41f28b1f0c8219ac1cd8389244e43a226bc36109ae389a298ccd91bfa2bec6ea44d795c6135a293cae306c202a43b383f70b2e149c2558e270a6238c40a48155158d14c615584591e7638c46b289ed011a13a44d48a5d10ba4cba293c3611c4e135e1b084ab1c7e118466c93c91c6112ae05483611b410f3e0ab845501410d861e784ab0ece02a42ba83611c5a1d44716846b0a9235842cc92f486c302a43b3859709560f3c26b85750ece37e471683e50ea20d8226bc0a90ece165c2558575079e0aa426b87511c59135e3b38361169e0f6c77b8ee714e22d6417e44ab879e02a46ce444190c6216c45488530dc510762cc841c879f02a43b38599079d107622a8670879f15c4536439988e6018c3a8845f0ae2216c1cc903510a60ad42ec8ff5242a10921d9c6b71ad50c060a38b5c81532b8c05441fd8c8e2dac10240a98152389c05492d319b202a479d81fd23ca38c20c3c14524f502a6054876706021d8ca148ef71dce0e440c38ff50cde10ac59e8b3f0eee2c72180d39906010e6623980630ae211ac3a8886310b640d445488530bb24024212843b09550e5e0028df687231d8c773881c860338b4180845f0ae24b4c1c88afb19bd0e462b8845f1bb60abc1c893831c6d0e4696991e519bd0c0605480cf1c0502a61808e2725a60e4405483010ece191c5f78cd51a4e019415d8dd121c22fec3238bef0f7a3a4c86d82051ac102a618080a91bf10e461808e2c870b0a7c0534301a5a62b8c18043678b060d6a1b0cb4f28522c7a1adc039089d0c063b3864716d6019405481fd1e7611fc42e8fe5060237f466c90e11ba90c060fe87670c8e2dac0328f3b0c8e2daca9b8217040a03b4180927b0766324a102c29d0c820814a77430181da49ec65340a9a5a602a2161c29306c102a605487670e964f640af82a907f64f8438d90b7112507fe63c8d311bb6203472240a981520b5c355876729f207fa102c15101bd080644091fa81bf0d6c1cc40a98152389466a8c6f0bf2389c69384e304a6011422082a9058619046b09217236241ea054c3fb1e7607f423f885b1d2602a461e8c9319b228549958889194d02a63b382d70d5601940fe8f3b08fe21747f2885b1d26080442f87b7007249ec18080a923ca31c2054c767055204e479d8045143e02a415a816505fa08940f780f701bd08066e991e5197907fe1008ef707f608140ff42c39c4a053466a420584021d1c37d420184021564a1485b084030194100829d0cce1b2c2e986fd0b461684197832d072d080615483fb0cce4e9c3ae8ebf112501969e9820100ca3bdc8ac82991dba0f3cae582d5065e0e2410285a72706456495b83910bd627aa102c29922b23b3c2e4838d040908f60a89502826705440994201840208f40324253806231ba100c0650e96149c0328ef707f60a942d381d70c8218643a38eeb0be208047cc4217980647945c041ff9e66164c29841fd8afa15c471840658c3a01920fbc45508a213e427b92b50cc907d632082990cd504be0028e2281eb0f1cae540f18ec61d7419686990df90196157939327be01942858343067e04bc07a406580ca0abc33385cd03fe1154313815f29ea20e48679347085207f41f881f703ea03c20fec2af0cce10a497183af112607f459d8e5b1cfe39bcab38d4683ff07fc12982171db9094e0ff82af00ca19640fb4247870a45620ffd36b00ca04bc0fb86470ec607fc4498e23058638ba0ffc2af03ee199c2e685e10df907de2168a4c825f0abc33393d30b9a0fec8d3876329163c2c449852680cb4f4c157939300ca107429f805d086103d616a8edc80cb0abc9ef93930a160abc33385cd00ca0d9c1f88f330b2604bc07a406580ca0abc33385cd0b8a4e4c37d8f330b2629c470280f500ba18fc741943309ad03d62188a4680cb0abc33385cd0b8a4e4c1fd92b9234e1d8c03294890df610c48ea889316761512032c1f704a63a0c12381ff01ea0192084c57b021100963bb8024892b0c4c24a445d9d7e18d220ac4551249104e3768412813b1dc404e43a380ae41c2104c47104110dd622e83a280c3115c03042ef882a0dd210bc2ef042d1b8e2358a668497118412546d188aa1cca360c08b15c9198e7c786628d7b022c3c146a783860212352c7711615) (ReplayFast.packedGroup 6 0x13e41c7843f16ee1bd466945458de2117ca7f86b7183e37746708d331c9a43842a291ee8deb18d46e746f1850e0a2465e46b782be1d0c1ff849d04e5033600886b724ba1adc0d480111c5e033469386f11b3a3354716846b0c621bd46b0813d24021ef4747911327a91bd61448159028e0a5455f46b780221b746e88287035200440668d2717ea2fe42848cd5011243843e287bd0aba22a437a86b7084e38b4608846b0c6244b490985d90b6a16bc33b8753269a102ca3a46f59ba233540d4801121c21ef43e2855d17ea2fe42848e171c5a10240448287285a047c896921309d621ea378cff919aa0a24372cff919aa16440af83ff039a05940be901b1ac1033600881a90de21bd40668d9d02e211b45fa8bf919aa1be414486e4819b115c05280cd1f111be66ce8f2d19a91bd66ce817108da374436e828717ea2fe466a90e10dcb1b948f746f180221bc47fc8cd5051238bc5fd815f07fe0a5437f8abe8de300447fc8cd517ea2fe46e890e10ddf1f14372c7bd102622a474982111c5918ce2b98058893b1b3c37240cd82ae03340cc89fc88cb119442743c58f8a1ef440988a91d26084473a40118352004471a8e2b0aca12743778d2f0c6616546d283c518ed18ce7158c7708be480c42e8fe50c6637643788a7d0b9e35a2378ccdd2aa651946b4463388be18cc90146ef9c5638d424e95a918ed14c6aa39044893b12742c48e2a893b38ac24e8dd90a624b0466e453193ba38d224ece3508d21dfc66e40598792120a008c531002201642c492c10ddd029e14b80a718e2011424e46ef9ba60a1c14d8a2085eb4f1c278405980b206a4008853112060bd202cc01100b21622371cda72b26376a292d5931b9d01660d484e300221594298922f10c6216c409852500b21bbc37191d11206240415a944b18f2574c6ed46e39a2e0a1c698829b0dc51bbe0028d2514fa357c48194111c41016600284e30aca240c480944b00b21ac671086498a9234c202cc903120201649da4525802214c43bf81a9245e216c271845f0d8231e424cc4991bb50166917885d10de046c53b8649094201621a4ce932b9d0bd648093b5052e411c51081390217192c29240118a6206a400892c11b3a38b4481863108d63e4c3fe8d6080230bd40858c6f1c4a14c40d48dd10d621bbc53e8d61011a17d414384e31c5e2fdc5fd8bf517f238b4318879708d6004470b85af0b6a11cc8e888cb00c6442c1688183210e100c1a486f921221584452874f0ea61e7439091af081622e44e042f5821631bc7128d27008a0bd4298810b2582349c6378dd1050e08bc8c68e2c8d6309ac08d86b0821714c40d486f125821bd46938057007a0ab492f809b087e05547bb810b03351bd67128d9d0ad202940b88f930332165456546f19ba21dfc377ce251b3a15a4143859505362c3234cc00519a5174ea9588ca8a631a640d485d30a611b961be83a88dc7254c4a8944a8ba7174c34c453199ae48bc42d89010a62337a35bcdd119aa38a444f8e2c8a83150436046b19c5215d46e8469983523354338c9dd1c4919ae6378d2726a63672332d5b710b919662c88a6c8c7f3c8c5bb454196a615048a845d38ba606a231ac56b15f518ce11793348c5349d4a278ff48c33117c2fcc8bb08fd174e22f870a81a7040406945b1a67221343dd8fde8b4f16440af83ff04e6492452281d084e716443a1827286f7423c1d4413382fe0dec09945758b6649122b7cf2300591366083856f09b1005618a912523e500461178035002a0042138c4e304e114c63188903224d045e2c8815f07fe1d0ca4a81d10f4a0db408b4527845e3ed2008d12d104a004444d44cda66e405a255c593099906a60d48dfc843722a481041a99c7a086c2938e27035212ac53e831912063594718944d1c7d06a610d8e27000a06a42988e3a8437149c0d4821b1c7a4b042ba45a38b4e38ea10dce3d1c4e149c2d180051c3633641448c0701ce568c69540e788e6086c0738a208b4706a42bac11b0b6238ea293ce3d0a4e06a46d085751c76389c0d48c730472168c2e985bb1c61174e11c91011e4d168e08d826b0b4e2bda2bac5271c4e06a42ba85a30ba616ec69585f19c6217ae7c993c71ac9174e08d85b194ee169e2d98dd48b47001470d88cb02ca16247c192c510ca57646b24575835238ea16fc2df036d14c666c82891c3631cc9848ebb24ce34aa293ce2719b254fc6d04377884e3a5a0d4cdfd1c7a0ddc18c81a8895734ac63982d3808a2db471f41a99c4e06a4298841d084e336469585271c7d06a671380050352336470d82d318e60a249818e3e86ef0ddc71384ab0ae912a683195c9095115d62ba8d3f19124c1473b457598e654c442d8e931a56411471f44ab895610721bbce2706ee06a471880051c3615246398a7d0ab30ccc6b2437786ee38f2298ccd9051231cc018949b1a550dde713837719b238c463995bf202d0dde71e8e270352168c16983771a55149e2fd82250a4d0dde2138e9706ed149e15d8289112e16ac31485d928a6228c4558fe50fa63d9a169c42723a2232c9ee8c0705a60b44a1f437788c60ddc6618deb1be20a242bb82bb26150dde1bb82bb0a4e3cf487088970bf61f142d5822511521ac43144527850e118c1ad847f1716143e431853110b50dde67f8e770aee0d6a0d4cdfd0352389c2ba855906ee))) (q (q (ReplayFast.packedGroup 6 0xbb41ff82890b1e02543e2855d115238b4909949316a5151686c8d268a2313d40c09559271e03be077948e89ff1ef474984bd9c5a0dc470b423fa3be1ef47498e8f20da35e48a88d0c834306a496981a0837700e499341a18342331411f81a10352191c0dd8b6b09fe11546708b8119be336451c85910e7e15ac09c8153194e02fc28881fd19a612c425e8b468a234d6c64944ff83420f862528b1514b50f0e12884fe847f068466281a1035206ec6708cdf19b207d42d38cdb19b215ac66f952f19ae2c5429a84e319a649f423995bd01d907d62b58c9309060aec42d8e9321b648d465381650ef607d20fbc73f271d07d666b8b1509c6154c09c937e837733540d0c1a90c8e02240dd8b6b0342015c0fb81fd1f4e07d470286251bfa380c6fb8251081212c427f8dfb08aa164439f938f1aae3ab4288823e83fb015c21393dd288107de0d081bb035207f422a81f51c0a164439f938f0c4a37fc6fe8e031aae4a9c29a84ef10ba37dc3f290ab119507d60d481fd08aa06840dd8f3b03ee1cfc40081f5078507de0028e230b72174c6ee41a1835207f422a81a11c0a164439f938f07c237f20d0c1bb035207f422a8f3b034239041e1873f03e9068679d864716d615ac9188afb10ba3f940fb911d034107de0328ddc8343001422a864716d6164439f90d30f364e3c0fb81a0842f118c6a241fd837607f47188f3b25cd07f60dd81a908be15ac10b81fd01da54a2288c28302ca545a0ddc1a9037614443238bef1c5e2fec30741bb9c4e06ec2d38e2e837715147168e291c4a158c252814d09422b1486b8b410376385a2a2c1a91c5e37e42a285110b221cfc3cd864717de183e0af8a388a8b14447168d271c4e164422a873f271e38a40fa82bb08de37446b08285046205cc8b345118ce2389a281ca351cbd127614e93a30ccd11b60028e1b13ea38621b8cdf91e12349a0dacd2102e635620d4c0170022380208bcfad2399005e0d48011002e045c1b88e051bf2364c2b5845f033e37ec236806308e61274632810708f6216c43288530ff23e4c6ab816b27d650940da84ad0e9e0f6c93a84250862183c3a1879c893b4b14288446d86e200446fd81a9002e37e42b586dd08d90dc608b80110a1216246fc419f872e37e208bc0111c0a005c6fc819f06e2045c6fd446d98ca117c68f956b08f50dc66328371079b29f41998d5686e331941b6d5a91a3d067e3bf80178022331400b83710352004422f841b1b25005e0088cc5033e06a41b8845f0022381400b874307fe16443d08c650c4a00c41b68f1a802f067c1b881a9002238141ff845f2ae231a4018856b24623c6c42e885b05163f947498dc9203a04e400b8c691a4649c496f932a833f06a41b880111c0a33141e683ff0e86039c1399249072e11b42e9819e88db057c7aa8b77255e0ebc1418d1f0c4a01621ecc14d1f810f364ee8dfa86e300446fc40e7887e11241c740cd8dd6108a02cc03715bd00460d4801100b2392c71580e7019a36947c98d690b7e09de01e910d18ed039e71580e71b4a15cc22f8cdd144654a2073ce2b08be09dc3a1859107fe1e8466e8c2701ce31dc018836d2479039e3a1859107fe1e84073836d8506423c41e40e7800a387c1b680e7033d0db66b48cdd116234ba13bc27307fe057c2c88743271e111494d849c84a7564c6a8405980220c6402c40cd8b221d0c1ff87a108ae0e3c0ae829b211e48a202cc05904a6033465b8fe3187903360d480cd0512117c1d895372479094e06681a908be0164008825318f61f4467042538e8616441ff87a104e6057c847883d07520a5436741c99abe4ff47104199902622a47498210819b016400881a91c5e31bc66a82891ee21f0c7c380cd1b3a06647de8d60833301640d480111c5e03340ac8d9d19aa051c4f540cd819a358466a84ef18de0a247b887bd011238b423586311206208a066c591019a05f4a1b827328f60db476c40cd98de33541448f710f7a3a4c7f282531a4e19ac2368a150b2235840a981c880b3004402c925d033101660cc80cd0352117c13b856b08fe21743f2805906e20f346539145196d0f3622f847f10ba3f941448b4d01290dc600283630fd2157a1b1d3dd17e5016630c8c93196e016466f4277819a00140cc8011035209dc2e9836284ef06640d480cd08be0dc42b5847f10b63a4c13b828907630a545104371833203340d4845f002215ac23f885d1fca40546708b8107fe0a5411d43639002388a13bcc93194e436c15d8cde8333004436e8199019a00440d4805708be001413b837106c615cc9aa885d10c6216c7f287ab10a60ec465e8cd3194e11cc9f584ad084a2ddc2ec8cdb069a140a1d8cafb240235421b1c6f108be0d8a1b8c277000a1bc422f93072a6e0d8c2b98af519a611cc66f95350c7e0d321b1d537247a32da13bc901120650e40cf8ddd19c235b472690e109de0f320cfc15f0b221d0c1ff82730f421b3c1bd41998022067c7fc8199033e4b14008419f819a004428481a90de20d8c3f48a210332047427d815904ee3d741be9307145e0324062819f067e0ec41ea83711f463f3441987370d6a233c9908a828333066432b89fc86c7001422f8545034237746708d6d1a66393487084ef0d821ef20d0c15f08be1644924874307fe09cc36687a1211e0ea459a836303960f640d087650e02) (ReplayFast.packedGroup 6 0x3be02d807f0ece1a3203fc05b1c5e389466a807f0d0238ac716828901de43646e18e2681df33541448bf917ea349c81780a78f8a06643de407f99aa389471480a700ae43647138e2d01de00fc2e98e17085201fc9ed40efa1b2389c054c48b1ba1029e7148cd51c4a2fec02d8d27010638b451a95891c2e37440eb8edd22b20a6432088c5007e03d410385cd0b8a197424a845308e20c32041c68b00b501fe03f82491665016e077808300b602a4238854b01064b4c0538cc5014e0c446fc80a781de020c02d80a908e2152c04192d300b6029c04180a921b2068401f87671dba45640eb829926d203d41e9820308ba091c1c688928343070429981a10456335c825885d10b621bc749915102ca29e437b41a1a1b206840f1820f86ce374a0e0ccdf233e38da053c0ef0106016c05484710a96020c969808300b602a4053808321b200fc02d80ef00ba11c429f876703822edc213825d216e18b20e0c2af0ece117415787671f1e3b748ac81d701ea0f4c1038247112618ec33040a780b6020c05490d91a4e335471682bb08de03bc02d8083015243640e08471084e4bac2f485d916ee12ec02e853f0ece029c6118de1078a0a14870829d16061f1457f88a9148619fc19683d70ee22c4c7528b10814f38b4077808300b602a4238805d0a7e191c5f78dd10af20a149b280a7053a081411286a7071235820e0ccd51a4e0aec1628e2881df03bc1cb8df901df016c04180a92742016c07780830152436400292d30382325469a8d3903c715f423091e48383020c02d80ef000a4b4c66980051c32118c93040ef8106016c05490d91a4e020c0778ed300b602a466a90d91c5a070470b91e106e1070672793690a0503be041805b0152436407784c119a906062bc851881df4b4c04140a7850a0a7458640838efe029c70080a701de0604041825d007e00144f48df68107016c3b38dff0de6020c0e085d31a3d070666281c12b450606077805b014e33146e295750072526c68f90d91bfa0e5c9e283991c05029e077805b014e060401f80051c3e078c12e89e883c71d9c72186f31ef207047ec8cdc83830a0c0e04181814e03bc02d8cdd1bb200e42c18afb089e117c3fb40a781de016c0c080a7007e078c12e89e90d31078e3b38cdb0de60a540e0c45d1501020e2148b3d1d7e020a053c05b01de06042c18b7b16fa1bc405381c119a607f4649882119be11fc15d881528320c1c43141c1800a03ba053ccbd0ece336c08d834d014d068668b8d310b06118457d418181de016c45d8f7881df03bc6fc414f829a1c9c817820f0f8610eca5f40ef8efe38ac02d80ef19aa0a2469390d91c4e370c712815f21b2389c3b394391c5a0e441e88751159103be0778cd4825f0a540af84fb28b20df411e929b0476190c0e081fa81df0a245fa8bf90dde3daa053c6f30aea3b345a8407b89f601ec7ae40818af2083c21d921a80f705941be80ad056a1a4a02dc05b025e3fe425295871c71016e09792d30342163c0978ff9029e436402d84a507ea34a202dc1a10b1e04bc01e80ef2a8a0174238853f00b601ec0978ff92b023f0a03dc1a1025e03bc0408ff9094a053c2c78a6d14b6060471a8e3309a2134c54089d90bae01ec05386cb0aea374a040c05d08e214fcaa2858f007a4bac9078081021e043410c8269096a100c3ad8ec681df053c0978ff90342163c0778463000a357c2e78e18825f053c0d083f103c6338409784710a9643646998e051c9a48945b6885d00023f9471c94972a4235b20f1c1e304e50c4670191c310ba3f948ef8dfa83c706842c7814f07e2078c23883110302152c66b431183420fc40a7864716d6078c188847106250c4602e84710a7e163c1884313a1b20c4c8cf854b1a510c4e2c7922510ba3f9418982bb16da415c0008283012204e43a083ff075e4abc3d24313806e467c0488e3702720c4a0f1c14f000a334c0a783f1034243640028d25000a4894233885d05762db47f294a920ae00040488165050604e40f18a79073d119e0028e2087e30fc4139c14f0342331470290d91a3e0e5c238858f08ce467c8fc8dfb24923d54139446788c600dc1e887c701210fc60a781a107e2337429987f708c611f442e94971fca4efc6b443f1829e068486c83f119c20a24ad18d3287e306840a783f121b2119c66b8c9308c60014669847108fa218c42d88a91d26337c5a991510e9e2e12233c14f03420fe480a8fe510ba43648e18d3087f30a24ad143f1829e06841fc8e4b0a121284252858f07e10fe60a781a121b20fe467082891a6600dc57043f98342163c0c0814e87eb12841f8c57716810f161fc83f1068d08fe0a291550006119a0c0c57714d9053e3bf823e80b7109c4f4805b25d61d6c1fa86110f4503be0a795650a0206040778f74847f08fc6fc4311884e2ddc18892ea862713d4869423f99aa0f140d093a11c5e06841e283131c4a43642c787410f360ffc3d287a1292e11c43ac864717de35848ef823f053a1ef40b2866727be3a3c3658557204e12e41b78efb09390c4e86c87410b1e0ffc3d0875b0eb21e943cd8741062618742604313a55e13047f4803f055e0c4c333869d1f31130627f90e11ba10c4625d84b90bce17a420184c106210f166fc8cd503420bb40d090d90a8a34f47398289185630b41e280948a8b38ac0d085450342)) (q (ReplayFast.packedGroup 6 0xb2c8568023016109a622f8565270108b6a558f1a82670a842808133111a4db210cd3f7033f449487e40a1833e08b413480a105e231da050c19f043208b43188269093e0a4423092c702b600740508445028609fc1b7902b0aa109a62cf84c918a908b60cf859f1f2608b2128c1431a15092631884e908c24a9ca25885d10b61034205886f2056146c122cee10e520912116d5a904590916392911484830aaca8f8f2e8433086463c423389c6569a10cc19f0b3e0862116c3331a15088e320935883ab07546d3421b863e1aca10cd5a91a61083e0a18a2884031c4c0fec451050107d6688880d1b45078e68b91c310ba216c7f28e932aa6287c6a881dd856a08ca0edcd2f1bb2203472141d5a54634c20e5c03123864b6442e95571a15067e002919f187a334c45395a91925061e9128d30825b0a7432086d281df116414e8641025a1cb2013cf8f053a1904119837d04fe009c0ed81dd05aa4e2c19f832d07aa1e3c3a284430e8e5494336401f83ae456401f8383003e0c5c25a90b0810715dc0c340818aca148203fc4710a2d016e02d81d500fe020486c80831bf237f47018f3b25a633140448625039601fc6fc808121b2189404192d3198a380c6fe819f254e217443780ee839707f43408df71c0a102412894a32306218c27788a90432355a0cfc05b0d1e020c040825903e9039e01f84b500f9020e03f80830efe3312041c08100fe020c6fb84091bf2380486c8dfd00b648c442e885b10de03bc701868d0c62517c07395bd1aad03be6fd9581029a416a041c08100b607540fe868a8103020c1c2808100fe37e404180051bee016c66282010621020e040805b033e109c041803d01dd020e02d8081033e1a341ff807f1c02380c31884271bf2347c2318cc5062216443a180e701064bac6e285d90c1247143cf821b0f89067e03f819e8107016c124868c810301fc04180811989020e02d868f00fe37e404181cb04b20c420e5c74107fe347c6e281e30072118c6fd8577253249ec1418139028a0eac1be8d5680ff01fc41d81cb00ae4f0402d81d5044600141b1820e844701fc41d81cb00ae4f0402d81d517f6083e116947d07460974305810d04de3f54111407f80fe3fe4134800503960914107837719a5083e02d807f039609149b48269000a1a3410783771a49083e9b480990512001412e803f052a3d3410785ab17da09047104269848a01fc7fc81cb00b6349c7168cd504ba00fc9b48099112e16ac7a6424580fe09140e5421788be085a12cc4550e7e16440ea82af27424ab41c7883d211e13e427b93b90f3e1b9c95a4249852a083a122c05b03aa1a3c34584550c820a6476e90c1078e0b542e685c506863f141c7420f8b22109c0af80e724920ffc3a18b7725d6123441e83af0c12179c36d8ee50f3d07d602d868f0e860ffc924815f0b2243640e88a45166a0dec3cf41cb80fe016c0ea81cb03ea07f41074219a01205f42f741f580fe07d47fc869919a907d60e5807f00b607540fa82190396091400290d91e76373c31a8e1a843307f410c42459ba20a140e58e2d21b2389c0fa807f00b609143408e2f07221d440af8489053a0f44560424583ea01fc02d821983c61a3a0fac1cb21b201fc7fc805b03aa1a2c346809903fa3e9ca9b81f515ea00142b58e1a83eb01fc7fc805b048a43643728e268397016c03f8ff9043207d4116820100b601fc7fc821903ea08b4213805d03aa1a342c8815f01ce49241ff87430a7e2ddc975848d0c1217a43cf84a70db60ea41bc908f1d2215540e542478ad638fa116c05b00fe083e34781e30d1507d60028cd31a4a38846e78bed17e22fcc107958903ea3872115d1e72179086603f8ff900b637445fa8bf919aa349c7168285041e08641008bfb03e9086622a8d27057611bc3478e290b221cfc118938f05c2459c6b0805124664e4470b420f8132029c8704201884e1d2c0af852d0b8e1814a5d92eb1dae280a0fad3a108ee198a0f1c4550b22057c296838f24921cec90f40ef93d21834975843f02b63fda03fc77f00fd02a60028e1880ff01fc02d81d5015203bc66b80051c32174c8e881fd1ba60ad47a98e3281df02a486c807f01de11ccade8f3b233e06e62e78ca681df01fc34c807f0152436479d846c815301fc02d80a919ae34a40dc80ef1c661a049b4820f1c7103be6948e370576001470c95891ba603bc71894a902e64adc6b141b99c6e2ff4600805b013206860539014815301fc002805b0152324c669846319be0aec0d081b90d02109c670857d236a2174431885b088221bc4548e9319b24544238816525d6176433d843b1f8204e49bf80ec8373016c03f80a91926068466f868f03ea15dc66c858f094a2c5452b41a199be0aec231800519a63374345842702fe336423892eb0aee17640dc847e82ff118c91784e30d82216a077c05d08e214fc0ea86411dba0a6446280f5216a197412c40a9a33e01fa049c289014e024a040c03d213a020a03fc77f00b601fc3b3868f1c4a335407790d91c4e02049b480a881df33540448e2517f22fd402d807f0ece1a3c69380ef1c5a11bc15d93691ba20a149b290e1045a1f143de88131d263a3c17284bd1d560f7c213817f001200343f08d6101da41f441784e929e20dca040ce2b051202020ccc20121b505fe53c8309046605fc2248a4325d5) (q (ReplayFast.packedGroup 6 0x640508dfb025e16ec00c83970032069c0508dfb025e000c70081a708e600640508dfb025e005c6fe92d31b2644346ab84fb0cb5005e00c80a1272237ea001ce030c62191c23091c310b6214c0018dfd0c4a0e6470280170d160cd425681e51b263e4c9f58d5683cb29f42c888f928be355a001d1c310be1edc42e8f111b8a11845078d93020e000c03983b70fae364c7c982f3037d069e00c8e032b1e347a09ac1d713160a5410d92cc825f00640508dfb025e380422a8397034e11cc7018461198a00c49c881350c4a10c478d8c1125e60a0c1959332826b2f94331412f8032380c2308cc5014237ec09a91c31b8a21747f2901d17ca2f6420d83d1025e364a0d3c0191a3e0e346624019834e167c00c8c4b014231c40d38c79200e31542c292a710ca1fe462a817b093d07560028c6c834f006405081a718e106b622a8adf116215842b88c5103ee31ea0d3cc79187a069ca688c54834f2d941c483a518a1064e2c28c5482f7059c5e3415787120f4208cc17309de15ac231808b2462512c987885a818715ac8fd40218b0a2b7a00cc0210b3e00840508019018603c60028d24818702a400280c31c3e41a436481010066001492590ff056a357c0ab82408033008405080c300c203c408c8d2f055641a40828d110b0a006402085b702f500661558d17074634b4341819302ae16dc79880191daa3a1c3a592f503e64e4c2a7942e832741a4688817b9a1644349c88d2a8233401c01984630232041c3d9816702ca05ec0ab87071da905ee6b493910cad04666d28da705564884082950b056a4e44496878b0cad03c66948e3524420ad4191892c81870f4c0618d3108c204148038d112386000c42e885f1e221f5c3db807301e216ec68b40f1876e06fc1ac813b00364c1c68540c3808a401ca8d91d91b4d00860508bd9034e04640bd80c30326001471091c310ba3f9480e81390062118491e8283085a008470f87b11c3a3884a6281e51c36388c3798751149e03c45294021800a388402480210d91064e0c980051f55064e0c9846108fa21747f2901d29622d320c9d4c508620752061c11902f600140d680c31c42534436440c3823205ec0d681931b4e53641108e3f214a030a110c1070b0a05940c887f51ad5064e0bd8193000a0d8c23981f58d060b0a0c9c11902f606b40c9803103ea369471e82cf296235a20fac2cb009236849189303026a0e641418d891b52095ca6d4193800a0d8c01882cb29b206540c98191049e0a3ca6d81f51b4a35a4725813d044107d62308031009236a42c18b4d24f506b600288a70042387c84581ac80430014a628e1b085648c4476885b004207220bdc005114e386208cccd719be05ec65b806d0092334c66e845503ea046466c857309060e6467081ff8e7e1a1418f411988aa11cc27a858108a6087c2d28ff5196e3d642188119020e44420faccdf02f632dc0248cdd00da0f1c66941d5a016304493a8331065e42fa0d6c68307f60aa40af94730e960984283417b8596229c9d6817b19a5069e05083af034e07540d681ff00624a8c0ea84610062367c0fa8d8923864b64463885d10b608941418fe51d26407450f8139056a3b7480782ff05f6111422883650d11075601881d4835b0ebc0d681ffa9a234420d6c3af006206b4951868315c6367a0edc11f269d06b602284610bea00c40d6934308c200c498091c317a2216c42f8bc1177a0b620d6cfcf1b49069e1d781a7035a34c40ff81872442217415a8fe51f360e1c80e41ad88c2069c5ec80a107a60ebc0188431035a0e3469691c3247a21741418fe5203a04e40f28d330de6076c68b845d149d076e8e188630f5608d42a68602835b076c8e1885d1fca40740d68d17174a04bc1c841ada386216c749803108c248f414192d9044a287c15a83fb035a2d0c17e422d9fa64df47cc41db83be04d40ed41a797b202841e983af071e305c69881a71c921a0c22a80051c420f541c28e4c834f118c60d85f500620e7c0d38e3f048e08b491841a788c600c42c6815f07f6525c0d38378871f0f4c991838e87ab4e4426b438987f60e221c7c3d3075e0e3c5d28d2f026a470c68b885d1fca04bc80e83918282342a1c7c3af072215841c7439188c20e421e9cd292b1e38da1e6cf5909050ebe1d78c92878f1a0c9c882930c82135c1e2c41519c10ebeac78cde8753118493d4339a9920ce21d2c66523850e8e8bd9282873f235c93c87c087230fec0d6438f820a440a1c6c03109890e26147823a819b1bb406643858e7e0c7a0d3c7c10f6e1ef47498045034e404a1c1d08f263a1d041d5437b8a5e280c29f8fc486f30f4480e41b3836636442b88d8e86db15ac79e40a181420db4632430d827e0c321b9c399265d0db6050836d06e60f349a58d928007000c0048fce86e702848cf8cc486db02841b64307860e120a1b8c3ff0e620eaa195c21f1d820caa1b3d3c71ab90d0e2678a6c867f10bc25543139d260c4a199c873162d04a60b98128862705c41898232865b00e4145912b0d2d08ae0a883fb051e0df417083a50daa08aa192c37d0c820c2453c827f08920c9c011902284571d34322822a863f1904a7d43138ce648d2134cefd04d10c46917886310b622a44298339095a09a2186c67d02d20922183c8990c9d0b860a893e8858b0c94392903285230b2c1478f0684e7) (ReplayFast.packedGroup 6 0x1bc008807301463b4c625939118e6000c05982d718f20aec320829f218205843a5849f06ba436c2778173017e0dbc83740b3800631e415d8641053e105463d85710332127a051c07300de00449c8800305ae312c63c8c730c6631540518c5b053214b42e482572705028e0018c79187a18cc62a8039050a06b2039c06f002201cc0518003189631e46388c7305762ba424f40a388b2312c63884630c824d642e78c5080e7004461e919f18e101be0088c7700de00445b58073016631cc23992d30cb6315427d935d18a101ce0088b6b00de3b4c0598c7318f211649698c5506e631ec62d800305ae04b41358c7504620702037c01116d631dc23993dd00060b5c61e806f233e31c412392a10a1501be0018c7908c230f462d8afb0aee31c49c8856b18e5008e10a8163139d0076a0284828023000c00e80111a5e01143344011803a39248e180030046007472182391c92217c00887b72512222c0394023814601bc020806303ae00b414b807f004603be2db946e80ff018c2399275084a184c3038f4a8047000c00e8e491c6a008c00e8e3525124d2c6d2406f803a028c001829b1f2601fc92d85bf1b4a37646b48277045e01bc71e407f9c6a37641178e49004601be944928b1b49008e71e8011245d00760518b6b00de3b4c21a80230006539c14f8641006601fc10e8f93213a0074496827f056a0dbc3e48d291a560944685922f09c61ce203fc00308b219049ac80ee80473b4c00182d7053e008c22c864100fe0584313874b0a5a0d7430286170b8e17041bf842308260dea03fc003006601fc10e822f1f2603bc001421d9a2e374c6ea8ddb0aca14c20fbcd17260a376a03fc00305ae0a7c01184590c8211c403f865b0a7e13f477d85a90a0a19b2077c0ef1a52215471b40efa5b234c468584610b9d01be051829f00062dac16b93dd08e62b3432d806f048248ec155406f81462dac769806f00060b5c0598ed308e6196c7c9821d01dd0706218859513ee2bb2037c0b325a611640e0806f03c74a2c6cf406f853e1164239865b25a602cc00181c11e76138416b847d10ba217c3db8f9301de04b401989ed07ee01bc003800d14ba185c3028c108383000c1178dd51bb636241b9812d1bb902ce00182d70565028e0598cdd0006028c72193091a5e00c47248461238616e442e8dd91fca02442c091d1043e4a6c5a2401181320b5c00840b3814602cc00181c119be336c0e5c239006621520e0c003008a4c245b68e448167028c0e08c9308e6018c059816503ee072c66c8cd704d212b446941cb8006336c11c8cdf08c214cc9c8858123a2335c2ec82b52386501c42e886310be21bc40988a90f561edc173867f0cf617fc3008073077210ec31c87710eae235443f92bb09aa132a0e0c0030382072c69881f703c638da0e5c1c11e7600c400182d7039607dc8e185b910ba345c57184891fca1a3c0488259169907de218824e839719040fb8d2d1a5234ac11c846903964a6c68b41f79e7611cc03180b323a2059415a91f703c638c47198dd3238608e48ac92b710ba3d7c1b78d630fca00249bb41e3a3a20ad48fb847300c602cc0b28f3b006246dc463812702fa078c8ac836f03ee407493d87bd0aca3a3c81b8d6483ef11cc03182cd0165078ea738dd51aa2138c24d41c180064e4423881c11a62391471b8063251207dc05982391b4e35ac0b2814b095d07069c88031000611840e08d2d1a5208e42dc81e3256e072a0e0c46100064a240fb91c3260221740938fe5236e1a8c04841b3a38621747f288508147000c0e080a308c628343e58e931fca216c0d982fb08fd06ce66e803101220bb451140a396d60c7c17982d7014a098414e864105fe14b4571848908aa1d2c20a85c90c2e18140668423247612b40518e3f1ad60b6472640a3857614c48fb8561014606ca18fd39105ff4c1417ed5a91c6d0bce66c8cdf008a3aac749885b245e335c3e687b70c82417caa48cbd0ae20a641e241c18382000c7248cdd00621184697809905ae470c42e8fe505e6004671e839900210bce0488d2f05e638d49fc8b4485e746dca9087931b49070600181c11a62324c01891c3260221741428fe51a2e024495b83908383070414e800327ba11cc33182f319ae336466f85650906217c1cc87b719c22b6c2e4852719790bce9ee84730cc6070400180311e760bcc23e885d1fca024417f82851ba6466ca908353024d070600193910382335c66f91c310ba217c3f287b71f6a08bc65e86e922b107069c881c100624e4423e885d1fca024417e82ffa56e03b217ec003006248f414284c285f70b5c04c8e3d0ae20042179cf3b2479070623081c085b313bc1ca42c3902a5062134c269245d0ace9ee82b308b211c407080ef0cb62b3427e8efb055742342c04023853e008a130c29d0045095e12c89fe849f4f742398c1100cf0a742968663159a4232011c6410046019c13f90ed2665092e320959c848311cc9ee84550c820a7c12042478c820a6433190c08483430433685a90da10886270953881df190414e847327ba1164077865b0e5a19b42d483350e2e1244282421b856a501a0fbc191119507960af82a90e964f847b08b352659069e15483830e821a141f99284825f059412540a186265572032c68322421cfc0324019884a182c20f401788aa07fa001c01918ca))))) (q (q (q (ReplayFast.packedGroup 6 0x11c40038c7901e62d7c5b180110006047c62584830576218c42d881311523a4c1088b530b2e3aac8a88c3d0e9e17640218165084a3df47bf807f18f6163462d8c55050e4e3208fc00718f211840088003254e21744318f11102622a408f8c3d23a20a2457d9213056a44b4059c6bf0165047e0038003002203cc944811f050e16ec62d411f800e31e400892a710ba3c4400194190e420b5c62a84570c8e058414d91630d1a044c0818a9481e7001c6388577000e31c40798c4b08c611fc431885b102622a463c8e9308c6001c5af8b630022000c10886c1187a13a424f40f3800e31c40798011000e31e43188c7309c611cc031800305ae191c46588a502ca1d440d4868b066a12b413440f3800e31c49448003000e315400880f3187a0a2435d846118f103ce0038c79000e31545b18011254e217442d87e5013e127a077c003057600443de8fe51d261b048a884e1025d02ce001800500220a2417194530bee0efa04fc13f013d029e918886310b622a4051ce930a81027e2308631011a0c2c1248169205101ce4679320808f0d0c0d4401d834a06a2005c50d2831001e0088647000e000c16b868b2829001e03980070b76027c00e800b03f200446948d312462138c42d91c923b1002e00182d31a55001e00e809f0006085c0fb8035045e028c96c8003045e00d4008828717462e7c698856b24624b5c7b794070ec2217442d85af0b6a0ed415b800b000e003402391c90ff607b408f84eb2345028e0018d2b156a38fa03fc041052e075c077401d813e001400e807f1c3616ec0088003000a48c442d856b1b9e14943b086c9001a29f40e4407f813e01fc239809f1e76007422b8011014e028c92d8f8523a20ce413a832708a5028e04f8f3b000611f442f87b70a4e027c79d8003002211f442f885710b6214c053801d08ae0b5c3238dd51b1215ac0d281a91bba0cd425684d927d6125c12991a50f224fba00ec005003a028c71081871c31028e00e809f00ff018c02081d70ade01fa00ec09f00060014008801d1c3638846e78e190ad648c427187612392216a00ec003013e3cec00880a7016629f48e882b5014638c46e9856b050e08bc00e40b3800603cc11781e31f26066a053c0030022376c143822f014d028e465816500220c442ac409f80e6027c22b925f0366027c27a80a308e2115c229862f0166057478e8721000600440fb8287006a08bc32992d90aba531c69840b38166563c0018199045e345a0d9c09f0146018c0d98041052e075c03f80ef81de00b20d9c0a32512027c05984612512000c23e885f10ca1edc3fc93f902c20a6c0898fb5045e36242c280031b123544083928b02760b7c546409f838206cc04f41f9808a000c5b682fc813f010400182d7052e075c8238543013e111487785d4838306cc0018011038207dc2308287006a08bc8c68d29173e2e8c2bb953125ae501c7b7876110ba216c2da85af056e0ae4005804723921fec0f684e709ca468a0fbc1f7000507060018d31093238da0d9c0a303660104051806303ae01fc7c9854683674a240318003002202cc0798287045e078caa8819b10c60f040ce419baaa2216c001822f00223d5c94587611a9213a48e440f388c2004431880031ba636245e48bcd0aee3e4c079825281671b8c00140a3814602cc00140a380e6000c00280a3141e0d142dd85248147001470c80a31c41061e9608461002218c40028bf117da0d143d38f931abe03ce046830c8147000c051934b25821b22039c011000600140398cd307363882039c00300e603cc649804516da337a079c011000601cc1cd90171fca21740c3407380e6337c0398003002203cc80b8fe510ba3e0c6d340f38022000c14480f31e76231a079c0730022000c8e88289202e1f1440982b505ca3f9442e88c709061cf444a87791c9a15dc19d8e3680e7018c2398003002201cc465833902ca03cc1cd81c1033633641888cd71e464c1a039c01100e606cc0e08cd928ca329c04684ef246215aca25885f001a28920f8c3bb0bc907060d98b7d0022018c239800506c601cc8e882b52996176421284bb097252e41688134836700441cd800280e700140398e210006004437881b3038232f40fc8d16838300d41178fe125b2324a0d9c0731bb601cc66f8003035b499c8fb4199a5163442039c01100061bc400280732606334a039c01100061bc40cc8073045e46349818c928333004400186f103324c0c65e4199800600443788198834b11841cc8fee8333000c1178461014f086c8e84073997a345c5e68bc900df029c80b4011800a00446368011000a387c037801100e63b4c00180051c3a08e416b826b0e9101ce03780730022000c00281991da6373a0ccc005045e190414f84151c46496c364810124ee4cba037c00500223884037800308c200140088cd31c3a11f498485b910ba34946e78fe5041a4072037c00300e600140088cd300de06946e74073800a004471080731da601cc00880030332001470d92d30d9244342784199800a3864051c0051b9e149455a85770d9234940f8876080e7000c00280111c42334c70c8461006246dc36480731b9e02cc0518e1b0aca49ec0a294651abd02ce0028e21260a3492051c011000a334c0028e2108c2386401891b70d9200c40d94073800a3884037c461050a231a008c01118ee) (ReplayFast.packedGroup 6 0x3a4c00180791926026c65b8171246a0ad4147904d194e046466f409b869a48c442d8e9310ba1f94788800300f2324c5c083890136329c1b784ef0251026e14783fb107a1c84a578cde80fb006403e80a9013610a426f800325c202a60cc8dfd1bee14d4701409b8cea000a03ec003198a334c66c802f80f2559c64940198032057404d800300b61fa408a8577005e015c23a809f000a0d8c054803d0a92454c8a18f771abe017c0b2813f04ca01f479380f71d6902a6002836308ea000c02b8cd3084e2ddc66f8c11097212ec95385d90bd2179c43188a928a60ad409a819d2a6e047c653409f800632dc2a486c8805f000c02d857702f600bc07380a900ba11c421384210bb206e432492a710ba1f9442d8ba31f26027c68541b988c64f1c23f88631152165c36f40e780061b24688805d08e2109c23184211b4e11fc2ec80e6805f000c5bd8c930d320ddc23186f108fe00bc66f417b8006016c6c98cc51a3e4f1c20c41158006016c66b8dfb1ea2001470c805d08e2109c2a484211c6e34a42ec92a701cf4e7c2cb40a9800a0bd4692409b813600640ae811508ea070400283630006015c02d80a90aee1fa424188650ff206e48a98f7700be059407380f7036204e40bd41b98152000c02d8577000a0d8c3f483330c6d04560ae8019013607040dc800300b602a429981d51f2615dc08a83331a150456001805b055a15dc24188650ff221743eb803f033e075c46285e10176045425289ed0942040c7db81b71526000416d91c683ab00140ef8c9308c64e1c42e885b10be1f5c749885702da03ba0e0c0a90006016c65b86c908e207048a18f771a920594a2a8b168383000c02d8d1108c63e4c2e78d488373000c02d80a91b2633140dc8d1f08ea450c7bb8d5702ca13a41f68b168373000c02d8d93278e355c0aa817b855a278a054c00300b6335c6cf8f83000a219470c87f908e202a48a18f7703d2358a054c00300b6367c6948f9302f5026e00c815d013602a20ccc0051c39026e0cc84a5000615dc01e811b0536026c09c81b88333000c02d8dd31bf62bf41438f512a6a38da054c0030032016c0ae8cc5196e0d3466b86f10afe54d466f401980320664054419fa78e00146af41998c2a000a054c019033e02a4001803d106e00146e781b30d921cd40cc8d5e8153000c00c803d033e20dc0ae80a8833f00640ae811b033e06cc2bb8003054e1cd425289ed0373120c42e886f0942286c28f864d14b106ce9708002833f000c01e80791a52118c23e88650ff24b1c39a8d9f02f705ec6b141998076047a00cc19902ba067c001800519a6337c03c8c930c6211c421392eb0bb2118c66b8577254e218c454867b056a32dc9e38ca70a0221943fc855b0031067e00180050332057466b80791926118c65b853326c6217442d885f0fae3a4c42b816d033e077c077ccd70aee32dc58a855b0206042407780d924fa4c5c2438869096d067e1a6811b094a2c5452c419b84aa0feca5983ef04dd06660ae819399ae000c03c8c9308c6525c0dc415d82d205720c3c003007a16dc0bd8d5682d31b74001415d99be05a434c81870006057465b8cc51f06216c74988c50326324c9fc946f0671064e8a8816502ce1dd20c3c16902ba1a640c38cdf08e2000c21392eb0bb205747ac8cb7198a120c431886511521fe42cb945319260ad49fc8ff503d2329a0c3cf5919be33141a686f12a6905a6001867519be05a40c38698831f0cf41a082090ba24234103418788e205740c3800302ba01e47ac92a710ca1fe442f885710c61eac42e8f11192632dc02e810302f6329ca728cdb08e218c43278721031e3384379860309ba17f20c7c1590542518a0b4ccdf02ba05a434c8471030f000c21392eb0bb201e47ac8cb719264a9c431886511521fe4a2982b5051e060e826817b194d05a600180791042057434c805d08e214fc31887e91eb232dc649834d254e54d442d886505060c1c74987f90e4205ec653815900f64c1c1be80c929ea3ecc36d83ac82bb05a4001805b05ae1c440ae416980063fe434c415d8006016c02e84710a7e16341fd8f6102be04340e6818b1d2223745dd41578b1a464a097c3fb010f0fbc5dd8086823f1284081819f162d03ce0ab927a81df128421c407b82b201ea059d2ef0b564b5a053c46107b2128421d80db01ae4dec33d8677069e0d5a03fc2930d0a063c8c385ab044a50ea005c0390516002c04b40438bc25232020c3fb051e0b82017d2ed0a1d006680287128023174486e908c800f43c49534003800e07540038011000631e4230802f18e600640538c4a803311cc0318007005e31cc63c801101e6000c16b8647034a31ec0d4868b0032010462a8591008630f42b5800718f2118400885f90005010e2398f8503060c9c25f848d23a5010601780110006001c6398c7908c218c42b9935510ba218c78888131152010461e91d105122bec90982b501664842020c007005e31cc2b9806308e60044323800305ae31e40d281a90d160064256846126aa216c42993eb093d00be0038c7908c203cc001801108e2010c2b0807f189603bc08f8041187a17ec44b91c5252e08942d58c5b005e3d32020c0070006004422b815d16ae1c840978283050e2acc0208c5a825f001c625800316be0b0c008411f800e064c021407f8086001c94481928087)) (q (ReplayFast.packedGroup 6 0x1c005800305ae016c6d28019278e1c7200cc00702d238d2005c0070006380403481310016369400c93c70945006600380031c0201848a5400b800e06cc70040078032001ca9f800305ae016c6d38289006e4c02003c0030032002c03c805b1b2616140038e028017000c005801d1a3e014402e94bd0042407a028c01d000a0102005c01d00061cac00c800b238a3f9442e805100f216149538e0280a316149538d308083000c1218d248017007400187110016011c02d804100f2109c5d2807c808f000c6c980791a21010600c801d00061cac02d807924aa34b4698800300b601e414584610c6244b4196855d10c61204aa892311a6634a4695840502ae0e42005c019003a000c364805b00f234c4001805b00f2349439584791a5a000c02d863100f23494204828b0112011ca51944b10ba216c7f28f112832002c3908d2900a234aca2f80411a1501462c685110739011e001805b04c601e42c18d33051e1a1a00ec01907f20072017c2bb22a206ac172401d8006006400e805b2bba364a010c00304aa00fc14681d7118a08b4072802e803b000c010801d297a011c00c8051183a0232028c0510006008412a803f00b2028c6d0828d045a0464321929b1a91028e00c800300420954051812b2031028e001802104aa00fc14180a30d4208b2051c021003a021e001805d010d0146001801d00ba0064238853f00a202362318da708fa21747f2919f277e38dc1c48d6a810f066c80f40598006008412a803f003a017414692ef22ca08b2028c021000602cc00e800300ba11c429f802104aa00fc141818f0006008412a803f003a2314116802f8d5a190c94d80ca8043000c017805b0032364c6e2957500720082017c019005e014423180590f8e471202ccdd50ad60162028c02f00320a2c6ea846300a236240b8830126a901460288d510232376a028cbcf0712130a023d5dd003100be01795a3003100be00c828b005e57746c4402f88c6525c6a887c7277d00761cb801d005e000c3888019000a386cad18019000a2fcc0018255007e0a0c2f0898b25de075c7cc936f0db200dc801802d017601442e180470d661b2406482cf1abd01467cc86d9045a190c13d929b056a357c1e8921c805f000c00e8711005e00640028bf30006095401f8463014a0a3497781d70b96170c02386c90bc2262c9b790030d6600b401b8147019251bc063927b032e0d1c2b08f2521b9011e0028bf3000617cc03e402f8006095401f8019051a08b4321802f0d92118c9e8836f00064bbc146803f04aa3e6436c827b056a178c002929b1abd00be00192ef051a00fc12a8f990db208b4321827b05921a842149030803b00640028dcf00720a2ca4d4019803a00640178297008e11147e5800304ba3e041c59046808f574400140198032011c017801d00a2021c046800300b6028c00280f10d620014073935510b60a1c22f800300b618c407f854905363e4c47281c881ff34a47c986570cfa342a051c0a30005023604380510032011c001805b005e00742ef8dfd1a3e37ec70180030a9237dc20484e32896023420c40f18006345c2a48dce81cf000c69585491c35028e36485491a210146028802f008e021c05180e70c663e4c71b93c71ad5039e051935510b6550c00680e71f260d9c70a40e78c620c4ca0b8f931ab5028e001805b0136369c0bf8d9e8137000c02d8d92810f000c36e802e80a30064023802f08c6000c02d8dd5180a37f46d082871c7e0aec0b48e3107d2143c8bf4047808e00bc00e8003007a20dc03c80f0808f00bc00e8019000601e401e883706ea021c0d986c92a8615cc006805108fe011c42d92c50391021e001803d106e1072017c01d0032000c66c845f005e32dc2b98087198a4d54002886310b6334c4548853084e337c31880a3192649d460881a5095a176467093eb0cf6329c15a86291fea335c0c684fb02b20df43a18fbf088a1a4a043c02f196e15cc0018079192605c466f8631254e550c42d800d1d260c4ca2f923519ae329c15a948280fb0fec1318086805f00bc03e8cd2805f000c017805a80fb000c02d826316fa2e04213812e808f000c03c86c91a4a386439a819e803b006403e801d00060b5c02d816913ee1a2c023401d80fa026c16b800519a6006466c868b003a337a04dc00300fa0b5c02d8cb700323364649863319bd01f600c800300fa026c0b480e700b6177c6fe8dfb0b2a03fc15688f711f227ec50e8139021503fe6ff811b1b8a16cc53440e782d2000c02e8079042e06cc4fb859511ee23e407390730546407c09c8a1d01ee11ec43287f901fe0454085c10b2769045600180791b4217ac69540ff9a5238c48838d9e81cf165400189f700f2085c08d8a6915fa570c92a85a308fe217442d87d71d26567c87d40a98aee15ac718409b800600646628cd900f2324c045809b19ae02a415084a5162a286c1d088f10c964ed2054c09b0032336466d856b02360d34054859514d102a666c8cd709c648c442e8f110006331403c8c93011615ac5bd8b7f03460fec66f86312192512ca5780ff081a102c162897c8137006466c923110ca1fe442d8e930006331403c8c93013602a465b8171246a0ad415081828153000c12a801919b248c442d8e9300f2324c0af83fb02de522c15a92350d1205942c881cc8137006466c923110b6) (q (ReplayFast.packedGroup 6 0x30840b28d6d005e3fca050c0071c824efc9d88d65092e07ca028c00508520142040c0070006016c00582a504aa00849b4800508c6191c5b5807f180638647198e3900ba11c401b901f08ba03dc9d285830de6218c42f927b14221eac42b8add09ba04cc2d585fc803b000c05080070006002c9b482a504aa3b4c0408509196e336c0108b152aa20074670885f00ba215c348901e8103000c04080a180b6002c0038ed3196d02669c8859881030164003800b054a000c9b4845d0102017480f91fd196e336c66b8ce10032084c3798cd9038607143a8838315110206003800b054a000c8fe8255000a1b24672802103b211746738e1d0852116a03fd3a1000d0166001800b000e0954182402f862e5382010c685230d00766708cd30b0656d2005c02f003a002c0108007000638dc66f93c7007a00a60148d6a805f008400e800700061e3466f401d80b201fc00e800b08c6020401c802f236e37ea040c05900fe00740058dd31b8a0aec20b405980fe007400580590102026431985f08133016400e8083001502062318dfb014237f202cc00b003a01fc040809900b2001c238865b09c2000c01e90e90272190422c935900163e0c42e885b10de3a4c8a881671f82358a02cc00b00fe118c66b93c722fe329c42d85011d26016204cc005000e000c70c8cd307c6067a040c005000e37ec6628df7278e11641118d56805f0d6c87082850f8a1ef44098e93005d01fe005808100fe161401c801d0016118c003864715f6023693d813d098d020600e800b01021614003808309060a7c00381a3014a0f3c32b808790b6219474987f922a2061a041c1a3198a0f341e48cd881030064002800700061e34669407f803a002c00280071b9e371431993911ba9016600380590f1d0076005801d000e000c8fe95dd19bd007600e8021abba002a00ec0070016000c8fe801d0d061a6403f802119c24e441b0407f8016068c7ac85f50d32118c00386470006335c23f885d10b6217c432886f0626215c3fc8cd908e22ddc58a855b095a009628f93750206139c0db802509b50076001800723fa068c66d801d19c20f3403f86f310be335c42b810880ff000c00391fd003a33840d1807f0b32037466c407f80321a6200ec003000e47f4342802107c1002e00e86c90016001c6c4808100fe364c1ad8f570ad64e446d0407f80fe367c003868308c60a4c01c8bc30c8e2dac2bb808324f6352409c80de810300740058d8908c6369c6d195891b2601fc6cf80811b5206f48f24081803a002c6c480071b4e368cac48d9300fe367c23182930c8200e42bb808324f6352409c91eb06d501fe00384631b4e1904364845503fe4e446d48da10ae211fc42d8e9310a601ec8fd8d48803b0074003800300c353e402d405982ca077491a4021802e001a00ec00b003a0084003800508c638dc7108ddb00724a640418283064a35aa010d22510ba3f94001805b000e376c01c929901220a0c09c83fb27421d2c9c181a7070614b40748e4c803b002c00e802108c602a402c859300c200e456f927b050604e42c980a90006016c002800715ba0fec1c181d114e63b147e883251c4501866ea8dd71bba1d44109866f14e50166054806100720162030c00300b61014003846324f604e40d340599ba627746ea402188c6008402c803924f61c8c00340598006016c003856103c9008600384550006016c6ea8dd70ad648c4431885b10be21ac4298857004237743a886f323f61df43c08d510e420f6c27d8153271e14bc24b934727622a2407b9259038d00863428658803b002c010801d08c6016423192e7007238e42c18827075101666e9805923c90076001805b000e1a14202858f293e007202cc5771ba500860058463000e00849c88003000a10a45038051949e38743798e228043163400384f50006016c3428405116e00dc56a9186803b001c001805b0526191c5b5818480170084005801d00a205a400380031b4e367c6d08d9305760f8c5748d4880a3002c00e8cb68043002c00e8003000e47f465b401d8006001c02d94f90006001c02d91fd19be008466b955110b6214c66c836d003a118c149805119c247ec1928ca680a3001c001805b23fa336466b8405034e04e458a80808043000c003805b23fa337c001800700b647f466c923110b6214c001800700b647f466c856b08aa07fc67091fb0dc10076001800700b647f466f8003000e016c8fe801d0116334c66b83c319b1007600380a508ee000c02d91fd0c8e2dac5c08cd319b207d4001800700b647f466f845519b6277c42588490f5621f4285807f09f633840618ca680170084005801d08e2000c2318007196e367c01e920321d2196c42e813909c221bc7e040218032002a00ec0190006001c02d91fd032500669c8800680171b24001800700b647f434c4007800e002c66e801900060b5c02d89f28033000c00380191b4a01a40989387000e00646d2800b21e2337200cc0071c02000c0028e1f00ba305400c80871d39006600380191c6a002c8cf8cdc8033001c6ec80070016337401c8e01000601a40988463182a006471e856b01e50066003800b19ba380404c858d14da160c725840502ae0f4440c400b800e002c00182d700b636940028e1f0132007469788cb1f06059442e87e5003214242c491431ad227b421b85ce803b) (ReplayFast.packedGroup 6 0x464341418002382a09ac0011ae904ce0008db8826300046b0412f80023432095c0011aed04a60008d78824f00046a9411f800235ca08dc0011ae104660008d7a822b0004629410b800235ba084c0011ab103fe0008c8281ef000473240f5800236ca079c0011cdd03c60008e5681df000472840e7800231f2072c0011bbd03860008e5281bf000467140cb8002393a061c0011c0d02ce0008e588157000463f40a98002315a053c00118cd028e0008b66814300046e8409f8002378a04dc0011b8d02660008de8811b000462e408780023782041c001197d02060008de680ff0004675406780022e22030c0011a2501660008d3a80ab000462640538002325a028c18b1776511a026cab518e9011e025933e808309ac218868b15dd00be0008cc700b6072c61f402980023892012c0011b3900768038019800237e2005c0011ff231ba004c00118ae3a9c6c5400780023352002c0011c5d000e70b8001800e00240008003000a38dc2c280372436040c08f84e12ad21c646b54005803a001c00480051c42002c71f800308e64d741d9400b800e195400e40038032000c16b805b0012369a000c0050012000400580030d62337a00ec00900510066004800b000634c403c8e0280130064004801d0106200a00ec0190006007403c805b00121184000800b000e367c023857715f6188200cc025005e15cc00e8009000a0d8c00080070c8e2dac001864126d2006401c82cf008211cc1b9850b09f648ec28a8d6c8083000c00e80790012118457d8df68033001400e80010006373c213847300323042017c025003a001c01786550006007403c800908c237f42c28afa805f00740008007000619549b48dd4804b000c00e807900b6002423080010016001c3238b6b008e0bbc36489e508e6190432a93690a1636846c4923b15f61454276401d8012009400e8007000600049b48461001634a4a1a8d16804b001c001800100160184688401d803a00940048007000600049b4800b1a2e00e41678446804b0074299800708aa000400580031a22016c34181ff06c234ca00ec0050016001c69593911a4900260018007213e00740048001000601e402d809f0106118466b917f000a217442f886519a621bc42b87f908e62ddc2568cd7000217d40038647162a156c012401d8006001c84f8009000a334c23980011702198c003400988c2002c0038003192647f402d8d110b0a05a4694917f10ba1f9400484610016000c00391fd00b634448bf885d10de00040028d2508b200f45d2864716d611c40708b7709723bec874865b049604e41104001800600bc03c805b003a0004a9f8da6805f0004014c00b1a61007600080070006427c66f4019800a0d8c03380068013000c00391fd00b6002c1f18d0b0cae41b2000c00129a20022000c0090006000416b805b08c2187a004c003000e427c00082d70012000c02d8cd7079a2174437801919b2156c58a905a8033002c649800322861bda004c003000e427c00082d700120014001805b08c2002c0038c9317023d641e68cd300ae216c23988530caa142c66c84fb194e019ca0d40098006016c003909f196d000600480010016000c0348585003a00640f0802f1da6001a00ccdfb08c20064a1a8cc4803b00240008585000e115400e8029005f200c6624029800e000c15895d0803b1614230800b000e191c001872b0032331401c808c8033001c84f80028013000c00391fd00f20004230800b0836324a000c09b000601e4230800b1a220004694955110ba21bc0018079001634a400391fd1926002c00385cf07b2342c27083088003001c22a85090002000c03c800b23fa324c3238069001212cc0ff939102be1d2c296931d028234cc75f89f080130a4c0034001800601e40058d2d000e47f46498ba30082177429a8d2b00fe34a4aa8885d10c6216c43787d71152210c7f5800100120154029814d014d002e003800300164da400e800300520b5c02d80191b4d00a6014801dabba0072014c0030052017400c801d0016118c6d38e031c8a4f0402c8ef31c9a467c10984811c6e163442d802f1c7d00a600c8466803b013400e8051000e002c00c8003007e118c04c8f8310b63a4c05681670051014600c800305ae016c6d3404d8032001c001801d23fa380a00eccdf00330074aee8019010201440264083834615fc7a84051800e002c8758051000600fc05291591dba075c1c580f504050136028801d000a068c00581df08c6331404183cd0a66217442f8b6d0fae215c02680ee8033020400c89e7000500660438051003a006404140878102014400e80050006002c01f86990b6e3e0c6af8167010d02060058299000d014602894d100390146001800723fa007434c800b2086068c23183cd10ba216c3eb8e93015602b4000800902e2336400c8fb719ad007604c8051003a02046c981270d850206001800b000e4da404040998016410c003408180a2368c001800b0d920174003901f00b23b146d482130132166a028c01d25d2001c001805b00160a9412a802126d202040288e331c7211740ba4051800e000c02d800b054a0954010936908ba014402e901f01ee470c42e885b10be3f9442b802f014238ea017ce930006016c005800726d20a9412a802108ba11540b783fb02be1d2c1c182b5107a0f9ca5490db0d52)))) (q (q (ReplayFast.packedGroup 6 0x5a401f825500850046006801127a6001a00dc315023d0046017801100360062017c0110043016c0c64011801a00447698006802300340d180a505e20002004c009034602940da808f031a0034000904308de0042004c1a3014a06d40478001001a0024014817500b60a9412a806500421174002874b07f6057c98e83e6801b00bc006818d014a068c04781b50012060c10780359f2604c2017c77f001b003416b805b030a001c0c3818b00de0632006c6ab034602940008009030600640038169001a06341fd82a11d1a04c40a8823b006900360d180a5030a18c400381690012060c000846f007e09540b782a1056a00340988041008e4a6a006c1730c564334006905880372ad40504009805e002400d818d008a02940d1808f036a01fcab0813080ff063418a87db0f723fec0c6401b803602940d18009011e06d4017818d208a1f2c3eb949700fd006e017818d003200240ad80a50346023c0da850908de022c9638185003618c4252936d094204c4274831502861f5448e88228013001c0178009030e062c0c6904500621f2c0498fe5030a4e848ee802880131aac0d180a5000e0004017800903460294003802f0002063401885f50316061c0ef82bd05da0242017c0a503461dfc0174027a56e009a051c40908c9021e3b380dc810b00cc8c4407daa8207d203ac5ad0abd017613c80ea801300243df818c808f190c1164009803206340bf80290b1a13d4018804502d211bc082804700223fec0048003056a1ed40b284711fca155c80784b90c864a540fd402f805e0b5c02d402f80022dcc017805b02d2010612e803f03ae178403e936f03364122017c00116e600fc02d8169005e0174020402f80b609540b484291f4200bc0424041a03e2574017c10d007e075c017816f0bc20fec150825503ae2eec32f8255058e0b24a468e910802073c95c858f0d1100d694d837d04561144321823d06e100460828bc480173a4c74780af03a60492000c0250002001c005805b006e00448ef89dd0f7a1f0474987d9006a021c4ee91df0f7a3a4c3e087d90082128402d80a7050a0a742528a1a808312849bd805b00ea0104043d045062a0504a4b81088083029c0518092806b026c822808c8023021c0d28ab50155002e16b8b73000e002c00080a1006a01040088683031a477c0b487c1040a1f6403fc31502610046250814d051e01d414584a5031a061c0c58abb0022054409840758382477c4ee87c103661f64a4b8315025501360c7949702290106a7c826309420a3c34381850516053c0024035800200a2017c64105264ccc86e903e802318c4250846f062a13a43ea87d90fbe1af4815902910e2103420583bd048a1472005c0010016016c008804d04d603f4020802f006a1efc07a4035834a24f4055402f810e1efc0464011805e01fa005c00105ae2dcc00380a1001605fc01487bf006e00a4252818d006a0aa4250814d064a01d4817816902621f0c00884e91d660604002407585520c940a68131094213a405f81690022001437985790a3221c43ec80db10ce01d2008d1a70c820aa41fd868500424a143a0825f049a00441af8b550f3a0e9c104908e806b128400184290552277c2ee884b160a2c9c3d5803525c64a140024077806a025a03ac1eb2a1d00d637990788017086c050400980621eca000c001001202840c68105006a0062000c0090002002c0509323031a0e7c0c24051817602fc7f9813080130854000932305ae2dcc000800b004a0144004800280a3017421380cd00f9002600485610b1a05a41c482168013071c1fd815f292a07347b082630012530403e400987f6098c03b807502d204c43f38051030500060878009009a043c004800b006e09ac23780fd008203d442a804724a2030c9c88141004e000207ac08d014e0a1414e8a04808303f40204009843a043c005800901ea03fc9d0848901ee3a3409a4009843a115408780a1001608040548113001208d408289d1068a2c849c881ff0ec6064c099875113b5080601c846f031a08d40829251178a059415a93a104060804098421d8142002c10dc17f113e0612087c10f042b016c012410f821e00940e3c1690711043e0508215004a0aa43a583fb02be4e849f0821b038e043c59a8ee929f9086e78f8ee90a59085e0c18131000612c42b34215801605fc1e883fd0309084e18c8006806b00d4022822f217101366eb804d1bfd08465ea89de82e305c4ae787cf21a908361a085ed244508261048346818b0a3c062401f918a45641c0801e818b0df40ac8f5d29064c1c1d683ab07960b1c0628fe6836b00a4005c025000e002c0bd401d96920062005c00b16920072000c001036903f600080fc840f00049e74203800248ca0fcc0011ce107de0008e6c83db00045b441e980022e0a0f2c00119dd078e0008b8683c3000467641dd800236da0ecc00117a507560008bd683a3000461f41cb800232e20e4c001195507160008c288387000461241c1800232120dec0011bc906e60008e548367000473341ab800236d20d3c0011c1d06960008e08833f00047304199800233a20cbc0011cd5064e0008db0831f0004640418d800231ba0c5c00117e9061e0008bf8830b000471541838002389a0bfc0011c5105ee0008d2682eb00045fb416980022fea0aec0011c59055e0008e6882a7) (ReplayFast.packedGroup 6 0x3bc00d87d5285a055a007c4a123e624cc43883370215002ea6282a907f601e416580cf20fe229c1398acd294e534c341912f04da4c6419f40098052006401e804d004a15ec032800902aa450c2ca84a5094205245614009807a019402380250012003c00581e4801f00f4023804d004a01940048631023a15ec02b837d0942052400581e303d2019c03a8083050e00ec007851f23e614643948725033210cc27084e50322067409b82b501763edc3ee855d102622a4328804f0b5e20d2007c03b050e040c0a486310af621d4436887110ee15743ec87f90ca619447db81b703621ca439285af0026003c06080bd07ba449c44387ed02f1002eaaa84e10015019602680250af6128409880bf27ee0d4443681831d1e11d4291400980120782026c0470226129401284a10af6040c5538aa5009a1a343cc87910f121e542ca85f5152e2aac5568aa90a660272027c2e526264002023c047004a013c84f8006809f1284252857b0226040c552859b009a04b422c8006809b10c454c4047808e0094aaa84e9009a450c098404d89c6060a023c0250af6052c0c68031020e46743e087c30f6e3e1c75081b1008b51440014041831a0284001822f009607ba01ec029007a008400c800700b629f40ad92c1094a02840988105094208bc0a18a8f14262ada01ec03d00b6068c02081c1014e054c1448dc3031e06240268289205e1f043ec87bd1d1e1f144098dc30c62053444e80371e82128404484e9017e2cdc836942d01ae036c1de80e701f63fd40bb82b50fde0b8c172881b16b5010602080450136069c14584a1029a370c81781410f821f6418a80852a1a0422022c031008a07e40409017045e0414250814d223d0116022817d008e013c15a81fd0899013e14490170f8a157489687c10fb222a4409863100623d2439387250e52429c75d82e50d8a0b8c114822f03e207640ea86792b4a12840a6808507721d5c05e902c808f2774a4b81b2808b429c00886af035a049a01ec03d25a6001a021d1ad23bd00f601e802100835194018853d026100f600c805b034600dc01e808d050a12840a6902f1b861ef43e087c31d1e1f64759804d09d202fc59b906d0a3a035c1de83eb01f620c40bb403d806e14f435c81308057428c0014027852a01d47a6816304ba007e3458abe803b4cf400140118d5e042a004c4a1029215ec081921b05f2477c00484e70f86077c7c38eb328e206dc015851e8017052401b90150f82010c3e140098a12007a000c15d00020094008818d001200f400585bf0051002e0048027030a040c008818d0af61e1c1f181308013009c0c281030012006415d8011031a00040528007028e0074014804102fe28d40018171001501060a380370032010400190f9091204c2020c37701420a149c8809703060d243de401d8a1212842528a27003a275a013c0270052002400c818b030e068400380110dba0632013c0090032062c0c381a1000e040c2bd878700690076a8282d5067a5032008c0090039002e9c881828013002c0c680092662004200fc0470379002e0058045008205fc00482d70e220044237818502d2410c8ac802706de000c2f1801f02610116a5e8003002200240b492ef0b8600fc12a828d1f321b640eb82d70e22262c2f0936f0d66400c01b90f90c3603240984041a5de0a3412a803f002200242378647045a168480793d1056a0dbc2f1929b0261002e0058009002211bc05080450072051c04887bd1d263a3c0148eb7026201040234045801602840048011238a1f0c7c387c10fb21ef43188039028e00a48338233026201140c140478072067c8cd87c31f0e1f043ec857b0296040c7db921b036202ec270950080871f647c38042808b1404021c57b020600be7db81b101765402005c00b02fe02840179323030900be0048011238a1ef4749818702d2062c16b8bd908de040c0178131260e031403d80c92b6500be0a3846f0f7a3a4c0b687c31f0e1f043ec8e8f0072059c05f918120a202b40d7939d01aa013c27982bf06961eb2005c00b001200bc008846f014200a401c919b0f7a3a4c7478eb70262010605080390052466c3e18f870af6052c08184a1241a06c42708718801700bc0059391002e00042cc80110306021c002400b805e010400580650005010601784550bea002401b8045008e010474382a90e9618f2020c045001200dc023852d03e61b5ca898a0080170024008846f008200e4021810b019604fc0b384e92a4208fc3de82830015010e00480110422277c021811a80cb277c42687d31d320ad432090ba808f00240088001008e042c6a5810302ce005c05985871de1011e0048011042217744ef88451096051c00b8fe50f5601dc08c404588de039402089df109a1f4c320807a808753748cd4041802203941088126805f0024008818506060282013d0b313bd0036753810a80130034008810700d2000408980090a122c3a008c0010049002e747812300150036006818d0c2a001a006c009031a00042378007004a02848fe84a10292061431887350262059c39790290fa900261098028800300bc0d180a50022023c00080090a1200342379043008200c480887cb1fca024404780a5004e03b2020c021005f00340d180a50022023c000800908de3b7415a802f23c24042017cedd05920b1c16b86ab031a)) (q (ReplayFast.packedGroup 6 0x167c0274011801e001c02180191f260042021c04f001e00c62cf80068057003c003401d86d2017c0884011802205840194011804a04c409d8033001e001c004818d08ae13d402c85bb0a520614050858b045e0a1c083800507ca49fc40882e8801f013c00e80190022060c0158025001e04e409e8841026100ae0088183003a0064004818d0062013c01587c5252e061435c865502625484014402b803a00640158289008500ae0088183003a0064015804702ba204ca4b855d0ece00240c682e3045e028414a83d1008a061434694c3157e057c0144047800a4924019402b82ba007400c8009031a010c80b87c50aba1ef40088183009e0ad48e88003011250b490987210056011c014850d09d2003c09894970049011e0088183003a00642c5852b0272003c0af80248057007400c80430512191c346802b07620282015c01d003200240c6804f056a474401540438022060c030804e8023007400c8009031a013c0228185202e1f143de88a910864ce4001847300c60574318803728a2004201bc46b0a66109420f85d92bc219dc3a881a88023007400c8045030a00cc29982891e4600dc00e8019001206340278011286e003c0124037a03604c2008c037011e013c0be94650022028415a822f008501160198045004a007402392490d1e2b8a023c045004a05a40af874b1406198a022c01d0032003c09e804b02610076027815d003a01b445380028077013c0238655005100760ae803b030a18c4027801d026200240c68031011253140c184ef008a00a492480050ea2002c2b6800308e6018c452404589de11ac3188089009e0514a9087bd285a0114814403b809e00740988009031a00c4a62818300aa13bc01481452a420bac13987bd06de00ea02ac3fb0552057c3a59249263a53f438180e900090076004818d02ba00740c29131009d012e0a581f300510076047804f0092009400e94c50305007602795ab0039003e04781a3009e002416b800f05060a1414480a1030a190424980530b92012c01e80d115b6176c20389e080a7013c566815d05ae06340bf83550006232c0b282ab0c824a6c09890c1082200a2007c009031a013caa787c51026003c0c2805300aa0a7416b8acd140a099c1b4810113a5015617190430309014e007818500120634aa787c5102608bc11c80a102fe012c82182e4809717241f2840f0009003e004818d2a9e1f043db8031009e040402991d10006012c035805505ba003a02ac04f23a2000c3e18f870f7a02240d781b702ca02dc0ae8475285a14dc0c14053856a4b2415a800f8012063411c822f045208dcaa787c510264e34454855d0f820b941ee805329be003a029c1870316060c0ae8015225a569435f859d03e216f40718328801f0404aa787c10fb21ef47478031009e4f0c959813102ca02fc87e8121116610440df86c708760c6c7a087af00e50006000800e806f051c0124009801201540298067006600be09c804f00f2016c0ba8169006e01943de92970376061401780a080cb00dc0ac813102ba05a4027807900b600940ba85090272015c74791450306195403281850f8a1f043188289113a204c3ec85ab00de028401f829503ae178429d820b005a4b34190838b018e3ecc7e4406f809e01e40ae86310512227402d8025002a1afc7479145030602fc01b8187031616bc03781e705c60ba415a83e527560594a3490a880df013c03c805b26f20092033c053000d00be14e8acd0c82015c01f81d70bb617844c5802d259a00bc06880c7061d0026029800700aa013c03c805b001200940b4813100ea051c05081bb0f863e1c0198f5d27f2059486a818280b313d49d74009809e01e402d8053023a2d3402a8057004a057401b8059030611d403287c50f86204c7c38009030a0a2400a8721006614ac2b0858b05820012004c001009e0164004818280cb4a5c030c0330caa061202cc0bf006e013c03c805b250e009202ac04f00f20062004c6550011014e36e8032809f00040bd404d825201b408540478a1200ca021cebd000d01060c681830fc604c200ac289002900f612d831c80770594747812480670004004402f8d5a1a6c2e28a74803701a400c81010081005604a8e8b242500461be945705010026004817a801f002402c80530942053401b800f00c215ec08191df243608643e087c309c204bc3ec8f87005d003e02c8053029a128402d8055020a010a004c0090051002e27780a2801300242cf80090016003c00d801100260054018919d0f821edc75080f1009206e200dc1cb03c201240f240118012003c00d857b029600cc08180108037002403c800b0226022400781dd015206ac0a681050c62006ca6c81910b2a064c2b184e323e611ac489843c803701e40548d490a72006a019c079038201240a9401b80f202a401882f6801f44c400740119cc64672007c00b001e004c00a801103ca01b406f401580f20052008c031233a1f048cc8010801f002c03c800f0396074408181c90af612840198218801f01e400780a9022a128408180370af6086200ac15300da039a009c48503b9003e01888bd05d653641b7816505ee1ef43e18e8f1f0e40dc6a4857b1d35002e0058291298a01e400781d103920e4c00a8198801f01e400781c103da063c02e8dc305160232007c14d0112081c453800f0366) (q (ReplayFast.packedGroup 5 0xb2c013803307f60094014815f29aa4c643118197263a2c243528b00804f013c00580010012055c0e1818500f2063407b88a700ba03bc84d809e8027009c009400b809e06140118015005a022403c818d0006002c318815c805b00740984029aa7a013a013d1170045009602782cb117d008e018804e803f013c026801d806652c4027401b809e0d8c03681c4802b229c02740118d5a1a6c2534009809e4a2401980151e6e004423a805f2082002200ac5130065004600d80151dae004200dc1890b1e511423a801500224a24780869f252500560c4847500663e1401540118312163c8d4803280131d7c0ca8008800b001402d400f886a00ca004c3d7016d001603c804e800300cc0028007000216ec050400580220a0c0128005031a0404047815d000202840048497009e003c144818500a64adc2e480410a5a00f402f811100450046002818d004a051caa787c10f6e04040048497228d003e0278019009241fc0c24005800202840048005007e013c02b816902ea0abc0eb898b005a123c25492b50a5900160128147009e01e400c815d030a18c4144889d0b56013c03c8019030a0a2400080a1007e023c0b48f4d004e0a5412e802f003d0006027800100f200942cf8009092e05740248185007644c402040018012125c012804f0002001c14d8f93000a003c0c2864100821db4019400f80320004003829b000a06341178f930262002424b8025009e0a1c0198161008204ec0808ab1003a2a32002c9e7006500060ae80190012125c0128187031600e41428147012e1f143e0855d10261f6400782b5002200040c28015225a0b8c17286c50d7e16bc0f3822707ba001409880d901b603e405d80c110524c1c34a87250051001614281470072025c3e288130f821f643de80330a1201ba000c00f056a00640128285028e00e404b87c51026023c320829d05c60b9411883e502fe001420a80008023003c15a8019004a0a140a38039012e1f1440991ff0319003e00c8025050a051c01c80970f821edc027800f00c6015c0018ea10319003e007844b016a013a007c019004a0a140a38039012e1f0c7c387c10f6e1ef43e2855d02ba077c0048497001e004413e829d030a005489686bf0b5e005404481870316013c05a91d1016211d4001816503061024a16827127ea076a008c019004a0a140a38039012e1ef4747804f06de0df409893cd030611d405c81652739003e027806300ae006c0c64009801e001c00480430031002601280110306003c003803500120634080800f000e45140b5813b01a6011474783e500521fcc00281610e8648140d840458ad245140b581168087) (ReplayFast.packedGroup 4 0xcc00080112b2e002400781850306007c00a80070056001480b849700061f143e088a90fb2002c7919291003200941e880848017004c006818502ba18c400540118022115caad4011803e00540508fe1000d003e000801f0012003c001933d0305003e57180110012003c00e802b2522005a008c009003e003c003817f004e00ac010801b210a0044011402182ba007c0108002804f01a4218402580a20002011c013041900861aa8014803f007c0004005800a06340048185002a060c26680068017002c01b401f8016008200ec335009d006e93a804e803350dc02740179196013a00ac00b0031004e239804e801b018c027400b809e002c0198655009e002c0068683019e002c00680330036004c224807c8027013c00581830066115400a845308e6004a00ac6410015003602788a7009e060c00684ef003e002c0198079031a005404080e51056005c04c4015809e060c00684ef001600cc03c818d002a07dc070882b002e03ca00ac04f030601e40c68235002a16c40784015809e01e42178183001600cc0c6810500e20bac00b908f25ee02ca006c04f003e007403c818d025204d409380150019007e027907f0015004e00f8013009d002e147804f030a008c00580010012070c02e809f0516)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33671 : (runProg 6 (evenMask 217) (s33671,get4 s33671 0) p33671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 49] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h72 h74 h85 h94 h98 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3508,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z929,(R (R Z4782 u8 8) u72 72),Z929,Z929⟩,⟨Z1649,(R (R Z6547 u34 34) u98 98),Z1649,Z1649⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7649 u34 34) u98 98),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R Z190 u72 72),Z3757,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z6858 u104 104),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,Z2896⟩,⟨⟨(R u10 Z576 10),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1251 u72 72),(R Z5454 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2317 101),Z7031,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3102 u108 108)⟩,⟨⟨Z754,Z4536,Z754,Z754⟩,⟨(R u85 Z1487 85),(R (R Z6064 u34 34) u98 98),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2451,Z7387,Z2451,Z2451⟩,(R Z3289 u56 56)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1814,(R (R Z6568 u34 34) u98 98),Z1814,Z1814⟩,⟨Z2691,(R (R (R Z7739 u34 34) u98 98) u119 119),Z2691,Z2691⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3818,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u94 Z1132 94),(R Z5018 u36 36),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z6899 u119 119),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z2936 121)⟩,⟨⟨Z639,(R Z4240 u56 56),Z639,Z639⟩,⟨(R u94 Z1351 94),(R Z5747 u56 56),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2367,(R Z7110 u104 104),Z2367,Z2367⟩,Z3158⟩,⟨⟨Z776,Z4620,Z776,Z776⟩,⟨(R u94 Z1545 94),(R (R Z6130 u34 34) u98 98),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u121 Z2519 121),(R (R Z7448 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1013,(R (R Z4858 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u101 Z1890 101),Z6725,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7762 u34 34) u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3862,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1169 u21 21),Z5101,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2220 u108 108),Z6953,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u10 Z676 10),Z4304,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1390 91),(R Z5798 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2398,Z7160,Z2398,Z2398⟩,(R u94 Z3199 94)⟩,⟨⟨Z813,(R Z4711 u56 56),Z813,Z813⟩,⟨(R u27 Z1570 27),(R (R Z6311 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2568,Z7480,Z2568,Z2568⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3692,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1033,(R (R Z4876 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u37 Z1961 37),Z6801,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2796,(R Z7805 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3980 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1223 u56 56),Z5362,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2276,(R (R Z7000 u34 34) u98 98),Z2276,Z2276⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u94 Z717 94),(R Z4432 u36 36),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1423 91),(R (R Z5990 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2435,Z2435⟩,Z3260⟩,⟨⟨Z887,(R (R Z4757 u8 8) u72 72),Z887,Z887⟩,⟨Z1623,(R Z6396 u119 119),Z1623,Z1623⟩,⟨Z2606,(R Z7540 u104 104),Z2606,Z2606⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z933,(R (R (R Z4789 u8 8) u36 36) u72 72),Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6552 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2678,(R Z7661 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3780,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1111,(R (R Z4902 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u57 Z2083 57),Z6869,(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R (R Z2906 u104 104) u119 119)⟩,⟨⟨(R u44 Z584 44),(R (R Z4044 u8 8) u72 72),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5470 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,(R Z7036 u119 119),Z2329,Z2329⟩,(R u57 Z3111 57)⟩,⟨⟨Z759,Z4552,Z759,Z759⟩,⟨(R u94 Z1530 94),(R Z6072 u104 104),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2455,(R (R Z7401 u34 34) u98 98),Z2455,Z2455⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,(R (R Z4840 u8 8) u72 72),Z995,Z995⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6624 u104 104) u119 119),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2696,(R (R (R Z7744 u34 34) u98 98) u104 104),Z2696,Z2696⟩⟩,⟨⟨(R Z322 u8 8),Z3824,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u94 Z1136 94),Z5026,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6923,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u121 Z2940 121)⟩,⟨⟨Z644,Z4264,Z644,Z644⟩,⟨(R u27 Z1377 27),(R (R Z5757 u36 36) u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2377,(R (R Z7131 u34 34) u98 98),Z2377,Z2377⟩,Z3175⟩,⟨⟨Z784,(R Z4659 u56 56),Z784,Z784⟩,⟨(R u94 Z1549 94),Z6234,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2537,(R (R Z7452 u34 34) u98 98),Z2537,Z2537⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1018,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1895 101),(R Z6729 u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2758,(R (R (R Z7766 u34 34) u98 98) u119 119),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z450 65),Z3873,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1176 85),(R Z5189 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2227 44),Z6976,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u10 Z684 10),Z4328,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1394,Z5820,Z1394,Z1394⟩,⟨Z2406,(R (R Z7297 u34 34) u98 98),Z2406,Z2406⟩,(R u94 Z3203 94)⟩,⟨⟨(R Z825 u72 72),Z4724,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1584 91),(R (R Z6361 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2580,Z7506,Z2580,Z2580⟩,Z3382⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨Z1037,(R (R Z4883 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u37 Z1971 37),Z6823,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2802,(R (R Z7810 u104 104) u119 119),Z2802,Z2802⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4000 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5372,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z2285 37),(R Z7011 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z727,Z4460,Z727,Z727⟩,⟨(R u91 Z1428 91),(R Z6000 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2439,(R (R Z7359 u34 34) u98 98),Z2439,Z2439⟩,Z3265⟩,⟨⟨Z899,(R (R Z4762 u8 8) u72 72),Z899,Z899⟩,⟨(R Z1629 u30 30),Z6470,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2630,(R Z7545 u104 104),Z2630,Z2630⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3548,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u27 Z945 27),(R (R Z4796 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6558 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2682,Z7673,Z2682,Z2682⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3795,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1124 85),Z4937,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2102 121),Z6889,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2911 u104 104)⟩,⟨⟨(R Z612 u74 74),(R Z4081 u36 36),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5503 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2342,(R (R Z7072 u34 34) u98 98),Z2342,Z2342⟩,(R u57 Z3118 57)⟩,⟨⟨Z765,(R Z4572 u36 36),Z765,Z765⟩,⟨(R u94 Z1536 94),Z6087,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2477,Z7410,Z2477,Z2477⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,(R (R Z4846 u8 8) u72 72),Z1002,Z1002⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z6666 u119 119),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u37 Z2703 37),(R (R Z7754 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3835,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1140,Z5073,Z1140,Z1140⟩,⟨(R u44 Z2175 44),Z6928,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z666 u69 69),(R Z4276 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1381 91),(R Z5761 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2381,(R (R (R Z7135 u34 34) u98 98) u119 119),Z2381,Z2381⟩,(R u94 Z3188 94)⟩,⟨⟨(R Z799 u8 8),Z4672,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1553,(R (R Z6256 u34 34) u98 98),Z1553,Z1553⟩,⟨Z2552,(R Z7463 u104 104),Z2552,Z2552⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1025,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1901 101),(R (R Z6769 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7771 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z475 10),Z3880,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1186 85),Z5345,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2235 44),(R Z6980 u119 119),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u94 Z700 94),(R Z4353 u56 56),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1398 27),(R Z5857 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2418,(R (R Z7310 u34 34) u98 98),Z2418,Z2418⟩,Z3219⟩,⟨⟨(R Z829 u72 72),(R (R Z4735 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1591 91),Z6366,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2590 u98 98),(R (R (R Z7523 u34 34) u98 98) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3388⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3745,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1041,(R (R Z4887 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u101 Z1995 101),(R (R Z6842 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2817,(R (R Z7815 u104 104) u119 119),Z2817,Z2817⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4015 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1234,Z5390,Z1234,Z1234⟩,⟨(R u37 Z2294 37),Z7022,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u44 Z3066 44)⟩,⟨⟨Z733,Z4496,Z733,Z733⟩,⟨(R (R Z1468 u21 21) u30 30),Z6030,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2443,(R Z7371 u104 104),Z2443,Z2443⟩,Z3271⟩,⟨⟨Z906,(R (R Z4767 u8 8) u72 72),Z906,Z906⟩,⟨(R u94 Z1635 94),(R (R Z6535 u34 34) u98 98),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2645 u119 119),(R Z7559 u119 119),(R Z2645 u119 119),(R Z2645 u119 119)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1787 u36 36),(R (R (R Z6562 u34 34) u98 98) u119 119),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2686,(R (R Z7735 u34 34) u98 98),Z2686,Z2686⟩⟩,⟨⟨Z293,Z3811,Z293,Z293⟩,⟨(R u85 Z1128 85),(R Z5012 u36 36),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2118 44),Z6895,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z616 u108 108),Z4116,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1307,(R Z5708 u36 36),Z1307,Z1307⟩,⟨(R Z2351 u38 38),Z7089,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨Z772,(R Z4588 u36 36),Z772,Z772⟩,⟨(R u94 Z1541 94),(R Z6096 u119 119),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7429,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1008,(R (R Z4853 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u37 Z1883 37),Z6717,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2714 37),(R (R Z7758 u34 34) u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z352 u69 69),Z3858,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1157,Z5085,Z1157,Z1157⟩,⟨Z2207,(R Z6938 u104 104),Z2207,Z2207⟩,(R u57 Z2948 57)⟩,⟨⟨Z671,Z4292,Z671,Z671⟩,⟨(R u91 Z1385 91),(R Z5773 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,(R Z7143 u119 119),Z2388,Z2388⟩,Z3195⟩,⟨⟨Z804,Z4688,Z804,Z804⟩,⟨(R u27 Z1560 27),(R Z6286 u119 119),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2563,(R Z7467 u104 104),Z2563,Z2563⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1029,(R (R Z4870 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1941 101),Z6794,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2784,(R Z7775 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u10 Z482 10),Z3884,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1202,Z5352,Z1202,Z1202⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6996 u34 34) u98 98),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u94 Z707 94),Z4404,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1402 27),Z5907,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2431,(R Z7335 u104 104),Z2431,Z2431⟩,Z3240⟩,⟨⟨(R u65 Z866 65),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),Z6378,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,(R (R Z7528 u34 34) u98 98),Z2594,Z2594⟩,Z3415⟩⟩,⟨⟨⟨Z183,Z3750,Z183,Z183⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4891 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z6846 u34 34) u98 98) u119 119),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2828 u56 56),Z7836,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u10 Z566 10),(R (R Z4023 u8 8) u72 72),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1245,Z5415,Z1245,Z1245⟩,⟨(R u101 Z2310 101),Z7026,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3096⟩,⟨⟨Z750,Z4524,Z750,Z750⟩,⟨(R u94 (R u85 Z1475 85) 94),Z6055,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u44 Z2447 44),(R (R Z7375 u104 104) u119 119),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3280⟩,⟨⟨Z918,(R (R Z4777 u8 8) u72 72),Z918,Z918⟩,⟨(R u94 Z1644 94),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2656,(R (R (R Z7644 u34 34) u98 98) u104 104),Z2656,Z2656⟩,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3509,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,(R (R Z4783 u8 8) u72 72),Z930,Z930⟩,⟨Z1651,(R (R Z6548 u34 34) u98 98),Z1651,Z1651⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R (R Z7650 u34 34) u98 98) u119 119),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨Z191,Z3763,Z191,Z191⟩,⟨Z1095,(R (R (R Z4899 u8 8) u56 56) u72 72),Z1095,Z1095⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6859 u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z2898⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1252 u72 72),(R Z5460 u56 56),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2320 101),(R Z7032 u119 119),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3103 u108 108)⟩,⟨⟨Z755,(R Z4540 u56 56),Z755,Z755⟩,⟨(R u85 Z1493 85),(R Z6069 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 Z2452 44),Z7388,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,(R (R Z4810 u8 8) u72 72),Z985,Z985⟩,⟨Z1815,(R Z6606 u104 104),Z1815,Z1815⟩,⟨Z2692,(R (R Z7740 u34 34) u98 98),Z2692,Z2692⟩⟩,⟨⟨(R Z298 u69 69),Z3820,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1133,(R Z5019 u36 36),Z1133,Z1133⟩,⟨(R (R Z2164 u98 98) u108 108),Z6900,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2937 121)⟩,⟨⟨Z640,Z4253,Z640,Z640⟩,⟨(R Z1357 u74 74),(R Z5748 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2368,Z7112,Z2368,Z2368⟩,Z3160⟩,⟨⟨Z777,Z4621,Z777,Z777⟩,⟨(R u94 Z1546 94),(R (R Z6131 u34 34) u98 98),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u121 Z2523 121),(R (R Z7449 u34 34) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3315⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨Z1014,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1014,Z1014⟩,⟨(R u101 Z1891 101),Z6726,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7763 u34 34) u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u1 Z424 1),Z3864,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1170 u21 21),Z5158,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2221 u108 108),Z6954,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u10 Z678 10),Z4308,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1391 91),Z5817,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,Z7164,Z2401,Z2401⟩,(R u94 Z3200 94)⟩,⟨⟨Z816,(R Z4712 u56 56),Z816,Z816⟩,⟨(R u27 Z1571 27),(R (R Z6312 u34 34) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2571,Z7482,Z2571,Z2571⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3694,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1034,(R (R (R Z4879 u8 8) u56 56) u72 72),Z1034,Z1034⟩,⟨(R u37 Z1962 37),(R Z6804 u119 119),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2797,(R Z7807 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z534,(R (R Z3988 u8 8) u72 72),Z534,Z534⟩,⟨(R (R Z1224 u8 8) u56 56),Z5366,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2278 37),(R Z7001 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z719 u74 74),Z4444,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1424 91),(R (R Z5991 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2436 44),(R (R Z7356 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3262 u119 119)⟩,⟨⟨Z894,(R (R (R Z4758 u8 8) u36 36) u72 72),Z894,Z894⟩,⟨Z1624,(R (R Z6454 u34 34) u98 98),Z1624,Z1624⟩,⟨Z2613,(R Z7541 u104 104),Z2613,Z2613⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3542,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z934,(R (R Z4792 u8 8) u72 72),Z934,Z934⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6554 u34 34) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2679,(R Z7662 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3784,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1114,(R (R Z4903 u8 8) u72 72),Z1114,Z1114⟩,⟨Z2086,Z6875,Z2086,Z2086⟩,(R (R Z2908 u104 104) u119 119)⟩,⟨⟨(R u44 Z585 44),(R (R Z4048 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5472 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2332,(R (R Z7058 u34 34) u98 98),Z2332,Z2332⟩,(R u57 Z3112 57)⟩,⟨⟨Z760,(R Z4556 u36 36),Z760,Z760⟩,⟨(R u94 Z1532 94),Z6081,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2464,(R Z7403 u104 104),Z2464,Z2464⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,(R (R Z4842 u8 8) u72 72),Z999,Z999⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6625 u104 104),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2697,(R (R (R Z7745 u34 34) u98 98) u104 104),Z2697,Z2697⟩⟩,⟨⟨(R Z323 u8 8),Z3825,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1137,Z5027,Z1137,Z1137⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z6924 u104 104),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 Z2941 121)⟩,⟨⟨Z647,Z4269,Z647,Z647⟩,⟨(R u91 Z1378 91),(R Z5758 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2378,(R (R Z7132 u34 34) u98 98),Z2378,Z2378⟩,(R Z3180 u30 30)⟩,⟨⟨Z787,(R Z4660 u56 56),Z787,Z787⟩,⟨(R u94 Z1550 94),Z6238,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2541,(R Z7453 u104 104),Z2541,Z2541⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1019,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1019,Z1019⟩,⟨(R u101 Z1896 101),(R (R Z6738 u34 34) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2762,(R (R Z7767 u34 34) u98 98),Z2762,Z2762⟩⟩,⟨⟨(R Z455 u74 74),Z3874,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1177 85),(R Z5294 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 Z2229 44),Z6977,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2974 121)⟩,⟨⟨Z686,(R Z4332 u36 36),Z686,Z686⟩,⟨(R u27 Z1395 27),(R Z5847 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2407,Z7298,Z2407,Z2407⟩,(R u94 Z3204 94)⟩,⟨⟨Z826,Z4728,Z826,Z826⟩,⟨(R u91 Z1585 91),(R (R Z6362 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2582,Z7507,Z2582,Z2582⟩,Z3384⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3727,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1038,(R (R Z4884 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u37 Z1972 37),Z6826,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2803,(R Z7811 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4008 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1228,(R Z5373 u36 36),Z1228,Z1228⟩,⟨(R u37 Z2287 37),(R Z7012 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z728,Z4464,Z728,Z728⟩,⟨(R u91 Z1429 91),Z6006,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2440 44),(R (R (R Z7360 u34 34) u98 98) u119 119),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3267⟩,⟨⟨Z901,(R (R (R Z4764 u8 8) u56 56) u72 72),Z901,Z901⟩,⟨(R Z1630 u30 30),(R Z6486 u119 119),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2641 u119 119),Z7552,(R Z2641 u119 119),(R Z2641 u119 119)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z954 27),(R (R Z4797 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6559 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2683,Z7675,Z2683,Z2683⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3799,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1125 85),Z4957,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2106 121),(R (R Z6891 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2923 57)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4095,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5504 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2345,(R Z7074 u104 104),Z2345,Z2345⟩,(R u121 Z3132 121)⟩,⟨⟨Z768,(R (R Z4576 u36 36) u56 56),Z768,Z768⟩,⟨(R u94 Z1537 94),(R Z6093 u119 119),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7424 u34 34) u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3305⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3596,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1004,(R (R Z4847 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u37 Z1879 37),Z6688,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2706 37),(R (R Z7755 u34 34) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3837,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u94 Z1141 94),Z5075,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u44 Z2179 44),(R Z6930 u119 119),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z668 u69 69),Z4279,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1382 91),(R Z5763 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,(R (R Z7136 u34 34) u98 98),Z2382,Z2382⟩,Z3192⟩,⟨⟨(R Z801 u8 8),Z4676,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1554 27),Z6270,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2554,(R Z7464 u104 104),Z2554,Z2554⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1026,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1026,Z1026⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6771 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7772 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z478 10),Z3881,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1188 85),Z5349,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2236 44),(R (R Z6992 u34 34) u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z701,(R Z4355 u56 56),Z701,Z701⟩,⟨(R u27 Z1399 27),(R Z5869 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2421,(R Z7312 u104 104),Z2421,Z2421⟩,Z3225⟩,⟨⟨Z830,(R (R Z4736 u8 8) u72 72),Z830,Z830⟩,⟨(R u91 Z1592 91),(R Z6369 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u98 98),(R (R Z7525 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3390⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3746,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1070 85),(R (R Z4888 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1997 101),(R (R Z6843 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2821,(R Z7816 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4016 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1236,(R Z5399 u56 56),Z1236,Z1236⟩,⟨(R u37 Z2296 37),Z7023,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u44 Z3069 44)⟩,⟨⟨Z739,(R Z4500 u56 56),Z739,Z739⟩,⟨(R (R Z1469 u21 21) u30 30),Z6046,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2444,(R Z7372 u104 104),Z2444,Z2444⟩,Z3274⟩,⟨⟨Z909,(R (R (R Z4774 u8 8) u36 36) u72 72),Z909,Z909⟩,⟨Z1640,(R (R Z6536 u34 34) u98 98),Z1640,Z1640⟩,⟨(R Z2646 u119 119),Z7560,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),(R (R Z4804 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1788 u36 36),(R (R (R Z6563 u34 34) u98 98) u119 119),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2687,(R (R Z7736 u34 34) u98 98),Z2687,Z2687⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3813,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z5013 u36 36),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6896,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4120,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1329 u30 30),(R Z5710 u36 36),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R Z2353 u38 38),Z7090,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨Z773,(R Z4608 u56 56),Z773,Z773⟩,⟨(R u94 Z1542 94),Z6112,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7444 u34 34) u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3311⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3616,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1010,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1010,Z1010⟩,⟨(R u37 Z1885 37),Z6719,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2722 u21 21),(R (R Z7759 u34 34) u98 98),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨Z1158,Z5093,Z1158,Z1158⟩,⟨Z2214,Z6940,Z2214,Z2214⟩,(R u57 Z2949 57)⟩,⟨⟨(R u10 Z672 10),(R Z4300 u56 56),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1387 91),(R (R Z5779 u36 36) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,(R Z7146 u104 104),Z2389,Z2389⟩,Z3196⟩,⟨⟨Z807,Z4700,Z807,Z807⟩,⟨(R u27 Z1564 27),(R Z6288 u119 119),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2564 u34 34),Z7474,(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1030,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1030,Z1030⟩,⟨Z1958,(R (R Z6796 u34 34) u98 98),Z1958,Z1958⟩,⟨Z2790,Z7793,Z2790,Z2790⟩⟩,⟨⟨(R u10 Z484 10),Z3886,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1203,Z5356,Z1203,Z1203⟩,⟨(R u44 Z2246 44),(R (R Z6997 u34 34) u98 98),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u94 Z711 94),Z4412,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1403 27),Z5954,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2432,Z7337,Z2432,Z2432⟩,Z3247⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4750 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1606,Z6381,Z1606,Z1606⟩,⟨Z2597,(R (R (R Z7529 u34 34) u98 98) u119 119),Z2597,Z2597⟩,Z3417⟩⟩,⟨⟨⟨Z187,Z3752,Z187,Z187⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6847 u34 34) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2829 u56 56),Z7839,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R (R Z4024 u8 8) u72 72),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R Z1248 u72 72),Z5416,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2311 101),Z7027,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3099 u108 108)⟩,⟨⟨Z751,Z4528,Z751,Z751⟩,⟨(R u94 Z1476 94),(R (R Z6061 u34 34) u98 98),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u44 Z2448 44),(R Z7376 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3283⟩,⟨⟨Z922,(R (R Z4778 u8 8) u72 72),Z922,Z922⟩,⟨(R u94 Z1646 94),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2662,(R (R Z7646 u34 34) u98 98),Z2662,Z2662⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3512,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,(R (R Z4784 u8 8) u72 72),Z931,Z931⟩,⟨Z1652,(R (R Z6549 u34 34) u98 98),Z1652,Z1652⟩,⟨Z2674,(R (R Z7651 u34 34) u98 98),Z2674,Z2674⟩⟩,⟨⟨(R Z192 u72 72),Z3775,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1107,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1107,Z1107⟩,⟨(R u57 Z2067 57),(R Z6860 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2900⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R (R Z4036 u8 8) u56 56) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R Z1253 u72 72),(R Z5464 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2322 101),Z7033,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z757,Z4544,Z757,Z757⟩,⟨(R u94 Z1527 94),(R Z6070 u104 104),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u44 Z2453 44),(R Z7393 u119 119),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R (R (R Z4816 u8 8) u36 36) u72 72),Z989,Z989⟩,⟨Z1817,(R Z6612 u104 104),Z1817,Z1817⟩,⟨Z2693,(R (R (R Z7742 u34 34) u98 98) u104 104),Z2693,Z2693⟩⟩,⟨⟨Z300,Z3822,Z300,Z300⟩,⟨Z1134,Z5022,Z1134,Z1134⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6917,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z642,Z4255,Z642,Z642⟩,⟨(R u27 Z1363 27),(R Z5754 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2371,(R (R Z7128 u34 34) u98 98),Z2371,Z2371⟩,Z3166⟩,⟨⟨Z778,(R Z4636 u56 56),Z778,Z778⟩,⟨(R u94 Z1547 94),(R (R Z6132 u34 34) u98 98),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u121 Z2525 121),(R (R Z7450 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1015,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1015,Z1015⟩,⟨(R u101 Z1892 101),Z6727,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z7764 u34 34) u98 98) u119 119),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3866,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1174 u21 21),(R Z5161 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u44 Z2224 44),(R (R Z6972 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2954 57)⟩,⟨⟨Z680,Z4312,Z680,Z680⟩,⟨(R u91 Z1392 91),Z5818,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2403,(R Z7165 u119 119),Z2403,Z2403⟩,Z3201⟩,⟨⟨Z822,(R Z4716 u56 56),Z822,Z822⟩,⟨(R u27 Z1572 27),Z6316,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2574,(R (R Z7502 u34 34) u98 98),Z2574,Z2574⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,(R (R Z4880 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u37 Z1969 37),(R (R Z6819 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2800,(R Z7808 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3991 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5370,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z2281 37),Z7003,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z724,Z4448,Z724,Z724⟩,⟨(R u91 Z1426 91),(R (R Z5992 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2437,(R (R Z7357 u34 34) u98 98),Z2437,Z2437⟩,(R Z3263 u119 119)⟩,⟨⟨Z896,(R (R Z4759 u8 8) u72 72),Z896,Z896⟩,⟨Z1626,(R (R Z6456 u34 34) u98 98),Z1626,Z1626⟩,⟨Z2618,(R Z7543 u104 104),Z2618,Z2618⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,(R (R Z4793 u8 8) u72 72),Z935,Z935⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6556 u34 34) u98 98),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2680,(R Z7663 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3786,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1122 85),Z4906,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u121 Z2093 121),(R Z6881 u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z2909 u104 104) u119 119)⟩,⟨⟨Z596,Z4060,Z596,Z596⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5490 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2339,(R Z7060 u104 104),Z2339,Z2339⟩,(R u57 Z3116 57)⟩,⟨⟨Z761,(R Z4564 u36 36),Z761,Z761⟩,⟨(R u94 Z1533 94),Z6083,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2465,Z7405,Z2465,Z2465⟩,Z3301⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3591,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1000,(R (R Z4843 u8 8) u72 72),Z1000,Z1000⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6627 u104 104),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2699,(R (R (R (R Z7746 u34 34) u98 98) u104 104) u119 119),Z2699,Z2699⟩⟩,⟨⟨(R Z324 u8 8),Z3830,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u94 Z1138 94),Z5028,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2170,Z6926,Z2170,Z2170⟩,(R u121 Z2942 121)⟩,⟨⟨Z656,Z4271,Z656,Z656⟩,⟨(R u91 Z1379 91),(R Z5759 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2379,(R (R Z7133 u34 34) u98 98),Z2379,Z2379⟩,(R Z3181 u30 30)⟩,⟨⟨Z789,Z4664,Z789,Z789⟩,⟨(R u94 Z1551 94),Z6246,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2542,(R Z7459 u119 119),Z2542,Z2542⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1021,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1898 101),(R Z6740 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2771,(R (R (R Z7768 u34 34) u98 98) u119 119),Z2771,Z2771⟩⟩,⟨⟨(R u10 Z471 10),Z3875,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1180,Z5340,Z1180,Z1180⟩,⟨(R u44 Z2230 44),Z6978,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u10 Z689 10),Z4348,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1396 27),(R Z5848 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2414,Z7301,Z2414,Z2414⟩,Z3205⟩,⟨⟨(R Z827 u72 72),Z4732,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1586 91),(R (R Z6363 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2585,(R Z7510 u119 119),Z2585,Z2585⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3742,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1039,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1039,Z1039⟩,⟨(R u37 Z1973 37),(R (R Z6839 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2804,(R (R Z7813 u104 104) u119 119),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4011 u8 8) u36 36) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1231,(R Z5375 u36 36),Z1231,Z1231⟩,⟨(R u37 Z2290 37),(R Z7013 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z729,Z4468,Z729,Z729⟩,⟨(R u91 Z1430 91),Z6018,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2441 44),(R (R Z7361 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3268⟩,⟨⟨Z904,(R (R Z4765 u8 8) u72 72),Z904,Z904⟩,⟨(R Z1632 u30 30),(R (R Z6533 u34 34) u98 98),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R Z2642 u119 119),Z7554,(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3551,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z964 91),(R (R Z4798 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1765,(R (R Z6560 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2684,(R Z7676 u119 119),Z2684,Z2684⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3803,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u94 (R u85 Z1126 85) 94),(R Z4962 u56 56),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u121 Z2109 121),Z6892,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4108 u56 56),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5505 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2348,Z7083,Z2348,Z2348⟩,(R u121 Z3136 121)⟩,⟨⟨Z770,(R Z4580 u36 36),Z770,Z770⟩,⟨(R u94 Z1538 94),(R Z6094 u119 119),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7426 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3307⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1005,Z1005⟩,⟨(R u37 Z1880 37),Z6713,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2708 37),(R (R Z7756 u34 34) u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3841,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1148,Z5076,Z1148,Z1148⟩,⟨Z2188,Z6931,Z2188,Z2188⟩,Z2946⟩,⟨⟨(R Z669 u69 69),Z4280,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1383 91),(R Z5765 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2383,Z7139,Z2383,Z2383⟩,(R u94 Z3193 94)⟩,⟨⟨(R Z802 u8 8),(R Z4680 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1558 27),Z6276,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2559,(R Z7465 u104 104),Z2559,Z2559⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1027,(R (R Z4868 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1939 101),(R (R Z6783 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7773 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z480 10),Z3882,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1199 u119 119),Z5350,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u44 Z2239 44),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u94 Z705 94),(R Z4356 u56 56),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1400 27),(R Z5870 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2427,(R Z7318 u119 119),Z2427,Z2427⟩,Z3233⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),(R Z6370 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u98 98),(R (R Z7526 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3412⟩⟩,⟨⟨⟨Z176,Z3747,Z176,Z176⟩,⟨(R u85 Z1072 85),(R (R Z4889 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1999 101),(R (R Z6844 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2824,(R (R Z7817 u104 104) u119 119),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4020 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1240,Z5400,Z1240,Z1240⟩,⟨(R u101 Z2304 101),Z7024,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u44 Z3072 44)⟩,⟨⟨Z747,(R Z4516 u36 36),Z747,Z747⟩,⟨(R Z1470 u30 30),Z6053,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2445,(R Z7373 u104 104),Z2445,Z2445⟩,Z3276⟩,⟨⟨Z910,(R (R Z4775 u8 8) u72 72),Z910,Z910⟩,⟨Z1642,(R (R (R Z6537 u34 34) u98 98) u104 104),Z1642,Z1642⟩,⟨Z2647,(R Z7564 u119 119),Z2647,Z2647⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),(R (R Z4806 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1812,(R (R (R Z6564 u34 34) u98 98) u119 119),Z1812,Z1812⟩,⟨Z2688,(R (R Z7737 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3816,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z5014 u36 36),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u10 Z2124 10),Z6897,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2933 121)⟩,⟨⟨Z618,Z4155,Z618,Z618⟩,⟨(R u94 Z1344 94),(R (R Z5713 u36 36) u56 56),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R Z2354 u38 38),(R Z7093 u119 119),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z774,Z4612,Z774,Z774⟩,⟨(R u94 Z1543 94),Z6114,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u57 Z2490 57),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1011,(R (R Z4856 u8 8) u72 72),Z1011,Z1011⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6721 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2732 101),(R (R Z7760 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3860,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1167,Z5097,Z1167,Z1167⟩,⟨(R Z2217 u108 108),(R (R Z6949 u34 34) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z673,Z4301,Z673,Z673⟩,⟨(R u91 Z1388 91),(R (R Z5783 u36 36) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,(R Z7151 u104 104),Z2392,Z2392⟩,(R u94 Z3197 94)⟩,⟨⟨Z809,Z4704,Z809,Z809⟩,⟨(R u27 Z1565 27),(R (R Z6309 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2565 u34 34),Z7476,(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,(R (R Z4873 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u37 Z1959 37),(R Z6798 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2791,(R Z7803 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u10 Z485 10),Z3891,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1206,Z5360,Z1206,Z1206⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6998 u34 34) u98 98),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z2998⟩,⟨⟨Z712,Z4416,Z712,Z712⟩,⟨(R u91 Z1421 91),Z5966,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2433,(R Z7341 u119 119),Z2433,Z2433⟩,(R Z3258 u119 119)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4752 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1614,Z6390,Z1614,Z1614⟩,⟨Z2600,(R (R Z7530 u34 34) u98 98),Z2600,Z2600⟩,Z3418⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3754,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4895 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6848 u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2830 u56 56),(R Z7840 u119 119),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4028 u8 8) u72 72),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1249,Z5417,Z1249,Z1249⟩,⟨(R u101 Z2313 101),Z7028,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3100⟩,⟨⟨Z752,Z4531,Z752,Z752⟩,⟨(R u94 (R u85 Z1481 85) 94),(R (R Z6062 u34 34) u98 98),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2449,Z7384,Z2449,Z2449⟩,(R Z3285 u56 56)⟩,⟨⟨Z924,(R (R (R Z4780 u8 8) u56 56) u72 72),Z924,Z924⟩,⟨(R u94 Z1647 94),(R (R Z6545 u34 34) u98 98),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7647 u34 34) u98 98),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3539,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z932,(R (R Z4788 u8 8) u72 72),Z932,Z932⟩,⟨Z1657,(R (R Z6550 u34 34) u98 98),Z1657,Z1657⟩,⟨Z2676,(R Z7652 u104 104),Z2676,Z2676⟩⟩,⟨⟨(R Z193 u72 72),Z3776,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1108,(R (R Z4901 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u57 Z2076 57),(R (R Z6861 u104 104) u119 119),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2903⟩,⟨⟨(R u44 Z583 44),(R (R Z4040 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1254,(R (R Z5469 u36 36) u56 56),Z1254,Z1254⟩,⟨Z2325,(R Z7034 u119 119),Z2325,Z2325⟩,(R u57 Z3110 57)⟩,⟨⟨Z758,Z4548,Z758,Z758⟩,⟨(R u94 Z1528 94),(R Z6071 u104 104),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u44 Z2454 44),Z7394,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,(R (R Z4817 u8 8) u72 72),Z990,Z990⟩,⟨Z1854,(R Z6618 u104 104),Z1854,Z1854⟩,⟨Z2695,(R (R (R Z7743 u34 34) u98 98) u104 104),Z2695,Z2695⟩⟩,⟨⟨(R Z321 u8 8),Z3823,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u94 Z1135 94),(R Z5025 u56 56),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z6922 u34 34) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z643,Z4256,Z643,Z643⟩,⟨(R u27 Z1364 27),(R Z5756 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2376,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2376,Z2376⟩,Z3172⟩,⟨⟨Z780,Z4652,Z780,Z780⟩,⟨(R u94 Z1548 94),(R Z6162 u119 119),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u121 Z2529 121),(R (R (R Z7451 u34 34) u98 98) u119 119),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1016,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1016,Z1016⟩,⟨(R u101 Z1894 101),Z6728,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2753,(R (R Z7765 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1175 85),(R Z5174 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2226 44),(R Z6974 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u10 Z682 10),Z4320,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1393 91),(R Z5819 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2404,Z7169,Z2404,Z2404⟩,(R u94 Z3202 94)⟩,⟨⟨(R Z824 u72 72),(R Z4720 u56 56),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1580 91),Z6326,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2578,(R Z7504 u104 104),Z2578,Z2578⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1036,(R (R Z4882 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u37 Z1970 37),(R Z6821 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2801,(R Z7809 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3992 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5371,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 Z2284 37),Z7008,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z726,(R Z4456 u56 56),Z726,Z726⟩,⟨(R u91 Z1427 91),(R Z5999 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2438,(R (R Z7358 u34 34) u98 98),Z2438,Z2438⟩,Z3264⟩,⟨⟨Z898,(R (R Z4761 u8 8) u72 72),Z898,Z898⟩,⟨(R Z1628 u30 30),(R Z6462 u104 104),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2623,(R (R Z7544 u104 104) u119 119),Z2623,Z2623⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u27 Z941 27),(R (R Z4794 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6557 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2681,(R Z7664 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z247,Z3789,Z247,Z247⟩,⟨(R u94 (R u85 Z1123 85) 94),Z4912,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u121 Z2100 121),Z6885,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z2910 u104 104) u119 119)⟩,⟨⟨Z608,Z4080,Z608,Z608⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5493,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2341,(R Z7066 u119 119),Z2341,Z2341⟩,(R u57 Z3117 57)⟩,⟨⟨Z764,(R Z4568 u36 36),Z764,Z764⟩,⟨(R u94 Z1534 94),Z6085,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2471,Z7406,Z2471,Z2471⟩,Z3302⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨Z1001,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1001,Z1001⟩,⟨(R (R Z1869 u104 104) u108 108),Z6654,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2700,(R (R (R Z7747 u34 34) u98 98) u104 104),Z2700,Z2700⟩⟩,⟨⟨Z326,Z3833,Z326,Z326⟩,⟨(R u94 Z1139 94),(R Z5038 u56 56),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u44 Z2172 44),Z6927,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z665 u69 69),Z4272,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1380 91),(R Z5760 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2380,(R (R Z7134 u34 34) u98 98),Z2380,Z2380⟩,Z3186⟩,⟨⟨(R Z798 u8 8),Z4668,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1552 94),(R (R Z6254 u34 34) u98 98),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2548,(R Z7462 u104 104),Z2548,Z2548⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1022,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1022,Z1022⟩,⟨(R u101 Z1899 101),Z6745,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7770 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z472 10),Z3879,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1182,Z5341,Z1182,Z1182⟩,⟨(R u44 Z2233 44),Z6979,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2976 121)⟩,⟨⟨Z699,Z4352,Z699,Z699⟩,⟨(R u27 Z1397 27),(R Z5849 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2415,Z7308,Z2415,Z2415⟩,Z3211⟩,⟨⟨(R Z828 u72 72),(R (R Z4733 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1590 91),(R (R Z6364 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2588 u98 98),(R (R Z7522 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3386⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3743,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1040,(R (R Z4886 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1974 37),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2805,(R Z7814 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1232,(R (R Z5378 u36 36) u56 56),Z1232,Z1232⟩,⟨(R u37 Z2291 37),(R (R Z7014 u104 104) u119 119),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3052⟩,⟨⟨Z731,Z4472,Z731,Z731⟩,⟨Z1447,(R Z6022 u119 119),Z1447,Z1447⟩,⟨(R u44 Z2442 44),(R Z7362 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3270⟩,⟨⟨Z905,(R (R Z4766 u8 8) u72 72),Z905,Z905⟩,⟨(R u94 Z1634 94),(R (R Z6534 u34 34) u98 98),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2644,(R Z7555 u119 119),Z2644,Z2644⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z967 91),(R (R Z4800 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1786 u36 36),(R (R (R Z6561 u34 34) u98 98) u119 119),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2685,(R (R (R Z7733 u34 34) u98 98) u104 104),Z2685,Z2685⟩⟩,⟨⟨(R Z272 u38 38),Z3810,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1127 85),Z5003,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2117,(R Z6893 u104 104),Z2117,Z2117⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4112,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5610 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2350 u38 38),(R (R Z7085 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨Z771,(R Z4584 u36 36),Z771,Z771⟩,⟨(R u94 Z1539 94),(R Z6095 u119 119),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2485 u104 104),Z7428,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3308⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3614,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1006,(R (R Z4852 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u37 Z1881 37),Z6715,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2712 37),(R (R (R Z7757 u34 34) u98 98) u119 119),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3854,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1155,Z5079,Z1155,Z1155⟩,⟨Z2196,(R (R Z6936 u34 34) u98 98),Z2196,Z2196⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z670 u69 69),Z4288,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1384 91),(R Z5771 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2386,Z7140,Z2386,Z2386⟩,(R u94 Z3194 94)⟩,⟨⟨(R Z803 u8 8),Z4684,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1559 27),Z6282,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2562 u34 34),(R (R Z7466 u104 104) u119 119),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1028,(R (R Z4869 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1940 101),(R Z6785 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2781,(R (R Z7774 u104 104) u119 119),Z2781,Z2781⟩⟩,⟨⟨(R u10 Z481 10),Z3883,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1201,Z5351,Z1201,Z1201⟩,⟨(R u44 Z2242 44),(R (R Z6995 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z706,Z4360,Z706,Z706⟩,⟨(R u27 Z1401 27),(R Z5871 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2430,(R (R Z7333 u34 34) u98 98),Z2430,Z2430⟩,Z3234⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4742 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1597 91),(R Z6371 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u98 98),(R (R Z7527 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3413⟩⟩,⟨⟨⟨Z182,Z3749,Z182,Z182⟩,⟨(R u85 Z1073 85),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z2009 u104 104) u119 119),(R (R Z6845 u34 34) u98 98),(R (R Z2009 u104 104) u119 119),(R (R Z2009 u104 104) u119 119)⟩,⟨(R Z2827 u56 56),(R Z7835 u119 119),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z565,(R (R Z4021 u8 8) u72 72),Z565,Z565⟩,⟨Z1242,(R Z5404 u56 56),Z1242,Z1242⟩,⟨(R u101 Z2307 101),(R Z7025 u119 119),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3074⟩,⟨⟨Z749,Z4520,Z749,Z749⟩,⟨(R (R Z1472 u21 21) u30 30),Z6054,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u44 Z2446 44),(R Z7374 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3277⟩,⟨⟨Z913,(R (R Z4776 u8 8) u72 72),Z913,Z913⟩,⟨(R u94 Z1643 94),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2651,(R (R Z7643 u34 34) u98 98),Z2651,Z2651⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),(R (R Z4807 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1813,(R (R Z6565 u34 34) u98 98),Z1813,Z1813⟩,⟨Z2690,(R (R Z7738 u34 34) u98 98),Z2690,Z2690⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3817,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1131 85),(R (R Z5017 u36 36) u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 Z2129 44),Z6898,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2934 121)⟩,⟨⟨Z621,Z4212,Z621,Z621⟩,⟨Z1348,(R Z5734 u56 56),Z1348,Z1348⟩,⟨(R Z2355 u38 38),(R (R Z7108 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨Z775,Z4616,Z775,Z775⟩,⟨(R u94 Z1544 94),(R (R Z6129 u34 34) u98 98),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u121 Z2516 121),(R (R Z7447 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1012,(R (R Z4857 u8 8) u72 72),Z1012,Z1012⟩,⟨(R u101 Z1889 101),(R Z6723 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2734 101),(R (R (R Z7761 u34 34) u98 98) u119 119),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3861,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1168,(R Z5098 u56 56),Z1168,Z1168⟩,⟨(R Z2219 u108 108),(R Z6951 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z675,Z4303,Z675,Z675⟩,⟨(R u91 Z1389 91),(R (R Z5784 u36 36) u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2394,Z7158,Z2394,Z2394⟩,Z3198⟩,⟨⟨Z810,Z4708,Z810,Z810⟩,⟨(R u27 Z1566 27),(R (R Z6310 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2567 u34 34),Z7478,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3691,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1032,(R (R Z4874 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u37 Z1960 37),Z6800,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2794,(R Z7804 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3976 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1212,Z5361,Z1212,Z1212⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R (R Z6999 u34 34) u98 98) u119 119),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u94 Z713 94),Z4428,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1422 91),(R (R Z5989 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2434,(R (R Z7353 u34 34) u98 98),Z2434,Z2434⟩,(R Z3259 u119 119)⟩,⟨⟨Z883,(R (R Z4753 u8 8) u72 72),Z883,Z883⟩,⟨Z1615,(R Z6394 u119 119),Z1615,Z1615⟩,⟨Z2604,(R Z7531 u104 104),Z2604,Z2604⟩,Z3420⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3756,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4897 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6857 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2831 u56 56),Z7845,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4032 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1250 u72 72),(R Z5427 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2316 101),(R Z7029 u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3101 u108 108)⟩,⟨⟨Z753,Z4532,Z753,Z753⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z6063 u34 34) u98 98),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2450,Z7385,Z2450,Z2450⟩,(R Z3288 u56 56)⟩,⟨⟨Z925,(R (R Z4781 u8 8) u72 72),Z925,Z925⟩,⟨(R u94 Z1648 94),(R (R Z6546 u34 34) u98 98),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7648 u34 34) u98 98),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33671 ok33671)
